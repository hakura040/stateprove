'use strict';
const { prepareInvocations, invocationState, deadlineMs, canRespond } = require('./invocations.cjs');
const { shortestCycle, explainTrace } = require('./trace-analysis.cjs');
const { evaluate } = require('./temporal.cjs');
const { observeBranches, measure } = require('./branches.cjs');
const { diagnostics } = require('./diagnostics.cjs');
const { monitor, fairCycle } = require('./liveness.cjs');
const { applyEffects, tick } = require('./timers.cjs');

// Explore a finite event alphabet using XState v5's pure transition API.
function checkNode(node, step) {
  if (node.after && !step) {
    throw new Error('Use timeStepMs for after');
  }
  for (const child of Object.values(node.states || {})) checkNode(child, step);
}

const { boundedMachine, historyOf } = require('./snapshot.cjs');
const { dataKey } = require('./data-key.cjs');

function stateKey(snapshot, timers, pending) {
  if (snapshot.status === 'error' && snapshot.error) throw snapshot.error;
  if (snapshot.status === 'error') {
    throw new Error('Error snapshot during exploration');
  }
  const context = snapshot.context;
  if (!context || Object.getPrototypeOf(context) !== Object.prototype) {
    throw new Error('Expected a plain context object');
  }
  const entries = dataKey(context);
  return JSON.stringify([snapshot.status, snapshot.value, snapshot.output === undefined ? [] : [dataKey(snapshot.output)], entries, [...timers], historyOf(snapshot), pending], (_, value) =>
    Object.is(value, -0) ? { negativeZero: true } : value);
}

function pathTo(node) {
  const trace = [];
  while (node) {
    const { value, context, status } = node.snapshot;
    trace.push({ ...node.action, value, context, status, output: node.snapshot.output, history: historyOf(node.snapshot) });
    node = node.parent;
  }
  return trace.reverse();
}

// A reachable cycle of enabled external events refutes universal termination.
// Repeatedly discard sinks, then follow surviving edges until a node repeats.
function cycleTrace(nodes) {
  const sinks = [];
  for (const node of nodes) {
    node.outDegree = node.edges.length;
    if (!node.outDegree) sinks.push(node);
  }
  for (const sink of sinks) {
    for (const parent of sink.predecessors) {
      if (--parent.outDegree === 0) sinks.push(parent);
    }
  }
  let node = nodes.find(n => n.outDegree);
  if (!node) return;
  const trace = pathTo(node);
  const positions = new Map();
  while (!positions.has(node)) {
    positions.set(node, trace.length - 1);
    const edge = node.edges.find(e => e.to.outDegree);
    node = edge.to;
    const { value, context, status } = node.snapshot;
    trace.push({ ...edge.action, value, context, status, output: node.snapshot.output, history: historyOf(node.snapshot) });
  }
  return { trace, cycleStart: positions.get(node) };
}

function inputWait(parent, action, options) {
  if (!parent || (action.event && !action.event.type.startsWith('xstate.'))) {
    return options.minEventDelayMs ?? 0;
  }
  return Math.max(0, parent.wait - (action.advanceMs || 0));
}

function search(machine, options, diag, collect) {
  const { events, timeStepMs, input, invariant, target, checkDeadlock = false, checkTermination = false,
    maxStates = 10000, timeoutMs = 5000 } = options;
  if (timeStepMs !== undefined && (!Number.isSafeInteger(timeStepMs) || timeStepMs <= 0)) {
    throw new RangeError('timeStepMs must be a positive safe integer');
  }
  if (!Array.isArray(events) || (!events.length && !timeStepMs && !options.invokeOutcomes) ||
      events.some(event => !event || typeof event.type !== 'string' || !event.type || event.type.startsWith('xstate.'))) {
    throw new TypeError('Provide external events, or an empty array with timeStepMs or invokeOutcomes');
  }
  if (!Number.isSafeInteger(maxStates) || maxStates < 1 || !Number.isFinite(timeoutMs) || timeoutMs <= 0) {
    throw new RangeError('Expected positive maxStates and timeoutMs');
  }
  if ((options.waitForInput && !timeStepMs) || (options.minEventDelayMs !== undefined &&
      (!timeStepMs || !Number.isSafeInteger(options.minEventDelayMs) || options.minEventDelayMs < 0 ||
       options.minEventDelayMs % timeStepMs))) throw new TypeError('Invalid input timing grid');
  const live = options.liveness;
  const fair = live?.weakFairness ?? [];
  const strong = live?.strongFairness ?? [];
  const batch = options.properties;
  if (batch !== undefined && (!batch || typeof batch !== 'object' || Array.isArray(batch) ||
      !Object.keys(batch).length || live || invariant || target || checkDeadlock || checkTermination)) {
    throw new TypeError('Use a nonempty properties map separately from single checks');
  }
  if (live !== undefined && (!live || typeof live.to !== 'string' || !live.to ||
      (live.from !== undefined && (typeof live.from !== 'string' || !live.from)) ||
      (live.withinMs !== undefined && (!timeStepMs || !Number.isSafeInteger(live.withinMs) ||
        live.withinMs < 0 || live.withinMs % timeStepMs)) ||
      !Array.isArray(fair) || !Array.isArray(strong) || [...fair, ...strong].some(label => label !== '$time' && !events.some(e => e.type === label)) ||
      events.some(e => e.type === '$time'))) throw new TypeError('Invalid liveness property');
  if (!batch && !live && !invariant && !target && !checkDeadlock && !checkTermination) throw new TypeError('Specify a property to explore');
  const runtime = options.xstate || require('xstate');
  const deadline = Date.now() + timeoutMs;
  const seen = new Map();
  const queue = [];
  let transitions = 0;
  let witness;
  let alphabet, delays;
  function answer(result, code, node) {
    return { result, code, ...(alphabet?.size ? { modeledInvocations: [...alphabet.keys()] } : {}), states: seen.size, transitions, witness,
      ...(node ? { trace: pathTo(node) } : {}) };
  }
  function enqueueTransition([snapshot, effects], parent, event) {
    const timers = new Map(parent?.timers);
    applyEffects(timers, effects, timeStepMs, alphabet);
    return enqueue({ snapshot, timers, action: { event } }, parent);
  }
  function enqueue({ snapshot, timers, action }, parent) {
    if (snapshot.status === 'done') timers.clear();
    const { pending, remaining } = invocationState(snapshot, parent, action.event, alphabet, delays, action.advanceMs);
    diag.branches.visit(snapshot);
    const age = monitor(live, snapshot, parent, action);
    const wait = inputWait(parent, action, options);
    const key = stateKey(snapshot, timers, [pending, [...remaining], age, wait]);
    function link(to) {
      if (!parent || !(checkTermination || live || batch)) return;
      parent.edges.push({ action, to });
      to.predecessors.push(parent);
    }
    const node = { snapshot, parent, action, timers, pending, remaining, age, wait };
    if (collect) { collect(key, snapshot, parent?.key, action); node.key = key; }
    if (age != null && age > live.withinMs) return answer('FAILS', 'RESPONSE_TIMEOUT', node);
    if (invariant) {
      const holds = invariant(snapshot);
      if (typeof holds !== 'boolean') throw new TypeError('Invariant must return a boolean');
      if (!holds) return answer('FAILS', 'INVARIANT_VIOLATION', node);
    }
    if (seen.has(key)) return link(seen.get(key));
    if (seen.size >= maxStates) return answer('UNKNOWN', 'STATE_LIMIT');
    if (checkTermination || live || batch) {
      node.edges = [];
      node.predecessors = [];
    }
    diag.visit(snapshot);
    seen.set(key, node);
    link(node);
    queue.push(node);
    if (target && !witness && snapshot.matches(target)) {
      witness = pathTo(node);
      if (!live && !invariant && !checkDeadlock && !checkTermination) return answer('REACHED', 'TARGET_REACHED');
    }
  }
  try {
    checkNode(machine.config, timeStepMs);
    let mayStall;
    ({ machine, alphabet, mayStall, delays } = prepareInvocations(machine, runtime, options.invokeOutcomes, options.invokeDelayMs, options.timeStepMs));
    machine = boundedMachine(machine, options.maxMicrosteps);
    diag.branches = observeBranches(machine, options);
    const initial = enqueueTransition(runtime.initialTransition(machine, input), null, null);
    if (initial) return initial;
    for (const node of queue) {
      if (node.snapshot.status === 'done') {
        if (node.age != null) return answer('FAILS', 'RESPONSE_MISSING', node);
        continue;
      }
      // A timer must advance before we can infer an indefinite wait.
      const canStall = !node.timers.size && node.pending.length > 0 &&
        node.pending.every(id => mayStall.has(id));
      let externalEnabled = false;
      // XState after timers run during the tick. Deliver all due responses
      // before accepting new external input or advancing the clock again.
      const due = deadlineMs(node.remaining) === 0;
      // A response deadline creates an independent clock even without after.
      const idle = node.wait > 0 || options.waitForInput ||
        (node.age != null && live.withinMs != null);
      let enabled = !due && (idle || node.timers.size > 0 || node.remaining.size > 0);
      if (enabled) {
        if (Date.now() >= deadline) return answer('UNKNOWN', 'TIME_LIMIT');
        const jump = !batch && options.skipIdleTime !== false && !idle && !events.length && !node.pending.some(id =>
          !node.remaining.has(id) && alphabet.get(id).length);
        const next = tick(runtime, machine, node, timeStepMs, jump, alphabet);
        transitions++;
        const result = enqueue(next, node);
        if (result) return result;
      }
      for (const id of node.pending) {
        if (!canRespond(node.remaining, id, due)) continue;
        for (const outcome of alphabet.get(id)) {
          if (Date.now() >= deadline) return answer('UNKNOWN', 'TIME_LIMIT');
          enabled = true;
          transitions++;
          const next = runtime.transition(machine, node.snapshot, outcome);
          const result = enqueueTransition(next, node, outcome);
          if (result) return result;
        }
      }
      if (batch && canStall && !node.wait) {
        node.edges.push({ action: { event: null }, to: node });
        node.predecessors.push(node);
      }
      if (due || node.wait) continue;
      for (const event of events) {
        if (Date.now() >= deadline) return answer('UNKNOWN', 'TIME_LIMIT');
        const next = runtime.transition(machine, node.snapshot, event);
        transitions++;
        if (next[0] === node.snapshot && !node.snapshot.can(event)) continue;
        diag.used.add(event.type);
        externalEnabled = true;
        enabled = true;
        const result = enqueueTransition(next, node, event);
        if (result) return result;
      }
      // External input can rescue a deadlock, but is not guaranteed to arrive.
      if (node.age != null && (!enabled || (canStall && !node.edges.some(e => [...fair, ...strong].includes(e.action.event?.type))))) {
        return answer('FAILS', canStall ? 'INVOCATION_STALLED' : 'RESPONSE_MISSING', node);
      }
      if (canStall && (checkTermination || (checkDeadlock && !externalEnabled))) {
        return { ...answer('FAILS', 'INVOCATION_STALLED', node), stalledInvocations: node.pending };
      }
      if ((checkDeadlock || checkTermination) && !enabled) return answer('FAILS', 'DEADLOCK', node);
    }
    if (batch) {
      const checks = evaluate(queue, batch, machine.root, deadline, diag.warnings);
      const values = Object.values(checks);
      const verdict = values.some(v => v.result === 'FAILS') ? ['FAILS','PROPERTY_VIOLATION']
        : values.some(v => v.result === 'UNKNOWN') ? ['UNKNOWN','INCONCLUSIVE_PROPERTIES']
        : ['EXHAUSTED','PROPERTIES_HOLD'];
      return { ...answer(...verdict), checks };
    }
    if (checkTermination) {
      const cycle = cycleTrace(queue);
      if (cycle) {
        const walk = options.minimize ? shortestCycle(queue, cycle, pathTo, 100000, deadline) : cycle;
        return { ...answer('FAILS', 'NON_TERMINATING_CYCLE'), ...walk, originalSteps: cycle.trace.length - 1 };
      }
    }
    if (live) {
      const cycle = fairCycle(queue, fair, pathTo, deadline, strong);
      if (cycle) return { ...answer('FAILS', 'RESPONSE_CYCLE'), ...cycle };
    }
    return answer('EXHAUSTED', target && !witness ? 'TARGET_UNREACHABLE' : 'EVENTS_EXHAUSTED');
  } catch (error) {
    const message = error?.message || String(error);
    const code = message === 'Liveness time limit' ? 'TIME_LIMIT' : /Infinite loop detected:.*microsteps/.test(message) ? 'MICROSTEP_LIMIT' : 'EXPLORATION_ERROR';
    return { ...answer('UNKNOWN', code), message };
  }
}

// Accept a JSON round trip of a trace, including reordered object keys.
function sameOutcome(a, b) {
  if (Object.is(a, b)) return true;
  if (!a || !b || typeof a !== 'object' || typeof b !== 'object') return false;
  if (Array.isArray(a)) {
    if (!Array.isArray(b) || a.length !== b.length) return false;
  } else if (Object.getPrototypeOf(a) !== Object.prototype ||
             Object.getPrototypeOf(b) !== Object.prototype) return false;
  const keys = Object.keys(a);
  return keys.length === Object.keys(b).length &&
    keys.every(key => Object.hasOwn(b, key) && sameOutcome(a[key], b[key]));
}

// Compare every stable snapshot, including the initial one, on a real actor.
function replayExploration(machine, trace, options = {}) {
  if (!Array.isArray(trace) || !trace.length) throw new TypeError('Expected a non-empty exploration trace');
  const runtime = options.xstate || require('xstate');
  const prepared = prepareInvocations(machine, runtime, options.invokeOutcomes, options.invokeDelayMs, options.timeStepMs);
  machine = prepared.machine;
  const clock = new runtime.SimulatedClock();
  // Observe actual deliveries and clock deadlines independently of search.tick.
  const timers = new Map();
  const schedule = clock.setTimeout.bind(clock);
  const cancel = clock.clearTimeout.bind(clock);
  clock.setTimeout = (fn, ms) => {
    const id = schedule(() => { timers.delete(id); fn(); }, ms);
    timers.set(id, clock.now() + ms);
    return id;
  };
  clock.clearTimeout = id => { timers.delete(id); cancel(id); };
  const fired = [];
  const keys = [];
  const ages = [];
  const enabled = [];
  const actor = runtime.createActor(boundedMachine(machine, options.maxMicrosteps), {
    input: options.input, clock,
    inspect(e) {
      if (e.type === '@xstate.event' && e.event.type.startsWith('xstate.after.')) fired.push(e.event.type);
    },
  });
  const observed = [];
  let previous;
  let requestedAt;
  let failure;
  actor.subscribe({ error: error => { failure = error; } });
  try {
    actor.start();
    for (const [index, step] of trace.entries()) {
      fired.length = 0;
      if (previous?.snapshot.status === 'done') return { matched: false, mismatchAt: index, observed };
      let completion;
      if (index === 0) {
        if (step.event !== null || step.advanceMs !== undefined) throw new Error('Expected initial snapshot');
      } else if (step.event === null && Number.isSafeInteger(step.advanceMs) && step.advanceMs > 0) {
        const idle = previous.wait > 0 || options.waitForInput ||
          (previous.age != null && options.liveness?.withinMs != null);
        const allowed = idle || timers.size || previous.remaining.size;
        const compress = options.skipIdleTime !== false && !idle && options.events?.length === 0 &&
          !previous.pending.some(id => !previous.remaining.has(id) && prepared.alphabet.get(id).length);
        let expected = options.timeStepMs;
        if (compress) {
          expected = Math.min(...timers.values()) - clock.now();
          for (const range of previous.remaining.values()) expected = Math.min(expected, range.min || options.timeStepMs);
        }
        if (!allowed || (options.events && (!options.timeStepMs || step.advanceMs !== expected)) ||
            (options.timeStepMs !== undefined && (!Number.isSafeInteger(options.timeStepMs) ||
            options.timeStepMs <= 0 || step.advanceMs % options.timeStepMs)) ||
            clock.now() + step.advanceMs > Math.min(...timers.values()) ||
            step.advanceMs > deadlineMs(previous.remaining)) {
          return { matched: false, mismatchAt: index, observed };
        }
        clock.increment(step.advanceMs);
      } else if (typeof step.event?.type === 'string' && step.advanceMs === undefined) {
        if (/^xstate\.(done|error)\.actor\./.test(step.event.type)) {
          const id = step.event.actorId;
          if (previous.pending.includes(id)) {
            completion = prepared.alphabet.get(id).find(candidate =>
              sameOutcome(candidate, step.event));
          }
          if (!completion) return { matched: false, mismatchAt: index, observed };
        }
        const due = deadlineMs(previous.remaining) === 0;
        if (completion ? !canRespond(previous.remaining, completion.actorId, due) : due) {
          return { matched: false, mismatchAt: index, observed };
        }
        if (!completion && (previous.wait || step.event.type.startsWith('xstate.') ||
            (options.events && !options.events.some(e => sameOutcome(e, step.event))) ||
            !previous.snapshot.can(step.event))) {
          return { matched: false, mismatchAt: index, observed };
        }
        actor.send(step.event);
      } else {
        throw new Error('Invalid exploration step ' + index);
      }
      if (failure) throw failure;
      const snapshot = actor.getSnapshot();
      // Recompute obligations using the actual actor clock, independently of monitor().
      const property = options.liveness;
      if (property && requestedAt === undefined &&
          (property.from ? snapshot.matches(property.from) : index === 0)) requestedAt = clock.now();
      let age = requestedAt === undefined ? null : (property.withinMs == null ? 0 : clock.now() - requestedAt);
      if (age != null && !(age > property.withinMs) && snapshot.matches(property.to)) {
        requestedAt = undefined;
        age = null;
      }
      const wait = inputWait(previous, step, options);
      if ((step.advanceMs === undefined && step.fired !== undefined) || !sameOutcome(step.fired ?? [], fired) ||
          (age != null && age > options.liveness.withinMs &&
           (options.expectedCode !== 'RESPONSE_TIMEOUT' || index !== trace.length - 1))) {
        return { matched: false, mismatchAt: index, observed };
      }
      previous = { snapshot, age, wait, ...invocationState(snapshot, previous, completion,
        prepared.alphabet, prepared.delays, step.advanceMs) };
      if (options.expectedCode) {
        const due = deadlineMs(previous.remaining) === 0;
        const labels = new Set();
        if (!due && !wait) for (const e of options.events || []) if (snapshot.can(e)) labels.add(e.type);
        if (!due && (timers.size || previous.remaining.size || wait || options.waitForInput ||
            (age != null && options.liveness.withinMs != null))) labels.add('$time');
        enabled.push(labels);
        ages.push(age);
        keys.push(stateKey(snapshot, [...timers.values()].map(t => t - clock.now()),
          [previous.pending, [...previous.remaining], age, wait]));
      }
      const { value, context, status } = snapshot;
      const history = historyOf(snapshot);
      observed.push({ value, context, status, output: snapshot.output, history, elapsedMs: clock.now() });
      if ((step.history && JSON.stringify(step.history) !== JSON.stringify(history)) ||
          !sameOutcome(snapshot.output, step.output) || status !== step.status || JSON.stringify(value) !== JSON.stringify(step.value) ||
          !sameOutcome(context, step.context)) {
        return { matched: false, mismatchAt: index, observed };
      }
    }
    const { expectedCode: code, cycleStart: start, liveness: live } = options;
    if (code) {
      const mismatch = { matched: false, mismatchAt: trace.length - 1, observed };
      const last = previous.snapshot;
      const dead = last.status !== 'done' && !enabled.at(-1).size && !previous.pending.length;
      if (code === 'RESPONSE_TIMEOUT') {
        if (!(ages.at(-1) != null && ages.at(-1) > live.withinMs)) return mismatch;
      } else if (code === 'RESPONSE_MISSING') {
        if (ages.at(-1) == null || !(last.status === 'done' || dead)) return mismatch;
      } else if (code === 'RESPONSE_CYCLE' || code === 'NON_TERMINATING_CYCLE') {
        if (code === 'NON_TERMINATING_CYCLE' && !options.checkTermination) return mismatch;
        if (!Number.isInteger(start) || start < 0 || start >= trace.length - 1 ||
            keys[start] !== keys.at(-1)) return mismatch;
        if (code === 'RESPONSE_CYCLE') {
          if (ages.slice(start).some(age => age == null)) return mismatch;
          for (const label of live.strongFairness || []) {
            if (enabled.slice(start).some(set => set.has(label)) &&
                !trace.slice(start + 1).some(s => (s.advanceMs ? '$time' : s.event.type) === label)) return mismatch;
          }
          for (const label of live.weakFairness || []) {
            if (enabled.slice(start).every(set => set.has(label)) &&
                !trace.slice(start + 1).some(s => (s.advanceMs ? '$time' : s.event.type) === label)) return mismatch;
          }
        }
      } else if (code === 'INVOCATION_STALLED') {
        const fair = [...(live?.weakFairness || []), ...(live?.strongFairness || [])];
        const stalls = options.checkTermination || (options.checkDeadlock && !enabled.at(-1).size) ||
          (previous.age != null && !fair.some(label => enabled.at(-1).has(label)));
        if (!stalls || timers.size || !previous.pending.length || !previous.pending.every(id => prepared.mayStall.has(id))) return mismatch;
      } else if (code === 'DEADLOCK') {
        if (!dead || !(options.checkDeadlock || options.checkTermination)) return mismatch;
      } else if (code === 'INVARIANT_VIOLATION') {
        if (options.invariant?.(last) !== false) return mismatch;
      } else if (code === 'TARGET_REACHED') {
        if (!options.target || !last.matches(options.target)) return mismatch;
      } else return mismatch;
    }
    return { matched: true, observed };
  } finally {
    actor.stop();
  }
}

// Remove contiguous chunks only when the actor reproduces the same failure.
// Never remove the initial snapshot, and remap a surviving loop boundary.
function minimizeCounterexample(machine, result, options) {
  if (result.result !== 'FAILS' || !result.trace?.length || !Array.isArray(options?.events)) {
    throw new TypeError('Expected a failing trace and its exploration options');
  }
  let { trace, cycleStart } = result;
  const deadline = Date.now() + (options.timeoutMs ?? 5000);
  function verify(candidate, start) {
    return replayExploration(machine, candidate, { ...options, expectedCode: result.code, cycleStart: start });
  }
  let replay = verify(trace, cycleStart);
  if (!replay.matched) throw new Error('Original counterexample did not replay');
  let attempts = 0;
  outer: for (let width = Math.floor((trace.length - 1) / 2); width; width = Math.floor(width / 2)) {
    for (let i = 1; i + width <= trace.length;) {
      if (attempts >= 128 || Date.now() >= deadline) break outer;
      if (cycleStart >= i && cycleStart < i + width) { i++; continue; }
      const start = cycleStart >= i + width ? cycleStart - width : cycleStart;
      const candidate = [...trace.slice(0, i), ...trace.slice(i + width)];
      attempts++;
      const check = verify(candidate, start);
      if (!check.matched) { i++; continue; }
      trace = candidate;
      cycleStart = start;
      replay = check;
    }
  }
  const reduced = { ...result, trace, cycleStart, replays: { ...result.replays, trace: replay },
    reduction: { before: result.trace.length - 1, after: trace.length - 1, attempts } };
  if (cycleStart != null) reduced.zeroTimeCycle = !trace.slice(cycleStart + 1).some(s => s.advanceMs);
  return { ...reduced, analysis: explainTrace(reduced) };
}

function searchWithReplay(machine, options, diag) {
  const result = search(machine, options, diag);
  if (result.cycleStart !== undefined) {
    result.zeroTimeCycle = !result.trace.slice(result.cycleStart + 1).some(s => s.advanceMs);
  }
  if (result.trace && options.explain) result.analysis = explainTrace(result);
  if (result.result === 'FAILS' && result.trace && options.minimize) {
    try {
      const reduced = minimizeCounterexample(machine, result, options);
      reduced.reduction.before = result.originalSteps ?? reduced.reduction.before;
      if (!result.witness || !options.replayOnActor) return reduced;
      Object.assign(result, reduced);
    } catch (error) {
      return { ...result, result: 'UNKNOWN', code: 'REPLAY_ERROR', message: error.message };
    }
  }
  if (!options.replayOnActor || (!result.trace && !result.witness)) return result;
  const replays = {};
  try {
    for (const name of ['trace', 'witness']) {
      if (!result[name]) continue;
      replays[name] = replayExploration(machine, result[name], { ...options,
        expectedCode: name === 'trace' ? result.code : 'TARGET_REACHED', cycleStart: result.cycleStart });
      if (!replays[name].matched) {
        return { ...result, result: 'UNKNOWN', code: 'REPLAY_MISMATCH', replays };
      }
    }
    return { ...result, replays };
  } catch (error) {
    return { ...result, result: 'UNKNOWN', code: 'REPLAY_ERROR', message: error.message, replays };
  }
}

// Report the scope of this run, including early exits and replay failures.
// Never expose event payloads, service data or input in the summary.
function exploreXState(machine, options) {
  const diag = diagnostics(machine, options);
  const result = diag.warnings.some(w => w.field.startsWith('liveness.'))
    ? { result: 'UNKNOWN', code: 'UNKNOWN_STATE_REFERENCE', states: 0, transitions: 0 }
    : searchWithReplay(machine, options, diag);
  diag.finish(result);
  if (result.result === 'EXHAUSTED' || result.checks) diag.branches?.diagnose(diag.warnings);
  for (const name of Object.keys(options.properties || {})) {
    if (!result.checks || result.checks[name]?.result === 'UNKNOWN') {
      diag.warnings.push({ code: 'UNCHECKED_PROPERTY', field: name });
    }
  }
  const ids = result.modeledInvocations || [];
  const assumptions = ['supplied-events-and-input-only', 'stable-snapshots-only', 'pure-deterministic-functions'];
  if (ids.length) assumptions.push('declared-outcomes-only');
  if (options.timeStepMs) assumptions.push('discrete-time', 'after-before-responses');
  const replay = result.code === 'REPLAY_ERROR' ? 'error'
    : result.code === 'REPLAY_MISMATCH' ? 'mismatch'
    : result.replays ? 'matched' : 'not-run';
  const coverage = {
    exhaustive: result.result === 'EXHAUSTED',
    eventDomain: 'finite',
    eventCount: options.events.length,
    eventTypes: [...new Set(options.events.map(e => e.type))],
    strongFairness: options.liveness?.strongFairness || [],
    weakFairness: options.liveness?.weakFairness || [],
    properties: options.properties ? Object.keys(options.properties) : ['liveness', 'invariant', 'target', 'checkDeadlock', 'checkTermination'].filter(k => options[k]),
    waitForInput: !!options.waitForInput,
    minEventDelayMs: options.minEventDelayMs ?? 0,
    timeResolutionMs: options.timeStepMs ?? null,
    asyncBehavior: ids.length ? 'modeled' : result.result === 'UNKNOWN' ? 'unknown' : 'none',
    invocations: ids.map(id => ({
      id,
      outcomes: options.invokeOutcomes[id].length,
      mayStall: options.invokeOutcomes[id].some(choice => choice.never === true),
      delayMs: options.invokeDelayMs?.[id] ?? null,
    })),
    assumptions,
    replay,
    inconclusiveReason: result.result === 'UNKNOWN' ? result.code : null,
  };
  coverage.report = measure(diag, coverage, result);
  return { ...result, coverage, warnings: diag.warnings };
}

module.exports = { search, exploreXState, replayExploration, minimizeCounterexample };

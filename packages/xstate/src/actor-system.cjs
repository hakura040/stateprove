'use strict';
const { diagnostics } = require('./diagnostics.cjs');
const { dataKey } = require('./data-key.cjs');

// Run each prefix from a clean root. A stable snapshot is sampled only after
// XState has drained all synchronous mailboxes, including parent notifications.
function exploreActorSystem(machine, options, collect) {
  const { events, input, target, invariant, checkDeadlock, maxStates = 1000,
    maxMessages = 1000, timeoutMs = 5000 } = options;
  if (!Array.isArray(events) || events.some(e => !e || typeof e.type !== 'string' ||
      !e.type || e.type.startsWith('xstate.')) || (!target && !invariant && !checkDeadlock) ||
      ![maxStates, maxMessages, timeoutMs].every(n => Number.isSafeInteger(n) && n > 0)) {
    throw new TypeError('Expected external events, a property and positive integer limits');
  }
  const supported = new Set(['events','input','target','invariant','checkDeadlock','maxStates',
    'maxMessages','timeoutMs','xstate']);
  for (const key of Object.keys(options)) {
    if (!supported.has(key)) throw new TypeError('Unsupported actor system option: ' + key);
  }
  const diag = diagnostics(machine, options);
  const runtime = options.xstate || require('xstate');
  const deadline = Date.now() + timeoutMs;
  const seen = new Set();
  const logicIds = new Map();
  let transitions = 0;
  let witness;
  function result(result, code, trace) {
    diag.finish({ result });
    return { result, code, warnings: diag.warnings, states: seen.size, transitions, trace, witness,
      coverage: { exhaustive: result === 'EXHAUSTED', eventTypes: events.map(e => e.type),
        assumptions: ['synchronous-state-machines', 'deterministic-actions', 'stable-mailboxes'] } };
  }
  function read(ref) {
    const s = ref.getSnapshot();
    if (s.status === 'error') throw s.error || new Error('Actor error');
    if (!logicIds.has(ref.logic)) logicIds.set(ref.logic, logicIds.size);
    const history = Object.fromEntries(Object.entries(s.historyValue).map(
      ([id, nodes]) => [id, nodes.map(n => n.id)]));
    const children = Object.fromEntries(Object.entries(s.children).map(([id, child]) => [id, read(child)]));
    return { logic: logicIds.get(ref.logic), value: s.value, status: s.status, context: s.context,
      history, children, ...(s.output === undefined ? {} : { output: s.output }) };
  }
  function run(path) {
    let failure;
    let count = 0;
    let messages = [];
    function fail(message) {
      failure = new Error(message);
      throw failure;
    }
    const actor = runtime.createActor(machine, { input, id: 'root',
      clock: { setTimeout() { fail('Actor timers are unsupported'); }, clearTimeout() {} },
      inspect(e) {
        if (e.type === '@xstate.actor' && !e.actorRef.logic.__xstatenode) fail('Expected a state machine actor');
        if (e.type === '@xstate.event' || e.type === '@xstate.microstep') {
          if (++count > maxMessages) fail('MESSAGE_LIMIT');
          if (Date.now() >= deadline) fail('TIME_LIMIT');
        }
        if (e.type === '@xstate.event') messages.push({
          from: e.sourceRef?.id ?? null, to: e.actorRef.id, type: e.event.type,
        });
      },
    });
    actor.subscribe({ error(err) { failure ||= err; } });
    try {
      actor.start();
      for (const event of path) {
        if (failure) throw failure;
        messages = [];
        count = 0;
        actor.send(event);
      }
      if (failure) throw failure;
      const s = actor.getSnapshot();
      const enabled = s.status === 'active' ? events.filter(e => s.can(e)) : [];
      return { state: read(actor), messages, enabled, matches: target && s.matches(target) };
    } finally { actor.stop(); }
  }
  const queue = [{ path: [], trace: [] }];
  try {
    for (const { path, trace, parentKey } of queue) {
      if (Date.now() >= deadline) return result('UNKNOWN', 'TIME_LIMIT');
      const { state, messages, enabled, matches } = run(path);
      if (path.length) transitions++;
      const key = JSON.stringify(dataKey(state));
      const next = [...trace, { event: path.at(-1) ?? null, ...state, messages }];
      if (collect) collect(key, state, parentKey, { event:path.at(-1) ?? null, messages }, run);
      if (invariant) {
        const ok = invariant(state);
        if (typeof ok !== 'boolean') throw new Error('Expected a boolean invariant');
        if (!ok) return result('FAILS', 'INVARIANT_VIOLATION', next);
      }
      if (seen.has(key)) continue;
      if (seen.size >= maxStates) return result('UNKNOWN', 'STATE_LIMIT');
      seen.add(key);
      if (matches && !witness) {
        witness = next;
        if (!invariant && !checkDeadlock) return result('REACHED', 'TARGET_REACHED');
      }
      if (checkDeadlock && state.status === 'active' && !enabled.length) {
        return result('FAILS', 'DEADLOCK', next);
      }
      for (const event of enabled) {
        diag.used.add(event.type);
        queue.push({ parentKey:key, path: [...path, event], trace: next });
      }
    }
    return result('EXHAUSTED', target && !witness ? 'TARGET_UNREACHABLE' : 'EVENTS_EXHAUSTED');
  } catch (error) {
    const message = error?.message || String(error);
    const code = ['MESSAGE_LIMIT', 'TIME_LIMIT'].includes(message) ? message : 'ACTOR_ERROR';
    return { ...result('UNKNOWN', code), message };
  }
}

module.exports = { exploreActorSystem };

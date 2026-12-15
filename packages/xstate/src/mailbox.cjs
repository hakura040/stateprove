'use strict';
const { dataKey } = require('./data-key.cjs');
const { fairCycle } = require('./liveness.cjs');

// Explicit transport for a fixed set of XState machines. Only emit(message)
// crosses the boundary. No mutation of ActorSystem internals or real I/O.
function exploreMailboxes(machines, options) {
  const { capacity = 8, order = 'fifo', delaySteps = 0, loss = false, duplicate = false,
    inputs = [], invariant, target, eventually, checkDeadlock, timeoutMs = 5000,
    maxStates = 10000 } = options;
  const ids = Object.keys(machines);
  if (!ids.length || ![capacity, maxStates, timeoutMs].every(n => Number.isSafeInteger(n) && n > 0) ||
      !Number.isSafeInteger(delaySteps) || delaySteps < 0 || !['any','fifo'].includes(order) ||
      ![invariant, target, eventually, checkDeadlock].some(Boolean)) throw new TypeError('Invalid mailbox options');
  const xs = require('xstate');
  const logic = Object.fromEntries(ids.map(id => {
    const m = machines[id].provide({});
    m.options.maxIterations = 1000;
    return [id, m];
  }));
  const deadline = Date.now() + timeoutMs;
  const queue = [];
  const seen = new Map();
  let transitions = 0;
  let witness;
  function pathTo(node) {
    const path = [];
    for (; node; node = node.parent) path.push({ ...node.action, ...node.snapshot });
    return path.reverse();
  }
  function answer(result, code, node) {
    return { result, code, states: seen.size, transitions, witness,
      ...(node && { trace: pathTo(node) }),
      coverage: { exhaustive: result === 'EXHAUSTED', capacity, order, delaySteps, loss, duplicate } };
  }
  function validate({ to, event }) {
    if (!Object.hasOwn(logic, to) || typeof event?.type !== 'string' || !event.type ||
        event.type.startsWith('xstate.')) throw new Error('Invalid destination or event');
    dataKey(event);
  }
  function collect(from, pair, messages) {
    const [snapshot, effects] = pair;
    if (!['active','done'].includes(snapshot.status) || Object.keys(snapshot.children).length) {
      throw new Error('Expected a standalone machine');
    }
    for (const effect of effects) {
      const msg = effect.params?.event;
      if (effect.type !== 'xstate.emit' || msg?.type !== 'message') throw new Error('Unsupported mailbox effect: ' + effect.type);
      validate(msg);
      messages.push({ from, to: msg.to, event: structuredClone(msg.event), wait: delaySteps, copied: false });
    }
    return snapshot;
  }
  function holds(predicate, context) {
    const ok = predicate(context);
    if (typeof ok !== 'boolean') throw new Error('Expected a boolean predicate');
    return ok;
  }
  function enqueue(actors, messages, parent, action) {
    if (Date.now() >= deadline) throw new Error('TIME_LIMIT');
    if (parent) transitions++;
    const states = Object.fromEntries(ids.map(id => {
      const s = actors[id];
      const history = Object.fromEntries(Object.entries(s.historyValue).map(([k,v]) => [k,v.map(n => n.id)]));
      return [id, { value: s.value, context: s.context, status: s.status, history,
        ...(s.output === undefined ? {} : { output: s.output }) }];
    }));
    const context = { actors: states, messages };
    const value = Object.fromEntries(ids.map(id => [id, states[id].value]));
    const status = !messages.length && ids.every(id => actors[id].status === 'done') ? 'done' : 'active';
    const snapshot = { context, value, status };
    const age = eventually && (!parent || parent.age != null) && !holds(eventually, context) ? 0 : null;
    const node = { actors, snapshot, parent, action, age, edges: [], predecessors: [] };
    if (messages.length > capacity) return answer('UNKNOWN', 'MAILBOX_LIMIT', node);
    if (invariant && !holds(invariant, context)) return answer('FAILS', 'INVARIANT_VIOLATION', node);
    const key = JSON.stringify([dataKey(context), age]);
    const existing = seen.get(key);
    if (parent) {
      const to = existing || node;
      parent.edges.push({ action, to });
      to.predecessors.push(parent);
    }
    if (existing) return;
    if (seen.size >= maxStates) return answer('UNKNOWN', 'STATE_LIMIT');
    seen.set(key, node);
    queue.push(node);
    if (target && !witness && holds(target, context)) {
      witness = pathTo(node);
      if (!invariant && !eventually && !checkDeadlock) return answer('REACHED', 'TARGET_REACHED');
    }
  }
  try {
    inputs.forEach(validate);
    const initial = [];
    const actors = Object.fromEntries(ids.map(id => [id, collect(id, xs.initialTransition(logic[id]), initial)]));
    const early = enqueue(actors, initial, null, { event: null });
    if (early) return early;
    for (const node of queue) {
      const { actors, snapshot } = node;
      const { messages } = snapshot.context;
      function send(msg, tail, kind, index) {
        const { to, event } = msg;
        const next = { ...actors };
        if (actors[to].status === 'active') {
          next[to] = collect(to, xs.transition(logic[to], actors[to], event), tail);
        } else kind = 'discard';
        return enqueue(next, tail, node, { event: { type: kind, to, index, payload: event } });
      }
      for (const input of inputs) {
        if (actors[input.to].status !== 'active' || !actors[input.to].can(input.event)) continue;
        const r = send(input, [...messages], 'input');
        if (r) return r;
      }
      if (messages.some(m => m.wait)) {
        const r = enqueue(actors, messages.map(m => ({ ...m, wait: Math.max(0, m.wait - 1) })),
          node, { event: { type: 'tick' } });
        if (r) return r;
      }
      for (const [i, msg] of messages.entries()) {
        if (msg.wait || (order === 'fifo' && messages.slice(0, i).some(m => m.to === msg.to))) continue;
        const tail = messages.filter((_, j) => i !== j);
        let r = send(msg, [...tail], 'deliver', i);
        if (r) return r;
        if (loss) {
          r = enqueue(actors, tail, node, { event: { type: 'drop', index: i } });
          if (r) return r;
        }
        if (duplicate && !msg.copied) {
          const copy = { ...msg, copied: true };
          const both = [...messages];
          both.splice(i, 1, copy, structuredClone(copy));
          r = enqueue(actors, both, node, { event: { type: 'duplicate', index: i } });
          if (r) return r;
        }
      }
      if (!node.edges.length) {
        if (node.age != null) return answer('FAILS', 'RESPONSE_MISSING', node);
        if (checkDeadlock && snapshot.status === 'active') return answer('FAILS', 'DEADLOCK', node);
      }
    }
    if (eventually) {
      const cycle = fairCycle(queue, [], pathTo, deadline);
      if (cycle) return { ...answer('FAILS', 'RESPONSE_CYCLE'), ...cycle };
    }
    return answer('EXHAUSTED', target && !witness ? 'TARGET_UNREACHABLE' : 'EVENTS_EXHAUSTED');
  } catch (error) {
    return { ...answer('UNKNOWN', error.message === 'TIME_LIMIT' ? 'TIME_LIMIT' : 'MAILBOX_ERROR'), message: error.message };
  }
}
module.exports = { exploreMailboxes };

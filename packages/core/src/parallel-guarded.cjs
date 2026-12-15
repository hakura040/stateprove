'use strict';
const { proveParallel } = require('./parallel-proof.cjs');

// Pure, deterministic local steps. The order of keys is observable in JS.
function snapshotKey({ value, context }) {
  if (typeof value !== 'string' || !context || Object.getPrototypeOf(context) !== Object.prototype ||
      Reflect.ownKeys(context).length !== Object.keys(context).length ||
      !Object.values(context).every(v => typeof v === 'boolean' || typeof v === 'string' ||
        (Number.isSafeInteger(v) && !Object.is(v, -0)))) throw new TypeError('Expected flat scalar context');
  return JSON.stringify([value, context]);
}
function createGuarded(proveParallelIC3) {
  const auto = require('./parallel-search.cjs').portfolio(proveParallelIC3);
  return function proveGuarded(machines, options = {}) {
  if (options.symbolic && (options.portfolio || options.checkDeadlock || options.shared !== undefined ||
      options.symmetry !== undefined || options.rotation !== undefined || options.por || options.strategy)) {
    throw new TypeError('Expected symbolic safety without explicit reductions');
  }
  const prove = options.symbolic ? proveParallelIC3 : options.portfolio ? auto : proveParallel;
  if (!Array.isArray(machines) || !machines.length || new Set(machines.map(m=>m.id)).size !== machines.length) {
    throw new TypeError('Expected distinct machines');
  }
  const limit = options.maxLocalStates ?? 10000;
  if (!Number.isSafeInteger(limit) || limit < 1) throw new TypeError('Invalid local state limit');
  let local = 0;
  const tables = [], snapshots = new Map();
  const empty = { states:0, transitions:0, groups:0, retained:0, classes:0 };
  const unknown = code => ({...empty, result:'UNKNOWN', code, localStates:local});
  for (const m of machines) {
    const initial = snapshotKey(m.initial);
    const states = new Map([[initial, m.initial]]);
    snapshots.set(m.id, states);
    const transitions = [];
    if (++local > limit) return unknown('LOCAL_STATE_LIMIT');
    for (const [from, state] of states) for (const event of m.events) {
      const next = m.step(state, event);
      if (snapshotKey(state) !== from) throw new TypeError('Local step mutated its input');
      if (next === null) continue;
      const to = snapshotKey(next);
      if (!states.has(to)) {
        if (local >= limit) return unknown('LOCAL_STATE_LIMIT');
        states.set(to, next);
        local++;
      }
      transitions.push({from, event, to});
    }
    tables.push({ id:m.id, initial, states:[...states.keys()], events:m.events, transitions });
  }
  const forbidden = [], indices = [];
  for (const [k, pattern] of (options.forbidden ?? []).entries()) {
    let rows = [[]];
    if (!Object.keys(pattern).length) throw new TypeError('Empty pattern');
    for (const [id, value] of Object.entries(pattern)) {
      if (!snapshots.has(id) || typeof value !== 'string') throw new TypeError('Unknown machine or invalid state');
      const matches = [...snapshots.get(id)].filter(([,s]) => s.value === value);
      if (rows.length * matches.length + forbidden.length > limit) return unknown('PATTERN_LIMIT');
      rows = rows.flatMap(row => matches.map(([key]) => [...row, [id,key]]));
    }
    for (const row of rows) {
      forbidden.push(Object.fromEntries(row));
      indices.push(k);
    }
  }
  if (!forbidden.length && !options.checkDeadlock) {
    if (!options.forbidden?.length) throw new TypeError('Expected safety property');
    return { ...empty, result:'PROVED', code:'LOCAL_EXCLUSION', localStates:local };
  }
  const result = prove(tables, { ...options, forbidden });
  if (result.index >= 0) result.index = indices[result.index];
  if (result.result === 'FAILS') {
    const current = machines.map(m => m.initial);
    result.snapshots = [current.map(snapshotKey)];
    for (const event of result.trace) {
      for (const [i, m] of machines.entries()) if (m.events.includes(event)) {
        const next = m.step(current[i], event);
        if (!next || !tables[i].transitions.some(t => t.event === event &&
          t.from === snapshotKey(current[i]) && t.to === snapshotKey(next))) return unknown('REPLAY_MISMATCH');
        current[i] = next;
      }
      result.snapshots.push(current.map(snapshotKey));
    }
  }
  return result;
  };
}
module.exports = { createGuarded, snapshotKey };

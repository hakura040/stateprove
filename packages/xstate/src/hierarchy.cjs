'use strict';
const { dataKey } = require('./data-key.cjs');
const { boundedMachine, historyOf } = require('./snapshot.cjs');

// The same visible state can resume into different children. Retain both
// the ordered active configuration and XState's shallow/deep history.
function keyOf(s) {
  return JSON.stringify([s.status, s.value, s._nodes.map(n => n.id),
    dataKey(s.context), historyOf(s)]);
}

function alphabet(machine) {
  const events = new Set(), ids = new Set();
  function checkActions(actions) {
    if (actions.some(a => a?.type !== 'xstate.assign' || typeof a.resolve !== 'function')) {
      throw new TypeError('Hierarchical verification supports only pure assign actions');
    }
  }
  function visit(node) {
    const c = node.config;
    if (ids.has(node.id) || c.invoke || c.after || c.always || c.output !== undefined ||
        c.activities || c.defer || c.delays) {
      throw new TypeError('Expected distinct nodes without services, timers, always or output');
    }
    ids.add(node.id);
    checkActions(node.entry);
    checkActions(node.exit);
    checkActions(node.initial.actions);
    for (const type of Object.keys(c.on || {})) {
      if (!type || type.includes('*') || type.startsWith('xstate.')) {
        throw new TypeError('Expected explicit external event names');
      }
      events.add(type);
    }
    for (const rules of node.transitions.values()) for (const rule of rules) checkActions(rule.actions);
    for (const child of Object.values(node.states)) visit(child);
  }
  visit(machine.root);
  return [...events];
}

// Compile a partial XState value (including a conjunction of regions)
// to a set of nodes. Reject misspellings instead of proving them unreachable.
function selector(node, value) {
  if (typeof value === 'string') {
    for (const key of value.split('.')) {
      if (!key || !Object.hasOwn(node.states, key) || node.states[key].type === 'history') {
        throw new TypeError('Unknown state path: ' + value);
      }
      node = node.states[key];
    }
    return [node];
  }
  if (!value || Object.getPrototypeOf(value) !== Object.prototype ||
      !Object.keys(value).length || (node.type !== 'parallel' && Object.keys(value).length !== 1)) {
    throw new TypeError('Expected a nonempty XState value');
  }
  return Object.entries(value).flatMap(([key, nested]) => {
    if (!Object.hasOwn(node.states,key) || node.states[key].type === 'history') {
      throw new TypeError('Unknown state: ' + key);
    }
    return selector(node.states[key],nested);
  });
}

function compileHierarchy(input, options) {
  const { initialTransition, transition } = require('xstate');
  const { maxLocalStates = 10000, forbidden = [], checkDeadlock = false } = options;
  if (!Number.isSafeInteger(maxLocalStates) || maxLocalStates < 1 || !input.length ||
      !Array.isArray(forbidden) || typeof checkDeadlock !== 'boolean' || (!forbidden.length && !checkDeadlock)) {
    throw new TypeError('Expected a positive local limit, machines and a safety property');
  }
  const machines = input.map(m => boundedMachine(m,options.maxMicrosteps));
  const indices = new Map();
  const models = machines.map((m,i) => {
    const id = m.config.id;
    if (!id || typeof id !== 'string' || indices.has(id)) throw new TypeError('Expected distinct machine IDs');
    indices.set(id,i);
    return {id, events:alphabet(m), transitions:[], states:[]};
  });
  const patterns = Array.from(forbidden, p => {
    if (!p || ![Object.prototype,null].includes(Object.getPrototypeOf(p)) || !Object.keys(p).length) {
      throw new TypeError('Expected a nonempty forbidden pattern');
    }
    return Object.entries(p).map(([id,v]) => {
      if (!indices.has(id)) throw new TypeError('Unknown machine: ' + id);
      const i = indices.get(id);
      return {i, nodes:selector(machines[i].root,v), matches:[]};
    });
  });
  let localStates = 0;
  const stop = code => ({result:{result:code==='LOCAL_EXCLUSION'?'PROVED':'UNKNOWN',code,
    localStates,states:0,transitions:0,groups:0,retained:0,classes:0}});
  function checked([s,effects]) {
    if (effects.length || Object.keys(s.children).length || !['active','done'].includes(s.status)) {
      throw new TypeError('Unexpected XState effect or snapshot');
    }
    return s;
  }
  for (const [i,m] of machines.entries()) {
    const table = models[i], initial = checked(initialTransition(m));
    table.initial = keyOf(initial);
    const snapshots = new Map([[table.initial,initial]]);
    if (++localStates > maxLocalStates) return stop('LOCAL_STATE_LIMIT');
    const observations = patterns.flat().filter(p => p.i === i);
    for (const [from,s] of snapshots) {
      table.states.push(from);
      for (const obs of observations) if (obs.nodes.every(n=>s._nodes.includes(n))) obs.matches.push(from);
      if (s.status === 'done') continue;
      for (const event of table.events) {
        const e = {type:event};
        const next = s.can(e) ? checked(transition(m,s,e)) : null;
        if (keyOf(s) !== from) throw new TypeError('Local callback mutated its input');
        if (!next) continue;
        const to = keyOf(next);
        if (!snapshots.has(to)) {
          if (++localStates > maxLocalStates) return stop('LOCAL_STATE_LIMIT');
          snapshots.set(to,next);
        }
        table.transitions.push({from,event,to});
      }
    }
  }
  const expanded = [], origins = [];
  for (const [k,pattern] of patterns.entries()) {
    if (pattern.some(p => !p.matches.length)) continue;
    let rows = [[]];
    for (const {i,matches} of pattern) {
      if (expanded.length + rows.length * matches.length > maxLocalStates) return stop('PATTERN_LIMIT');
      rows = rows.flatMap(row=>matches.map(key=>[...row,[models[i].id,key]]));
    }
    for (const row of rows) {
      expanded.push(Object.fromEntries(row));
      origins.push(k);
    }
  }
  if (!expanded.length && !checkDeadlock) return stop('LOCAL_EXCLUSION');
  return {machines,models,origins,options:{...options,forbidden:expanded}};
}
module.exports = {compileHierarchy,keyOf};

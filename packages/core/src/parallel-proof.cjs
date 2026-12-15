'use strict';

// Deterministic finite labelled machines. Each declared participant must
// enable a shared label. Non-participants stutter. No implicit broadcasts.
function check(ok, message) {
  if (!ok) throw new TypeError(message);
}
function name(s) {
  check(typeof s === 'string' && s.length, 'Expected a nonempty name');
  return s;
}
function names(xs) {
  check(Array.isArray(xs), 'Expected a list');
  const set = new Set(Array.from(xs, name));
  check(set.size === xs.length, 'Duplicate name');
  return set;
}
// Theme 13. Refine by forbidden observations, then by the target
// class (including absence) for every label until stable.
function quotient(model, observed) {
  const { states, edges } = model;
  let classes = new Map(Array.from(states, s => [s, observed.has(s) ? s : null]));
  for (;;) {
    const representatives = new Map();
    const next = new Map();
    let changed = false;
    for (const s of states) {
      const key = JSON.stringify([classes.get(s), ...Array.from(edges.values(),
        e => e.has(s) ? [classes.get(e.get(s))] : [])]);
      if (!representatives.has(key)) representatives.set(key, s);
      next.set(s, representatives.get(key));
      if (next.get(s) !== classes.get(s)) changed = true;
    }
    classes = next;
    if (!changed) break;
  }
  for (const edge of edges.values()) {
    for (const [from, to] of edge) {
      if (classes.get(from) !== from) edge.delete(from);
      else edge.set(from, classes.get(to));
    }
  }
  model.classes = classes;
}

// Theme 12. One node is the product of local closures after ONE
// shared word. Never union different histories coordinate by coordinate.
// Store predecessor links for each endpoint to lift a concrete trace.
function boundaries(first, actions, patterns, budget) {
  const privateSteps = first.map(() => []);
  const shared = [];
  for (const [event, rules] of actions) {
    if (rules.length === 1) privateSteps[rules[0][0]].push([event, rules[0][1]]);
    else shared.push([event, new Map(rules)]);
  }
  const queue = [], seen = new Set();
  function add(sets, prev, event) {
    for (const [i, set] of sets.entries()) {
      for (const s of set.keys()) for (const [label, edge] of privateSteps[i]) {
        if (!edge.has(s)) continue;
        budget.transitions++;
        const to = edge.get(s);
        if (!set.has(to)) set.set(to, { local: s, label });
      }
    }
    const key = JSON.stringify(sets.map(set => [...set.keys()].sort()));
    if (seen.has(key)) return true;
    if (budget.states >= budget.limit) return false;
    budget.states++;
    seen.add(key);
    queue.push({ sets, prev, event });
    return true;
  }
  if (!add(first.map(s => new Map([[s, {}]])))) return null;
  const hits = patterns.map(() => null);
  for (const node of queue) {
    for (const [k, pattern] of patterns.entries()) {
      if (hits[k] || !pattern.every(([i, s]) => node.sets[i].has(s))) continue;
      const target = node.sets.map(set => set.keys().next().value);
      for (const [i, s] of pattern) target[i] = s;
      hits[k] = { node, target };
    }
    for (const [label, rules] of shared) {
      const sets = node.sets.map((set, i) => {
        const edge = rules.get(i);
        const next = new Map();
        for (const s of set.keys()) {
          if (!edge || edge.has(s)) next.set(edge ? edge.get(s) : s, { source: s });
        }
        return next;
      });
      if (sets.some(set => !set.size)) continue;
      budget.transitions++;
      if (!add(sets, node, label)) return null;
    }
  }
  return hits;
}
function lift({ node, target }) {
  const path = [];
  for (; node; node = node.prev) {
    target = target.map((s, i) => {
      const set = node.sets[i];
      let link = set.get(s);
      while (link.label !== undefined) {
        path.push(link.label);
        link = set.get(link.local);
      }
      return link.source;
    });
    if (node.prev) path.push(node.event);
  }
  return path.reverse();
}

function validate(machines, options) {
  const { forbidden = [], checkDeadlock = false, maxStates = 100000, decompose = true } = options;
  check(Array.isArray(machines) && machines.length && Array.isArray(forbidden) &&
    typeof checkDeadlock === 'boolean' && typeof decompose === 'boolean' &&
    Number.isSafeInteger(maxStates) && maxStates > 0 && (forbidden.length || checkDeadlock),
    'Expected machines, a safety property and a positive state limit');
  names(machines.map(m => m.id));
  const labels = new Map();
  const models = machines.map((m, i) => {
    const states = names(m.states);
    check(states.has(m.initial) && Array.isArray(m.transitions), 'Invalid machine');
    const alphabet = names(m.events);
    const edges = new Map();
    for (const event of alphabet) {
      if (!labels.has(event)) labels.set(event, []);
      const users = labels.get(event);
      users.push(i);
      edges.set(event, new Map());
    }
    for (const { from, event, to } of m.transitions) {
      check(states.has(from) && states.has(to) && alphabet.has(event) &&
        !edges.get(event).has(from), 'Invalid or nondeterministic transition');
      edges.get(event).set(from, to);
    }
    return { states, edges };
  });
  const ids = new Map(machines.map((m, i) => [m.id, i]));
  const bad = Array.from(forbidden, pattern => {
    check(pattern && [Object.prototype, null].includes(Object.getPrototypeOf(pattern)) &&
      Object.keys(pattern).length, 'Expected a nonempty forbidden pattern');
    return Object.entries(pattern).map(([id, state]) => {
      const i = ids.get(id);
      check(models[i]?.states.has(state), 'Unknown machine or state');
      return [i, state];
    });
  });
  return {labels,models,ids,bad,checkDeadlock,maxStates,decompose};
}

function proveParallel(machines, options = {}) {
  const {labels,models,ids,bad,checkDeadlock,maxStates,decompose} = validate(machines, options);
  const parent = machines.map((_, i) => i);
  function root(i) {
    while (parent[i] !== i) i = parent[i] = parent[parent[i]];
    return i;
  }
  check(options.por === undefined || typeof options.por === 'boolean' || ['stubborn','dpor'].includes(options.por), 'Unknown POR mode');
  const auto = options.strategy === 'auto';
  check(options.strategy === undefined || auto, 'Unknown parallel strategy');
  check(!auto || (decompose && !options.por), 'Use auto without decompose:false or forced por');
  check(options.por !== 'dpor' || options.rotation === undefined, 'Sleep sets require original coordinates');
  if (options.symmetry !== undefined) {
    check(decompose && !auto && options.rotation === undefined && options.shared === undefined &&
      options.por !== 'dpor', 'Use symmetry without rotation, strategy, shared or sleep sets');
    return require('./parallel-reductions.cjs').reducedProduct(machines,models,labels,ids,bad,
      {symmetry:options.symmetry,por:options.por,checkDeadlock,maxStates});
  }
  if (options.shared !== undefined) {
    const registers = (Array.isArray(options.shared) ? Array.from(options.shared) : [options.shared]).map(id=>ids.get(id));
    const limit = options.maxPairs ?? maxStates;
    check(registers.length > 0 && !registers.includes(undefined) && new Set(registers).size === registers.length && models.length > registers.length && Number.isSafeInteger(limit) && limit > 0,
      'Expected a finite shared register and a positive pair limit');
    check(!checkDeadlock && decompose && options.rotation === undefined && !options.por,
      'Shared contracts support safety only, without forced reductions');
    const contract = require('./parallel-contract.cjs').contracts(models, machines, labels, bad, registers, limit);
    if (contract.status === 'excluded') {
      const localStates = models.reduce((sum,m) => sum + m.states.size,0);
      return {result:'PROVED', code:'ASSUME_GUARANTEE', states:0, transitions:0, contract,
        groups:models.length-registers.length, retained:models.length, localStates, classes:localStates};
    }
    // Never produce a counterexample from the abstraction.
    return { ...proveParallel(machines, { ...options, shared:undefined }), contract };
  }
  const reductions = require('./parallel-reductions.cjs');
  if (options.rotation === 'auto') {
    check(decompose, 'Rotation discovery requires decomposition');
    const detectedRotation = reductions.discover(machines, models, labels, ids, bad);
    const result = proveParallel(machines, { ...options, rotation: detectedRotation ?? undefined });
    return { ...result, detectedRotation };
  }
  if (options.rotation !== undefined || options.por) {
    check(decompose, 'Use decompose:false alone for the full product');
    return reductions.reducedProduct(machines, models, labels, ids, bad,
      { auto, rotation: options.rotation, por: options.por, checkDeadlock, maxStates });
  }
  // Safety cone: a participant with a total transition for a label
  // cannot block it. Include every partial participant transitively.
  // For deadlock every enabled label matters, so keep all machines.
  const keep = new Set();
  if (decompose && !checkDeadlock) {
    for (const pattern of bad) for (const [i] of pattern) keep.add(i);
    const visited = new Set();
    for (const i of keep) for (const event of models[i].edges.keys()) {
      if (visited.has(event)) continue;
      visited.add(event);
      for (const j of labels.get(event)) {
        if (models[j].edges.get(event).size !== models[j].states.size) keep.add(j);
      }
    }
  } else machines.forEach((_, i) => keep.add(i));
  for (const [event, users] of labels) {
    const active = users.filter(i => keep.has(i));
    if (!active.length) labels.delete(event);
    else {
      labels.set(event, active);
      for (const i of active) parent[root(i)] = root(active[0]);
    }
  }
  const groups = new Map();
  for (const i of keep) {
    const key = decompose ? root(i) : 0;
    if (!groups.has(key)) groups.set(key, []);
    groups.get(key).push(i);
  }
  let localStates = 0, classes = 0;
  for (const i of keep) {
    const model = models[i];
    localStates += model.states.size;
    if (decompose) quotient(model, new Set(bad.flat().filter(([j]) => i === j).map(([, s]) => s)));
    classes += model.classes ? new Set(model.classes.values()).size : model.states.size;
  }
  const budget = { states: 0, transitions: 0, limit: maxStates };
  const stats = auto ? { plan: [], reducedExpansions: 0 } : {};
  const answer = (result, code, extra) => ({ result, code, states: budget.states, transitions: budget.transitions, localStates, classes, groups: groups.size, retained: keep.size, ...stats, ...extra });
  const candidates = bad.map(() => []);
  let deadlocks = checkDeadlock ? [] : null;
  for (const members of groups.values()) {
    const local = new Map(members.map((i, j) => [i, j]));
    const actions = [];
    for (const [event, users] of labels) if (local.has(users[0])) {
      actions.push([event, users.map(i => [local.get(i), models[i].edges.get(event)])]);
    }
    const patterns = bad.map(p => p.filter(([i]) => local.has(i)).map(([i, s]) => [local.get(i), s]));
    const hits = patterns.map(() => null);
    let stuck = null;
    const first = members.map(i => models[i].classes?.get(machines[i].initial) ?? machines[i].initial);
    const steps = actions.map(([event, rules]) => ({ event, rules }));
    const choice = auto ? reductions.plan(steps,
      members.map(i => new Set(models[i].classes.values()).size), checkDeadlock, false, options.por) : null;
    if (choice) stats.plan.push({ ...choice, members: members.map(i => machines[i].id) });
    if (choice ? choice.method === 'boundary' : decompose && !checkDeadlock && members.length > 1) {
      const found = boundaries(first, actions, patterns, budget);
      if (!found) return answer('UNKNOWN', 'STATE_LIMIT');
      for (const [k, hit] of found.entries()) {
        if (!hit) candidates[k] = null;
        else candidates[k]?.push(hit);
      }
      continue;
    }
    const ample = choice?.method === 'por' && reductions.preparePor(steps, patterns, members.length);
    const queue = [{ value: first }];
    const seen = new Set([JSON.stringify(first)]);
    if (budget.states >= maxStates) return answer('UNKNOWN', 'STATE_LIMIT');
    budget.states++;
    for (let head = 0; head < queue.length; head++) {
      const node = queue[head];
      for (let k = 0; k < hits.length; k++) {
        if (!hits[k] && patterns[k].every(([i, s]) => node.value[i] === s)) hits[k] = node;
      }
      const enabled = reductions.select(steps, node, ample, seen, JSON.stringify, stats);
      for (const step of enabled) {
        budget.transitions++;
        const next = reductions.successor(step, node);
        const value = next.value;
        const key = JSON.stringify(value);
        if (seen.has(key)) continue;
        if (budget.states >= maxStates) return answer('UNKNOWN', 'STATE_LIMIT');
        budget.states++;
        seen.add(key);
        queue.push(next);
      }
      if (!enabled.length && !stuck) stuck = node;
    }
    // Disjoint alphabets make the global reachable set exactly the
    // Cartesian product. Concatenated local witnesses are executable.
    for (let k = 0; k < hits.length; k++) {
      if (!hits[k]) candidates[k] = null;
      else candidates[k]?.push(hits[k]);
    }
    if (!stuck) deadlocks = null;
    else deadlocks?.push(stuck);
  }
  const index = candidates.findIndex(Boolean);
  const nodes = index < 0 ? deadlocks : candidates[index];
  if (!nodes) return answer('PROVED', 'SAFE');
  const trace = nodes.flatMap(node => {
    if (node.node) return lift(node);
    const path = [];
    for (; node.prev; node = node.prev) path.push(node.event);
    return path.reverse();
  });
  return answer('FAILS', index < 0 ? 'DEADLOCK' : 'FORBIDDEN', { trace, index });
}
module.exports = { proveParallel };
Object.defineProperty(module.exports, 'validate', {value:validate});

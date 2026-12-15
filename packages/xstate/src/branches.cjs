'use strict';

// Instrument only the private machine copy. Observe XState's own ordered
// choices so diagnostics neither re-run guards nor mutate caller definitions.
function observeBranches(machine, options) {
  const branches = [];
  const states = [];
  const reached = new Set();
  const last = new Set();
  const supplied = new Set(options.events.map(e => e.type));
  function walk(node) {
    if (node.type === 'history') return;
    if (node !== machine.root) states.push(node.id);
    const groups = new Map();
    for (const [type, list] of node.transitions) {
      if (type.startsWith('xstate.') || type.includes('*')) continue;
      const group = list.map((transition, index) => ({
        source: node.id, type, index, guarded: !!transition.guard,
        destinations: transition.target?.map(n => n.id) ?? [node.id],
        selected: false, tested: false, shadowed: false,
      }));
      groups.set(type, group);
      branches.push(...group);
    }
    if (groups.size) {
      const original = node.next.bind(node);
      node.next = (snapshot, event) => {
        const selected = original(snapshot, event);
        const group = groups.get(event.type);
        if (group) {
          const choice = node.transitions.get(event.type).indexOf(selected?.[0]);
          for (const item of group) {
            if (choice >= 0 && item.index > choice) item.shadowed = true;
            else item.tested = true;
            if (item.index === choice) item.selected = true;
          }
        }
        return selected;
      };
    }
    Object.values(node.states).forEach(walk);
  }
  walk(machine.root);
  return {
    branches, states, reached, last,
    visit(s) {
      last.clear();
      for (const n of s._nodes) { reached.add(n.id); last.add(n.id); }
    },
    diagnose(warnings) {
      const missing = new Set();
      for (const b of branches) {
        if (!supplied.has(b.type)) missing.add(b.type);
        if (b.selected) continue;
        const code = b.shadowed && !b.tested ? 'SHADOWED_TRANSITION'
          : b.guarded && b.tested ? 'NEVER_ENABLED_GUARD' : 'UNREACHABLE_BRANCH';
        warnings.push({ code, field: b.source, value: { type: b.type, index: b.index } });
      }
      for (const type of missing) warnings.push({ code: 'INCOMPLETE_EVENT_DOMAIN', value: type });
    },
  };
}
function measure(diag, coverage, result) {
  if (!diag.branches) return;
  const { branches, states, reached, last } = diag.branches;
  const complete = result.result === 'EXHAUSTED' || !!result.checks;
  const missed = complete ? 'unreached' : 'unobserved';
  const failed = result.code === 'INVARIANT_VIOLATION';
  const nodes = states.map(id => ({ id, status: failed && last.has(id) ? 'violation'
    : reached.has(id) ? 'reached' : missed }));
  const guards = branches.filter(b => b.guarded);
  const types = new Set([...coverage.eventTypes, ...branches.map(b => b.type)]);
  const ratio = (hit,total) => ({ hit, total, percent: total ? Math.round(1000 * hit / total) / 10 : null });
  const outcomes = { INVARIANT_VIOLATION: 'invariant', DEADLOCK: 'checkDeadlock',
    NON_TERMINATING_CYCLE: 'checkTermination', RESPONSE_MISSING: 'liveness',
    RESPONSE_CYCLE: 'liveness', RESPONSE_TIMEOUT: 'liveness' };
  const checked = coverage.properties.filter(name => result.checks ?
    ['FAILS','HOLDS'].includes(result.checks[name]?.result) :
    !result.checks && (complete || (name === 'target' && result.witness) ||
      name === outcomes[result.code]));
  return {
    metrics: {
      states: ratio(states.filter(id => reached.has(id)).length, states.length),
      transitions: ratio(branches.filter(b => b.selected).length, branches.length),
      guards: ratio(guards.filter(b => b.tested).length, guards.length),
      events: ratio(diag.used.size, types.size),
      properties: ratio(checked.length, coverage.properties.length),
    },
    nodes, branches,
  };
}
module.exports = { observeBranches, measure };

'use strict';
const { validReference } = require('./diagnostics.cjs');

// Maximal finite executions stutter at the last state. Work backwards from
// the right operand: existential until needs one successor, universal all.
function evaluate(nodes, properties, root, deadline, warnings) {
  const check = () => { if (Date.now() >= deadline) throw new Error('TIME_LIMIT'); };
  const select = f => new Set(nodes.filter(n => { check(); return f(n); }));
  const not = a => select(n => !a.has(n));
  function next(a, all) {
    return select(n => !n.edges.length ? a.has(n) :
      n.edges[all ? 'every' : 'some'](e => a.has(e.to)));
  }
  function until(left, right, all) {
    const reached = new Set(right);
    const remaining = new Map();
    for (const node of reached) {
      check();
      for (const before of node.predecessors) {
        if (reached.has(before) || (left && !left.has(before))) continue;
        const count = (remaining.get(before) ?? before.edges.length) - 1;
        remaining.set(before, count);
        if (!all || count === 0) reached.add(before);
      }
    }
    return reached;
  }
  let property;
  function formula(expr, stateOnly = false) {
    if (typeof expr === 'string') {
      if (!validReference(root, expr)) throw new Error('Unknown state: ' + expr);
      return select(n => n.snapshot.matches(expr));
    }
    if (typeof expr === 'function') return select(n => {
      const value = expr(n.snapshot);
      if (typeof value !== 'boolean') throw new Error('Expected boolean predicate');
      return value;
    });
    if (!expr || typeof expr !== 'object' || Object.keys(expr).length !== 1) throw new Error('Invalid formula');
    const [[op, arg]] = Object.entries(expr);
    if (op === 'not') return not(formula(arg, stateOnly));
    if (op === 'and' || op === 'or') {
      if (!Array.isArray(arg) || !arg.length) throw new Error('Expected nonempty operands');
      const terms = arg.map(a => formula(a, stateOnly));
      return select(n => terms[op === 'and' ? 'every' : 'some'](s => s.has(n)));
    }
    if (stateOnly) throw new Error('Expected a state predicate');
    if (['EU','AU','U','response'].includes(op)) {
      if (!Array.isArray(arg) || arg.length !== 2) throw new Error('Expected two operands');
      const [a,b] = arg.map(v => formula(v, op === 'U' || op === 'response'));
      if (op === 'response') {
        if (!a.size) {
          warnings.push({ code: 'UNREACHABLE_TRIGGER', field: property });
          warnings.push({ code: 'VACUOUS_PROPERTY', field: property });
        }
        const good = until(null, b, true);
        return not(until(null, select(n => a.has(n) && !good.has(n)), false));
      }
      return until(a, b, op !== 'EU');
    }
    const a = formula(arg, ['G','F','X','GF'].includes(op));
    switch (op) {
      case 'X': case 'AX': return next(a, true);
      case 'EX': return next(a, false);
      case 'F': case 'AF': return until(null, a, true);
      case 'EF': return until(null, a, false);
      case 'G': case 'AG': return not(until(null, not(a), false));
      case 'EG': return not(until(null, not(a), true));
      case 'GF': return not(until(null, not(until(null, a, true)), false));
      default: throw new Error('Unsupported operator: ' + op);
    }
  }
  return Object.fromEntries(Object.entries(properties).map(([name, expr]) => {
    try {
      property = name;
      const holds = formula(expr).has(nodes[0]);
      return [name, { result: holds ? 'HOLDS' : 'FAILS' }];
    } catch (e) { return [name, { result: 'UNKNOWN', message: e.message }]; }
  }));
}
module.exports = { evaluate };

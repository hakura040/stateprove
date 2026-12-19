'use strict';

// A sufficient global invariant for flat arithmetic models. Intersect every
// state's bounds, then require every guarded write to preserve that same box.
// No scheduling or reachability assumptions are needed.
const max = Number.MAX_VALUE;
const name = n => n?.kind === 'NameExpression' && n.parts.length === 1 ? n.parts[0] : null;
function literal(n, type) {
  if (n?.kind !== 'Literal' || n.literalType !== type) return null;
  const v = Number(n.value);
  return (type === 'int' ? Number.isSafeInteger(v) : Number.isFinite(v)) ? v : null;
}

function restrict(n, box, types, writable) {
  if (n?.kind !== 'BinaryExpression') return false;
  if (n.operator === 'AND')
    return restrict(n.left, box, types, writable) && restrict(n.right, box, types, writable);
  const key = name(n.left);
  if (!box.has(key) || (writable && !writable.has(key))) return false;
  const v = literal(n.right, types.get(key));
  if (v === null) return false;
  const [lo, hi] = box.get(key);
  if (n.operator === '>=') box.set(key, [Math.max(lo, v), hi]);
  else if (n.operator === '<=') box.set(key, [lo, Math.min(hi, v)]);
  else return false;
  return box.get(key)[0] <= box.get(key)[1];
}

const arithmetic = new Map([
  ['+', (x,y) => x+y], ['-', (x,y) => x-y],
  ['*', (x,y) => x*y], ['/', (x,y) => x/y]
]);

// Each basic operation is monotone in each argument on the appropriate
// sign intervals. IEEE round-to-nearest is monotone too. Evaluate the four
// corners in JS at EVERY node, retaining intermediate rounding and underflow.
function range(n, box, types) {
  const v = literal(n, 'real');
  if (v !== null) return [v,v];
  const key = name(n);
  if (key) return types.get(key) === 'real' ? box.get(key) : null;
  if (n?.kind === 'CallExpression' && n.callee === 'to_real' && n.args.length === 1) {
    const k = name(n.args[0]);
    return types.get(k) === 'int' ? box.get(k) : null;
  }
  if (n?.kind !== 'BinaryExpression' || !arithmetic.has(n.operator)) return null;
  const a = range(n.left, box, types), b = range(n.right, box, types);
  if (!a || !b || (n.operator === '/' && b[0] <= 0 && b[1] >= 0)) return null;
  const op = arithmetic.get(n.operator);
  const values = a.flatMap(x => b.map(y => op(x,y)));
  return values.every(Number.isFinite) ? [Math.min(...values), Math.max(...values)] : null;
}

function bind(box, types, v) {
  if (types.has(v.name) || !['real','int'].includes(v.type)) return false;
  types.set(v.name, v.type);
  const limit = v.type === 'real' ? max : Number.MAX_SAFE_INTEGER;
  box.set(v.name, [-limit, limit]);
  return true;
}

function certifyBox(M, end) {
  const start = Date.now();
  if (start >= end || M.timers.length || M.limits.microsteps < 1 ||
      M.states.some(s => s.parent || !s.leaf || s.entry || s.exit)) return null;
  const box = new Map(), types = new Map(), vars = new Set();
  for (const v of M.values) {
    if (!bind(box, types, v)) return null;
    if (v.storage === 'var' && v.type === 'real') vars.add(v.name);
    else if (v.storage !== 'input') return null;
  }
  if (!vars.size || !M.states.some(s => s.invariant)) return null;
  for (const s of M.states)
    if (s.invariant && !restrict(s.invariant, box, types, vars)) return null;
  for (const v of M.values) {
    const x = v.initial?.value, [lo, hi] = box.get(v.name);
    if (!Number.isFinite(x) || x < lo || x > hi || (v.type === 'int' && !Number.isSafeInteger(x))) return null;
  }
  const events = new Map(M.events.map(e => [e.name,e.parameters]));
  const seen = new Set(), writes = [];
  for (const t of M.transitions) {
    const id = JSON.stringify([t.source,t.trigger]);
    if (Date.now() >= end || seen.has(id) || t.sourceKind !== 'state' ||
        t.triggerKind !== 'event' || !events.has(t.trigger)) return null;
    seen.add(id);
    const local = new Map(box), ts = new Map(types);
    for (const p of events.get(t.trigger)) if (!bind(local, ts, p)) return null;
    if (t.guard && !restrict(t.guard, local, ts)) return null;
    if (!t.action) continue;
    if (t.action.kind !== 'Block' || t.action.statements.length !== 1) return null;
    const stmt = t.action.statements[0];
    if (stmt.kind !== 'AssignmentStatement' || !vars.has(stmt.target)) return null;
    const result = range(stmt.expression, local, ts), [lo, hi] = box.get(stmt.target);
    if (!result || result[0] < lo || result[1] > hi) return null;
    writes.push({ transition:t.id, variable:stmt.target, range:result });
  }
  if (!writes.length || Date.now() >= end) return null;
  return { status:'CERTIFIED_BINARY64', method:'inductive-box', ms:Date.now()-start,
    bounds:[...vars].map(variable => ({variable, range:box.get(variable)})), writes,
    meaning:'Initial values and every guarded write preserve a common interval invariant under binary64 arithmetic.' };
}
module.exports = { certifyBox };

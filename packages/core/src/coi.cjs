'use strict';

const isObj = (n) => n && typeof n === 'object';
function names(n, known, out = new Set()) {
  if (!isObj(n)) return out;
  if (Array.isArray(n)) { for (const x of n) names(x, known, out); return out; }
  if (n.kind === 'NameExpression' && Array.isArray(n.parts) && n.parts.length === 1 && known.has(n.parts[0])) out.add(n.parts[0]);
  for (const v of Object.values(n)) names(v, known, out);
  return out;
}
// an expression that may fail when evaluated (a division, a remainder, a call): what it reads is kept, and so is the assignment
function mayFail(n) {
  if (!isObj(n)) return false; if (Array.isArray(n)) return n.some(mayFail);
  if (n.kind === 'BinaryExpression' && (n.operator === '/' || n.operator === '%')) return true;
  if (n.kind === 'CallExpression') return true;
  return Object.values(n).some(mayFail);
}
// every statement of a block, nested lists included
function statements(block, out = []) {
  if (!isObj(block)) return out;
  for (const s of block.statements || []) { out.push(s); for (const v of Object.values(s)) if (isObj(v) && Array.isArray(v.statements)) statements(v, out); }
  return out;
}
function slice(M) {
  const known = new Set(M.values.filter((v) => v.storage === 'var' || v.storage === 'input').map((v) => v.name)), need = new Set(), assigns = [];
  const blocks = [...M.states.flatMap((s) => [s.entry, s.exit]), ...M.transitions.map((t) => t.action)];
  for (const s of M.states) names(s.invariant, known, need);
  for (const t of M.transitions) names(t.guard, known, need);
  for (const b of blocks) for (const st of statements(b)) {
    if (st.kind === 'AssignmentStatement') { assigns.push(st); if (module.exports.mayFail(st.expression) /* through the exports: a test may put another in its place */) { names(st.expression, known, need); if (known.has(st.target)) need.add(st.target); } }
    else for (const [k, v] of Object.entries(st)) if (k !== 'statements' && k !== 'span' && isObj(v)) names(v, known, need); // a timer's time, a condition
  }
  for (let grew = true; grew;) { grew = false; const n0 = need.size;
    for (const st of assigns) if (need.has(st.target)) names(st.expression, known, need);
    for (const v of M.values) if (need.has(v.name)) names(v.initial, known, need);
    grew = need.size > n0; }
  const dropped = [...known].filter((n) => !need.has(n));
  if (!dropped.length) return { M, dropped, kept: [...need] };
  const keep = (st) => st.kind !== 'AssignmentStatement' || need.has(st.target) || !known.has(st.target);
  const filter = (b) => { if (!isObj(b) || !Array.isArray(b.statements)) return b;
    const statements2 = b.statements.filter(keep).map((st) => { const o = { ...st }; for (const [k, v] of Object.entries(st)) if (isObj(v) && Array.isArray(v.statements)) o[k] = filter(v); return o; });
    return { ...b, statements: statements2 }; };
  const M2 = { ...M, values: M.values.filter((v) => !known.has(v.name) || need.has(v.name)),
    states: M.states.map((s) => ({ ...s, entry: filter(s.entry), exit: filter(s.exit) })), transitions: M.transitions.map((t) => ({ ...t, action: filter(t.action) })) };
  return { M: M2, dropped: dropped.sort(), kept: [...need].sort() };
}
// not the default (the measurement of , 247 models: Factory62 PROVED -> UNKNOWN, EVCharger20 15 -> 42 s, +4.0 %): --search coi, or
// SML_COI=1 (for measuring)
const on = () => { if ((typeof process !== 'undefined' && process.env ? process.env.SML_COI : undefined) === '1') return true; // no process in the Worker of the screen
  const cur = require('./ic3ia.cjs').searchNow(); return !!(cur && cur.cti && cur.cti.coi); };
module.exports = { slice, on, names, mayFail };

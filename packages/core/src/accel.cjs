'use strict';

const LINEAR = new Set(['<', '<=', '>', '>=', '==']);
const within = (leaf, st) => leaf === st || leaf.startsWith(st + '.');
const nameOf = (e) => (e && e.kind === 'NameExpression' && e.parts && e.parts.length === 1 ? e.parts[0] : null);
// an integer or real literal as a number text (null otherwise); a negation of one
function constOf(e, constVals) {
  if (!e) return null;
  if (e.kind === 'Literal' && (e.literalType === 'int' || e.literalType === 'real')) return { v: String(e.value), type: e.literalType };
  if (constVals && e.kind === 'NameExpression' && e.parts && e.parts.length === 1 && constVals.has(e.parts[0])) return constVals.get(e.parts[0]);
  if (e.kind === 'UnaryExpression' && e.operator === '-') { const c = constOf(e.operand || e.expression || e.argument, constVals); return c && { v: c.v.startsWith('-') ? c.v.slice(1) : '-' + c.v, type: c.type }; }
  return null;
}
// (the C-151 widening, 第 17 期 2(c)): the bounds of a guard in exact rationals with a mark of strictness (delta-rationals of
// rational.cjs: x < k is the upper bound k - δ, x > k the lower bound k + δ; null is no bound). Before: Number with offsets of 1e-9,
// which said x < 0.3 and x >= 0.29999999995 apart (0.29999999996 meets both) and lost the strictness at 1e10. A constant whose text is
// not read (1e-3) gives no bound, so the guards are only said to be apart when they are
function guardBounds(e, constVals) {
  const R = require('@stateprove/smt/rational'), m = new Map();
  const lt = (a, b) => R.dcmp(a, b) < 0;
  const put = (n, lo, hi) => { const cur = m.get(n) || [null, null]; m.set(n, [lo && (!cur[0] || lt(cur[0], lo)) ? lo : cur[0], hi && (!cur[1] || lt(hi, cur[1])) ? hi : cur[1]]); };
  const num = (c) => { try { return R.parse(c.v); } catch { return null; } };
  const bound = (n, op, k) => { // n op k
    const at = R.D(k), below = R.D(k, R.MINUS_ONE), above = R.D(k, R.ONE);
    if (op === '<') put(n, null, below); else if (op === '<=') put(n, null, at); else if (op === '>') put(n, above, null); else if (op === '>=') put(n, at, null); else if (op === '==') put(n, at, at);
  };
  const flip = { '<': '>', '<=': '>=', '>': '<', '>=': '<=', '==': '==' };
  const walk = (x) => {
    if (!x) return;
    if (x.kind === 'BinaryExpression' && /^(AND|and|&&)$/.test(x.operator)) { walk(x.left); walk(x.right); return; }
    if (x.kind === 'BinaryExpression' && LINEAR.has(x.operator) && flip[x.operator]) {
      const ln = nameOf(x.left), rn = nameOf(x.right), lc = constOf(x.left, constVals), rc = constOf(x.right, constVals);
      if (ln && rc) { const k = num(rc); if (k) bound(ln, x.operator, k); }
      else if (rn && lc) { const k = num(lc); if (k) bound(rn, flip[x.operator], k); }
    }
  };
  walk(e);
  return m;
}
function guardsDisjoint(g1, g2, constVals) {
  if (!g1 || !g2) return false;
  const R = require('@stateprove/smt/rational'), b1 = guardBounds(g1, constVals), b2 = guardBounds(g2, constVals);
  for (const [k, [lo1, hi1]] of b1) {
    if (!b2.has(k)) continue;
    const [lo2, hi2] = b2.get(k);
    if ((hi1 && lo2 && R.dcmp(hi1, lo2) < 0) || (hi2 && lo1 && R.dcmp(hi2, lo1) < 0)) return true;
  }
  return false;
}
// the names an expression reads; null when it has a node other than names, literals, + - * by a constant, comparisons, AND
function reads(e, out = new Set()) {
  if (!e) return out; if (e.kind === 'Literal') return out; const n = nameOf(e); if (n) { out.add(n); return out; }
  if (e.kind === 'BinaryExpression') { const op = e.operator;
    if (/^(AND|and|&&)$/.test(op) || LINEAR.has(op) || op === '+' || op === '-') { if (!reads(e.left, out) || !reads(e.right, out)) return null; return out; }
    if (op === '*' && (constOf(e.left) || constOf(e.right))) { if (!reads(e.left, out) || !reads(e.right, out)) return null; return out; } return null; }
  if (e.kind === 'UnaryExpression' && e.operator === '-') return reads(e.operand || e.expression || e.argument, out);
  return null;
}
// a conjunction of linear comparisons (no OR, no NOT, no !=): convex
function convex(e) { if (!e) return true; if (e.kind === 'BinaryExpression' && /^(AND|and|&&)$/.test(e.operator)) return convex(e.left) && convex(e.right); return e.kind === 'BinaryExpression' && LINEAR.has(e.operator); }

function loops(M) {
  const out = [], skipped = [], leaves = M.states.filter((s) => s.leaf).map((s) => s.name), states = new Map(M.states.map((s) => [s.name, s]));
  const types = new Map(M.values.map((v) => [v.name, { type: v.type, storage: v.storage }])), consts = new Set(M.values.filter((v) => v.storage === 'const').map((v) => v.name));
  const constVals = new Map(M.values.filter((v) => v.storage === 'const' && v.initial && v.initial.value != null && (v.type === 'int' || v.type === 'real')).map((v) => [v.name, { v: String(v.initial.value), type: v.type }]));
  const covers = (t, leaf) => (t.sourceKind === 'global' ? true : t.sourceKind === 'descendants' ? leaf !== t.source && within(leaf, t.source) : within(leaf, t.source));
  const chain = (leaf) => { const o = []; for (let n = leaf; n; n = states.get(n).parent) o.push(n); return o; };
  for (const t of M.transitions) {
    if (t.triggerKind !== 'event') continue; const skip = (why) => skipped.push({ transition: t.id, why });
    if (t.sourceKind !== 'state') { skip('the source is not one state'); continue; }
    const ls = leaves.filter((l) => within(l, t.source)); if (ls.length !== 1) { skip('the source is not one leaf'); continue; } const L = ls[0];
    if (t.kind !== 'internal' && !(t.target === L && t.source === L && !states.get(L).entry && !states.get(L).exit)) { skip('it leaves the leaf (or runs an entry or an exit)'); continue; }
    const cmpRank = (a, b) => (a[0] - b[0]) || (a[1] - b[1]) || (a[2] - b[2]);
    if (M.transitions.some((u) => u !== t && u.triggerKind === 'event' && u.trigger === t.trigger && covers(u, L) && cmpRank(u.rank || [0,0,0], t.rank || [0,0,0]) >= 0)) { skip('another transition of equal or higher rank for event ' + t.trigger + ' starts in the leaf'); continue; }
    if (M.transitions.some((u) => u.triggerKind === 'auto' && covers(u, L) && !guardsDisjoint(t.guard, u.guard, constVals))) { skip('an automatic transition leaves the leaf'); continue; }
    const sts = !t.action ? [] : t.action.kind === 'Block' ? t.action.statements || [] : [t.action], delta = {}, sets = {}; let why = null;
    for (const st of sts) { if (st.kind !== 'AssignmentStatement' || !types.has(st.target) || types.get(st.target).storage !== 'var') { why = 'the action does more than assignments to values of the model'; break; }
      if (Object.hasOwn(delta, st.target) || Object.hasOwn(sets, st.target)) { why = st.target + ' is assigned twice'; break; }
      const x = st.target, e = st.expression, ty = types.get(x).type, c = constOf(e);
      if (c) { sets[x] = e; continue; }
      if (e.kind === 'BinaryExpression' && (e.operator === '+' || e.operator === '-') && nameOf(e.left) === x && constOf(e.right, constVals) && (ty === 'int' || ty === 'real' || ty === 'duration')) { const d = constOf(e.right, constVals); delta[x] = e.operator === '+' ? d.v : d.v.startsWith('-') ? d.v.slice(1) : '-' + d.v; continue; }
      if (e.kind === 'BinaryExpression' && e.operator === '+' && nameOf(e.right) === x && constOf(e.left, constVals) && (ty === 'int' || ty === 'real' || ty === 'duration')) { delta[x] = constOf(e.left, constVals).v; continue; }
      if (e.kind === 'Literal' || (nameOf(e) && consts.has(nameOf(e)))) { sets[x] = e; continue; }
      why = 'the update of ' + x + ' is not x + c (it moves by another value: a polynomial)'; break; }
    if (why) { skip(why); continue; }
    if (!Object.keys(delta).length || Object.values(delta).every((d) => Number(d) === 0)) { skip('nothing moves'); continue; }
    const invs = chain(L).map((n) => states.get(n).invariant).filter(Boolean), rg = reads(t.guard || null), ri = invs.map((e) => reads(e));
    if (rg === null || ri.includes(null) || !convex(t.guard) || !invs.every(convex)) { skip('the guard or an invariant is not a conjunction of linear comparisons'); continue; }
    const read = new Set([...rg, ...ri.flatMap((s) => [...s])]);
    if ([...read].some((n) => !types.has(n) || types.get(n).storage === 'input')) { skip('the guard or an invariant reads an argument or an input'); continue; }
    if (Object.keys(sets).some((x) => read.has(x))) { skip('a value set to a constant is read by the guard or an invariant'); continue; }
    out.push({ transition: t.id, event: t.trigger, leaf: L, delta, sets, guard: t.guard || null, invariants: invs, line: t.line });
  }
  return { loops: out, skipped };
}

module.exports = { loops, guardsDisjoint }; // guardsDisjoint for the test (r346h)

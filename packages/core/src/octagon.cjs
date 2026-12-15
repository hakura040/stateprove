'use strict';

const INF = Infinity;

const name1 = (e) => (e && e.kind === 'NameExpression' && e.parts.length === 1 ? e.parts[0] : null);
const within = (leaf, state) => leaf === state || String(leaf).startsWith(state + '.');

// an octagon over n integers: m[i][j] bounds v_j - v_i, with v_{2k} = x_k and v_{2k+1} = -x_k (Mine's DBM)
class Oct {
  constructor(n, m = null) { this.n = n; const N = 2 * n; this.m = m || Array.from({ length: N }, (_, i) => { const r = new Array(N).fill(INF); r[i] = 0; return r; }); this.bottom = false; }
  copy() { const o = new Oct(this.n, this.m.map((r) => r.slice())); o.bottom = this.bottom; return o; }
  static bot(n) { const o = new Oct(n); o.bottom = true; return o; }
  // v_j - v_i <= c
  add(i, j, c) { if (c < this.m[i][j]) this.m[i][j] = c; const bi = j ^ 1, bj = i ^ 1; if (c < this.m[bi][bj]) this.m[bi][bj] = c; }
  close() {
    if (this.bottom) return this; const N = 2 * this.n, m = this.m;
    for (let k = 0; k < N; k++) for (let i = 0; i < N; i++) { const mik = m[i][k]; if (mik === INF) continue; const rk = m[k], ri = m[i]; for (let j = 0; j < N; j++) { const v = mik + rk[j]; if (v < ri[j]) ri[j] = v; } }
    // the integers: v_i - (-v_i) = 2 x <= c gives x <= floor(c / 2); then the strengthening
    for (let i = 0; i < N; i++) { const c = m[i ^ 1][i]; if (c !== INF) m[i ^ 1][i] = 2 * Math.floor(c / 2); }
    for (let i = 0; i < N; i++) for (let j = 0; j < N; j++) { const a = m[i][i ^ 1], b = m[j ^ 1][j]; if (a !== INF && b !== INF) { const v = Math.floor(a / 2) + Math.floor(b / 2); if (v < m[i][j]) m[i][j] = v; } }
    for (let i = 0; i < N; i++) if (m[i][i] < 0) { this.bottom = true; return this; }
    return this;
  }
  join(o) { if (this.bottom) return o.copy(); if (o.bottom) return this.copy(); const r = this.copy(); for (let i = 0; i < r.m.length; i++) for (let j = 0; j < r.m.length; j++) r.m[i][j] = Math.max(this.m[i][j], o.m[i][j]); return r; }
  widen(o) { if (this.bottom) return o.copy(); if (o.bottom) return this.copy(); const r = this.copy(); for (let i = 0; i < r.m.length; i++) for (let j = 0; j < r.m.length; j++) r.m[i][j] = o.m[i][j] <= this.m[i][j] ? this.m[i][j] : INF; return r; }
  leq(o) { if (this.bottom) return true; if (o.bottom) return false; for (let i = 0; i < this.m.length; i++) for (let j = 0; j < this.m.length; j++) if (this.m[i][j] > o.m[i][j]) return false; return true; }
  forget(k) { if (this.bottom) return; const N = 2 * this.n; for (const v of [2 * k, 2 * k + 1]) for (let j = 0; j < N; j++) { if (j !== v) { this.m[v][j] = INF; this.m[j][v] = INF; } } }
  // the interval of x_k (after close)
  hi(k) { const c = this.m[2 * k + 1][2 * k]; return c === INF ? INF : c / 2; }
  lo(k) { const c = this.m[2 * k][2 * k + 1]; return c === INF ? -INF : -c / 2; }
}

// a linear form over the integers of the octagon: { c, t: Map(k -> coefficient) } or null (not linear, or a value not known)
function linOf(e, ix, consts) {
  if (!e) return null;
  if (e.kind === 'Literal') { if (e.literalType === 'int' && /^-?\d+$/.test(String(e.value))) return { c: Number(e.value), t: new Map() }; return null; }
  if (e.kind === 'NameExpression') { const x = name1(e); if (x && ix.has(x)) return { c: 0, t: new Map([[ix.get(x), 1]]) }; if (x && consts.has(x)) return { c: consts.get(x), t: new Map() }; return null; }
  if (e.kind === 'UnaryExpression' && (e.operator === '-' || e.operator === '+')) { const a = linOf(e.operand || e.argument || e.expression, ix, consts); if (!a) return null; return e.operator === '+' ? a : scale(a, -1); }
  if (e.kind === 'BinaryExpression' && (e.operator === '+' || e.operator === '-')) { const a = linOf(e.left, ix, consts), b = linOf(e.right, ix, consts); if (!a || !b) return null; return addL(a, e.operator === '+' ? b : scale(b, -1)); }
  if (e.kind === 'BinaryExpression' && e.operator === '*') { const a = linOf(e.left, ix, consts), b = linOf(e.right, ix, consts); if (!a || !b) return null; if (!a.t.size) return scale(b, a.c); if (!b.t.size) return scale(a, b.c); return null; }
  return null;
}
const scale = (a, k) => ({ c: a.c * k, t: new Map([...a.t].map(([v, x]) => [v, x * k]).filter(([, x]) => x !== 0)) });
const addL = (a, b) => { const t = new Map(a.t); for (const [v, x] of b.t) { const y = (t.get(v) || 0) + x; if (y) t.set(v, y); else t.delete(v); } return { c: a.c + b.c, t }; };

// l <= 0 into the octagon, when l has at most two integers with coefficients +-1 (else nothing: a looser octagon)
function meetLe(o, l) {
  const ts = [...l.t]; if (!ts.length) { if (l.c > 0) o.bottom = true; return; }
  if (ts.length > 2 || ts.some(([, k]) => k !== 1 && k !== -1)) return;
  const node = ([v, k]) => (k === 1 ? 2 * v : 2 * v + 1); // +x is v_{2v}, -x is v_{2v+1}
  if (ts.length === 1) { const a = node(ts[0]); o.add(a ^ 1, a, 2 * -l.c); return; } // a <= -c: v_a - v_{a^1} <= -2c
  const a = node(ts[0]), b = node(ts[1]); o.add(b ^ 1, a, -l.c); // v_a + v_b <= -c: v_a - v_{b^1} <= -c
}
// a guard as constraints: the conjunction of the comparisons (an or, a not, a bool: nothing)
function guard(o, g, ix, consts) {
  if (!g || o.bottom) return;
  if (g.kind === 'BinaryExpression' && g.operator === 'AND') { guard(o, g.left, ix, consts); guard(o, g.right, ix, consts); return; }
  if (g.kind !== 'BinaryExpression' || !['<', '<=', '>', '>=', '=='].includes(g.operator)) return;
  const a = linOf(g.left, ix, consts), b = linOf(g.right, ix, consts); if (!a || !b) return;
  const d = addL(a, scale(b, -1)); // a - b
  if (g.operator === '<=') meetLe(o, d); else if (g.operator === '<') meetLe(o, addL(d, { c: 1, t: new Map() }));
  else if (g.operator === '>=') meetLe(o, scale(d, -1)); else if (g.operator === '>') meetLe(o, addL(scale(d, -1), { c: 1, t: new Map() }));
  else { meetLe(o, d); meetLe(o, scale(d, -1)); }
  o.close();
}
// x := e
function assign(o, k, e, ix, consts) {
  if (o.bottom) return; const l = linOf(e, ix, consts);
  if (l && l.t.size === 1 && l.t.get(k) === 1) { // x := x + c: shift every bound of x
    const c = l.c, p = 2 * k, q = 2 * k + 1, N = 2 * o.n;
    for (let j = 0; j < N; j++) { if (j !== p && j !== q) { if (o.m[j][p] !== INF) o.m[j][p] += c; if (o.m[p][j] !== INF) o.m[p][j] -= c; if (o.m[j][q] !== INF) o.m[j][q] -= c; if (o.m[q][j] !== INF) o.m[q][j] += c; } }
    if (o.m[q][p] !== INF) o.m[q][p] += 2 * c; if (o.m[p][q] !== INF) o.m[p][q] -= 2 * c; return;
  }
  // the interval of e (before x is forgotten), then the exact relation when e is +-y + c
  let lo = l ? l.c : -INF, hi = l ? l.c : INF;
  if (l) for (const [v, a] of l.t) { const vl = o.lo(v), vh = o.hi(v); if (a > 0) { lo += a * vl; hi += a * vh; } else { lo += a * vh; hi += a * vl; } }
  o.forget(k);
  if (l && l.t.size === 1 && !l.t.has(k)) { const [[v, a]] = [...l.t]; if (a === 1 || a === -1) { const x = { c: -l.c, t: new Map([[k, 1], [v, -a]]) }; meetLe(o, x); meetLe(o, scale(x, -1)); } }
  if (Number.isFinite(lo)) meetLe(o, { c: lo, t: new Map([[k, -1]]) });
  if (Number.isFinite(hi)) meetLe(o, { c: -hi, t: new Map([[k, 1]]) });
  o.close();
}
function run(o, body, ix, consts) {
  if (!body) return; const list = body.kind === 'Block' ? body.statements || [] : [body];
  for (const st of list) { if (st.kind === 'AssignmentStatement' && ix.has(st.target)) assign(o, ix.get(st.target), st.expression, ix, consts); }
}

function analyse(M, { maxVars = 40, widenAfter = 3, narrow = 2, deadline = Date.now() + 2000 } = {}) {
  const t0 = Date.now();
  const consts = new Map(M.values.filter((v) => v.storage === 'const' && v.type === 'int' && /^-?\d+$/.test(String(v.initial && v.initial.value))).map((v) => [v.name, Number(v.initial.value)]));
  let vars = M.values.filter((v) => v.storage === 'var' && v.type === 'int').map((v) => v.name);
  if (vars.length > maxVars) vars = vars.slice(0, maxVars); // the first ones; the rest are any value
  const ix = new Map(vars.map((x, i) => [x, i])), n = vars.length;
  const states = new Map(M.states.map((x) => [x.name, x])), leaves = M.states.filter((x) => x.leaf).map((x) => x.name);
  const chain = (st) => { const p = []; for (let x = states.get(st); x; x = x.parent ? states.get(x.parent) : null) p.unshift(x.name); return p; };
  const down = (st) => { let x = st; const p = []; while (states.get(x) && !states.get(x).leaf && states.get(x).initialChild) { x = states.get(x).initialChild; p.push(x); } return { leaf: x, entered: p }; };
  // the start: the initial values, the entries from the top to the first leaf
  const init = new Oct(n); for (const v of M.values) if (ix.has(v.name) && /^-?\d+$/.test(String(v.initial && v.initial.value))) { const c = Number(v.initial.value), k = ix.get(v.name); meetLe(init, { c: -c, t: new Map([[k, 1]]) }); meetLe(init, { c, t: new Map([[k, -1]]) }); }
  init.close();
  const first = down(M.initial); for (const st of [...chain(M.initial), ...first.entered]) run(init, (states.get(st) || {}).entry, ix, consts);
  const A = new Map(leaves.map((l) => [l, Oct.bot(n)])), seen = new Map(leaves.map((l) => [l, 0]));
  A.set(first.leaf, init.copy());
  // the posts of one leaf: every transition that fires there
  const posts = (L, o) => {
    const out = [];
    for (const t of M.transitions || []) {
      const fires = t.sourceKind === 'global' || (t.sourceKind === 'descendants' ? L.startsWith(String(t.source).replace(/\.\*$/, '') + '.') : within(L, t.source)); if (!fires) continue;
      const p = o.copy(); guard(p, t.guard, ix, consts); if (p.bottom) continue;
      if (t.kind === 'internal' || !t.target) { run(p, t.action, ix, consts); if (!p.bottom) out.push([L, p]); continue; }
      // as V53 (v53-engine.js executeTransition): the exits start at the leaf; the common part is of the source state (of the leaf for
      // X.* and *); a target within the source leaves and enters the source again
      const cl = chain(L), ct = chain(t.target), cs = t.sourceKind === 'state' ? chain(t.source) : cl; let lca = 0; while (lca < cs.length && lca < ct.length && cs[lca] === ct[lca]) lca++;
      if (lca === cs.length) lca--;
      for (const st of cl.slice(Math.max(0, lca)).reverse()) run(p, (states.get(st) || {}).exit, ix, consts);
      run(p, t.action, ix, consts);
      const d = down(t.target); for (const st of [...ct.slice(Math.max(0, lca)), ...d.entered]) run(p, (states.get(st) || {}).entry, ix, consts);
      if (!p.bottom && A.has(d.leaf)) out.push([d.leaf, p]);
    }
    return out;
  };
  let rounds = 0, timedOut = false;
  for (let changed = true; changed;) {
    changed = false; rounds++;
    if (Date.now() > deadline || rounds > 200) { timedOut = true; break; }
    for (const L of leaves) { const o = A.get(L); if (o.bottom) continue;
      for (const [T, p] of posts(L, o)) { const cur = A.get(T); if (p.leq(cur)) continue; const s = (seen.get(T) || 0) + 1; seen.set(T, s);
        A.set(T, (s > widenAfter ? cur.widen(cur.join(p)) : cur.join(p)).close()); changed = true; } }
  }
  if (timedOut) return { leaves: new Map(), vars, rounds, ms: Date.now() - t0, timedOut };
  // narrowing: each leaf the join of the start and every post of the solution (an invariant that is a post-fixpoint stays one)
  for (let r = 0; r < narrow; r++) {
    const B = new Map(leaves.map((l) => [l, Oct.bot(n)])); B.set(first.leaf, init.copy());
    for (const L of leaves) { const o = A.get(L); if (o.bottom) continue; for (const [T, p] of posts(L, o)) B.set(T, B.get(T).join(p).close()); }
    for (const L of leaves) { const b = B.get(L), a = A.get(L); if (b.leq(a)) A.set(L, b); }
  }
  return { leaves: A, vars, rounds, ms: Date.now() - t0 };
}

// the finite bounds of a closed octagon as [text of the term, c] (term <= c), unary and binary
function bounds(o, vars, sv) {
  const out = []; if (o.bottom) return out; const n = o.n, num = (c) => (c < 0 ? '(- ' + -c + ')' : String(c));
  for (let k = 0; k < n; k++) { const h = o.hi(k), l = o.lo(k); if (Number.isFinite(h)) out.push([sv(vars[k]), h, '<=']); if (Number.isFinite(l)) out.push([sv(vars[k]), l, '>=']); }
  for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) {
    const xa = sv(vars[a]), xb = sv(vars[b]);
    // x_a - x_b <= m[2b][2a]; x_b - x_a <= m[2a][2b]; x_a + x_b <= m[2b+1][2a]; -x_a - x_b <= m[2b][2a+1]
    const forms = [['(- ' + xa + ' ' + xb + ')', o.m[2 * b][2 * a], '<='], ['(- ' + xa + ' ' + xb + ')', o.m[2 * a][2 * b], '>='], ['(+ ' + xa + ' ' + xb + ')', o.m[2 * b + 1][2 * a], '<='], ['(+ ' + xa + ' ' + xb + ')', o.m[2 * b][2 * a + 1], '>=']];
    for (const [t, c, op] of forms) { if (!Number.isFinite(c)) continue; const bnd = op === '<=' ? c : -c;
      // only the binary bounds the intervals do not give
      const ha = o.hi(a), la = o.lo(a), hb = o.hi(b), lb = o.lo(b), sub = t.startsWith('(-'), iv = op === '<=' ? (sub ? ha - lb : ha + hb) : (sub ? la - hb : la + lb);
      if (Number.isFinite(iv) && (op === '<=' ? iv <= bnd : iv >= bnd)) continue; out.push([t, bnd, op]); }
  }
  return out.map(([t, c, op]) => ({ text: '(' + op + ' ' + t + ' ' + num(c) + ')', key: t + op, c, binary: t.startsWith('(') }));
}

function candidates(M, E, s, { cap = 300, deadline = Date.now() + 2000, idle = null, one = true } = {}) {
  const r = analyse(M, { deadline }), out = [], seen = new Set(), sv = (x) => s[x];
  const vars = r.vars.filter((x) => s[x]); if (!r.leaves.size || vars.length !== r.vars.length) return { candidates: out, stats: { ms: r.ms, rounds: r.rounds, timedOut: !!r.timedOut, vars: r.vars.length, given: 0 } };
  let all = null; for (const o of r.leaves.values()) if (!o.bottom) all = all ? all.join(o) : o.copy();
  const g = all ? bounds(all.close(), r.vars, sv) : [], gk = new Map(g.map((b) => [b.key, b.c]));
  for (const b of g) { if (out.length >= cap) break; if (!seen.has(b.text)) { seen.add(b.text); out.push({ text: b.text, kind: 'O1', from: 'every leaf' }); } }
  for (const [i, L] of E.leaves.entries()) { const o = r.leaves.get(L); if (!o || o.bottom) continue;
    for (const b of bounds(o, r.vars, sv)) { if (out.length >= cap) break; if (!b.binary && !one) continue; if (gk.has(b.key) && gk.get(b.key) === b.c) continue; const at = '(= ' + s.leaf + ' ' + i + ')', t = '(=> ' + (idle ? '(and ' + idle + ' ' + at + ')' : at) + ' ' + b.text + ')'; if (!seen.has(t)) { seen.add(t); out.push({ text: t, kind: b.binary ? 'O2' : 'O3', from: L }); } } }
  return { candidates: out, stats: { ms: r.ms, rounds: r.rounds, vars: r.vars.length, given: out.length } };
}

module.exports = { Oct, analyse, candidates, linOf };

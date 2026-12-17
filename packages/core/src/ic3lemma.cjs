'use strict';

const R = require('@stateprove/smt/rational');
const Stuck = require('./ic3stuck.cjs'); //
// at most GG_CAP questions of each kind (farkas, conjecture, subsume) in one search
const GG_CAP = 400;
// the affine relations of points (columns: one list of values per coordinate): [w, b] with sum w_j v_j = b for every point, a basis of
// them (the null space of the rows [v_1 .. v_d, -1], Gauss-Jordan over the rationals)
function affineHull(cols) { const d = cols.length, n = cols[0].length, rows = [...Array(n).keys()].map((p) => [...cols.map((c) => c[p]), R.MINUS_ONE]);
  const A = rows.map((r) => r.slice()), piv = []; let r = 0;
  for (let c = 0; c <= d && r < A.length; c++) { const k = A.findIndex((row, q) => q >= r && !R.isZero(row[c])); if (k < 0) continue; [A[r], A[k]] = [A[k], A[r]];
    const p = A[r][c]; A[r] = A[r].map((x) => R.div(x, p)); for (let q = 0; q < A.length; q++) if (q !== r && !R.isZero(A[q][c])) { const f = A[q][c]; A[q] = A[q].map((x, j) => R.sub(x, R.mul(f, A[r][j]))); } piv.push(c); r++; }
  const out = []; for (let fc = 0; fc <= d; fc++) { if (piv.includes(fc)) continue; const v = Array(d + 1).fill(R.ZERO); v[fc] = R.ONE; piv.forEach((pc, q) => { v[pc] = R.neg(A[q][fc]); });
    if (R.isZero(v[d]) && v.slice(0, d).every(R.isZero)) continue; if (v.slice(0, d).every(R.isZero)) continue; out.push([v.slice(0, d), v[d]]); }
  return out; }
// the edges of the convex hull of the points (x_p, y_p) as [a, b, c] with a x + b y <= c for every point (Andrew's monotone chain); none
// when the points are on a line (the affine hull says it)
function hullEdges(xs, ys) { const P = []; const seen = new Set(); xs.forEach((x, p) => { const k = R.str(x) + ',' + R.str(ys[p]); if (!seen.has(k)) { seen.add(k); P.push([x, ys[p]]); } });
  if (P.length < 3) return []; P.sort((a, b) => R.cmp(a[0], b[0]) || R.cmp(a[1], b[1]));
  const cross = (o, a, b) => R.sub(R.mul(R.sub(a[0], o[0]), R.sub(b[1], o[1])), R.mul(R.sub(a[1], o[1]), R.sub(b[0], o[0])));
  const half = (pts) => { const h = []; for (const p of pts) { while (h.length >= 2 && R.sign(cross(h[h.length - 2], h[h.length - 1], p)) <= 0) h.pop(); h.push(p); } h.pop(); return h; };
  const hull = [...half(P), ...half(P.slice().reverse())]; if (hull.length < 3) return [];
  const out = []; for (let k = 0; k < hull.length; k++) { const p = hull[k], q = hull[(k + 1) % hull.length]; // counter-clockwise: the inside is on the left
    const a = R.sub(q[1], p[1]), b = R.neg(R.sub(q[0], p[0])), c = R.add(R.mul(a, p[0]), R.mul(b, p[1])); out.push([a, b, c]); }
  return out; }

function lemmaEngine(IC3ia) {

// the projection of Cooper (and d | e as one atom): SML_COOPER=0 turns it off (no process in the Worker of the screen)
const cooperOn = (cti) => cti.cooper !== false && !(typeof process !== 'undefined' && process.env && process.env.SML_COOPER === '0');
return class IC3lemma extends IC3ia {
  constructor(E, M, opts = {}) {
    super(E, M, { ...opts, interpolation: false });
    this.widened = 0; this.widenAsked = 0; this.widenOpen = 0; this.cubesMade = 0; this.projected = { eq: 0, mbp: 0, mbpInt: 0, cooper: 0, cooperMod: 0, cooperFree: 0, pinned: 0 }; this.lemmaEngine = true;
  }
  seed() { this.seeded = 0; this.modelAtoms = []; }
  addPred() { return false; }
  // (cti.chc on the lemma engine): the leaf of a cube is the value its bounds on the variable of the leaf fix (leaf <= L and
  // leaf >= L, or leaf = L); the step is then into[L] (from[L] with start) and those literals are kept in the cores
  leafBounds(l) { const S = this.S; if (this.leafVar === undefined) { try { this.leafVar = S.parse(this.s.leaf); } catch { this.leafVar = null; } }
    if (this.leafVar === null) return null; const T = S.terms[l], neg = T.op === 'not', q = neg ? T.args[0] : l, Q = S.terms[q];
    if (!['<=', '<', '>=', '>', '='].includes(Q.op) || Q.args.length !== 2 || (neg && Q.op === '=')) return null;
    let f; try { f = S.addLin(S.lin(Q.args[0]), S.scale(S.lin(Q.args[1]), R.MINUS_ONE)); } catch { return null; }
    if (f.m.size !== 1 || !f.m.has(this.leafVar)) return null; const k = f.m.get(this.leafVar), v = R.div(R.neg(f.c), k); // leaf op v (k > 0) or v op leaf
    let op = Q.op; if (R.sign(k) < 0) op = { '<=': '>=', '<': '>', '>=': '<=', '>': '<', '=': '=' }[op]; if (neg) op = { '<=': '>', '<': '>=', '>=': '<', '>': '<=' }[op];
    const lo = op === '>=' ? R.ceil(v) : op === '>' ? R.add(R.floor(v), R.ONE) : op === '=' ? v : null, hi = op === '<=' ? R.floor(v) : op === '<' ? R.sub(R.ceil(v), R.ONE) : op === '=' ? v : null;
    return { lo, hi }; }
  isLeafLit(l) { return this.leafBounds(l) !== null; }
  stepFor(cube, start = false) { if (!this.cti.chc) return [this.aT, null]; let lo = null, hi = null; const ks = [];
    for (const l of cube) { const b = this.leafBounds(l); if (!b) continue; ks.push(l); if (b.lo && (!lo || R.cmp(b.lo, lo) > 0)) lo = b.lo; if (b.hi && (!hi || R.cmp(b.hi, hi) < 0)) hi = b.hi; }
    if (!lo || !hi || !R.eq(lo, hi) || !R.isInt(lo)) return [this.aT, null]; const L = Number(lo.n); if (L < 0 || L >= this.E.leaves.length) return [this.aT, null];
    this.chcAsked++; return [this.leafStep(L, start), ks]; }
  prime(l) { return this.S.subst(l, this.sub); }
  litText(l) { return this.toText(l); }
  // the cube of the model for a formula over a (and the inputs): its true part, then without the inputs
  cubeOfModel(f, m, upd = null) {
    const S = this.S, atoms = [], seen = new Set();
    const iteFree = (t, memo = new Map()) => { // the term with each ite replaced by the branch the model takes (its condition added)
      if (memo.has(t)) return memo.get(t); const T = S.terms[t]; let r = t;
      if (T.op === 'var' && String(T.extra).startsWith('#ite')) { const it = S.terms[Number(String(T.extra).slice(4))], c = S.evalTerm(it.args[0], m); imp(it.args[0], c); r = iteFree(c ? it.args[1] : it.args[2], memo); }
      else if (T.op === 'ite' && T.sort !== 'Bool') { const c = S.evalTerm(T.args[0], m); imp(T.args[0], c); r = iteFree(c ? T.args[1] : T.args[2], memo); }
      else if (T.args.length && !['and', 'or', 'not', 'iff', 'ite', '=>'].includes(T.op)) { const a = T.args.map((x) => iteFree(x, memo)); if (a.some((x, i) => x !== T.args[i])) r = S.mk(T.op, a, T.sort, T.extra); }
      memo.set(t, r); return r; };
    const add = (t, v) => { const k = t + ':' + v; if (seen.has(k)) return; seen.add(k); atoms.push(v ? t : S.mk('not', [t], 'Bool')); };
    // imp(t, v): t has the value v in the model; the atoms that make it so
    const imp = (t, v) => { const T = S.terms[t];
      switch (T.op) {
        case 'true': case 'false': return;
        case 'not': return imp(T.args[0], !v);
        case 'and': if (v) { for (const a of T.args) imp(a, true); return; } return imp(T.args.find((a) => S.evalTerm(a, m) === false), false);
        case 'or': if (!v) { for (const a of T.args) imp(a, false); return; } return imp(T.args.find((a) => S.evalTerm(a, m) === true), true);
        case '=>': return imp(S.mk('or', [S.mk('not', [T.args[0]], 'Bool'), T.args[1]], 'Bool'), v);
        case 'ite': { const c = S.evalTerm(T.args[0], m); imp(T.args[0], c); return imp(c ? T.args[1] : T.args[2], v); }
        case 'iff': case '=': if (S.sortOf(T.args[0]) === 'Bool') { const a = S.evalTerm(T.args[0], m); imp(T.args[0], a); imp(T.args[1], a === v); return; }
        // falls through: a numeric equality
        default: { const u = iteFree(t); if (u !== t) return imp(u, v); return add(t, v); } } };
    let g = f; if (upd) g = S.subst(f, upd);
    imp(g, true);
    return this.project(atoms, m);
  }
  // the atoms without the inputs (and without the variables of b, already replaced), as described above; numeric equalities split
  project(atoms, m) {
    const S = this.S, sv = new Set(this.v), keep = [];
    const isIn = (x) => !sv.has(x);
    let work = [];
    const cooper = cooperOn(this.cti);
    for (const a of atoms) { const A = S.terms[a], neg = A.op === 'not', p = neg ? A.args[0] : a, P = S.terms[p];
      if (['true', 'false'].includes(P.op)) continue;
      // d | e kept as one atom, its coefficients taken mod d (before: two inequalities over the term mod, which the inputs in e
      // then pinned)
      if (cooper && !neg) { const z = this.modZero(P); if (z) { if (z.atom !== null) work.push(z.atom); continue; } }
      if (P.op === '=' && S.sortOf(P.args[0]) !== 'Bool') {
        if (!neg) { work.push(S.mk('<=', [P.args[0], P.args[1]], 'Bool'), S.mk('<=', [P.args[1], P.args[0]], 'Bool')); continue; }
        const lt = R.cmp(S.evalTerm(P.args[0], m), S.evalTerm(P.args[1], m)) < 0; work.push(lt ? S.mk('<', [P.args[0], P.args[1]], 'Bool') : S.mk('<', [P.args[1], P.args[0]], 'Bool')); continue; }
      work.push(a); }
    work = work.map((t) => this.norm(t)).filter((t) => t !== null);
    // the inputs, one at a time
    const inputsIn = () => { const s = new Set(); for (const a of work) for (const x of S.freeVars(a)) if (isIn(x)) s.add(x); return [...s]; };
    for (const x of inputsIn()) {
      const lf = (a) => { const A = S.terms[a], neg = A.op === 'not', p = neg ? A.args[0] : a, P = S.terms[p]; if (!['<=', '<'].includes(P.op)) return null;
        try { const l = S.addLin(S.lin(P.args[0]), S.scale(S.lin(P.args[1]), R.MINUS_ONE)); if ([...l.m.keys()].some((y) => S.terms[y].op !== 'var' || String(S.terms[y].extra).startsWith('#'))) return null; return { l, strict: P.op === '<' ? !neg : neg, neg }; } catch { return null; } };
      const withX = work.filter((a) => S.freeVars(a).has(x)), forms = withX.map(lf);
      const val = m.get(S.terms[x].extra) ?? (S.terms[x].sort === 'Bool' ? false : R.ZERO);
      const unitInt = S.sortOf(x) === 'Int' && forms.every((f) => f && f.l.m.has(x) && !f.strict && [...f.l.m].every(([y, k]) => S.sortOf(y) === 'Int' && R.isInt(k)) && R.isInt(f.l.c) && (R.eq(f.l.m.get(x), R.ONE) || R.eq(f.l.m.get(x), R.MINUS_ONE)));
      // an integer input with coefficient 1 or -1 in every (non-strict, integer) atom: the same projection is exact over the integers (the
      // bounds are integers, so a lower bound <= an upper bound leaves an integer between)
      if ((S.sortOf(x) === 'Real' && forms.every((f) => f && f.l.m.has(x))) || unitInt) {
        // C-142: sum a y + c <= 0 (or < 0) as a bound of x; the greatest lower bound at the model, then every other bound against it
        const bs = forms.map((f, i) => { const l = f.neg ? S.scale(f.l, R.MINUS_ONE) : f.l, ax = l.m.get(x), rest = new Map([...l.m].filter(([y]) => y !== x).map(([y, k]) => [y, R.neg(R.div(k, ax))]));
          return { lower: R.sign(ax) < 0, strict: f.strict, beta: { m: rest, c: R.neg(R.div(l.c, ax)) }, i }; });
        const ev = (b) => { let s = b.c; for (const [y, k] of b.m) s = R.add(s, R.mul(k, S.evalTerm(y, m))); return s; };
        let best = null; for (const b of bs) if (b.lower) { const d = best ? R.cmp(ev(b.beta), ev(best.beta)) : 1; if (d > 0 || (d === 0 && b.strict && !best.strict)) best = b; }
        const others = work.filter((a) => !S.freeVars(a).has(x)), out = [];
        if (best) for (const b of bs) { if (b === best) continue; const [lo, hi, st] = b.lower ? [b.beta, best.beta, b.strict && !best.strict] : [best.beta, b.beta, best.strict || b.strict]; out.push(this.linAtom(lo, hi, st)); }
        work = [...others, ...out.filter((t) => t !== null)]; if (unitInt) this.projected.mbpInt++; else this.projected.mbp++; continue; }

      if (cooper && S.sortOf(x) === 'Int' && forms.every((f) => f && f.l.m.has(x) && !f.strict && [...f.l.m].every(([y, k]) => S.sortOf(y) === 'Int' && R.isInt(k)) && R.isInt(f.l.c))) {
        const lows = [], ups = [], others = work.filter((a) => !S.freeVars(a).has(x));
        for (const f of forms) { const l = f.neg ? S.scale(f.l, R.MINUS_ONE) : f.l, k = l.m.get(x).n, rest = new Map([...l.m].filter(([y]) => y !== x).map(([y, c]) => [y, c.n]));
          // k x + rest + c <= 0: k < 0 is a lower bound (-k) x >= rest + c, k > 0 an upper bound k x <= -(rest + c)
          if (k < 0n) lows.push({ a: -k, m: rest, c: l.c.n }); else ups.push({ a: k, m: new Map([...rest].map(([y, c]) => [y, -c])), c: -l.c.n }); }
        if (!lows.length || !ups.length) { work = others; this.projected.cooperFree++; continue; }
        const at = (b) => { let v = b.c; for (const [y, k] of b.m) v += k * S.evalTerm(y, m).n; return v; };
        let best = null, bv = 0n; for (const b of lows) { const v = at(b); if (!best || v * best.a > bv * b.a) { best = b; bv = v; } }
        const A = best.a, xlo = bv >= 0n ? (bv + A - 1n) / A : -((-bv) / A), r = A * xlo - bv;
        const times = (b, k) => new Map([...b.m].map(([y, c]) => [y, c * k]));
        // p <= q for p, q = (map, constant) over the integers, as an atom (null when it holds for every value)
        const le = (pm, pc, qm, qc) => { const d = new Map(pm); for (const [y, c] of qm) { const v = (d.get(y) || 0n) - c; if (v) d.set(y, v); else d.delete(y); }
          if (!d.size) return pc - qc <= 0n ? null : S.mk('false', [], 'Bool');
          return this.linAtom({ m: new Map([...d].map(([y, c]) => [y, R.q(c)])), c: R.q(pc - qc) }, { m: new Map(), c: R.ZERO }, false); };
        const out = [];
        for (const b of lows) if (b !== best) out.push(le(times(b, A), b.c * A, times(best, b.a), best.c * b.a));
        const room = ups.every((u) => u.a * (bv + A - 1n) <= A * at(u)), add = room ? A - 1n : r;
        for (const u of ups) out.push(le(times(best, u.a), u.a * (best.c + add), times(u, A), u.c * A));
        if (!room && A > 1n) out.push(this.divAtom(best.m, best.c + r, A));
        work = [...others, ...out.filter((t) => t !== null)]; if (room) this.projected.cooper++; else this.projected.cooperMod++; continue; }
      // an equality a x + rest = 0 (two inequalities) with x: x replaced by -rest/a where the sort allows it
      const eqPair = this.solveFor(x, work);
      if (eqPair) { const map = new Map([[x, eqPair]]); work = work.map((a) => S.subst(a, map)); this.projected.eq++; continue; }
      const map = new Map([[x, S.terms[x].sort === 'Bool' ? S.mk(val ? 'true' : 'false', [], 'Bool') : this.numTerm(val, S.sortOf(x))]]);
      work = work.map((a) => S.subst(a, map)); this.projected.pinned++;
    }
    // Index wide projections without changing the order of proposals.
    const unique = work.length >= 32 ? new Set() : null;
    for (const a0 of work) { const fv = S.freeVars(a0); if (!fv.size) continue; if ([...fv].some(isIn)) continue; const a = this.norm(a0); if (a !== null && !(unique ? unique.has(a) : keep.includes(a))) { unique?.add(a); keep.push(a); } }
    return keep;
  }
  // d | (sum k y + c) as the atom (= (mod e d) 0) with the coefficients taken mod d, divided by their gcd with d, and the first
  // coefficient prime to d made 1 by its inverse mod d (an equivalent atom: the report saw 2x + 1 = 0 mod 3 take the own SMT 64 s, as
  // x + 2 = 0 mod 3 0.13 s); null when it always holds, false when never
  divAtom(lm, c, d) {
    const S = this.S, md = (v, n) => ((v % n) + n) % n; if (d <= 1n) return null;
    let ks = [...lm].map(([y, k]) => [y, md(k, d)]).filter(([, k]) => k !== 0n).sort((a, b) => a[0] - b[0]), c2 = md(c, d);
    if (!ks.length) return c2 === 0n ? null : S.mk('false', [], 'Bool');
    let g = d; for (const [, k] of ks) g = R.gcd(g, k);
    if (g > 1n) { if (c2 % g !== 0n) return S.mk('false', [], 'Bool'); d /= g; c2 /= g; ks = ks.map(([y, k]) => [y, k / g]); }
    if (d <= 1n) return null;
    const lead = ks.find(([, k]) => R.gcd(k, d) === 1n);
    if (lead && lead[1] !== 1n) { let [t, nt, q0, nr] = [0n, 1n, d, lead[1]]; while (nr !== 0n) { const qq = q0 / nr; [t, nt] = [nt, t - qq * nt]; [q0, nr] = [nr, q0 - qq * nr]; }
      const inv = md(t, d); ks = ks.map(([y, k]) => [y, md(k * inv, d)]); c2 = md(c2 * inv, d); }
    const parts = ks.map(([y, k]) => (k === 1n ? this.toText(y) : '(* ' + this.num(k) + ' ' + this.toText(y) + ')')); if (c2 !== 0n) parts.push(this.num(c2));
    return S.parse('(= (mod ' + (parts.length === 1 ? parts[0] : '(+ ' + parts.join(' ') + ')') + ' ' + this.num(d) + ') 0)');
  }
  // (= (mod e d) 0) or (= 0 (mod e d)) with e linear over integer variables and d >= 2 a numeral: { atom } (divAtom), else null
  modZero(P) {
    const S = this.S; if (P.op !== '=' || S.sortOf(P.args[0]) !== 'Int') return null;
    const zero = (t) => t.op === 'num' && String(t.extra) === '0'; // a numeral keeps its text
    const [u, v] = P.args.map((t) => S.terms[t]), mt = u.op === 'mod' && zero(v) ? u : v.op === 'mod' && zero(u) ? v : null; if (!mt) return null;
    const dt = S.terms[mt.args[1]]; if (dt.op !== 'num' || !/^[0-9]+$/.test(String(dt.extra)) || BigInt(dt.extra) < 2n) return null;
    let l; try { l = S.lin(mt.args[0]); } catch { return null; }
    if (!R.isInt(l.c) || [...l.m].some(([y, k]) => S.terms[y].op !== 'var' || String(S.terms[y].extra).startsWith('#') || S.sortOf(y) !== 'Int' || !R.isInt(k))) return null;
    return { atom: this.divAtom(new Map([...l.m].map(([y, k]) => [y, k.n])), l.c.n, BigInt(dt.extra)) };
  }
  numTerm(v, sort) { const S = this.S; return S.parse(sort === 'Int' || R.isInt(v) ? this.num(v.n) + (sort === 'Real' && R.isInt(v) ? '' : '') : '(/ ' + this.num(v.n) + ' ' + v.d + ')'); }
  // lo <= hi (or <) for two linear forms over a as an atom; null when constant
  linAtom(lo, hi, strict) {
    const S = this.S, m = new Map(hi.m); for (const [y, k] of lo.m) { const w = R.sub(m.get(y) || R.ZERO, k); if (R.isZero(w)) m.delete(y); else m.set(y, w); }
    let c = R.sub(lo.c, hi.c); // lo <= hi  is  lo.c - hi.c <= (hi.m - lo.m) y
    if (!m.size) return null;
    const ints = [...m.keys()].every((y) => S.sortOf(y) === 'Int') && [...m.values()].every((k) => R.isInt(k));
    if (ints) { if (strict) { c = R.add(R.floor(c), R.ONE); strict = false; } else if (!R.isInt(c)) c = R.add(R.floor(c), R.ONE); }
    const v = (y) => (!ints && S.sortOf(y) === 'Int' ? '(to_real ' + this.toText(y) + ')' : this.toText(y));
    const sum = [...m].map(([y, k]) => (R.eq(k, R.ONE) ? v(y) : '(* ' + this.rat(k) + ' ' + v(y) + ')')), txt = sum.length === 1 ? sum[0] : '(+ ' + sum.join(' ') + ')';
    return S.parse('(' + (strict ? '<' : '<=') + ' ' + this.rat(c) + ' ' + txt + ')');
  }
  // a linear atom written as sum <= c or sum < c (integer coefficients with no common factor over integers; the first variable positive
  // is not required); a constant atom: null when true, kept as false; others as they are
  norm(a) {
    const S = this.S, A = S.terms[a], neg = A.op === 'not', p = neg ? A.args[0] : a, P = S.terms[p];
    if (!['<=', '<', '>=', '>'].includes(P.op)) return a;
    let l; try { l = S.addLin(S.lin(P.args[0]), S.scale(S.lin(P.args[1]), R.MINUS_ONE)); } catch { return a; }
    if ([...l.m.keys()].some((y) => S.terms[y].op !== 'var' || String(S.terms[y].extra).startsWith('#'))) return a;
    let op = P.op; if (op === '>=' || op === '>') { l = S.scale(l, R.MINUS_ONE); op = op === '>=' ? '<=' : '<'; } // l op 0
    if (neg) { l = S.scale(l, R.MINUS_ONE); op = op === '<=' ? '<' : '<='; }
    if (!l.m.size) { const d = R.sign(l.c); return (op === '<=' ? d <= 0 : d < 0) ? null : S.mk('false', [], 'Bool'); }
    let c = R.neg(l.c), m = l.m; const ints = [...m.keys()].every((y) => S.sortOf(y) === 'Int');
    if (ints) { let den = 1n; for (const k of m.values()) den = den / R.gcd(den, k.d) * k.d; m = new Map([...m].map(([y, k]) => [y, R.mul(k, R.q(den))])); c = R.mul(c, R.q(den));
      const g = [...m.values()].reduce((x, k) => R.gcd(x, k.n < 0n ? -k.n : k.n), 0n); m = new Map([...m].map(([y, k]) => [y, R.q(k.n / g)])); c = R.div(c, R.q(g));
      if (op === '<') { c = R.isInt(c) ? R.sub(c, R.ONE) : R.floor(c); op = '<='; } else c = R.floor(c); }
    const v = (y) => (!ints && S.sortOf(y) === 'Int' ? '(to_real ' + this.toText(y) + ')' : this.toText(y));
    const sum = [...m].sort((x, y) => x[0] - y[0]).map(([y, k]) => (R.eq(k, R.ONE) ? v(y) : '(* ' + this.rat(k) + ' ' + v(y) + ')'));
    return S.parse('(' + op + ' ' + (sum.length === 1 ? sum[0] : '(+ ' + sum.join(' ') + ')') + ' ' + this.rat(c) + ')');
  }
  rat(r) { return R.isInt(r) ? this.num(r.n) : '(/ ' + this.num(r.n) + ' ' + r.d + ')'; }
  // x from a pair a <= b, b <= a in work (an equality split above) when x has a coefficient that keeps the sort: the term for x
  solveFor(x, work) {
    const S = this.S;
    const index = work.length >= 32 ? new Set(work) : null;
    for (const a of work) { const A = S.terms[a]; if (A.op !== '<=') continue; const back = S.mk('<=', [A.args[1], A.args[0]], 'Bool'); if (!(index ? index.has(back) : work.includes(back))) continue;
      let l; try { l = S.addLin(S.lin(A.args[0]), S.scale(S.lin(A.args[1]), R.MINUS_ONE)); } catch { continue; }
      const ax = l.m.get(x); if (!ax || [...l.m.keys()].some((y) => S.terms[y].op !== 'var' || String(S.terms[y].extra).startsWith('#'))) continue;
      if (S.sortOf(x) === 'Int' && !(R.eq(ax, R.ONE) || R.eq(ax, R.MINUS_ONE))) continue;
      if (S.sortOf(x) === 'Int' && ![...l.m.values(), l.c].every((k) => R.isInt(k))) continue;
      const parts = [...l.m].filter(([y]) => y !== x).map(([y, k]) => '(* ' + this.rat(R.neg(R.div(k, ax))) + ' ' + this.toText(y) + ')'); parts.push(this.rat(R.neg(R.div(l.c, ax))));
      if (S.sortOf(x) === 'Real' && [...l.m.keys()].some((y) => y !== x && S.sortOf(y) === 'Int')) parts.splice(0, parts.length, ...[...l.m].filter(([y]) => y !== x).map(([y, k]) => '(* ' + this.rat(R.neg(R.div(k, ax))) + ' ' + (S.sortOf(y) === 'Int' ? '(to_real ' + this.toText(y) + ')' : this.toText(y)) + ')'), this.rat(R.neg(R.div(l.c, ax))));
      try { return S.parse(parts.length === 1 ? parts[0] : '(+ ' + parts.join(' ') + ')'); } catch { continue; } }
    return null;
  }
  // the bad cube: the part of Bad true in the model
  cubeAt(m) { this.cubesMade++; return this.cubeOfModel(this.Bad, m); }
  // the predecessor: a step from a state of frame i - 1 into cube; the part of the step true in the model with b replaced by its updates
  predecessor(cube, i) {
    const S = this.S, cp = cube.map((l) => this.prime(l)), [aT] = this.stepFor(cube);
    const r = i - 1 === 0 ? this.ask([this.aInit, aT, ...cp]) : this.askNotAll([aT, ...this.frame(i - 1), ...cp], cube);
    if (r !== 'sat') return null;
    const m = S.model(); this.cubesMade++; Stuck.notePre(this, m);
    const part = this.stepPart(m);
    if (part) { const pre = this.cubeOfModel(S.mk('and', [part.guard, ...cp], 'Bool'), m, part.upd); if (pre.length) return pre; }
    return this.pointOf(m);
  }
  // the disjunct of T (an and with an update for every key) true in the model: its other conjuncts and its updates
  stepPart(m) {
    const S = this.S, s2 = new Set(this.v2);
    // the context: the conjuncts of the ands above (the guards of the part), each kept as a formula (its true part is taken later)
    if (!this._parts) { this._parts = []; const walk = (x, ctx) => { const X = S.terms[x];
        if (X.op === 'and') { const eqs = new Map(), rest = []; for (const c of X.args) { const C = S.terms[c]; if ((C.op === '=' || C.op === 'iff') && s2.has(C.args[0]) && !eqs.has(C.args[0])) eqs.set(C.args[0], C.args[1]); else if ((C.op === '=' || C.op === 'iff') && s2.has(C.args[1]) && !eqs.has(C.args[1])) eqs.set(C.args[1], C.args[0]); else rest.push(c); }
          if (eqs.size === this.v2.length) { const g = [...ctx, ...rest]; this._parts.push({ x: S.mk('and', [x, ...ctx], 'Bool'), upd: eqs, guard: g.length ? S.mk('and', g, 'Bool') : S.mk('true', [], 'Bool') }); return; }
          for (const c of X.args) walk(c, [...ctx, ...X.args.filter((y) => y !== c)]); return; }
        if (X.op === 'or') for (const a of X.args) walk(a, ctx); };
      walk(this.T, []); }
    for (const p of this._parts) if (S.evalTerm(p.x, m) === true) return p;
    return null;
  }
  // every key at its value in the model (a point)
  pointOf(m) { const S = this.S, out = [];
    for (const x of this.v) { const v = m.get(S.terms[x].extra); if (S.terms[x].sort === 'Bool') out.push(v ? x : S.mk('not', [x], 'Bool'));
      else { const t = this.numTerm(v ?? R.ZERO, S.sortOf(x)); out.push(S.mk('<=', [x, t], 'Bool'), S.mk('<=', [t, x], 'Bool')); } }
    return out; }
  // the literals of pc that force the step into cube: as IC3ia's lift, on the atoms (the inputs are already out of pc)
  lift(pc) { return pc; }
  down(t, i) {
    for (let round = 0; ; round++) {
      if (!t.length || this.ask([this.aInit, ...t]) === 'sat') return null;
      const cp = t.map((l) => this.prime(l)), [aT, keep] = this.stepFor(t);
      const r = i - 1 === 0 ? this.ask([this.aInit, aT, ...cp]) : this.askNotAll([aT, ...this.frame(i - 1), ...cp], t);
      if (r === 'unsat') { const core = this.coreIds(); const u = t.filter((l, j) => core.has(cp[j]) || this.isKeep(l, keep)); return u.length && u.length < t.length && this.ask([this.aInit, ...u]) === 'unsat' ? u : t; }
      if (!this.cti.down || round >= 3 || i - 1 === 0) return null;
      const m = this.S.model(), u = t.filter((l) => this.S.evalTerm(l, m) === true);
      if (u.length === t.length || !u.length) return null;
      t = u;
    }
  }
  refine() { return 0; }

  generalize(cube, i) { let g = this.widenGen(super.generalize(cube, i), i);
    const c = this.cti; if (c.farkas !== true && c.guidance !== true && c.combine !== true && c.template !== true) return g;
    const cl = this.cluster(g, i); if (!cl) return g;
    // the light ones first (3.5: no fresh SMT, a few questions of inductive)
    if (c.combine === true) { const h = this.combineGen(g, i); if (h) return h; }
    if (c.template === true) { const h = this.templateGen(g, i); if (h) return h; }
    if (c.guidance === true) { const h = this.guide(g, i, cl); if (h) return h; }
    if (c.farkas === true && i > 1) { const h = this.farkasGen(g, i); if (h) return h; }
    return g; }
  // (widen2 of the lemma roadmap, Q_approved; not the default, as widen): the same for a bound on two integer variables
  // (a x + b y <= c, the octagonal and difference bounds such as micro - c <= k), with --search widen2
  widenGen(g, i) { if (this.cti.widen !== true && this.cti.widen2 !== true) return g;
    for (let j = 0; j < g.length; j++) { const b = (this.cti.widen === true && this.bound1(g[j])) || (this.cti.widen2 === true && this.bound2(g[j])); if (!b) continue;
      const at = (d) => { const c = b.up ? R.add(b.c, d) : R.sub(b.c, d); return this.S.parse('(' + (b.up ? '<=' : '>=') + ' ' + (b.lhs || this.toText(b.x)) + ' ' + this.rat(c) + ')'); };
      const ok = (d) => { const h = g.slice(); h[j] = at(d); this.widenAsked++; return this.inductive(h, i); };
      let good = R.ZERO, bad = null, d = R.ONE;
      for (let n = 0; n < 40; n++) { if (ok(d)) { good = d; d = R.add(d, d); } else { bad = d; break; } }
      if (R.isZero(good)) continue; if (bad === null) { this.widenOpen++; } // every step held: the bound is kept at the last (the drop failed before)
      else while (R.cmp(R.sub(bad, good), R.ONE) > 0) { const mid = R.floor(R.div(R.add(good, bad), R.q(2n))); if (ok(mid)) good = mid; else bad = mid; }
      g = g.slice(); g[j] = at(good); this.widened++; }
    return g; }
  // the literal as a bound on two integer variables: a x + b y <= c (up) or >= c, a and b integers; else null
  bound2(l) { const S = this.S, T = S.terms[l], neg = T.op === 'not', q = neg ? T.args[0] : l, Q = S.terms[q];
    if (!['<=', '<', '>=', '>'].includes(Q.op) || Q.args.length !== 2) return null;
    let f; try { f = S.addLin(S.lin(Q.args[0]), S.scale(S.lin(Q.args[1]), R.MINUS_ONE)); } catch { return null; }
    if (f.m.size !== 2 || !R.isInt(f.c)) return null;
    for (const [x, k] of f.m) if (!R.isInt(k) || S.sortOf(x) !== 'Int' || S.terms[x].op !== 'var' || String(S.terms[x].extra).startsWith('#') || !this.v.includes(x)) return null;
    let op = Q.op; if (neg) op = { '<=': '>', '<': '>=', '>=': '<', '>': '<=' }[op];
    const lhs = '(+ ' + [...f.m].map(([x, k]) => '(* ' + this.rat(k) + ' ' + this.toText(x) + ')').join(' ') + ')', c = R.neg(f.c);
    if (op === '<=') return { lhs, up: true, c }; if (op === '<') return { lhs, up: true, c: R.sub(c, R.ONE) };
    if (op === '>=') return { lhs, up: false, c }; return { lhs, up: false, c: R.add(c, R.ONE) }; }
  gg() { if (!this.ggStats) this.ggStats = { farkas: { asked: 0, kept: 0 }, subsume: { asked: 0, kept: 0 }, conjecture: { asked: 0, kept: 0 }, combine: { asked: 0, kept: 0 }, template: { asked: 0, kept: 0 } }; return this.ggStats; }

  lowers(g) { const out = []; for (const l of g) { const a = this.shapeOf(l); if (!a.m || a.m.size !== 1 || a.strict) continue;
    out.push({ l, m: a.up ? new Map([...a.m].map(([x, k]) => [x, R.neg(k)])) : a.m, c: a.up ? R.neg(a.c) : a.c, x: [...a.m.keys()][0] }); } return out; }
  // literal combination: two bounds of one variable each (x >= a, y >= b) become one atom of their sum (x + y >= a + b; x <= a and y >= b
  // give y - x >= b - a). The cube with it in place of the two contains g; it is taken when it is inductive
  combineGen(g, i) {
    const G = this.gg().combine, lo = this.lowers(g);
    for (let p = 0; p < lo.length; p++) for (let q = p + 1; q < lo.length; q++) { const a = lo[p], b = lo[q]; if (a.x === b.x) continue; if (G.asked >= GG_CAP) return null;
      const m = new Map(a.m); for (const [x, k] of b.m) m.set(x, R.add(m.get(x) || R.ZERO, k)); const n = this.atomOf(m, R.add(a.c, b.c), false, false);
      if (n == null || this.S.terms[n].op === 'false') continue; G.asked++;
      const h = [...g.filter((l) => l !== a.l && l !== b.l), n]; if (this.inductive(h, i)) { G.kept++; return h; } }
    return null;
  }
  // templates: for two variables x, y of g (in its atoms), +-x +-y >= c with c the value at a point of g, made weaker (by 0, 1, 2, 4, ...
  // at most 6 tries) until the atom holds in all of g (asked of the SMT). The cube is g without its atoms over x and y only, and the new
  // atom: it contains g, and is taken when inductive. Every question of the SMT counts against the cap (a template on every cube of
  // realexact/Steps with the cube of one atom made it UNKNOWN in 30 s)
  templateGen(g, i) {
    const G = this.gg().template, S = this.S; if (G.asked >= GG_CAP) return null;
    const vs = [...new Set(g.flatMap((l) => { const a = this.shapeOf(l); return a.m ? [...a.m.keys()] : []; }))].slice(0, 4);
    if (vs.length < 2) return null; G.asked++; if (this.ask(g) !== 'sat') return null; const md = S.model(), pt = new Map(vs.map((x) => [x, S.evalTerm(x, md)]));
    if ([...pt.values()].some((v) => v == null || typeof v !== 'object')) return null;
    for (let p = 0; p < vs.length; p++) for (let q = p + 1; q < vs.length; q++) { const two = new Set([vs[p], vs[q]]);
      const rest = g.filter((l) => { const a = this.shapeOf(l); return !(a.m && [...a.m.keys()].every((x) => two.has(x))); }); if (rest.length === g.length) continue;
      for (const [sa, sb] of [[1, 1], [1, -1], [-1, 1], [-1, -1]]) {
        const m = new Map([[vs[p], sa > 0 ? R.ONE : R.MINUS_ONE], [vs[q], sb > 0 ? R.ONE : R.MINUS_ONE]]), v = R.add(R.mul(m.get(vs[p]), pt.get(vs[p])), R.mul(m.get(vs[q]), pt.get(vs[q])));
        let n = null; for (let d = R.ZERO, k = 0; k < 6; k++, d = R.isZero(d) ? R.ONE : R.add(d, d)) { if (G.asked >= GG_CAP) return null;
          const t = this.atomOf(m, R.sub(v, d), false, false); if (t == null || S.terms[t].op === 'false') break;
          G.asked++; if (this.ask([...g, S.mk('not', [t], 'Bool')]) === 'unsat') { n = t; break; } }
        if (n == null) continue; G.asked++; const h = [...rest, n]; if (this.inductive(h, i)) { G.kept++; return h; } } }
    return null;
  }
  // 3.1: the cube g was blocked at level i (frame i - 1, not g, a step into g' is unsat). Asked again in a fresh SMT that keeps
  // its record (as stepPreds of ), the atoms p of the McMillan interpolant over b (Farkas sums of the arithmetic lemmas, projected
  // by Fourier-Motzkin: adapters/interpolate.cjs) are atoms over the configuration, of any number of variables. not p is a cube that
  // contains g when g and p have no common configuration; it is taken when it is inductive relative to frame i - 1
  farkasGen(g, i) {
    const G = this.gg().farkas; if (G.asked >= GG_CAP) return null; G.asked++;
    const S = this.S, txt = (l) => this.litText(l), AND = (xs) => (xs.length === 1 ? xs[0] : '(and ' + xs.join(' ') + ')'), OR = (xs) => (!xs.length ? 'false' : xs.length === 1 ? xs[0] : '(or ' + xs.join(' ') + ')');
    let preds; try { const T = this.fresh(true);
      T.assert(T.parse(this.text.dom)); T.assert(T.parse(this.text.T));
      for (let j = i - 1; j < this.F.length; j++) for (const cl of this.F[j]) T.assert(T.parse(OR(cl.map(txt))));
      for (const c of this.lemmas) if (c.kind !== 'cong') T.assert(T.parse(c));
      T.assert(T.parse('(not ' + AND(g.map(txt)) + ')')); T.assert(T.parse(this.primeText(AND(g.map(txt)))));
      if (T.check() !== 'unsat') return null;
      const vo = new Map(); for (const k of this.E.keys) { const a = T.names.get(this.s[k]), b = T.names.get(this.s2[k]); if (a !== undefined) vo.set(String(a), { state: 0, key: k }); if (b !== undefined) vo.set(String(b), { state: 1, key: k }); }
      for (const [n] of this.E.start(this.s).free) { const t = T.names.get(n); if (t !== undefined) vo.set(String(t), { part: 0 }); }
      for (const n of this.inputs) { const t = T.names.get(n); if (t !== undefined) vo.set(String(t), { part: 0 }); }
      preds = require('./interpolate.cjs').cutPredicates(T.proofData(), 2, (x) => vo.get(x) || null, { maxPerCut: 6 }).preds;
    } catch (e) { if (e && e.constructor && e.constructor.name === 'Budget') throw e; return null; }
    for (const p of preds.slice().sort((a, b) => b.lin.length - a.lin.length)) { let n; try { n = this.norm(S.parse('(not ' + this.interpolantText(p) + ')')); } catch { continue; }
      if (n == null || S.terms[n].op === 'false' || g.length === 1 && g[0] === n) continue;
      if (this.ask([...g, S.mk('not', [n], 'Bool')]) !== 'unsat' || !this.inductive([n], i)) continue;
      G.kept++; return [n]; }
    return null;
  }
  // 3.2: the atoms of a cube as linear forms: { key (the form and the direction, without the constant), c, l } with the form
  // sum k x <= c (or <) over the variables of the configuration, the first coefficient positive (dir 'up') or negative made positive
  // ('down': sum k x >= -c); an atom that is not such a form keeps its literal as its key (no constant)
  shapeOf(l) { const S = this.S, T = S.terms[l], neg = T.op === 'not', q = neg ? T.args[0] : l, Q = S.terms[q];
    if (!['<=', '<', '>=', '>'].includes(Q.op) || Q.args.length !== 2) return { key: 'lit:' + l, l };
    let f; try { f = S.addLin(S.lin(Q.args[0]), S.scale(S.lin(Q.args[1]), R.MINUS_ONE)); } catch { return { key: 'lit:' + l, l }; }
    if (!f.m.size || [...f.m.keys()].some((x) => !this.v.includes(x))) return { key: 'lit:' + l, l };
    let op = Q.op; if (neg) op = { '<=': '>', '<': '>=', '>=': '<', '>': '<=' }[op]; if (op === '>=' || op === '>') { f = S.scale(f, R.MINUS_ONE); op = op === '>=' ? '<=' : '<'; } // f op 0
    const vs = [...f.m.keys()].sort((a, b) => a - b), k0 = f.m.get(vs[0]), s = R.div(R.ONE, R.sign(k0) < 0 ? R.neg(k0) : k0), up = R.sign(k0) > 0;
    const m = new Map(vs.map((x) => [x, R.mul(f.m.get(x), s)])), c = R.mul(R.neg(f.c), s); // sum m x op c
    return { key: [...m].map(([x, k]) => x + '*' + R.str(R.sign(k0) < 0 ? R.neg(k) : k)).join('+') + (up ? '<' : '>') + op, form: [...m].map(([x, k]) => x + '*' + R.str(R.sign(k0) < 0 ? R.neg(k) : k)).join('+'), m: up ? m : new Map([...m].map(([x, k]) => [x, R.neg(k)])), up, strict: op === '<', c: up ? c : R.neg(c), l };
  }
  // the atom sum m x <= c (up) or >= c (down) as a literal of S (normalized; null when it holds for every configuration)
  atomOf(m, c, up, strict) { const S = this.S, sum = [...m].map(([x, k]) => (R.eq(k, R.ONE) ? this.toText(x) : '(* ' + this.rat(k) + ' ' + this.toText(x) + ')'));
    const lhs = sum.length === 1 ? sum[0] : '(+ ' + sum.join(' ') + ')'; return this.norm(S.parse('(' + (up ? (strict ? '<' : '<=') : (strict ? '>' : '>=')) + ' ' + lhs + ' ' + this.rat(c) + ')')); }
  // 3.2 (Krishnan, Vizel, Ganesh and Gurfinkel, Global Guidance for Local Generalization in Model Checking, CAV 2020): the cubes
  // learned at level i or below with the same shape (the same atoms up to their constants) are a cluster. With 3 or more (the last 8):
  //   Conjecture: the atoms whose constant differs are dropped; the cube of the others is taken when it is inductive
  //   Subsume: the constants of a form fixed in each cube (f <= c and f >= c, a point) are points; the cube of the atoms that do not
  //   differ, the bounds of each point coordinate, the affine hull of the points (equalities over the forms: several variables) and the
  //   edges of the convex hull of each pair of coordinates (a f1 + b f2 <= c) contains each cube of the cluster; an atom that is not a
  //   point takes its weakest constant. It is taken when it is inductive
  // No may-POB (Q_6.2): a cube is taken only when inductive. Concretize is not done (the cubes are linear)
  // the cluster of g: this cube and the last 7 of the same shape learned at level i or below; null with fewer than 2 before it (g is
  // kept in the cluster either way)
  cluster(g, i) {
    const sh = g.map((l) => this.shapeOf(l)), order = sh.map((x, j) => j).sort((a, b) => (sh[a].key < sh[b].key ? -1 : sh[a].key > sh[b].key ? 1 : 0)), key = order.map((j) => sh[j].key).join('&');
    if (!this.clusters) this.clusters = new Map(); let cl = this.clusters.get(key); if (!cl) this.clusters.set(key, (cl = []));
    const me = { i, c: order.map((j) => sh[j].c || null), sh: order.map((j) => sh[j]) }; const same = cl.filter((x) => x.i <= i).slice(-7); cl.push(me); if (cl.length > 64) cl.shift();
    return same.length < 2 ? null : { me, pts: [...same, me] };
  }
  guide(g, i, { me, pts }) {
    const n = me.sh.length;
    const differs = (j) => me.sh[j].c != null && pts.some((x) => !R.eq(x.c[j], me.c[j])); const vary = [...Array(n).keys()].filter(differs); if (!vary.length) return null;
    const S = this.S, G = this.gg();
    const fixed = [...Array(n).keys()].filter((j) => !vary.includes(j)).map((j) => me.sh[j].l);
    if (fixed.length && G.conjecture.asked < GG_CAP) { G.conjecture.asked++; if (this.inductive(fixed, i)) { G.conjecture.kept++; return fixed; } }
    if (G.subsume.asked >= GG_CAP) return null; G.subsume.asked++;
    // the point coordinates: a form with an up and a down atom of the same constant in every cube
    const byForm = new Map(); for (const j of vary) { const f = me.sh[j].form; if (!byForm.has(f)) byForm.set(f, []); byForm.get(f).push(j); }
    const coords = [], atoms = [...fixed];
    for (const [, js] of byForm) { const u = js.find((j) => me.sh[j].up && !me.sh[j].strict), d = js.find((j) => !me.sh[j].up && !me.sh[j].strict);
      if (u !== undefined && d !== undefined && pts.every((x) => R.eq(x.c[u], x.c[d]))) { coords.push({ m: me.sh[u].m, v: pts.map((x) => x.c[u]) }); js.filter((j) => j !== u && j !== d).forEach((j) => atoms.push(this.weakest(j, pts, me))); }
      else js.forEach((j) => atoms.push(this.weakest(j, pts, me))); }
    if (coords.length > 4) return null;
    const lin = (ws) => { const m = new Map(); ws.forEach((w, j) => { if (R.isZero(w)) return; for (const [x, k] of coords[j].m) { const v = R.add(m.get(x) || R.ZERO, R.mul(w, k)); if (R.isZero(v)) m.delete(x); else m.set(x, v); } }); return m; };
    for (const [j, c] of coords.entries()) { const lo = c.v.reduce((a, b) => (R.cmp(a, b) <= 0 ? a : b)), hi = c.v.reduce((a, b) => (R.cmp(a, b) >= 0 ? a : b)); atoms.push(this.atomOf(c.m, hi, true, false), this.atomOf(c.m, lo, false, false)); }
    if (coords.length >= 2) {
      for (const [w, b] of affineHull(coords.map((c) => c.v))) { const m = lin(w); if (m.size) atoms.push(this.atomOf(m, b, true, false), this.atomOf(m, b, false, false)); }
      for (let a = 0; a < coords.length; a++) for (let b = a + 1; b < coords.length; b++) for (const [wa, wb, c] of hullEdges(coords[a].v, coords[b].v)) { const w = coords.map(() => R.ZERO); w[a] = wa; w[b] = wb; const m = lin(w); if (m.size) atoms.push(this.atomOf(m, c, true, false)); }
    }
    const h = [...new Set(atoms.filter((x) => x != null))]; if (!h.length || h.some((x) => S.terms[x].op === 'false')) return null;
    if (h.length === g.length && h.every((x) => g.includes(x))) return null;
    if (!this.inductive(h, i)) return null; G.subsume.kept++; return h;
  }
  weakest(j, pts, me) { const a = me.sh[j], cs = pts.map((x) => x.c[j]), c = cs.reduce((x, y) => ((a.up ? R.cmp(x, y) >= 0 : R.cmp(x, y) <= 0) ? x : y)); return this.atomOf(a.m, c, a.up, a.strict); }
  // the literal as a bound on one integer variable: x <= c (up: true, a weaker one is larger) or x >= c; else null
  bound1(l) { const S = this.S, T = S.terms[l], neg = T.op === 'not', q = neg ? T.args[0] : l, Q = S.terms[q];
    if (!['<=', '<', '>=', '>'].includes(Q.op) || Q.args.length !== 2) return null;
    let f; try { f = S.addLin(S.lin(Q.args[0]), S.scale(S.lin(Q.args[1]), R.MINUS_ONE)); } catch { return null; }
    if (f.m.size !== 1) return null; const [[x, k]] = [...f.m]; if (S.sortOf(x) !== 'Int' || S.terms[x].op !== 'var' || String(S.terms[x].extra).startsWith('#') || !this.v.includes(x)) return null;
    // k x + c0 op 0  ->  x op' v
    let op = Q.op; if (neg) op = { '<=': '>', '<': '>=', '>=': '<', '>': '<=' }[op]; const v = R.div(R.neg(f.c), k); if (R.sign(k) < 0) op = { '<=': '>=', '<': '>', '>=': '<=', '>': '<' }[op];
    if (op === '<=') return { x, up: true, c: R.floor(v) }; if (op === '<') return { x, up: true, c: R.sub(R.ceil(v), R.ONE) };
    if (op === '>=') return { x, up: false, c: R.ceil(v) }; return { x, up: false, c: R.add(R.floor(v), R.ONE) }; }
}

}
module.exports = { lemmaEngine, affineHull, hullEdges };

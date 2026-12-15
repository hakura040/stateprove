'use strict';

const R = require('@stateprove/smt/rational');

const isBudgetTime = (e) => e && e.constructor && e.constructor.name === 'Budget' && e.why === 'time';
const lcmBig = (a, b) => (a / R.gcd(a, b)) * b;
// the null space of the rows (each a list of rationals): a basis of the vectors v with row . v = 0 for every row (Gauss-Jordan)
function nullSpace(rows, n) {
  const A = rows.map((r) => r.slice()), piv = []; let r = 0;
  for (let c = 0; c < n && r < A.length; c++) { const k = A.findIndex((row, q) => q >= r && !R.isZero(row[c])); if (k < 0) continue; [A[r], A[k]] = [A[k], A[r]];
    const p = A[r][c]; A[r] = A[r].map((x) => R.div(x, p)); for (let q = 0; q < A.length; q++) if (q !== r && !R.isZero(A[q][c])) { const f = A[q][c]; A[q] = A[q].map((x, j) => R.sub(x, R.mul(f, A[r][j]))); } piv.push(c); r++; }
  const out = []; for (let fc = 0; fc < n; fc++) { if (piv.includes(fc)) continue; const v = Array(n).fill(R.ZERO); v[fc] = R.ONE; piv.forEach((pc, q) => { v[pc] = R.neg(A[q][fc]); }); out.push(v); }
  return out;
}
// integer coefficients for a rational vector (the least common multiple of the denominators, then the gcd of the numerators out)
function integral(v) { let L = 1n; for (const x of v) L = lcmBig(L, x.d); let g = 0n; const w = v.map((x) => (x.n * (L / x.d))); for (const x of w) g = R.gcd(g, x < 0n ? -x : x); return g > 1n ? w.map((x) => x / g) : w; }
const num = (n) => (n < 0n ? '(- ' + (-n) + ')' : String(n));

// ---------- the data ----------
// the value of a key in a model as SMT text (an equality fixing it)
function fix(P, side, k, v) { const name = (side === 'b' ? P.s2 : P.s)[k]; if (v === true || v === false) return v ? name : '(not ' + name + ')';
  if (v && typeof v === 'object' && v.d !== undefined) { const so = P.E.sortKey(k); let t = R.smt(v); if (so === 'Real' && v.d === 1n) t = v.n < 0n ? '(- ' + (-v.n) + '.0)' : v.n + '.0'; return '(= ' + name + ' ' + t + ')'; } return null; }
function stateOf(P, m, side) { const st = {}; for (const k of P.E.keys) { const v = m.get((side === 'b' ? P.s2 : P.s)[k]); if (v !== undefined) st[k] = v; } return st; }
const keyOf = (st) => Object.keys(st).sort().map((k) => k + '=' + (typeof st[k] === 'object' ? R.str(st[k]) : String(st[k]))).join(',');
// positive configurations: paths from starts, each step a successor the SMT gives (one not taken before from that configuration when
// there is one); at most `max` configurations, `paths` paths of `len` steps
function positives(P, { max = 300, paths = 8, len = 40 } = {}) {
  const T = P.fresh(); T.assert(T.parse(P.text.dom)); const seen = new Map(), out = [], starts = [];
  const ask = (asm) => { T.push(); try { for (const a of asm) T.assert(T.parse(a)); const r = T.check(); return r === 'sat' ? T.model() : null; } finally { T.pop(); } };
  const not = (st, side) => '(not (and ' + Object.keys(st).map((k) => fix(P, side, k, st[k])).filter(Boolean).join(' ') + ' true))';
  for (let p = 0; p < paths && out.length < max; p++) { P.left();
    const m0 = ask([P.text.init, ...starts.map((s) => not(s, 'a'))]) || (starts.length ? ask([P.text.init]) : null); if (!m0) break;
    let st = stateOf(P, m0, 'a'); starts.push(st);
    for (let i = 0; i < len && out.length < max; i++) { const k = keyOf(st); if (!seen.has(k)) { seen.set(k, []); out.push(st); }
      P.left(); const here = Object.keys(st).map((x) => fix(P, 'a', x, st[x])).filter(Boolean), took = seen.get(k);
      const m = ask([...here, P.text.T, ...took.map((s) => not(s, 'b'))]) || (took.length ? ask([...here, P.text.T]) : null); if (!m) break;
      const nx = stateOf(P, m, 'b'); took.push(nx); st = nx; } }
  return out;
}

// ---------- the learner of equalities ----------
const PLACE = ['leaf', 'phase'];
function equalities(P, pos, { maxVars = 6, maxOut = 40 } = {}) {
  const E = P.E, nums = E.vars.filter((v) => v.type === 'int' || v.type === 'real' || v.type === 'duration').map((v) => v.name), groups = new Map(), out = [];
  for (const st of pos) { const g = PLACE.map((k) => (st[k] === undefined ? '' : R.str(st[k]))).join('/'); if (!groups.has(g)) groups.set(g, []); groups.get(g).push(st); }
  for (const [g, sts] of groups) {
    const vary = nums.filter((x) => sts.every((s) => s[x] && typeof s[x] === 'object') && new Set(sts.map((s) => R.str(s[x]))).size > 1).slice(0, maxVars);
    if (!vary.length) continue;
    const mons = [[]]; for (let i = 0; i < vary.length; i++) mons.push([vary[i]]); for (let i = 0; i < vary.length; i++) for (let j = i; j < vary.length; j++) mons.push([vary[i], vary[j]]);
    // a monomial of degree 2 only with more rows than columns (else the null space says nothing of the data)
    const cols = sts.length > mons.length + 2 ? mons : mons.filter((m) => m.length < 2); if (sts.length <= cols.length) continue;
    const rows = sts.map((s) => cols.map((m) => m.reduce((a, x) => R.mul(a, s[x]), R.ONE)));
    for (const v of nullSpace(rows, cols.length)) { if (!cols.some((m, j) => m.length === 2 && !R.isZero(v[j]))) continue; // the linear ones: affineCandidates
      const w = integral(v), terms = []; let c = 0n;
      cols.forEach((m, j) => { if (w[j] === 0n) return; if (!m.length) { c = -w[j]; return; } const t = m.length === 1 ? P.s[m[0]] : '(* ' + P.s[m[0]] + ' ' + P.s[m[1]] + ')'; terms.push(w[j] === 1n ? t : '(* ' + num(w[j]) + ' ' + t + ')'); });
      const real = vary.some((x) => E.sortKey(x) === 'Real'), cst = real ? (c < 0n ? '(- ' + (-c) + '.0)' : c + '.0') : num(c);
      const lhs = terms.length === 1 ? terms[0] : '(+ ' + terms.join(' ') + ')', [leaf, phase] = g.split('/');
      out.push({ text: '(=> (and (= ' + P.s.leaf + ' ' + leaf + ') (= ' + P.s.phase + ' ' + phase + ')) (= ' + lhs + ' ' + cst + '))', place: g, vars: vary });
      if (out.length >= maxOut) return out; } }
  return out;
}

// ---------- the teacher ----------
// Houdini on the candidates (texts), the lemmas already proved as hypotheses; an answer unknown of the SMT drops the candidate
function teach(P, cands, base) {
  const ok = (hyps, goal) => { try { return P.valid(hyps, goal); } catch (e) { if (isBudgetTime(e)) throw e; if (e && e.constructor && e.constructor.name === 'Budget') return false; throw e; } };
  const baseTexts = base.map((c) => (c.kind === 'cong' ? P.congText(c, 'a', 'ice') : c));
  let L = cands.filter((c) => ok([P.text.init], c)); let rounds = 0;
  for (;;) { P.left(); rounds++;
    const hyp = [P.text.dom, P.text.T, ...baseTexts, ...L], drop = L.filter((c) => !ok(hyp, P.primeText(c)));
    if (!drop.length) return { kept: L, rounds }; L = L.filter((c) => !drop.includes(c)); }
}

// ---------- the atoms and the values of the data ----------
const valsOf = (P, st) => new Map(Object.keys(st).map((k) => [P.s[k], st[k]]));
const truth = (P, t, pt) => { try { return P.S.evalTerm(t, pt.vals) === true; } catch { return false; } };
// the atoms: the predicates of the search over the configuration (the atoms of the model, the bounds of its constants, the octagonal
// ones of its pairs) and the bounds cut between the data (x <= v, x - y <= v, x + y <= v for values v of the data)
function atomsFor(P, pts, { maxPreds = 600, maxCut = 24 } = {}) {
  const S = P.S, out = [], seen = new Set(), add = (t) => { if (t != null && !seen.has(t)) { seen.add(t); out.push(t); } };
  for (const t of (P.preds || []).slice(0, maxPreds)) add(t);
  const nums = P.E.vars.filter((v) => v.type === 'int' || v.type === 'duration').map((v) => v.name).filter((x) => pts.some((p) => p.st[x] && typeof p.st[x] === 'object'));
  const vals = (f) => [...new Set(pts.map(f).filter((v) => v && typeof v === 'object').map((v) => R.str(v)))].map((x) => R.parse(x)).sort(R.cmp);
  const cut = (vs) => { if (vs.length <= maxCut) return vs; const o = []; for (let i = 0; i < maxCut; i++) o.push(vs[Math.floor(i * (vs.length - 1) / (maxCut - 1))]); return o; };
  for (const x of nums) for (const v of cut(vals((p) => p.st[x]))) add(S.parse('(<= ' + P.s[x] + ' ' + R.smt(v) + ')'));
  for (let i = 0; i < nums.length && i < 6; i++) for (let j = i + 1; j < nums.length && j < 6; j++) { const x = nums[i], y = nums[j];
    for (const v of cut(vals((p) => (p.st[x] && p.st[y] ? R.sub(p.st[x], p.st[y]) : null)))) add(S.parse('(<= (- ' + P.s[x] + ' ' + P.s[y] + ') ' + R.smt(v) + ')'));
    for (const v of cut(vals((p) => (p.st[x] && p.st[y] ? R.add(p.st[x], p.st[y]) : null)))) add(S.parse('(<= (+ ' + P.s[x] + ' ' + P.s[y] + ') ' + R.smt(v) + ')')); }
  return out;
}

// ---------- the learner of decision trees (HoIce) ----------
// points: { st, vals, label: true | false | null }; a tree that puts no true and false point in one leaf; the leaves with no false point
// are true. null when two points with different labels agree on every atom
function tree(P, pts, atoms, depth = 0) {
  const pos = pts.filter((p) => p.label === true).length, neg = pts.filter((p) => p.label === false).length;
  if (!neg) return { leaf: true }; if (!pos) return { leaf: false }; if (depth > 12) return null;
  const H = (a, b) => { const n = a + b; if (!a || !b) return 0; const x = a / n, y = b / n; return -(x * Math.log2(x) + y * Math.log2(y)) * n; };
  let best = null;
  for (const t of atoms) { let tp = 0, tn = 0; for (const p of pts) { if (p.label === null) continue; if (truth(P, t, p)) { if (p.label) tp++; else tn++; } }
    if ((tp + tn === 0) || (tp === pos && tn === neg)) continue; const g = H(tp, tn) + H(pos - tp, neg - tn); if (!best || g < best.g) best = { t, g }; }
  if (!best) return null;
  const yes = pts.filter((p) => truth(P, best.t, p)), no = pts.filter((p) => !truth(P, best.t, p));
  const a = tree(P, yes, atoms, depth + 1), b = a && tree(P, no, atoms, depth + 1); return a && b ? { t: best.t, yes: a, no: b } : null;
}
function treeText(P, n, path = []) { if (n.leaf !== undefined) return n.leaf ? ['(and true ' + path.join(' ') + ')'] : [];
  const a = P.toText(n.t); return [...treeText(P, n.yes, [...path, a]), ...treeText(P, n.no, [...path, '(not ' + a + ')'])]; }
const orText = (xs) => (!xs.length ? 'false' : xs.length === 1 ? xs[0] : '(or ' + xs.join(' ') + ')');
function inTree(P, n, pt) { while (n.leaf === undefined) n = truth(P, n.t, pt) ? n.yes : n.no; return n.leaf; }
// a model of the formulas asm (a fresh SMT), null when unsat; unknown is an error of the kind Budget is not (the caller stops)
function modelOf(P, asm) { const T = P.fresh(); for (const a of asm) T.assert(T.parse(a)); P.queries++; const r = T.check(); if (r === 'sat') return T.model(); if (r === 'unsat') return null; throw Object.assign(new Error('unknown'), { iceUnknown: true }); }
// CEGIS: the tree of the data, asked of the SMT (init => I, I => not bad, I and T => I' given the lemmas); a counterexample is a new point
// (a start: true; bad: false) or an implication. The formula I is a lemma when every check passes; at most `rounds` rounds
function treeLearn(P, pos, base, stats, { rounds = 20, deadline } = {}) {
  const pts = [], by = new Map(), point = (st, label) => { const k = keyOf(st); let p = by.get(k); if (!p) { p = { st, vals: valsOf(P, st), label: null }; by.set(k, p); pts.push(p); } if (label !== null && p.label === null) p.label = label; return p; };
  for (const st of pos) point(st, true);
  const baseTexts = base.map((c) => (c.kind === 'cong' ? null : c)).filter(Boolean), impl = [];
  for (let k = 0; k < 8; k++) { const m = modelOf(P, [P.text.bad, ...pts.filter((p) => p.label === false).map((p) => '(not (and true ' + Object.keys(p.st).map((x) => fix(P, 'a', x, p.st[x])).filter(Boolean).join(' ') + '))')]); if (!m) break; point(stateOf(P, m, 'a'), false); }
  stats.samples.neg = pts.filter((p) => p.label === false).length;
  for (let r = 0; r < rounds; r++) { P.left(); if (deadline && Date.now() > deadline) { stats.why = 'the time of ice'; return null; } stats.rounds = r + 1;
    let n = null; for (let fix2 = 0; fix2 < 40; fix2++) { const atoms = atomsFor(P, pts); n = tree(P, pts, atoms); if (!n) { stats.why = 'a positive and a negative point agree on every atom'; return null; }
      const bad = impl.find(([s, t]) => inTree(P, n, s) && !inTree(P, n, t)); if (!bad) break; const [s, t] = bad; if (s.label === true) t.label = true; else if (t.label === false) s.label = false; else s.label = false; }
    const I = orText(treeText(P, n)), Ip = P.primeText(I);
    let m = modelOf(P, [P.text.init, '(not ' + I + ')']); if (m) { point(stateOf(P, m, 'a'), true); continue; }
    m = modelOf(P, [I, P.text.bad]); if (m) { const p = point(stateOf(P, m, 'a'), false); if (p.label === true) { stats.why = 'a reached configuration is bad'; return null; } continue; }
    m = modelOf(P, [P.text.dom, P.text.T, ...baseTexts, I, '(not ' + Ip + ')']); if (m) { impl.push([point(stateOf(P, m, 'a'), null), point(stateOf(P, m, 'b'), null)]); stats.samples.impl = impl.length; continue; }
    return I; }
  stats.why = 'rounds'; return null;
}

// ---------- the learner of the frequency grammar (FreqHorn) ----------
// the atoms of the model weighted by how often their variables occur in the atoms of the model; per leaf, an atom true at every positive
// configuration of the leaf, and implications a1 => a2 (both atoms of the pool) true there, drawn by weight (a fixed seed), at most `max`
function freqLearn(P, pos, { max = 200 } = {}) {
  const S = P.S, pool = [...new Set([...(P.modelAtoms || []), ...(P.preds || []).slice(0, 300)])].filter((t) => { const v = S.freeVars(t); return v.size && ![...v].some((x) => /^\|(leaf|phase)#/.test(S.terms[x].extra)); });
  const freq = new Map(); for (const t of P.modelAtoms || []) for (const x of S.freeVars(t)) freq.set(x, (freq.get(x) || 0) + 1);
  const w = (t) => [...S.freeVars(t)].reduce((a, x) => a + (freq.get(x) || 0), 0) + ((P.modelAtoms || []).includes(t) ? 3 : 0) + 1;
  const pts = pos.map((st) => ({ st, vals: valsOf(P, st) })), leaves = new Map(); for (const p of pts) { const l = p.st.leaf ? R.str(p.st.leaf) : '0'; if (!leaves.has(l)) leaves.set(l, []); leaves.get(l).push(p); }
  let seed = 7; const rnd = () => { seed = (seed * 1103515245 + 12345) % 2147483648; return (seed >> 8) / 8388608; };
  const pick = (xs) => { const tot = xs.reduce((a, t) => a + w(t), 0); let r = rnd() * tot; for (const t of xs) { r -= w(t); if (r <= 0) return t; } return xs[xs.length - 1]; };
  const out = new Set();
  for (const [l, ps] of leaves) { const at = (t) => ps.every((p) => truth(P, t, p)), always = pool.filter(at), some = pool.filter((t) => !always.includes(t) && ps.some((p) => truth(P, t, p)));
    for (const t of always.sort((a, b) => w(b) - w(a)).slice(0, 20)) out.add('(=> (= ' + P.s.leaf + ' ' + l + ') ' + P.toText(t) + ')');
    for (let k = 0; k < 60 && some.length > 1 && out.size < max; k++) { const a = pick(some), b = pick(some); if (a === b) continue;
      if (ps.every((p) => !truth(P, a, p) || truth(P, b, p))) out.add('(=> (and (= ' + P.s.leaf + ' ' + l + ') ' + P.toText(a) + ') ' + P.toText(b) + ')'); } }
  return [...out].slice(0, max);
}

// the learners given (names of --search: ice-eq, ice-tree, freqhorn), the lemmas of the search kept so far; the lemmas learned
function learn(P, which, base) {
  const t0 = Date.now(), stats = { learners: [...which], samples: { pos: 0, neg: 0, impl: 0 }, asked: 0, kept: 0, learned: [], ms: 0 };
  let kept = [];
  // the whole of the learning in a quarter of the time left (2 .. 30 s), each SMT made here too (fresh() gives a minute more: not here)
  const deadline = P.deadline, fresh = P.fresh, until = Date.now() + Math.max(2000, Math.min(30000, (deadline - Date.now()) / 4));
  P.deadline = Math.min(deadline, until); P.fresh = function () { const T = fresh.apply(this, arguments); T.deadline = Math.min(T.deadline, until); return T; };
  try {
    const pos = positives(P); stats.samples.pos = pos.length; const cands = [];
    if (which.includes('eq')) for (const c of equalities(P, pos)) cands.push({ by: 'eq', ...c });
    if (which.includes('freq')) for (const t of freqLearn(P, pos)) cands.push({ by: 'freq', text: t });
    const texts = [...new Set(cands.map((c) => c.text))]; stats.asked = texts.length;
    if (texts.length) { const r = teach(P, texts, base); kept = r.kept; stats.houdiniRounds = r.rounds; }
    // the tree last, given the lemmas kept: at most a quarter of the time left (2 .. 30 s)
    if (which.includes('tree')) { const dl = until;
      try { const I = treeLearn(P, pos, [...base, ...kept], stats, { deadline: dl }); if (I) { stats.asked++; kept.push(I); } } catch (e) { if (!e.iceUnknown) throw e; stats.why = 'the SMT gave no answer'; } }
  } catch (e) { if (!isBudgetTime(e)) throw e; stats.why = 'time'; } finally { P.deadline = deadline; delete P.fresh; }
  stats.kept = kept.length; stats.learned = kept.slice(0, 8); stats.ms = Date.now() - t0;
  return { kept, stats };
}

module.exports = { learn, positives, equalities, teach, nullSpace, integral, atomsFor, tree, treeText, treeLearn, freqLearn };

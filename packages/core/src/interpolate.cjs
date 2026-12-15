'use strict';

const R = require('@stateprove/smt/rational');
const { literalConstraint } = require('@stateprove/smt/check-unsat');

// ---- 1. the core of the proof: indices (into proof.log) of the clauses the final clause needs ----
function core(proof, { maxClauses = 200000 } = {}) {
  const log = proof.log; if (!log.length || log.length > maxClauses) return null;
  const fin = log.findIndex((e) => e.k === 'final'); if (fin < 0) return null;
  const lits = [], val = new Map(), why = new Map(), trail = [], watch = new Map(); let qhead = 0, dead = null;
  const value = (l) => { const v = val.get(Math.abs(l)); return v === undefined ? 0 : (l > 0 ? v : -v); };
  const W = (l) => { let a = watch.get(l); if (!a) { a = []; watch.set(l, a); } return a; };
  const set = (l, ci) => { val.set(Math.abs(l), l > 0 ? 1 : -1); why.set(Math.abs(l), ci); trail.push(l); };
  // the clauses behind a falsified clause ci: ci and, for each of its literals, the clause that made it false (and so on)
  const behind = (ci, out) => { const st = [ci]; const seen = new Set();
    while (st.length) { const c = st.pop(); if (c == null || c < 0 || seen.has(c)) continue; seen.add(c); out.add(c);
      for (const l of lits[c]) { const r = why.get(Math.abs(l)); if (r !== undefined && r !== c) st.push(r); } } return out; };
  const propagate = () => {
    while (qhead < trail.length) {
      const p = trail[qhead++], ws = W(-p), keep = []; // clauses watching the literal -p, now false
      for (let i = 0; i < ws.length; i++) {
        const ci = ws[i], c = lits[ci];
        if (c[0] === -p) { c[0] = c[1]; c[1] = -p; }
        if (value(c[0]) > 0) { keep.push(ci); continue; }
        let moved = false;
        for (let k = 2; k < c.length; k++) if (value(c[k]) >= 0) { c[1] = c[k]; c[k] = -p; W(c[1]).push(ci); moved = true; break; }
        if (moved) continue;
        keep.push(ci);
        if (value(c[0]) < 0) { for (let j = i + 1; j < ws.length; j++) keep.push(ws[j]); watch.set(-p, keep); return ci; }
        set(c[0], ci);
      }
      watch.set(-p, keep);
    }
    return null;
  };
  const deps = new Map(); // learned clause index -> the clause indices its reverse unit propagation used
  const add = (i, ls) => {
    const c = [...new Set(ls)]; lits[i] = c; if (dead != null) return; if (c.some((l) => c.includes(-l))) return;
    if (c.some((l) => value(l) > 0)) { if (c.length >= 2) { c.sort((x, y) => (value(y) >= 0) - (value(x) >= 0)); W(c[0]).push(i); W(c[1]).push(i); } return; }
    const open = c.filter((l) => value(l) === 0);
    if (!open.length) { dead = i; return; }
    if (open.length === 1) { set(open[0], i); const cf = propagate(); if (cf != null) { dead = cf; return; } }
    if (c.length >= 2) { c.sort((x, y) => (value(y) >= 0) - (value(x) >= 0)); W(c[0]).push(i); W(c[1]).push(i); }
  };
  const rup = (ls) => {
    if (dead != null) return behind(dead, new Set());
    const mark = trail.length, q = qhead; let cf = null;
    for (const l of ls) { const v = value(l); if (v > 0) { cf = why.get(Math.abs(l)) ?? -1; break; } if (v === 0) set(-l, -1); }
    if (cf == null) cf = propagate();
    const out = cf == null ? null : behind(cf, new Set());
    while (trail.length > mark) { const l = trail.pop(); val.delete(Math.abs(l)); why.delete(Math.abs(l)); }
    qhead = Math.min(q, mark);
    return out;
  };
  for (let i = 0; i < log.length; i++) {
    const e = log[i];
    if (e.k === 'input' || e.k === 'theory' || e.k === 'int') { add(i, e.lits); continue; }
    if (e.k === 'learned') { const d = rup(e.lits); if (!d) return null; deps.set(i, d); add(i, e.lits); continue; }
    if (e.k === 'final') {
      const d = rup(e.lits); if (!d) return null;
      const all = new Set(), st = [...d];
      while (st.length) { const c = st.pop(); if (all.has(c)) continue; all.add(c); const dd = deps.get(c); if (dd) for (const x of dd) st.push(x); }
      return all;
    }
  }
  return null;
}

// ---- 2. Fourier-Motzkin projection of linear constraints {a: Map(var -> rational), c, strict} (sum a x <= c, or < c) ----
function project(cons, elim, { limit = 400 } = {}) {
  let cs = cons.slice();
  for (;;) {
    const vs = new Set(); for (const k of cs) for (const x of k.a.keys()) if (elim.has(x)) vs.add(x);
    if (!vs.size) return cs;
    let best = null, bestCost = Infinity;
    for (const x of vs) { let p = 0, n = 0; for (const k of cs) { const s = k.a.has(x) ? R.sign(k.a.get(x)) : 0; if (s > 0) p++; else if (s < 0) n++; } const cost = p * n - p - n; if (cost < bestCost) { best = x; bestCost = cost; } }
    const P = [], N = [], Z = [];
    for (const k of cs) { const s = k.a.has(best) ? R.sign(k.a.get(best)) : 0; (s > 0 ? P : s < 0 ? N : Z).push(k); }
    if (Z.length + P.length * N.length > limit) return null;
    for (const p of P) for (const n of N) {
      const ap = p.a.get(best), an = R.neg(n.a.get(best)); // p * an + n * ap: the coefficient of best cancels
      const a = new Map();
      for (const [x, v] of p.a) if (x !== best) a.set(x, R.mul(v, an));
      for (const [x, v] of n.a) if (x !== best) { const w = R.add(a.get(x) || R.ZERO, R.mul(v, ap)); if (R.isZero(w)) a.delete(x); else a.set(x, w); }
      Z.push({ a, c: R.add(R.mul(p.c, an), R.mul(n.c, ap)), strict: p.strict || n.strict });
    }
    cs = Z;
  }
}


function sumFarkas(A) { // A: [{ a, c, strict, m }]: sum of m * constraint
  const a = new Map(); let c = R.ZERO, strict = false;
  for (const k of A) { if (R.isZero(k.m)) continue; for (const [x, v] of k.a) { const w = R.add(a.get(x) || R.ZERO, R.mul(v, k.m)); if (R.isZero(w)) a.delete(x); else a.set(x, w); }
    c = R.add(c, R.mul(k.c, k.m)); if (k.strict) strict = true; }
  return { a, c, strict };
}
function cutPredicates(proof, n, varOf, { maxPerCut = 12, maxLemmas = 4000, farkas = true } = {}) {
  const cr = core(proof); if (!cr) return { preds: [], why: 'no core' };
  const atoms = proof.atoms, order = [...cr].sort((x, y) => x - y), used = order.filter((i) => proof.log[i].k === 'theory' || proof.log[i].k === 'int').slice(0, maxLemmas);
  const inputs = order.filter((i) => proof.log[i].k === 'input');
  const memo = new Map(), info = (x) => { let f = memo.get(x); if (f === undefined) { f = varOf(String(x)) || null; memo.set(x, f); } return f; };
  const cand = new Map(); // text key -> { lin, c, strict, cut, votes, first }
  const stats = { farkas: 0, eliminated: 0, failed: 0 };
  const keep = (k, cut, at) => {
    if (!k.a.size) return; const lin = []; for (const [x, v] of k.a) { const f = info(x); if (!f || f.state !== cut + 1) return; lin.push([f.key, v]); }
    lin.sort((p, q) => (p[0] < q[0] ? -1 : p[0] > q[0] ? 1 : 0));
    // a scale that makes the coefficients integers with gcd 1 (a positive multiple: the same half-space)
    let l = 1n; for (const [, v] of lin) l = l / R.gcd(l, v.d) * v.d; l = l / R.gcd(l, k.c.d) * k.c.d;
    let g = 0n; for (const [, v] of lin) g = R.gcd(g, v.n * (l / v.d)); if (g === 0n) return;
    const L = lin.map(([x, v]) => [x, v.n * (l / v.d) / g]), c = R.div(R.mul(k.c, R.q(l)), R.q(g));
    const key = L.map(([x, v]) => v + '*' + x).join('+') + (k.strict ? '<' : '<=') + R.str(c);
    const e = cand.get(key); if (e) e.votes++; else cand.set(key, { lin: L, c, strict: k.strict, cut, votes: 1, first: at });
  };
  const toQ = (k) => ({ a: new Map([...k.a].map(([x, v]) => [x, R.q(v.n, v.d)])), c: R.q(k.c.n, k.c.d), strict: k.strict });
  // each lemma once: its constraints, the lowest and highest part of each, and so the cuts where it has an A-coloured literal
  for (const i of used) {
    const e = proof.log[i], fk = farkas && e.k === 'theory' && Array.isArray(e.farkas) && e.farkas.length === e.lits.length ? e.farkas : null;
    const parts = []; // per literal: { k, lo, hi, ok }  (lo/hi: the lowest and highest part of its variables; ok: every variable known)
    for (let j = 0; j < e.lits.length; j++) { const l = e.lits[j], at = atoms[Math.abs(l)]; if (!at) { parts.push(null); continue; }
      let lo = Infinity, hi = -Infinity, ok = true;
      for (const [x] of at.lin) { const f = info(String(x)); if (!f) { ok = false; break; } const p = f.state !== undefined ? f.state - 0.5 : f.part; if (p < lo) lo = p; if (p > hi) hi = p; }
      let k = null; if (ok && at.lin.length) { try { k = toQ(literalConstraint(at, l < 0)); } catch { ok = false; } }
      parts.push(ok && k ? { k, lo, hi, mt: fk ? String(fk[j]) : null } : null); }
    // the cuts that matter: those with an A-coloured literal (a variable local to A: part <= cut, state <= cut)
    let minLo = Infinity, maxHi = -Infinity; for (const p of parts) if (p) { if (p.lo < minLo) minLo = p.lo; if (p.hi > maxHi) maxHi = p.hi; }
    for (let cut = Math.max(0, Math.ceil(minLo - 0.5)); cut + 1 < n && cut <= maxHi + 1; cut++) {
      // local: state <= cut (p = state - 0.5 <= cut - 0.5) or part <= cut; shared: state cut + 1 (p = cut + 0.5)
      const A = []; let mixed = false;
      for (const p of parts) { if (!p) continue; if (p.lo > cut) continue; // no local variable
        if (p.hi > cut + 0.5) { mixed = true; continue; } // a variable of B with one of A
        A.push(p); }
      if (!A.length) continue;
      let done = false;
      if (fk && !mixed && A.every((p) => p.mt !== null)) {
        const s = sumFarkas(A.map((p) => ({ ...p.k, m: mt2q(p.mt) })));
        const left = [...s.a.keys()].some((x) => { const f = info(x); return !f || !(f.state === cut + 1); });
        if (!left) { keep(s, cut, i); stats.farkas++; done = true; }
      }
      if (!done) {
        const P = project(A.map((p) => p.k), new Set([...new Set(A.flatMap((p) => [...p.k.a.keys()]))].filter((x) => { const f = info(x); return !!f && ((f.state !== undefined && f.state <= cut) || (f.part !== undefined && f.part <= cut)); })));
        if (!P) { stats.failed++; continue; } stats.eliminated++; for (const k of P) keep(k, cut, i);
      }
    }
  }
  // the shared literals of the core input clauses (the leaves of the A clauses keep them)
  for (const i of inputs) for (const l of proof.log[i].lits) { const at = atoms[Math.abs(l)]; if (!at || !at.lin.length) continue;
    const st = at.lin.map(([x]) => info(String(x))); if (!st.every((f) => f && f.state !== undefined && f.state === st[0].state)) continue;
    const cut = st[0].state - 1; if (cut < 0 || cut + 1 >= n) continue;
    let k; try { k = literalConstraint(at, true); } catch { continue; } keep(toQ(k), cut, i); }
  const byCut = new Map(); for (const p of cand.values()) { if (!byCut.has(p.cut)) byCut.set(p.cut, []); byCut.get(p.cut).push(p); }
  const preds = [];
  for (const cut of [...byCut.keys()].sort((a, b) => a - b)) {
    const ps = byCut.get(cut).sort((a, b) => b.votes - a.votes || a.lin.length - b.lin.length || a.first - b.first);
    for (const p of ps.slice(0, maxPerCut)) preds.push({ lin: p.lin, c: p.c, strict: p.strict, cut: p.cut, votes: p.votes });
  }
  return { preds, core: cr.size, lemmas: used.length, ...stats };
}
const mt2q = (s) => { const [a, b] = String(s).split('/'); return R.q(BigInt(a), BigInt(b || '1')); };

module.exports = { core, project, cutPredicates };

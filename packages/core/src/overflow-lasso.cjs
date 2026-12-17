'use strict';

const SMT = require('@stateprove/smt'), Q = require('@stateprove/smt/rational');
const SAFE = 9007199254740991n, big = (r) => (r ? r.n / r.d : 0n);
const num = (r) => { const a = r.n < 0n ? -r.n : r.n, t = r.d === 1n ? String(a) : '(/ ' + a + ' ' + r.d + ')'; return r.n < 0n ? '(- ' + t + ')' : t; };
const lit = (v) => (typeof v === 'boolean' ? String(v) : num(v));
const not = (x, yes) => (yes ? x : '(not ' + x + ')');

function search(P, E, names, { maxPrefix = 8, maxTurn = 10, deadline, accept = null }) {
  const ints = E.keys.filter((k) => E.sortKey(k) === 'Int' && !['leaf', 'phase', 'micro'].includes(k));
  const decl = (U) => [...U.free].map(([n, so]) => '(declare-const ' + n + ' ' + so + ')');

  const solve = (lines) => { const o = SMT.runText(['(set-logic ALL)', ...lines, '(check-sat)', ''].join('\n'), { deadline: Math.min(deadline, Date.now() + 20000), theoryProp: false, minimize: false }); return o.answers[o.answers.length - 1] === 'sat' ? o.solver : null; };
  // Cache second turns by exact length, independently of the first turn.
  const ucOf = new Map(), Ucache = (c) => { if (!ucOf.has(c)) ucOf.set(c, P.unroll(E, c + 1)); return ucOf.get(c); };
  // K increases monotonically. Second turns can be shorter, so they must
  // keep their own exact-depth declarations in Ucache above.
  // Only the first-turn feasibility filter is incremental. Each new depth
  // strengthens the path. Closing constraints are scoped by push/pop.
  // Reuse at most one adjacent prefix. Longer chains grew the learned
  // clause database and increased propagation on input-heavy searches.
  // Discard the entire cache at a pair boundary, never individual reasons.
  const reuse = !(typeof process !== 'undefined' && process.env?.SML_LASSO_REUSE === '0');
  let extend, filter;
  const exclude = [];
  let tried = 0, rejected = 0, unconfirmed = 0, lastWhy = null;
  for (let K = 1; K <= maxPrefix + maxTurn; K += 1) {
    if (Date.now() > deadline) return { why: 'the time limit', tried, rejected, unconfirmed };
    extend ??= P.unrollPrefix ? P.unrollPrefix(E) : depth => P.unroll(E, depth);
    const U = extend(K + 1), body = U.tried[K].body;
    const end = Math.min(deadline, Date.now() + 20000);
    // A custom unroller need not have monotone prefixes. Do not carry over
    // a solver after an incomplete check or beyond its local deadline.
    if (!reuse || K % 2 === 1 || !P.unrollPrefix || !filter || filter.incomplete || Date.now() >= filter.solver.deadline) {
      filter = {solver:new SMT.Solver({deadline:end, theoryProp:false, minimize:false}),
        declared:new Set(), asserted:0, excluded:0};
    }
    const S0 = filter.solver;
    S0.deadline = end;
    for (const [n, so] of U.free) {
      if (!filter.declared.has(n)) {
        S0.declare(n, so);
        filter.declared.add(n);
      }
    }
    if (!filter.asserted) for (const x of ints) S0.declare('|d#' + x + '|', 'Int');
    for (; filter.asserted < body.length; filter.asserted++)
      S0.assert(S0.parse(body[filter.asserted]));
    // V53 does not dispatch an event and set inputs in the same operation.
    // Keep the full list for the independent model-producing query below.
    if (!P.unrollPrefix) exclude.length = 0;
    for (let i = P.unrollPrefix ? K - 1 : 0; i < K; i++) U.tried[i].ops.forEach((op, oi) => {
      if (op.op.kind === 'event' && op.op.inputs) exclude.push('(not |c#' + i + '#' + oi + '|)');
    });
    for (; filter.excluded < exclude.length; filter.excluded++)
      S0.assert(S0.parse(exclude[filter.excluded]));
    for (let c = 1; c <= Math.min(maxTurn, K); c += 1) {
      const k = K - c; if (k > maxPrefix) continue; if (Date.now() > deadline) return { why: 'the time limit', tried, rejected, unconfirmed };
      tried += 1;
      const Sk = U.S[k], Se = U.S[K], close = ['(= ' + Sk.phase + ' 0)', names.length ? '(or ' + names.map((n) => '(>= |d#' + n + '| 1)').join(' ') + ')' : 'false']; // (or) of nothing is false (smt refuses (or))
      for (const x of E.keys) if (ints.includes(x)) close.push('(= ' + Se[x] + ' (+ ' + Sk[x] + ' |d#' + x + '|))'); else close.push('(= ' + Se[x] + ' ' + Sk[x] + ')');
      S0.push(); for (const b of close) S0.assert(S0.parse(b)); const ans = S0.check(); S0.pop();
      if (ans === 'unknown') filter.incomplete = true;
      if (ans !== 'sat') continue;
      // a sat answer is asked again of a new solver, as before the model a solver gives depends on what it learned before, and the
      // lasso must grow in V53's binary64 and keep the truth of every atom (Zoom: the model of the reused solver broke an atom at turn n*)
      const S1 = solve([...decl(U), ...ints.map((x) => '(declare-const |d#' + x + '| Int)'), ...body.map((b) => '(assert ' + b + ')'), ...exclude.map((b) => '(assert ' + b + ')'), ...close.map((b) => '(assert ' + b + ')')]); if (!S1) continue;
      const mv = S1.model(), d = Object.fromEntries(ints.map((x) => [x, mv.get('|d#' + x + '|') || Q.ZERO]));
      const chosen = (i) => U.tried[i].ops.findIndex((_, j) => mv.get('|c#' + i + '#' + j + '|') === true);

      const Uc = Ucache(c), fixedFrom = (at0) => { const fixed = [];
      for (const x of E.keys) { const v = mv.get(U.S[at0][x]); if (v !== undefined) fixed.push('(= ' + Uc.S[0][x] + ' ' + lit(v) + ')'); }
      for (let j = 0; j < c; j += 1) { const i = k + j;
        U.tried[i].ops.forEach((op, oi) => { const on = mv.get('|c#' + i + '#' + oi + '|') === true; fixed.push(not('|c#' + j + '#' + oi + '|', on));
          // (report SOLVER-01, EvCharger): the names of the step end in u<i>| (|in#authValid#AUTH_SUBMITu3| as well as |...#u3|); a name
          // left with the step of the first unrolling was not declared in the second (smt: unknown name)
          for (const [n] of op.free) { const v = mv.get(n), suf = 'u' + i + '|', m = n.endsWith(suf) ? n.slice(0, -suf.length) + 'u' + j + '|' : null; if (v !== undefined && m && Uc.free.has(m)) fixed.push('(= ' + m + ' ' + lit(v) + ')'); } }); }
      for (const x of E.keys) fixed.push(ints.includes(x) ? '(= ' + Uc.S[c][x] + ' (+ ' + Uc.S[0][x] + ' ' + num(d[x]) + '))' : '(= ' + Uc.S[c][x] + ' ' + Uc.S[0][x] + ')');
      return fixed; };
      const turnOf = (at0) => solve([...decl(Uc), ...Uc.tried[c].body.slice(1).map((b) => '(assert ' + b + ')'), ...fixedFrom(at0).map((b) => '(assert ' + b + ')')]);
      const S2 = turnOf(K); if (!S2) continue;
      const mv2 = S2.model(), delta = [];
      for (let j = 0; j <= c; j += 1) delta.push(Object.fromEntries(ints.map((x) => [x, Q.sub(mv2.get(Uc.S[j][x]) || Q.ZERO, mv.get(U.S[k + j][x]) || Q.ZERO)])));
      // n*: the first turn where one of the integers passes SAFE at a point of the turn (the first overflow stops the run)
      let nstar = null, jstar = null, first = null;
      for (const name of names) for (let j = 0; j <= c; j += 1) { const v = big(mv.get(U.S[k + j][name])), s = big(delta[j][name]); let n; if (v > SAFE) n = 0n; else if (s <= 0n) continue; else n = (SAFE - v) / s + 1n;
        if (nstar === null || n < nstar || (n === nstar && j < jstar)) { nstar = n; jstar = j; first = name; } }
      if (nstar === null) continue;
      const at = new Map(mv); for (let j = 0; j <= c; j += 1) for (const x of ints) { const n = U.S[k + j][x]; at.set(n, Q.add(mv.get(n) || Q.ZERO, Q.mul(delta[j][x], Q.q(nstar)))); }
      // OP-2: every atom of the turn keeps its truth from turn 0 to turn n*
      let atoms = 0, broken = false;
      for (let j = 0; j < c && !broken; j += 1) { const seen = new Set(), walk = (t) => { if (seen.has(t) || broken) return; seen.add(t); const T = S1.terms[t];
          if (['<', '<=', '>', '>=', '='].includes(T.op) && S1.sortOf(T.args[0]) !== 'Bool') { atoms += 1;
            const s0 = Q.cmp(Q.sub(S1.evalTerm(T.args[0], mv), S1.evalTerm(T.args[1], mv)), Q.ZERO), s1 = Q.cmp(Q.sub(S1.evalTerm(T.args[0], at), S1.evalTerm(T.args[1], at)), Q.ZERO);
            if (s0 !== s1) broken = true; }
          for (const y of T.args) walk(y); }; walk(S1.parse(body[k + j + 1])); }

      let cells = 0;
      if (broken) { const T = turnsByCells(turnOf(k), S2, Uc, c, nstar); if (!T) { rejected += 1; continue; } cells = T; }
      const isOp = (i) => { const j = chosen(i); return j >= 0 && ['event', 'set', 'advance'].includes(U.tried[i].ops[j].op.kind) ? 1n : 0n; };
      let pre = 0n, cyc = 0n, part = 0n; for (let i = 0; i < k; i += 1) pre += isOp(i); for (let j = 0; j < c; j += 1) { cyc += isOp(k + j); if (j < jstar) part += isOp(k + j); }
      if (cyc === 0n) continue;
      const L = { k, c, U, mv, d, ints, first, rejected, turns: nstar, operations: pre + nstar * cyc + part, prefixOperations: pre, operationsPerTurn: cyc, atoms, tried, chosen, ...(cells ? { cells } : {}) };
      // a loop V53 does not confirm no longer ends the search: the next turn length and the next K are tried (at most 3 such)
      if (!accept) return L;
      const C = accept(L); if (C.ok) return Object.assign(L, { confirmed: C, unconfirmed });
      unconfirmed += 1; lastWhy = C.why; if (unconfirmed >= 3) return { why: C.why, tried, rejected, unconfirmed };
    }
  }
  return { why: lastWhy || 'no repeatable loop within ' + maxPrefix + ' + ' + maxTurn + ' steps of the encoding', tried, rejected, unconfirmed };
}

// the turns 0 .. n* of a loop whose atoms do not all keep their truth. A and B are the first and the second turn solved with the
// same operations and arguments (the same unrolling Uc of c steps: A from the configuration after the prefix, B from the one after the
// first turn). Every number of the turn (the configurations, the values inside a step, the arguments) is taken at turn n as
// A + n (B - A), every boolean as in A: one assignment of the names for each turn. Each atom (a comparison of numbers) is then an affine
// function f(n) of the turn (checked at n = 0, 1, 2 and n*; a loop where it is not is rejected, as before); it changes its truth only
// at the integers next to its zero. Between two such integers no atom changes its truth, so the formulas of the steps have the same
// truth at every turn of the cell; they are evaluated at the integers next to the zeros, at 0 and n*, and at one turn inside each cell.
// When they are all true, every turn 0 .. n* is a run of the encoding with this assignment (its configurations are those of the turns,
// the steps being functions of the configuration and the operation). The number of turns evaluated, or 0 when a turn is not a run
function turnsByCells(SA, SB, Uc, c, nstar) {
  if (!SA || !SB) return 0;
  const a = SA.model(), b = SB.model(), N = Q.q(nstar), nums = [], bools = [];
  for (const [n, so] of Uc.free) (so === 'Bool' ? bools : nums).push(n);
  const at = (n) => { const m = new Map(), t = Q.q(n); for (const x of nums) { const u = a.get(x) || Q.ZERO, v = b.get(x) || Q.ZERO; m.set(x, Q.add(u, Q.mul(Q.sub(v, u), t))); }
    for (const x of bools) m.set(x, a.get(x) === true); return m; };
  const S = SB, body = Uc.tried[c].body.slice(1).map((t) => S.parse(t)), atoms = [], seen = new Set();
  const walk = (t) => { if (seen.has(t)) return; seen.add(t); const T = S.terms[t]; if (['<', '<=', '>', '>=', '='].includes(T.op) && S.sortOf(T.args[0]) !== 'Bool') atoms.push(T); for (const y of T.args) walk(y); };
  body.forEach(walk);
  const m0 = at(0n), m1 = at(1n), m2 = at(2n), mN = at(nstar), f = (T, m) => Q.sub(S.evalTerm(T.args[0], m), S.evalTerm(T.args[1], m));
  const points = new Set([0n, nstar]);
  for (const T of atoms) { const f0 = f(T, m0), s = Q.sub(f(T, m1), f0);
    if (!Q.eq(Q.sub(f(T, m2), f(T, m1)), s) || !Q.eq(f(T, mN), Q.add(f0, Q.mul(s, N)))) return 0; // not affine in the turn
    if (Q.isZero(s)) continue;
    const r = Q.div(Q.neg(f0), s), lo = Q.floor(r).n, hi = Q.isInt(r) ? lo : lo + 1n;
    for (const p of [lo, hi]) if (p >= 0n && p <= nstar) points.add(p); }
  const P = [...points].sort((x, y) => (x < y ? -1 : x > y ? 1 : 0)), turns = [];
  for (let i = 0; i < P.length; i += 1) { turns.push(P[i]); if (i + 1 < P.length && P[i + 1] - P[i] > 1n) turns.push(P[i] + 1n); }
  for (const n of turns) { const m = n === 0n ? m0 : n === 1n ? m1 : n === 2n ? m2 : n === nstar ? mN : at(n); if (!body.every((t) => S.evalTerm(t, m) === true)) return 0; }
  return turns.length;
}

// the prefix and two turns on V53: the operations of the lasso, and the integers of the model after the prefix and after each turn
function confirm(engineFactory, M, E, L) {
  const { U, mv, k, c, d, chosen } = L, s = engineFactory.createSession();
  const conv = (t, x) => (t === 'bool' ? x === true : E.enums[t] ? E.enums[t][Number(big(x))] : t === 'real' ? Number(x.n) / Number(x.d) : Number(big(x)));
  const init = Object.fromEntries(E.inputs.map((v) => [v.name, mv.get('|init#' + v.name + '|')]).filter(([, x]) => x !== undefined).map(([n, x]) => [n, conv(E.inputs.find((v) => v.name === n).type, x)]));
  const ops = [], r0 = s.start(init); if (!r0.ok) return { ok: false, why: 'start: ' + r0.code };
  const run = (i) => { const j = chosen(i); if (j < 0) return { ok: false, code: 'NO_OPERATION' }; const op = U.tried[i].ops[j].op;
    if (op.kind === 'event') { if (op.inputs) return { ok: false, code: 'INPUTS_WITH_EVENT' }; const e = M.events.find((x) => x.name === op.event), a = Object.fromEntries(e.parameters.map((q) => [q.name, conv(q.type, mv.get(op.params[q.name]))])); ops.push({ dispatch: op.event, arguments: a }); return s.dispatch(op.event, a); }
    if (op.kind === 'set') { const p = Object.fromEntries(E.inputs.map((v) => [v.name, conv(v.type, mv.get(op.inputs[v.name]))])); ops.push({ setInputs: p }); return s.setInputs(p); }
    if (op.kind === 'advance') { const n = Number(big(mv.get(op.d))); ops.push({ advance: n }); return s.advance(n); }
    return { ok: true }; };
  for (let i = 0; i < k; i += 1) { const r = run(i); if (!r.ok && !r.rejected) return { ok: false, why: 'the prefix, step ' + i + ': ' + r.code }; }
  const names = Object.keys(d).filter((x) => !Q.isZero(d[x]) && E.vars.some((v) => v.name === x)), take = () => { const sn = s.snapshot(), v = sn.variables || sn.values; return names.map((n) => BigInt(v[n])); };
  const seen = [take()], prefix = ops.length;
  for (let t = 0; t < 2; t += 1) { for (let j = 0; j < c; j += 1) { const r = run(k + j); if (!r.ok && !r.rejected) return { ok: false, why: 'turn ' + (t + 1) + ': ' + r.code }; } seen.push(take()); }
  const ok = names.every((n, i) => seen[1][i] - seen[0][i] === big(d[n]) && seen[2][i] - seen[1][i] === big(d[n]));
  return { ok, why: ok ? undefined : 'the engine does not grow as the formulas do (for example: V53 computes real numbers in floating point, the formulas exactly)', values: Object.fromEntries(names.map((n, i) => [n, seen.map((x) => String(x[i]))])), prefix: ops.slice(0, prefix), turn: ops.slice(prefix, prefix + (ops.length - prefix) / 2) };
}

// at most how many operations reach an overflow of one of the integers names: { operations, integer (the first to pass), ... } or { why }
function atMost(engineFactory, M, E, P, names, opts) {
  const L = search(P, E, names, { ...opts, accept: (x) => confirm(engineFactory, M, E, x) }); if (!L.U) return { why: L.why };
  const C = L.confirmed;
  return { operations: String(L.operations), integer: L.first, prefixOperations: String(L.prefixOperations), operationsPerTurn: String(L.operationsPerTurn), turns: String(L.turns),
    steps: Object.fromEntries(Object.entries(L.d).filter(([x, v]) => !Q.isZero(v) && E.vars.some((w) => w.name === x)).map(([x, v]) => [x, String(big(v))])),
    example: { prefix: C.prefix, turn: C.turn, engine: C.values }, atomsChecked: L.atoms, loopsRejected: L.rejected,
    ...(L.cells ? { turnsByCells: L.cells } : {}) }; // an atom changed its truth between turn 0 and n*; the turns evaluated (turnsByCells)
}
module.exports = { atMost, search, confirm };

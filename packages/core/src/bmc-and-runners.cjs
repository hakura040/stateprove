'use strict';
// Horn clause emission, bounded unrolling, SMT runners (own pure-JS + optional Z3), and counterexample search.
const SMT = require('@stateprove/smt');
const { encoder, fpValue, and, or, not, eq, Unsupported } = require('./smt-encoder.cjs');
const { replay } = require('./replay.cjs');

function loadChildProcess() {
  // Dynamically resolved only when Z3 CLI solver is explicitly requested in Node.js; returns null in browser bundles.
  try {
    const modName = 'node:' + 'child_process';
    return require(modName);
  } catch {
    return null;
  }
}

function horn(E, query = null) {
  const s = E.conf('a'), s2 = E.conf('b'), decl = (c) => E.keys.map((k) => '(' + c[k] + ' ' + E.sortKey(k) + ')').join(' ');
  const inv = (c) => '(Inv ' + E.keys.map((k) => c[k]).join(' ') + ')', st = E.start(s), O = E.ops('p'), steps = [], bads = [], free = new Map();
  for (const o of O) { const m = E.micro(s, s2, o.op); steps.push(and([o.dom, m.ok])); bads.push(and([o.dom, m.bad])); for (const [n, so] of o.free) free.set(n, so); }
  const fd = [...free].map(([n, so]) => '(' + n + ' ' + so + ')').join(' ');
  return ['(set-logic HORN)', '(set-option :timeout 0)', '(declare-fun Inv (' + E.keys.map(E.sortKey).join(' ') + ') Bool)',
    '(assert (forall (' + decl(s) + (st.free.length ? ' ' + st.free.map(([n, so]) => '(' + n + ' ' + so + ')').join(' ') : '') + ') (=> ' + st.ok + ' ' + inv(s) + ')))',
    '(assert (forall (' + decl(s) + ' ' + decl(s2) + (fd ? ' ' + fd : '') + ') (=> (and ' + inv(s) + ' ' + E.domain(s) + ' ' + or(steps) + ') ' + inv(s2) + ')))',
    query ? '(assert (forall (' + decl(s) + ') (=> (and ' + inv(s) + ' ' + query(s) + ') false)))' : '(assert (forall (' + decl(s) + (fd ? ' ' + fd : '') + ') (=> (and ' + inv(s) + ' ' + E.domain(s) + ' ' + or(bads) + ') false)))', '(check-sat)', ''].join('\n'); }

// ---- the shortest path to a failure (unrolled), as operations for the engine ----
function unroll(E, K, badState = null) {
  return unrollPrefix(E, badState)(K);
}

// A single search owns this growing view. Consume each depth before extending
// it. No solver, model, or learned assertions are retained between checks.
function unrollPrefix(E, badState = null) {
  const S = [E.conf('u0')], free = new Map(), st = E.start(S[0]);
  for (const k of E.keys) free.set(S[0][k], E.sortKey(k)); for (const [n, so] of st.free) free.set(n, so);
  const body = [st.ok], tried = [];
  return function extend(K) {
    if (K < tried.length) throw new RangeError('cannot shrink an unrolling');
    for (let i = tried.length; i < K; i += 1) {
      const ops = E.ops('u' + i); for (const o of ops) for (const [n, so] of o.free) free.set(n, so);
      // a failure at step i
      const bad = badState ? badState(S[i]) : or(ops.map((o, j) => and([o.dom, '|c#' + i + '#' + j + '|', E.micro(S[i], E.conf('z' + i + '_' + j), o.op).bad])));
      for (let j = 0; j < ops.length; j += 1) { free.set('|c#' + i + '#' + j + '|', 'Bool'); for (const k of E.keys) free.set(E.conf('z' + i + '_' + j)[k], E.sortKey(k)); }
      // exactly one operation at each step (the path read back names it)
      const one = (pre) => '(= 1 (+ 0 ' + ops.map((_, j) => '(ite |' + pre + '#' + i + '#' + j + '| 1 0)').join(' ') + '))';
      tried.push({ i, ops, bad: badState ? bad : and([bad, one('c')]), state: !!badState, body: body.slice(), S: S.slice() });
      S.push(E.conf('u' + (i + 1))); for (const k of E.keys) free.set(S[i + 1][k], E.sortKey(k));
      body.push(and([one('c'), or(ops.map((o, j) => and([o.dom, '|c#' + i + '#' + j + '|', E.micro(S[i], S[i + 1], o.op).ok])))]));
    }
    return { free, tried, S };
  };
}

function unrollSmt2(E, K, badState = null) {
  const U = unroll(E, K, badState);
  const last = U.tried[U.tried.length - 1];
  const decls = [...U.free].map(([n, so]) => `(declare-const ${n} ${so})`);
  const asserts = [...last.body, last.bad].map((f) => `(assert ${f})`);
  return [...decls, ...asserts, '(check-sat)', ''].join('\n');
}

function fail(code, message) {
  const err = new Error(message);
  err.code = code;
  return err;
}

function z3run(text, { z3 = 'z3', timeoutMs = 120000 } = {}) {
  const cp = loadChildProcess();
  if (!cp || typeof cp.spawnSync !== 'function') throw fail('Z3_NOT_FOUND', 'External Z3 CLI is not available in browser environments.');
  const r = cp.spawnSync(z3, ['-in', '-T:' + Math.max(1, Math.ceil(timeoutMs / 1000))], { input: text, encoding: 'utf8', timeout: timeoutMs + 5000, maxBuffer: 256 << 20 });
  if (r.error && r.error.code === 'ENOENT') throw fail('Z3_NOT_FOUND', 'Z3 is not installed (no ' + z3 + ' on the PATH; STATEPROVE_Z3 or SML_Z3 can name it). Nothing was proved; the other checks are as before');
  if (r.error) throw fail('Z3_FAILED', 'Z3 did not run: ' + (r.error.code || r.error.message));
  return { out: (r.stdout || '').trim(), err: (r.stderr || '').trim(), status: r.status };
}
function z3version(z3 = 'z3') {
  const cp = loadChildProcess();
  if (!cp || typeof cp.spawnSync !== 'function') return null;
  const r = cp.spawnSync(z3, ['--version'], { encoding: 'utf8' });
  return r.error ? null : (r.stdout || '').trim();
}

// the own SMT (adapters/smt) on SMT-LIB text: { out, model } as z3run gives the answer, the model written as Z3 writes it (for replay)
function ownRun(text, { timeoutMs = 120000 } = {}) {
  const { runText } = SMT;
  const o = runText(text, { deadline: Date.now() + timeoutMs }), a = o.answers[o.answers.length - 1], m = a === 'sat' ? o.solver.model() : null, model = new Map();
  if (m) for (const [n, v] of m) { if (typeof v === 'boolean') { model.set(n, String(v)); continue; } const neg = v.n < 0n, n0 = neg ? -v.n : v.n, t = v.d === 1n ? String(n0) : '(/ ' + n0 + ' ' + v.d + ')'; model.set(n, neg ? '(- ' + t + ')' : t); }
  return { out: a, model };
}

function textModel(m) { const model = new Map(); if (!m) return model;
  for (const [n, v] of m) { if (typeof v === 'boolean') { model.set(n, String(v)); continue; } if (typeof v === 'bigint') { model.set(n, String(v)); continue; }
    const neg = v.n < 0n, n0 = neg ? -v.n : v.n, t = v.d === 1n ? String(n0) : '(/ ' + n0 + ' ' + v.d + ')'; model.set(n, neg ? '(- ' + t + ')' : t); }
  return model; }
function incUnroll(E, { deadline = Infinity } = {}) {
  const { Solver } = SMT, T = new Solver({ deadline }), declared = new Set();
  const decl = (n, so) => { if (!declared.has(n)) { declared.add(n); T.declare(n, so); } };
  const declConf = (c) => { for (const k of E.keys) decl(c[k], E.sortKey(k)); return c; };
  const S = [declConf(E.conf('u0'))], st = E.start(S[0]); for (const [n, so] of st.free) decl(n, so); T.assert(T.parse(st.ok));
  const opsAt = [], sel = (i, j) => '|c#' + i + '#' + j + '|';
  const ops = (i) => { if (!opsAt[i]) { opsAt[i] = E.ops('u' + i); opsAt[i].forEach((o, j) => { for (const [n, so] of o.free) decl(n, so); decl(sel(i, j), 'Bool'); }); } return opsAt[i]; };
  const choice = (i, f) => and([or(ops(i).map((_, j) => sel(i, j))), ...ops(i).map((o, j) => '(=> ' + sel(i, j) + ' ' + and([o.dom, f(o, j)]) + ')')]);
  const U = {
    S, ops, queries: 0,
    get depth() { return S.length - 1; },
    // a failing step at the last configuration: each chosen operation fails there
    badText() { const i = U.depth; return choice(i, (o, j) => E.micro(S[i], declConf(E.conf('z' + i + '_' + j)), o.op).bad); },
    // the question with the steps so far: the model (name -> SMT-LIB text), null (unsat) or 'unknown'
    ask(text) { U.queries++; T.push(); try { T.assert(T.parse(text)); const r = T.check(); return r === 'sat' ? textModel(T.model()) : r === 'unknown' ? 'unknown' : null; } finally { T.pop(); } },
    step() { const i = U.depth; S.push(declConf(E.conf('u' + (i + 1)))); T.assert(T.parse(choice(i, (o) => E.micro(S[i], S[i + 1], o.op).ok))); },
    // the operations of the path read back (steps 0..n-1), without the automatic transitions and the ticks (V53 makes them)
    path(model, n) { const path = []; for (let q = 0; q < n; q += 1) { const os = ops(q), j = os.findIndex((_, jj) => model.get(sel(q, jj)) === 'true'); if (j < 0) continue;
      const o = os[j].op; if (o.kind === 'auto' || o.kind === 'tick') continue; path.push({ op: o, i: q }); } return path; },
  };
  return U; }
// the shortest failing path with the own SMT (K micro-steps at most); the same answer as the texts below, on one solver
function ownCounterexample(E, K, { timeoutMs = 120000 } = {}, badState = null) {
  const U = incUnroll(E, { deadline: Date.now() + timeoutMs });
  for (let i = 0; i < K; i += 1) {
    if (i) U.step();
    const m = U.ask(badState ? badState(U.S[i]) : U.badText());
    if (m === 'unknown') return null; if (!m) continue;
    return { path: U.path(m, badState ? i : i + 1), get: (n) => m.get(n), depth: i };
  }
  return null; }
// (the report on the search for counterexamples, 2.1 and 2.2): the real path IC3ia found (ic3ia.cjs concrete), as counterexample()
// gives a path; its length is not bounded by depth. The caller replays it on V53 and unrolls again only when V53 does not show it
function witnessOf(r) { const w = r && r.witness; if (!w) return null; const m = textModel(w.model); return { path: w.path, get: (n) => m.get(n), depth: w.depth, from: 'ic3ia' }; }
// the shortest failing path (K micro-steps at most), replayed in the engine
function counterexample(engineFactory, E, K, opt, badState = null) {
  if (opt && opt.solver === 'own') return ownCounterexample(E, K, opt, badState);
  const U = unroll(E, K, badState);
  for (const t of U.tried) {
    const decls = [...U.free].map(([n, so]) => '(declare-const ' + n + ' ' + so + ')');
    const text = ['(set-logic ALL)', ...decls, ...t.body.map((b) => '(assert ' + b + ')'), '(assert ' + t.bad + ')', ...t.ops.flatMap((o, j) => []),
      '(check-sat)', '(get-model)', ''].join('\n');
    let model;
    if (opt && opt.solver === 'own') { const r = ownRun(text, opt); if (r.out !== 'sat') continue; model = r.model; }
    else { const r = z3run(text, opt); if (!/^sat/.test(r.out)) continue;
      model = new Map(); for (const m of r.out.matchAll(/\(define-fun (\|[^|]*\||\S+) \(\) \w+\s+([^)]*?|\([^()]*\))\)/g)) model.set(m[1], m[2].trim()); }
    const get = (n) => model.get(n), path = [];
    for (let i = 0; i < t.i + (t.state ? 0 : 1); i += 1) { const ops = i === t.i ? t.ops : U.tried[i].ops; const j = ops.findIndex((_, jj) => get('|c#' + i + '#' + jj + '|') === 'true'); if (j < 0) continue;
      const o = ops[j].op; if (o.kind === 'auto' || o.kind === 'tick') continue; path.push({ op: o, i }); }
    return { path, get, depth: t.i }; }
  return null; }

// /b (report SOLVER-03, math OP-133 (C)): an automatic loop. V53 stops an operation whose automatic transitions come back to a
// configuration they passed (processAuto: NON_PROGRESS_LOOP, runtimeEqual of the leaf, the time, the inputs, the variables, the timers);
// the formulas say it only when the micro-steps pass limits.microsteps, so the solver must unroll about a thousand steps (BugLoop: UNKNOWN).
// Here a short unrolling looks for two configurations of one operation that are equal (micro grew by one at every step between them);
// the operations found are replayed on V53, and only a failure V53 shows is an answer (a model of the formulas that is not a run of V53
// gives nothing, never a wrong answer)
const LOOP_SKIP = new Set(['phase', 'micro', 'target', 'mon~', 'rej~', 'rk~', 'act~', 'rl~']);
// (the report on the search for counterexamples, 2.4): before IC3ia (its predicates and Houdini), a short search on one own SMT:
// at each depth i < K a failing step (a shallow bug) and, when the model has automatic transitions, an automatic loop as above. Only a
// path that fails on V53 is an answer (kind 'bad' or 'loop'); a path V53 does not fail is left to IC3ia. null: nothing found in time
function shallow(engineFactory, M, E, { deadline, K = 8 } = {}) {
  const hasAuto = M.transitions.some((t) => t.trigger === 'auto' || (t.trigger && t.trigger.kind === 'auto')), cmp = E.keys.filter((k) => !LOOP_SKIP.has(k));
  const timers = E.keys.filter((k) => k.startsWith('dl~')).map((k) => k.slice(3)), cmpT = cmp.filter((k) => k !== 'time' && !k.startsWith('dl~'));
  let U; try { U = incUnroll(E, { deadline }); } catch (e) { return null; }
  try {
    for (let i = 0; i < K; i += 1) {
      if (Date.now() > deadline) return null;
      if (i) U.step();
      const m = U.ask(U.badText()); if (m === 'unknown') return null;
      if (m) { const rp = replay(engineFactory, M, E, { path: U.path(m, i + 1), get: (n) => m.get(n), depth: i }); if (rp.failed) return { ...rp, depth: i, kind: 'bad', queries: U.queries }; }
      if (hasAuto && i >= 1) {
        const eqs = []; for (let j = 0; j < i; j += 1) eqs.push(and(['(= ' + U.S[i].micro + ' (+ ' + U.S[j].micro + ' ' + (i - j) + '))', ...cmp.map((k) => '(= ' + U.S[i][k] + ' ' + U.S[j][k] + ')')]));
        const l = U.ask(or(eqs)); if (l === 'unknown') return null;
        if (l) { const rp = replay(engineFactory, M, E, { path: U.path(l, i), get: (n) => l.get(n), depth: i }); if (rp.failed) return { ...rp, depth: i, kind: 'loop', queries: U.queries }; }
      }
      // a loop of timers. In one operation (time advanced to its target) the configuration comes back with the time and the
      // deadlines of the running timers moved on by the same delta > 0 (micro grew; a timer that starts itself again on its timeout: regions/
      // CallLimitTwo, ux44f/DoorLockTimer): with an advance long enough it runs until the micro-steps pass limits.microsteps. The path
      // is replayed on V53 with the advance that leads to the loop made longer by (limit + 2) deltas; only a failure V53 shows is an answer
      if (timers.length && i >= 1) {
        const eqs = []; for (let j = 0; j < i; j += 1) eqs.push(and(['(> ' + U.S[i].micro + ' ' + U.S[j].micro + ')', '(= ' + U.S[i].phase + ' ' + U.S[j].phase + ')', '(> ' + U.S[i].time + ' ' + U.S[j].time + ')',
          ...cmpT.map((k) => '(= ' + U.S[i][k] + ' ' + U.S[j][k] + ')'), ...timers.map((t) => '(=> ' + U.S[i]['run~' + t] + ' (= (- ' + U.S[i]['dl~' + t] + ' ' + U.S[i].time + ') (- ' + U.S[j]['dl~' + t] + ' ' + U.S[j].time + ')))')]));
        const l = U.ask(or(eqs)); if (l === 'unknown') return null;
        if (l) { const num = (n) => { const x = l.get(n); if (x == null) return null; const t = String(x).replace(/[()]/g, ' ').trim().split(/\s+/); return t[0] === '-' ? -Number(t[1]) : Number(t[0]); };
          const path = U.path(l, i); let j = -1; for (let q = 0; q < i; q += 1) if (num(U.S[i].micro) > num(U.S[q].micro) && num(U.S[i].time) > num(U.S[q].time) && num(U.S[i].phase) === num(U.S[q].phase)) { j = q; break; }
          const adv = path.filter((x) => x.op.kind === 'advance' && x.i <= j).pop(), delta = j < 0 ? null : num(U.S[i].time) - num(U.S[j].time);
          if (adv && delta > 0) { const d0 = num(adv.op.d) || 0, longer = String(d0 + (M.limits.microsteps + 2) * delta);
            const rp = replay(engineFactory, M, E, { path, get: (n) => (n === adv.op.d ? longer : l.get(n)), depth: i }); if (rp.failed) return { ...rp, depth: i, kind: 'loop', timerLoop: { delta, advance: Number(longer) }, queries: U.queries }; } }
      }
    }
  } catch (e) { if (e && e.code === 'STATE_MODEL_MISMATCH') throw e; return null; }
  return null; }
// the loop found, as the answer names it (a loop of timers with its delta and the advance replayed)
function loopOf(lp) { return lp.timerLoop ? { depth: lp.depth, timers: lp.timerLoop, meaning: 'in one operation the configuration comes back with the time and the deadlines of the running timers moved on by the same delta (a timer that starts itself again), so a long advance passes the limit of the micro-steps (found by a short unrolling, replayed on V53 with a longer advance)' }
  : { depth: lp.depth, meaning: 'the automatic transitions of one operation come back to a configuration they passed (found by a short unrolling, replayed on V53)' }; }
function autoLoop(engineFactory, M, E, { deadline, solver = 'own', z3, K = 8 } = {}) {
  // a loop of timers (above) is looked for with the own SMT also when Z3 is the solver (the answer is the replay on V53)
  if (solver !== 'own' && E.keys.some((k) => k.startsWith('dl~'))) { const r = shallow(engineFactory, M, E, { deadline, K }); if (r && r.kind === 'loop') return r; }
  if (!M.transitions.some((t) => t.trigger === 'auto' || (t.trigger && t.trigger.kind === 'auto'))) return null;
  if (solver === 'own') { const r = shallow(engineFactory, M, E, { deadline, K }); return r && r.kind === 'loop' ? r : null; }
  const U = unroll(E, K), cmp = E.keys.filter((k) => !LOOP_SKIP.has(k));
  for (let i = 1; i < K; i += 1) {
    if (Date.now() > deadline) return null;
    const t = U.tried[i], eqs = [];
    for (let j = 0; j < i; j += 1) eqs.push(and(['(= ' + U.S[i].micro + ' (+ ' + U.S[j].micro + ' ' + (i - j) + '))', ...cmp.map((k) => '(= ' + U.S[i][k] + ' ' + U.S[j][k] + ')')]));
    const decls = [...U.free].map(([n, so]) => '(declare-const ' + n + ' ' + so + ')');
    const text = ['(set-logic ALL)', ...decls, ...t.body.map((b) => '(assert ' + b + ')'), '(assert ' + or(eqs) + ')', '(check-sat)', '(get-model)', ''].join('\n');
    const ms = Math.max(1, deadline - Date.now()); let model;
    if (solver === 'own') { let r; try { r = ownRun(text, { timeoutMs: ms }); } catch (e) { return null; } if (r.out !== 'sat') continue; model = r.model; }
    else { const r = z3run(text, { timeoutMs: ms, ...(z3 ? { z3 } : {}) }); if (!/^sat/.test(r.out)) continue;
      model = new Map(); for (const m of r.out.matchAll(/\(define-fun (\|[^|]*\||\S+) \(\) \w+\s+([^)]*?|\([^()]*\))\)/g)) model.set(m[1], m[2].trim()); }
    const get = (n) => model.get(n), path = [];
    for (let q = 0; q < i; q += 1) { const ops = U.tried[q].ops, j = ops.findIndex((_, jj) => get('|c#' + q + '#' + jj + '|') === 'true'); if (j < 0) continue;
      const o = ops[j].op; if (o.kind === 'auto' || o.kind === 'tick') continue; path.push({ op: o, i: q }); }
    const rp = replay(engineFactory, M, E, { path, get, depth: i });
    if (rp.failed) return { ...rp, depth: i };
  }
  return null; }

// the model Z3 writes ((define-fun NAME () SORT VALUE) ...), read as s-expressions: NAME -> the text of VALUE (any sort, FloatingPoint too)
function z3Model(out) {
  const toks = String(out).match(/\|[^|]*\||"[^"]*"|[()]|[^\s()]+/g) || []; let i = 0;
  const read = () => { const t = toks[i++]; if (t !== '(') return t; const l = []; while (i < toks.length && toks[i] !== ')') l.push(read()); i++; return l; };
  const text = (x) => (Array.isArray(x) ? '(' + x.map(text).join(' ') + ')' : x), model = new Map();
  const walk = (x) => { if (!Array.isArray(x)) return; if (x[0] === 'define-fun' && x.length === 5 && Array.isArray(x[2]) && !x[2].length) { model.set(x[1], text(x[4])); return; } x.forEach(walk); };
  while (i < toks.length) walk(read()); return model; }
// (math C-38): the bounded search in binary64. The model with its reals as binary64 (encoder fp) is unrolled K micro-steps with Z3
// (the own SMT has no FloatingPoint); the first failing path is replayed on V53, and only a failure V53 shows is an answer (FAILS). It
// proves nothing: no failure within K steps says only that (found false). null: not run (no Z3, or a form binary64 does not take here)
function binary64Search(engineFactory, M, { K = 12, timeoutMs = 30000, z3 } = {}) {
  let E; try { E = encoder(M, { math: false, fp: true }); } catch (e) { if (e instanceof Unsupported) return { found: false, notRun: e.detail }; throw e; }
  if (!z3version(z3)) return null;
  try { return b64Run(engineFactory, M, E, K, timeoutMs, z3); } catch (e) { if (e instanceof Unsupported) return { found: false, notRun: e.detail }; throw e; }
}
function b64Run(engineFactory, M, E, K, timeoutMs, z3) {
  const U = unroll(E, K), t0 = Date.now(), decls = [...U.free].map(([n, so]) => '(declare-const ' + n + ' ' + so + ')');
  for (const t of U.tried) {
    const ms = timeoutMs - (Date.now() - t0); if (ms < 200) return { found: false, steps: t.i, why: 'the time of the search (' + timeoutMs + ' ms) ran out at step ' + t.i };
    const text = ['(set-logic ALL)', ...decls, ...t.body.map((b) => '(assert ' + b + ')'), '(assert ' + t.bad + ')', '(check-sat)', '(get-model)', ''].join('\n');
    const r = z3run(text, { timeoutMs: ms, ...(z3 ? { z3 } : {}) }); if (!/^sat/.test(r.out)) { if (/^unsat/.test(r.out)) continue; return { found: false, steps: t.i, why: 'Z3 gave no answer at step ' + t.i }; }
    const model = z3Model(r.out), get = (n) => model.get(n), path = [];
    for (let i = 0; i < t.i + 1; i += 1) { const ops = i === t.i ? t.ops : U.tried[i].ops; const j = ops.findIndex((_, jj) => get('|c#' + i + '#' + jj + '|') === 'true'); if (j < 0) continue;
      const o = ops[j].op; if (o.kind === 'auto' || o.kind === 'tick') continue; path.push({ op: o, i }); }
    const rp = replay(engineFactory, M, E, { path, get, depth: t.i });
    return rp.failed ? { found: true, depth: t.i, replay: rp.steps, code: rp.code, message: rp.message } : { found: false, steps: t.i, why: 'the path found in binary64 at step ' + t.i + ' does not fail on V53', replay: rp.steps };
  }
  return { found: false, steps: K };
}

module.exports = {
  horn, unroll, unrollPrefix, unrollSmt2, z3run, z3version, ownRun, textModel, witnessOf, incUnroll,
  ownCounterexample, counterexample, shallow, loopOf, autoLoop, z3Model, binary64Search, b64Run,
};

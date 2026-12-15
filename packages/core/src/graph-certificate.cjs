'use strict';

const _enc = require('./smt-encoder.cjs');
const _bmc = require('./bmc-and-runners.cjs');
const _rep = require('./replay.cjs');
const _orch = require('./orchestrator.cjs');
const S = { ..._enc, ..._bmc, ..._rep, ..._orch };

const IDLE = 0;
const and = (xs) => { const y = xs.filter((x) => x !== 'true'); return y.includes('false') ? 'false' : !y.length ? 'true' : y.length === 1 ? y[0] : '(and ' + y.join(' ') + ')'; };
const or = (xs) => { const y = xs.filter((x) => x !== 'false'); return y.includes('true') ? 'true' : !y.length ? 'false' : y.length === 1 ? y[0] : '(or ' + y.join(' ') + ')'; };
const not = (x) => (x === 'true' ? 'false' : x === 'false' ? 'true' : '(not ' + x + ')');
const eq = (a, b) => '(= ' + a + ' ' + b + ')';
const int = (n) => { if (!Number.isSafeInteger(n)) throw new S.Unsupported('an integer of the graph ' + n); return n < 0 ? '(- ' + -n + ')' : String(n); };
const realLit = (v) => { if (!Number.isFinite(v)) throw new S.Unsupported('a real of the graph ' + v); const t = String(Math.abs(v)); if (/e/i.test(t)) throw new S.Unsupported('a real of the graph ' + v); const r = t.includes('.') ? t : t + '.0'; return v < 0 ? '(- ' + r + ')' : r; };

// one kept value of a key as a formula on the configuration s
function valueFormula(E, M, P, s, k, w) {
  if (w === '-' || w === '*') return 'true';
  // (math OP-120, C-25, SML_C_BuildTimed_Cut_Rename.lean): the order renaming class B+r reads as x >= B; the order of the
  // values of the same group is added by invariantOf (rename_pair_preserves_order)
  const rg = (P.rename || []).find((g) => g.vars.includes(k)), rm = typeof w === 'string' && /^(-?\d+)\+(\d+)$/.exec(w);
  if (rg && rm) { if (Number(rm[1]) !== rg.B) throw new S.Unsupported('a class of the graph ' + JSON.stringify(w)); return '(>= ' + s[k] + ' ' + int(rg.B) + ')'; }
  if (rg && typeof w === 'number') return eq(s[k], int(w));
  const cut = P.cut ? P.cut.counters.find((c) => (c.kind === 'diff' ? c.y : c.name) === k) : null;
  if (typeof w === 'string' && w.startsWith('>=')) return '(>= ' + s[k] + ' ' + int(Number(w.slice(2))) + ')';
  if (cut) {
    const t = cut.kind === 'diff' ? ((cut.sign || 1) === 1 ? '(- ' + s[cut.y] + ' ' + s[cut.x] + ')' : '(- ' + s[cut.x] + ' ' + s[cut.y] + ')') : s[k];
    if (w === 'ω#B') return eq(t, int(cut.B));
    if (w === 'ω#B+1') return '(>= ' + t + ' ' + int(cut.B + 1) + ')';
    if (typeof w === 'string' && w.startsWith('μ#')) { const lo = Number(w.slice(2)), g = (cut.gaps || []).find(([a]) => a === lo); if (!g) throw new S.Unsupported('a gap of the graph ' + w);
      return and(['(< ' + int(g[0]) + ' ' + t + ')', '(< ' + t + ' ' + int(g[1]) + ')']); }
    if (typeof w === 'number') return eq(t, int(w));
    throw new S.Unsupported('a class of the graph ' + JSON.stringify(w));
  }
  const v = M.values.find((x) => x.name === k); if (!v) throw new S.Unsupported('a value of the graph not in the model: ' + k);
  if (v.type === 'bool') return w ? s[k] : not(s[k]);
  if (v.type === 'int' || v.type === 'duration') return eq(s[k], int(w));
  if (v.type === 'real') return eq(s[k], realLit(w));
  const ix = (E.enums[v.type] || []).indexOf(typeof w === 'string' ? w : w && w.member); if (ix < 0) throw new S.Unsupported('an enum value of the graph ' + JSON.stringify(w));
  return eq(s[k], String(ix));
}

// the formula of the graph: the committed configurations whose key is a node
function invariantOf(E, M, P, G, mode = 'diff') {
  const timers = E.timers, consts = [...new Set((P.durations || []).filter((d) => Number.isSafeInteger(d) && d > 0))].sort((a, b) => a - b);
  return (s) => and([eq(s.phase, String(IDLE)), eq(s.micro, '0'), eq(s.target, s.time), or(G.nodes.map((n) => {
    const [state, kv, iv, tm] = JSON.parse(n.key), cs = [];
    if (!E.leafIx.has(state)) throw new S.Unsupported('a state of the graph not a leaf: ' + state);
    cs.push(eq(s.leaf, String(E.leafIx.get(state))));
    P.keep.forEach((k, i) => cs.push(valueFormula(E, M, P, s, k, kv[i])));
    P.inputs.forEach((k, i) => cs.push(valueFormula(E, M, P, s, k, iv[i])));
    for (const g of P.rename || []) {
      const rk = g.vars.map((v) => [v, kv[P.keep.indexOf(v)]]).filter(([, w]) => typeof w === 'string' && /^-?\d+\+\d+$/.test(w)).map(([v, w]) => [v, Number(w.split('+')[1])]);
      for (let a = 0; a < rk.length; a++) for (let b = a + 1; b < rk.length; b++) {
        const [x, ri] = rk[a], [y, rj] = rk[b];
        cs.push(ri < rj ? '(< ' + s[x] + ' ' + s[y] + ')' : ri > rj ? '(> ' + s[x] + ' ' + s[y] + ')' : eq(s[x], s[y]));
      }
    }
    const run = new Map((tm || []).map((x) => (Array.isArray(x) ? [x[0], x[1]] : [x, null])));
    for (const t of run.keys()) if (!timers.includes(t)) throw new S.Unsupported('a timer of the graph not in the model: ' + t);
    // the keys of T1R without the waits hold the region in units of g ([name, quotient, rank of the remainder]): the remaining
    // time in [q·g, (q + 1)·g), a multiple of g exactly at rank 0, the remainders of two timers ordered as their ranks
    if ((tm || []).some((x) => Array.isArray(x) && x.length === 3)) {
      const g = P.timerG; if (!Number.isSafeInteger(g) || g <= 0) throw new S.Unsupported('the regions of the timers without their unit');
      const reg = new Map(tm.map((x) => [x[0], x])), left = (t) => '(- ' + s['dl~' + t] + ' ' + s.time + ')', frac = (t) => '(- ' + left(t) + ' ' + int(reg.get(t)[1] * g) + ')';
      const on = timers.filter((t) => reg.has(t)), key = (t) => [reg.get(t)[1], reg.get(t)[2]], cmpK = (x, y) => (x[0] - y[0]) || (x[1] - y[1]);
      for (const t of timers) { if (!reg.has(t)) { cs.push(not(s['run~' + t])); continue; } const [, q, rk] = reg.get(t);
        // 'diff' preserves due-now timers exactly, otherwise keeps a positive remaining time up to the region ceiling and the deadlines in
        // the order of the regions; 'region': the region itself
        if (mode === 'region') cs.push(s['run~' + t], '(<= ' + int(q * g) + ' ' + left(t) + ')', '(< ' + left(t) + ' ' + int((q + 1) * g) + ')', rk === 0 ? eq(frac(t), '0') : '(> ' + frac(t) + ' 0)');
        else if (q === 0 && rk === 0) cs.push(s['run~' + t], eq(left(t), '0'));
        else cs.push(s['run~' + t], '(< 0 ' + left(t) + ')', rk === 0 ? '(<= ' + left(t) + ' ' + int(q * g) + ')' : '(< ' + left(t) + ' ' + int((q + 1) * g) + ')'); }
      for (let i = 0; i < on.length; i++) for (let j = i + 1; j < on.length; j++) {
        if (mode === 'region') { const a = reg.get(on[i])[2], b = reg.get(on[j])[2]; cs.push(a < b ? '(< ' + frac(on[i]) + ' ' + frac(on[j]) + ')' : a === b ? eq(frac(on[i]), frac(on[j])) : '(> ' + frac(on[i]) + ' ' + frac(on[j]) + ')'); }
        else { const c = cmpK(key(on[i]), key(on[j])), x = s['dl~' + on[i]], y = s['dl~' + on[j]]; cs.push(c < 0 ? '(< ' + x + ' ' + y + ')' : c === 0 ? eq(x, y) : '(> ' + x + ' ' + y + ')'); } }
      return and(cs);
    }
    // a wait may stop between two deadlines. timers 'diff': the remaining time r of the key read as 0 < remaining <= r, the
    // differences of the running deadlines exact; timers 'region' (math OP-42, the regions of Alur–Dill in integers): only the order of
    // the deadlines and how each remaining time compares with every length of a timer of the model (the constants) are kept
    const on = timers.filter((t) => run.has(t)), rem = on.filter((t) => run.get(t) !== null), left = (t) => '(- ' + s['dl~' + t] + ' ' + s.time + ')';
    for (const t of timers) { if (!run.has(t)) { cs.push(not(s['run~' + t])); continue; } cs.push(s['run~' + t]); const r = run.get(t);
      if (r === 0) cs.push(eq(left(t), '0'));
      else if (r !== null) cs.push('(< ' + s.time + ' ' + s['dl~' + t] + ')', mode === 'region' ? 'true' : '(<= ' + s['dl~' + t] + ' (+ ' + s.time + ' ' + int(r) + '))'); }
    if (mode === 'region') {
      const sign = (a, b) => (a < b ? '<' : a === b ? '=' : '>'), rel = (x, y, o) => (o === '<' ? '(< ' + x + ' ' + y + ')' : o === '=' ? eq(x, y) : '(> ' + x + ' ' + y + ')');
      for (const t of rem) for (const c of consts) cs.push(rel(left(t), int(c), sign(run.get(t), c)));
      for (let i = 0; i < rem.length; i++) for (let j = i + 1; j < rem.length; j++) { const d = run.get(rem[i]) - run.get(rem[j]), dd = '(- ' + s['dl~' + rem[i]] + ' ' + s['dl~' + rem[j]] + ')';
        cs.push(rel(dd, '0', sign(d, 0))); for (const c of consts) { cs.push(rel(dd, int(c), sign(d, c))); cs.push(rel(dd, int(-c), sign(d, -c))); } } // the differences against the lengths too
    } else for (let i = 1; i < rem.length; i++) cs.push(eq('(- ' + s['dl~' + rem[i]] + ' ' + s['dl~' + rem[0]] + ')', int(run.get(rem[i]) - run.get(rem[0]))));
    return and(cs); }))]);
}

// the SMT script of one check: from the start (mode 'init') or from Inv (mode 'step'), J micro-steps unrolled; for each depth j, in
// order: bad_j (a failing micro-step at s_j), commit_j (s_j committed outside Inv), more_j (s_j not yet committed)
function script(E, inv, mode, J) {
  const decl = new Map(), S0 = E.conf('g0'), lines = ['(set-option :produce-models false)'];
  const add = (c) => { for (const k of E.keys) decl.set(c[k], E.sortKey(k)); };
  add(S0); const body = [], checks = [], St = [S0];
  if (mode === 'init') { const st = E.start(S0); for (const [n, so] of st.free) decl.set(n, so); body.push(st.ok); checks.push(['bad', 0, st.err]); }
  else body.push(and([E.domain(S0), inv(S0)]));
  const step = (j, s, s2) => { const O = E.ops('q' + j), ok = [], bad = [], z = E.conf('z' + j); add(z);
    for (const o of O) { for (const [n, so] of o.free) decl.set(n, so); const m = E.micro(s, s2, o.op), mb = E.micro(s, z, o.op); ok.push(and([o.dom, m.ok])); bad.push(and([o.dom, mb.bad])); }
    return { ok: or(ok), bad: or(bad) }; };
  const out = [];
  for (let j = 0; j <= J; j++) {
    const s = St[j], live = j === 0 ? 'true' : not(eq(s.phase, String(IDLE)));
    if (j > 0) { out.push(['commit', j, and([eq(s.phase, String(IDLE)), not(inv(s))])]); out.push(['more', j, live]); }
    if (j === J) break;
    const s2 = E.conf('g' + (j + 1)); add(s2); St.push(s2); const t = step(j, s, s2);
    out.push(['bad', j, and([live, t.bad])]);
    out.push(['path', j, and([live, t.ok])]);
  }
  for (const [n, so] of decl) lines.push('(declare-const ' + n + ' ' + so + ')');
  lines.push('(assert ' + and(body) + ')');
  const asked = [];
  for (const [kind, j, f] of [...checks, ...out]) {
    if (kind === 'path') { lines.push('(assert ' + f + ')'); continue; }
    lines.push('(push 1)', '(assert ' + f + ')', '(check-sat)', '(pop 1)'); asked.push([kind, j]);
  }
  return { text: lines.join('\n') + '\n', asked };
}

function run(text, solver, timeoutMs) {
  if (solver === 'own') { const { runText } = require('@stateprove/smt'); const o = runText(text, { deadline: Date.now() + timeoutMs }); return o.answers; }
  const r = S.z3run(text, { timeoutMs }); return r.out.split(/\s+/).filter((x) => /^(sat|unsat|unknown)$/.test(x));
}

// the certificate of a COMPLETE result kept with keepGraph: { status: 'CERTIFIED' | 'NOT_INDUCTIVE' | 'UNDECIDED' | 'NOT_SUPPORTED', ... }


function extractCounterexample(engineFactory, G, { solver, t0 }) {
  const errEdges = (G && Array.isArray(G.edges) ? G.edges : []).filter((e) => e && e.error && Number.isInteger(e.from) && G.nodes && G.nodes[e.from]);
  if (!errEdges.length) return null;
  errEdges.sort((a, b) => ((G.nodes[a.from].path || []).length) - ((G.nodes[b.from].path || []).length));
  const e = errEdges[0], node = G.nodes[e.from];
  const s = engineFactory.createSession();
  const initInputs = node.root || {};
  const st0 = s.start(initInputs);
  const steps = [{ op: 'start', inputs: initInputs, code: st0.code }];
  if (st0.ok === false && !st0.rejected) {
    return { status: 'COUNTEREXAMPLE', code: st0.code, message: st0.diagnostic && st0.diagnostic.message, operations: steps, nodes: G.nodes.length, ms: Date.now() - t0, solver };
  }
  const runOne = (op) => {
    if (!op) return null;
    if (op.kind === 'dispatch') {
      if (op.inputs) s.setInputs(op.inputs);
      const r = s.dispatch(op.event, op.arguments || {});
      steps.push({ op: 'dispatch', event: op.event, args: op.arguments || {}, ...(op.inputs ? { inputs: op.inputs } : {}), code: r.code, ok: !!r.ok });
      return r;
    }
    if (op.kind === 'setInputs') {
      const r = s.setInputs(op.inputs || {});
      steps.push({ op: 'setInputs', inputs: op.inputs || {}, code: r.code, ok: !!r.ok });
      return r;
    }
    if (op.kind === 'advance') {
      const r = s.advance(op.duration);
      steps.push({ op: 'advance', duration: op.duration, code: r.code, ok: !!r.ok });
      return r;
    }
    return null;
  };
  for (const op of [...(node.path || []), e.op]) {
    const r = runOne(op);
    if (r && r.ok === false && !r.rejected) {
      return { status: 'COUNTEREXAMPLE', code: r.code, message: r.diagnostic && r.diagnostic.message, operations: steps, nodes: G.nodes.length, ms: Date.now() - t0, solver };
    }
  }
  return null;
}

function certify(M, engineFactory, r, { solver = 'own', timeoutMs = 120000, maxMicro = 24 } = {}) {
  const t0 = Date.now();
  try {

    if (!r || !r.graph || !r.profile) throw new S.Unsupported(!r ? 'no result of the search' : r.graph && !r.profile ? 'the result keeps no profile of the search' : 'the F11.7 search ended with ' + (r.status || 'no status') + ' and kept no graph' + ((r.reasons || []).length ? ': ' + [...new Set(r.reasons)].slice(0, 5).join('; ') : '') + (r.stats && r.stats.configs != null ? ' (' + r.stats.configs + ' configurations)' : '') + (r.status === 'UNKNOWN' ? ' (a construct the search does not take; the ordinary prove answers)' : ''));
    if (r.status !== 'COMPLETE') throw new S.Unsupported('the search did not complete (' + r.status + ')');
    const P = r.profile, G = r.graph;
    const cx = extractCounterexample(engineFactory, G, { solver, t0 });
    if (cx) return cx;
    if (P.env && Object.keys(P.env).length) throw new S.Unsupported('an environment contract (the arguments are not of their whole type)');
    const E = S.encoder(M, { math: true });
    // the timers read two ways (any formula that passes is an invariant): first the differences of the deadlines, then the regions
    let last = null;
    for (const tmode of E.timers.length ? ['diff', 'region'] : ['diff']) {
      const out = once(E, invariantOf(E, M, P, G, tmode), { solver, timeoutMs, maxMicro, t0 });

      if (out.status === 'CERTIFIED' && E.hasReal) return Object.assign(out, { status: 'CERTIFIED_EXACT_REALS', reals: 'the graph is an invariant with the reals taken exactly; V53 computes them in binary64: not a proof in V53', nodes: G.nodes.length, ...(E.timers.length ? { timers: tmode } : {}) });
      if (out.status === 'CERTIFIED') return Object.assign(out, { nodes: G.nodes.length, ...(E.timers.length ? { timers: tmode } : {}) });
      last = out; if (out.status !== 'NOT_INDUCTIVE') break;
    }
    return last;
  } catch (e) {
    if (e instanceof S.Unsupported || e.code === 'PROVE_NOT_SUPPORTED') return { status: 'NOT_SUPPORTED', reason: e.detail || e.message, ms: Date.now() - t0 };
    if (e.code === 'Z3_NOT_FOUND') return { status: 'NOT_SUPPORTED', reason: e.detail, ms: Date.now() - t0 };
    throw e;
  }
}

function once(E, inv, { solver, timeoutMs, maxMicro, t0 }) {
  {
    const res = {};
    for (const mode of ['init', 'step']) {
      let J = Math.min(4, maxMicro), done = null;
      for (;;) {
        const { text, asked } = script(E, inv, mode, J), ans = run(text, solver, Math.max(1000, timeoutMs - (Date.now() - t0)));
        if (ans.length !== asked.length) return { status: 'UNDECIDED', reason: 'the solver answered ' + ans.length + ' of ' + asked.length + ' checks (' + mode + ')', ms: Date.now() - t0, solver };
        const at = (kind) => asked.map((a, i) => [a, ans[i]]).filter(([a]) => a[0] === kind);
        const end = at('more').find(([, x]) => x === 'unsat'), endJ = end ? end[0][1] : Infinity;
        const sat = (kind) => at(kind).find(([a, x]) => a[1] <= endJ && x !== 'unsat');
        const b = sat('bad'), c = sat('commit');
        if (b) return { status: b[1] === 'sat' ? 'NOT_INDUCTIVE' : 'UNDECIDED', reason: (mode === 'init' ? 'the start' : 'an operation from the graph') + ' may fail at micro-step ' + b[0][1] + ' (' + b[1] + ')', mode, ms: Date.now() - t0, solver };
        if (c) return { status: c[1] === 'sat' ? 'NOT_INDUCTIVE' : 'UNDECIDED', reason: (mode === 'init' ? 'the start' : 'an operation from the graph') + ' may commit outside the graph after ' + c[0][1] + ' micro-steps (' + c[1] + ')', mode, ms: Date.now() - t0, solver };
        if (end) { done = endJ; break; }
        if (J >= maxMicro) return { status: 'UNDECIDED', reason: 'an operation ' + (mode === 'init' ? 'of the start ' : '') + 'may take more than ' + J + ' micro-steps', mode, ms: Date.now() - t0, solver };
        J = Math.min(maxMicro, J * 2);
      }
      res[mode] = done;
    }
    return { status: 'CERTIFIED', microSteps: res, integers: 'mathematics', solver, ms: Date.now() - t0 };
  }
}

module.exports = { certify, invariantOf, script };

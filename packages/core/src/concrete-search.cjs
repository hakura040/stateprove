'use strict';
// Breadth-first concrete search over a StepEngineFactory (decoupled from V53 / .dpp).
// Discovers concrete counterexamples on the real engine and replays them on a fresh session.
const MAX_STATES = 200000, MAX_ARGS = 64, MAX_INPUT_OPS = 64;

function numbersOf(M) {
  const consts = new Map(M.values.filter((v) => v.storage === 'const').map((v) => [v.name, v.initial && v.initial.value]));
  const nums = new Set([0]);
  const walk = (n) => {
    if (!n || typeof n !== 'object') return;
    if (Array.isArray(n)) { n.forEach(walk); return; }
    if (/Literal$/.test(n.kind || '') && typeof n.value !== 'boolean') {
      const v = Number(n.value);
      if (Number.isSafeInteger(v)) nums.add(v);
    }
    if (n.kind === 'NameExpression' && Array.isArray(n.parts) && n.parts.length === 1 && Number.isSafeInteger(consts.get(n.parts[0]))) {
      nums.add(consts.get(n.parts[0]));
    }
    for (const v of Object.values(n)) walk(v);
  };
  walk(M.transitions.map((t) => t.guard));
  walk(M.states.map((s) => s.invariant));
  return [...new Set([...nums].flatMap((k) => [k - 1, k, k + 1]))].filter(Number.isSafeInteger).sort((a, b) => a - b);
}

function operationsOf(M) {
  const ints = numbersOf(M);
  const enumOf = (t) => {
    if (!M.enums) return null;
    if (Array.isArray(M.enums)) {
      const e = M.enums.find((x) => x.name === t);
      return e ? e.members : null;
    }
    return M.enums[t] ? (M.enums[t].members || M.enums[t]) : null;
  };
  const valsOf = (t) => (t === 'bool' ? [false, true] : enumOf(t) ? enumOf(t) : t === 'int' ? ints : t === 'duration' ? ints.filter((x) => x >= 0) : t === 'real' ? [-1, 0, 0.5, 1] : [0]);
  let cut = false;
  const combos = (ps) => {
    let out = [{}];
    for (const p of ps) {
      const n = [];
      for (const o of out) for (const v of valsOf(p.type)) n.push({ ...o, [p.name]: v });
      if (n.length > MAX_ARGS) cut = true;
      out = n.slice(0, MAX_ARGS);
    }
    return out;
  };
  const events = M.events.flatMap((e) => combos(e.parameters || []).map((a) => ({ kind: 'dispatch', event: e.name, arguments: a })));
  const ins = M.values.filter((v) => v.storage === 'input');
  const share = Math.max(2, Math.floor(MAX_INPUT_OPS / Math.max(1, ins.length)));
  const spread = (vs) => {
    if (vs.length <= share) return vs;
    cut = true;
    return [...new Set(Array.from({ length: share }, (_, i) => vs[Math.round(i * (vs.length - 1) / (share - 1))]))];
  };
  const inputs = ins.flatMap((v) => spread(valsOf(v.type)).map((x) => ({ kind: 'setInputs', inputs: { [v.name]: x } })));
  return { events, inputs, cut };
}

function snapKey(snap, varNames, inNames, timerNames) {
  const tm = timerNames.map((n) => {
    const t = snap.timers && snap.timers[n];
    return t && t.running ? t.remaining : -1;
  });
  return JSON.stringify([
    snap.leafState,
    varNames.map((n) => snap.variables[n]),
    inNames.map((n) => snap.inputs[n]),
    tm,
  ]);
}

function applyOp(eng, op) {
  if (op.kind === 'dispatch') return eng.dispatch(op.event, op.arguments);
  if (op.kind === 'setInputs') return eng.setInputs(op.inputs);
  return eng.advance(op.duration);
}

// { found, path (operations after the start), code, states, depth, ms, complete | cut }
// Witness search only. Keep a self-updated integer constrained by an
// invariant, and the inputs that can change the current transition choice.
function dependencyKey(M) {
  function reads(expr, names = new Set()) {
    if (!expr || typeof expr !== 'object') return names;
    if (expr.kind === 'NameExpression') names.add(expr.parts[0]);
    for (const child of Object.values(expr)) reads(child, names);
    return names;
  }
  const constrained = new Set(), counters = new Map(), local = new Map();
  for (const s of M.states) reads(s.invariant, constrained);
  const ints = new Set(M.values.filter(v => v.storage === 'var' && v.type === 'int').map(v => v.name));
  const inputs = new Set(M.values.filter(v => v.storage === 'input').map(v => v.name));
  for (const t of M.transitions) {
    for (const a of t.action?.statements || []) {
      if (ints.has(a.target) && constrained.has(a.target) && reads(a.expression).has(a.target))
        counters.set(a.target, (counters.get(a.target) || 0) + 1);
    }
  }
  const vars = [...counters].sort((a,b) => b[1]-a[1]).slice(0,1).map(([name]) => name);
  return snap => {
    const leaf = snap.leafState;
    if (!local.has(leaf)) {
      const names = new Set();
      for (const t of M.transitions)
        if (t.sourceKind !== 'state' || leaf === t.source || leaf.startsWith(t.source + '.'))
          reads(t.guard, names);
      local.set(leaf, [...names].filter(n => inputs.has(n)).slice(0,2));
    }
    return snapKey(snap, vars, local.get(leaf), []);
  };
}

function search(engineFactory, M, { deadline = Infinity, maxStates = MAX_STATES, byLeaf = false } = {}) {
  const t0 = Date.now(), L = (M.limits && M.limits.microsteps) || 64;
  const { events, inputs, cut } = operationsOf(M);
  const varNames = M.values.filter((v) => v.storage === 'var').map((v) => v.name);
  const inNames = M.values.filter((v) => v.storage === 'input').map((v) => v.name);
  const timerNames = (M.timers || []).map((t) => t.name);

  let E = engineFactory.createSession({ fast: true });
  const st = E.start({});
  // a start that fails (an invariant false in the initial state, say) is a failure found with no operation (before: found false)
  if (!st.ok) return st.rejected ? { found: false, states: 0, depth: 0, ms: Date.now() - t0, complete: !byLeaf, start: st.code } : { found: true, path: [], code: st.code, states: 1, depth: 0, ms: Date.now() - t0, start: st.code };

  const hasRestore = typeof E.restore === 'function';
  const gotoNode = (node) => {
    if (hasRestore) {
      E.restore(node.snap);
    } else {
      E = engineFactory.createSession({ fast: true });
      E.start({});
      for (const op of node.path) applyOp(E, op);
    }
  };

  const memo = new Map();
  const handled = (leaf) => {
    if (!memo.has(leaf)) {
      memo.set(leaf, new Set(M.transitions.filter((t) => t.triggerKind === 'event' && (t.sourceKind !== 'state' || leaf === t.source || leaf.startsWith(t.source + '.'))).map((t) => t.trigger)));
    }
    return memo.get(leaf);
  };

  const snap0 = E.snapshot();
  // A projected visit key is only a witness heuristic. Its exhaustion
  // never establishes completeness, even when every leaf was visited.
  const key = byLeaf === 'dependencies' ? dependencyKey(M) : snap => byLeaf ? snap.leafState : snapKey(snap, varNames, inNames, timerNames);
  const seen = new Set([key(snap0)]);
  let level = [{ snap: snap0, path: [] }], depth = 0;

  while (level.length) {
    const next = [];
    for (const node of level) {
      const snap = node.snap;
      const rem = timerNames.map((n) => snap.timers && snap.timers[n]).filter((t) => t && t.running).map((t) => t.remaining);
      const h = handled(snap.leafState);
      const adv = rem.length ? [...new Set([Math.min(...rem), (L + 2) * Math.max(...rem)])].filter(Number.isSafeInteger).map((d) => ({ kind: 'advance', duration: d })) : [];
      for (const op of [...events.filter((o) => h.has(o.event)), ...inputs, ...adv]) {
        if (Date.now() > deadline || seen.size > maxStates) {
          return { found: false, states: seen.size, depth, ms: Date.now() - t0, cut: true, ...(cut ? { valuesCut: true } : {}) };
        }
        if (op.kind === 'setInputs') {
          const [n, x] = Object.entries(op.inputs)[0];
          if (snap.inputs[n] === x) continue;
        }
        gotoNode(node);
        let r;
        try { r = applyOp(E, op); } catch { continue; }
        if (!r.ok && !r.rejected) {
          return { found: true, path: [...node.path, op], code: r.code, states: seen.size, depth: depth + 1, ms: Date.now() - t0 };
        }
        if (!r.ok) continue;
        const ns = E.snapshot();
        const k = key(ns);
        if (seen.has(k)) continue;
        seen.add(k);
        next.push({ snap: ns, path: [...node.path, op] });
      }
    }
    level = next;
    depth += 1;
  }
  return { found: false, states: seen.size, depth, ms: Date.now() - t0, complete: !byLeaf, ...(cut ? { valuesCut: true } : {}) };
}

function replayPath(engineFactory, path) {
  const s = engineFactory.createSession();
  const st0 = s.start({});
  const steps = [{ op: 'start', inputs: {}, code: st0.code }];
  if (!st0.ok && !st0.rejected) return { steps, failed: true, code: st0.code, message: st0.message || (st0.diagnostic && st0.diagnostic.message) };
  for (const op of path) {
    const r = applyOp(s, op);
    const d = op.kind === 'dispatch' ? { op: 'dispatch', event: op.event, args: op.arguments } : op.kind === 'setInputs' ? { op: 'setInputs', inputs: op.inputs } : { op: 'advance', d: op.duration };
    steps.push({ ...d, code: r.code, ok: r.ok });
    if (!r.ok && !r.rejected) return { steps, failed: true, code: r.code, message: r.message || (r.diagnostic && r.diagnostic.message) };
  }
  return { steps, failed: false };
}

const budget = (timeoutMs) => Math.max(1000, Math.min(3000, Math.ceil(timeoutMs / 40)));

const on = () => {
  const cur = require('./ic3ia.cjs').searchNow();
  return !!(cur && cur.cti && cur.cti.concrete);
};

function run(engineFactory, M, { timeoutMs, t0 = Date.now() }) {
  const r = search(engineFactory, M, { deadline: t0 + budget(timeoutMs) });
  const info = { states: r.states, depth: r.depth, ms: r.ms, ...(r.complete ? { complete: true } : {}), ...(r.cut ? { cut: true } : {}), ...(r.valuesCut ? { valuesCut: true } : {}) };
  if (!r.found) return { found: false, info };
  const rp = replayPath(engineFactory, r.path);
  return rp.failed ? { found: true, replay: rp, info: { ...info, operations: r.path.length } } : { found: false, info: { ...info, notReplayed: r.code } };
}

module.exports = { search, replayPath, run, on, budget, operationsOf, numbersOf };

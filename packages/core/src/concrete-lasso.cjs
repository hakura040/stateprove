'use strict';
// Guard-guided concrete lasso search for 53-bit integer overflow witnesses,
// decoupled from V53 via StepEngineFactory.
const CS = require('./concrete-search.cjs');
const SAFE = 9007199254740991n, MAX_STATES = 20000, MAX_TURN = 40;

const name1 = (e) => (e && e.kind === 'NameExpression' && Array.isArray(e.parts) && e.parts.length === 1 ? e.parts[0] : null);
function mentions(n, set) {
  if (!n || typeof n !== 'object') return false;
  if (Array.isArray(n)) return n.some((x) => mentions(x, set));
  const x = name1(n);
  if (x && set.has(x)) return true;
  for (const [k, v] of Object.entries(n)) if (k !== 'span' && mentions(v, set)) return true;
  return false;
}

function monotoneUp(g, G) {
  if (!g || !mentions(g, G)) return true;
  if (g.kind === 'BinaryExpression' && g.operator === 'AND') return monotoneUp(g.left, G) && monotoneUp(g.right, G);
  if (g.kind === 'BinaryExpression') {
    const l = name1(g.left), r = name1(g.right);
    if ((g.operator === '>=' || g.operator === '>') && l && G.has(l) && !mentions(g.right, G)) return true;
    if ((g.operator === '<=' || g.operator === '<') && r && G.has(r) && !mentions(g.left, G)) return true;
  }
  return false;
}

function bodyOk(body, G) {
  if (!body) return true;
  const list = body.kind === 'Block' ? body.statements || [] : [body];
  for (const st of list) {
    if (st.kind === 'AssignmentStatement') {
      if (!G.has(st.target)) { if (mentions(st.expression, G)) return false; continue; }
      const e = st.expression;
      if (!mentions(e, G)) continue;
      if (e.kind === 'BinaryExpression' && (e.operator === '+' || e.operator === '-') && name1(e.left) === st.target && !mentions(e.right, G)) continue;
      if (e.kind === 'BinaryExpression' && e.operator === '+' && name1(e.right) === st.target && !mentions(e.left, G)) continue;
      return false;
    }
    if (mentions(st, G)) return false;
  }
  return true;
}

const within = (leaf, st) => leaf === st || leaf.startsWith(st + '.');
const covers = (t, leaf) => t.sourceKind === 'global' || t.sourceKind === 'any' || (t.sourceKind === 'descendants' ? leaf !== String(t.source).replace(/\.\*$/, '') && within(leaf, String(t.source).replace(/\.\*$/, '')) : within(leaf, t.source));

function staticCheck(M, G, fired, statesSeen) {
  const states = new Map(M.states.map((s) => [s.name, s]));
  const leaves = [...statesSeen].filter((s) => states.has(s) && states.get(s).leaf);
  const ancestors = (s) => { const out = []; for (let x = states.get(s); x; x = x.parent ? states.get(x.parent) : null) out.push(x); return out; };
  for (const s of M.states) { if (!bodyOk(s.entry, G) || !bodyOk(s.exit, G)) return 'the entry or exit of ' + s.name + ' reads a growing integer'; }
  for (const t of M.transitions) if (!bodyOk(t.action, G)) return 'the action of ' + t.id + ' reads a growing integer';
  for (const s of statesSeen) for (const a of ancestors(s)) if (!monotoneUp(a.invariant, G)) return 'the invariant of ' + a.name + ' can break as the integers grow';
  for (const t of M.transitions) {
    if (!leaves.some((l) => covers(t, l))) continue;
    if (fired.has(t.id)) { if (!monotoneUp(t.guard, G)) return 'the guard of ' + t.id + ' can break as the integers grow'; }
    else if (mentions(t.guard, G)) return 'the guard of ' + t.id + ' (not fired in the turn) reads a growing integer';
  }
  return null;
}

function guidance(g, look, isIn, isPar, typeOf) {
  const inputs = {}, args = {};
  const set = (n, v) => { if (isIn(n)) inputs[n] = v; else if (isPar(n)) args[n] = v; };
  const valueOf = (e) => {
    if (!e) return undefined;
    if (e.kind === 'Literal') return e.literalType === 'bool' ? String(e.value) === 'true' : /^(int|real|duration)$/.test(e.literalType) ? Number(e.value) : undefined;
    if (e.kind === 'UnaryExpression' && e.operator === '-') { const v = valueOf(e.operand || e.argument || e.expression); return typeof v === 'number' ? -v : undefined; }
    const n = name1(e); return n ? look(n) : undefined;
  };
  const walk = (n, neg) => {
    if (!n || typeof n !== 'object') return;
    if (n.kind === 'UnaryExpression' && /^(NOT|not|!)$/.test(n.operator)) return walk(n.operand || n.argument || n.expression, !neg);
    if (n.kind === 'BinaryExpression' && n.operator === 'AND' && !neg) { walk(n.left, false); walk(n.right, false); return; }
    if (n.kind === 'BinaryExpression' && n.operator === 'OR' && !neg) return walk(n.left, false);
    const x = name1(n); if (x) { if (typeOf(x) === 'bool') set(x, !neg); return; }
    if (n.kind !== 'BinaryExpression' || !['==', '!=', '<', '<=', '>', '>='].includes(n.operator)) return;
    const NEG = { '==': '!=', '!=': '==', '<': '>=', '<=': '>', '>': '<=', '>=': '<' };
    const FLIP = { '==': '==', '!=': '!=', '<': '>', '<=': '>=', '>': '<', '>=': '<=' };
    let op = neg ? NEG[n.operator] : n.operator, a = name1(n.left), other = n.right;
    if (!(a && (isIn(a) || isPar(a)))) { a = name1(n.right); other = n.left; op = FLIP[op]; if (!(a && (isIn(a) || isPar(a)))) return; }
    const v = valueOf(other); if (v === undefined) return; const ty = typeOf(a);
    if (ty === 'bool') { set(a, op === '==' ? !!v : !v); return; }
    if (typeof v !== 'number') { if (op === '==') set(a, v); return; }
    const w = ty === 'int' || ty === 'duration' ? Math.trunc(v) : v;
    set(a, op === '>' || op === '!=' ? w + 1 : op === '<' ? w - 1 : w);
  };
  walk(g, false);
  return { inputs, args };
}

function search(engineFactory, M, names, { deadline = Infinity, maxStates = MAX_STATES, accept = () => true } = {}) {
  const t0 = Date.now(), L = (M.limits && M.limits.microsteps) || 64;
  const { events, inputs } = CS.operationsOf(M);
  const want = new Set(M.values.filter((v) => v.storage === 'var' && v.type === 'int').map((v) => v.name));
  const nonIntVars = M.values.filter((v) => v.storage === 'var' && !want.has(v.name)).map((v) => v.name);
  const inNames = M.values.filter((v) => v.storage === 'input').map((v) => v.name);
  const timerNames = (M.timers || []).map((t) => t.name);
  const consts = new Map(M.values.filter((v) => v.storage === 'const').map((v) => [v.name, v.initial && v.initial.value]));

  let E = engineFactory.createSession({ fast: true });
  const st = E.start({});
  if (!st.ok) return { found: [], states: 0, ms: Date.now() - t0 };
  const hasRestore = typeof E.restore === 'function';

  const pathOf = (z, stop) => { const p = []; for (let y = z; y !== stop; y = y.up) p.unshift(y.op); return p; };
  const runOp = (eng, op) => {
    if (op.kind === 'dispatch' && op.inputs) { const r0 = eng.setInputs(op.inputs); if (!r0.ok) return r0; }
    return op.kind === 'dispatch' ? eng.dispatch(op.event, op.arguments) : op.kind === 'setInputs' ? eng.setInputs(op.inputs) : eng.advance(op.duration);
  };
  const gotoNode = (node) => {
    if (hasRestore) {
      E.restore(node.snap);
    } else {
      E = engineFactory.createSession({ fast: true });
      E.start({});
      for (const op of pathOf(node, null).filter(Boolean)) runOp(E, op);
    }
  };

  const proj = (snap) => {
    const tm = timerNames.map((n) => { const t = snap.timers && snap.timers[n]; return t && t.running ? t.remaining : -1; });
    return JSON.stringify([snap.leafState, nonIntVars.map((n) => snap.variables[n]), inNames.map((n) => snap.inputs[n]), tm]);
  };
  const intsOf = (snap) => names.map((n) => snap.variables[n]);
  const full = (snap) => proj(snap) + JSON.stringify(intsOf(snap));

  const memo = new Map();
  const handled = (leaf) => {
    if (!memo.has(leaf)) {
      memo.set(leaf, new Set(M.transitions.filter((t) => t.triggerKind === 'event' && (t.sourceKind !== 'state' || leaf === t.source || leaf.startsWith(t.source + '.'))).map((t) => t.trigger)));
    }
    return memo.get(leaf);
  };

  const snap0 = E.snapshot();
  const root = { snap: snap0, op: null, up: null, depth: 0, p: proj(snap0), v: intsOf(snap0) };
  const seen = new Set([full(snap0)]), found = [], pumped = new Set();
  const inTypes = new Map(M.values.filter((v) => v.storage === 'input').map((v) => [v.name, v.type]));
  const evs = new Map((M.events || []).map((e) => [e.name, e]));

  const opsAt = (snap) => {
    const h = handled(snap.leafState), out = events.filter((o) => h.has(o.event)), keys = new Set(out.map((o) => JSON.stringify(o)));
    const look = (n) => (Object.hasOwn(snap.variables, n) ? snap.variables[n] : Object.hasOwn(snap.inputs, n) ? snap.inputs[n] : consts.get(n));
    for (const t of M.transitions) {
      if (t.triggerKind !== 'event' || !t.guard || !h.has(t.trigger) || !covers(t, snap.leafState)) continue;
      const ev = evs.get(t.trigger), ptype = new Map(((ev && ev.parameters) || []).map((q) => [q.name, q.type]));
      const gd = guidance(t.guard, look, (n) => inTypes.has(n), (n) => ptype.has(n), (n) => inTypes.get(n) || ptype.get(n) || (M.values.find((v) => v.name === n) || {}).type);
      const base = events.find((o) => o.event === t.trigger); if (!base) continue;
      const ins = Object.fromEntries(Object.entries(gd.inputs).filter(([n, v]) => snap.inputs[n] !== v));
      const op = { kind: 'dispatch', event: t.trigger, arguments: { ...base.arguments, ...gd.args }, ...(Object.keys(ins).length ? { inputs: ins } : {}) };
      const k = JSON.stringify(op); if (!keys.has(k)) { keys.add(k); out.unshift(op); }
    }
    const rem = timerNames.map((n) => snap.timers && snap.timers[n]).filter((t) => t && t.running).map((t) => t.remaining);
    const adv = rem.length ? [...new Set([Math.min(...rem), (L + 2) * Math.max(...rem)])].filter(Number.isSafeInteger).map((d) => ({ kind: 'advance', duration: d })) : [];
    return [...out, ...inputs, ...adv];
  };

  const hi = [root], lo = [], projSeen = new Set([root.p]);
  while (hi.length || lo.length) {
    const node = hi.length ? hi.shift() : lo.shift();
    for (const op of opsAt(node.snap)) {
      if (Date.now() > deadline || seen.size > maxStates) return { found, states: seen.size, ms: Date.now() - t0, cut: true };
      if (op.kind === 'setInputs') { const [n, x] = Object.entries(op.inputs)[0]; if (node.snap.inputs[n] === x) continue; }
      gotoNode(node);
      let r;
      try { r = runOp(E, op); } catch { continue; }
      if (!r.ok) continue;
      const ns = E.snapshot(), k = full(ns);
      if (seen.has(k)) continue;
      seen.add(k);
      const nd = { snap: ns, op, up: node, depth: node.depth + 1, p: proj(ns), v: intsOf(ns) };
      if (!projSeen.has(nd.p) || nd.v.some((x, i) => x > node.v[i] && !pumped.has(names[i]))) { projSeen.add(nd.p); hi.push(nd); } else lo.push(nd);
      for (let a = node, len = 1; a && len <= MAX_TURN; a = a.up, len++) {
        if (a.p !== nd.p) continue;
        const d = nd.v.map((x, i) => x - a.v[i]); if (!d.some((x) => x > 0)) continue;
        const grow = names.filter((_, i) => d[i] > 0); if (grow.every((n) => pumped.has(n))) break;
        const Lp = { names: grow, prefix: pathOf(a, null).filter(Boolean), turn: pathOf(nd, a), d: Object.fromEntries(grow.map((n) => [n, d[names.indexOf(n)]])) };
        if (accept(Lp)) { found.push(Lp); for (const n of Lp.names) pumped.add(n); }
        break;
      }
      if (pumped.size === names.length) return { found, states: seen.size, ms: Date.now() - t0 };
    }
  }
  return { found, states: seen.size, ms: Date.now() - t0, complete: true };
}

function replay(engineFactory, M, L) {
  const s = engineFactory.createSession(), r0 = s.start({});
  if (!r0.ok) return { ok: false, why: 'start' };
  const run = (op) => {
    if (op.kind === 'dispatch' && op.inputs) { const r = s.setInputs(op.inputs); if (!r.ok) return r; }
    return op.kind === 'dispatch' ? s.dispatch(op.event, op.arguments) : op.kind === 'setInputs' ? s.setInputs(op.inputs) : s.advance(op.duration);
  };
  for (const op of L.prefix) { const r = run(op); if (!r.ok) return { ok: false, why: 'the prefix: ' + r.code }; }
  const ints = M.values.filter((v) => v.storage === 'var' && v.type === 'int').map((v) => v.name);
  const snaps = [s.snapshot()], fired = new Set(), seenStates = new Set(), inner = [];
  for (let t = 0; t < 4; t++) {
    for (const op of L.turn) {
      const r = run(op);
      if (!r.ok) return { ok: false, why: 'turn ' + (t + 1) + ': ' + r.code };
      if (t > 0) {
        for (const f of r.fired || []) fired.add(f);
        for (const x of r.trace || []) { if (x.stateId) seenStates.add(x.stateId); if (x.leafState) seenStates.add(x.leafState); }
        const st = r.state || s.snapshot().leafState;
        if (st) seenStates.add(st);
      }
      if (t === 1) inner.push(s.snapshot());
    }
    snaps.push(s.snapshot());
  }
  const big = (sn, n) => BigInt(sn.variables[n]);
  const G = ints.filter((n) => big(snaps[2], n) > big(snaps[1], n));
  if (!G.length) return { ok: false, why: 'no integer grows from the second turn on' };
  const Gs = new Set(G);
  const conf = (sn) => JSON.stringify([
    sn.leafState,
    Object.entries(sn.variables).filter(([n]) => !Gs.has(n)),
    sn.inputs,
    Object.values(sn.timers || {}).map((t) => (t.running ? t.remaining : -1)),
  ]);
  if (![2, 3, 4].every((i) => conf(snaps[i]) === conf(snaps[1]))) return { ok: false, why: 'the configuration (but the growing integers) is not the same after each turn' };
  const d = G.map((n) => big(snaps[2], n) - big(snaps[1], n));
  if (!G.every((n, i) => big(snaps[3], n) - big(snaps[2], n) === d[i] && big(snaps[4], n) - big(snaps[3], n) === d[i])) return { ok: false, why: 'the growth is not the same in each turn' };
  const points = [snaps[1], ...inner].map((sn) => G.map((n) => big(sn, n)));
  return { ok: true, names: G, fired, seenStates, d, points };
}

function atMost(engineFactory, M, names, { deadline }) {
  const t0 = Date.now(), out = new Map(), rejected = [], checked = new WeakMap(), bad = new Set();
  const no = (why) => { if (rejected.length < 20) rejected.push(why); return false; };
  const accept = (L) => {
    const sig = JSON.stringify([L.names, L.turn]); if (bad.has(sig)) return false;
    const R = replay(engineFactory, M, L); if (!R.ok) return no(R.why);
    const why = staticCheck(M, new Set(R.names), R.fired, R.seenStates); if (why) { bad.add(sig); return no(why); }
    L.names = R.names; checked.set(L, R); return true;
  };
  const r = search(engineFactory, M, names, { deadline, accept });
  for (const L of r.found) {
    const R = checked.get(L);
    let nstar = null, jstar = 0, first = null;
    R.names.forEach((name, i) => R.points.forEach((p, j) => {
      const v = p[i], st = R.d[i];
      const n = v > SAFE ? 0n : (SAFE - v) / st + 1n;
      if (nstar === null || n < nstar || (n === nstar && j < jstar)) { nstar = n; jstar = j; first = name; }
    }));
    const nops = (ops) => BigInt(ops.reduce((a, o) => a + (o.kind === 'dispatch' && o.inputs ? 2 : 1), 0));
    const pre = nops(L.prefix) + nops(L.turn), cyc = nops(L.turn);
    const res = {
      operations: String(pre + nstar * cyc + nops(L.turn.slice(0, jstar))),
      integer: first,
      prefixOperations: String(pre),
      operationsPerTurn: String(cyc),
      turns: String(nstar),
      steps: Object.fromEntries(R.names.map((n, i) => [n, String(R.d[i])])),
      example: { prefix: [...L.prefix, ...L.turn], turn: L.turn },
      by: 'concrete',
    };
    for (const n of R.names) if (!out.has(n)) out.set(n, res);
  }
  return { byName: out, states: r.states, ms: Date.now() - t0, rejected };
}

module.exports = { search, replay, staticCheck, atMost, monotoneUp, bodyOk, guidance };

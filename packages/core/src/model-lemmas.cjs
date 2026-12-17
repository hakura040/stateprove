'use strict';
const KINDS = new Set(['A1', 'B1', 'B2', 'C1', 'E1', 'C3', 'A4', 'B3', 'B4', 'B5', 'C4', 'D2', 'D3', 'D4', 'E2', 'F1', 'F2', 'A5', 'A6', 'A7', 'O1', 'O2', 'O4']);
const OPTIONAL = new Set(['C2', 'A2', 'A3', 'O3']);
const CAP = 200;
const IDLE = 0, AUTO = 1, AUTO_ADV = 3;

const name1 = (e) => (e && e.kind === 'NameExpression' && e.parts.length === 1 ? e.parts[0] : null);
function intOf(M, e) {
  if (!e) return null;
  if (e.kind === 'Literal' && e.literalType === 'int' && /^-?\d+$/.test(String(e.value))) return BigInt(e.value);
  if (e.kind === 'UnaryExpression' && e.operator === '-') { const v = intOf(M, e.operand); return v == null ? null : -v; }
  const n = name1(e), c = n && M.values.find((v) => v.storage === 'const' && v.name === n && v.type === 'int');
  return c && /^-?\d+$/.test(String(c.initial && c.initial.value)) ? BigInt(c.initial.value) : null;
}
const num = (n) => (n < 0n ? '(- ' + (-n) + ')' : String(n));
function walk(n, f) { if (!n || typeof n !== 'object') return; if (Array.isArray(n)) { n.forEach((x) => walk(x, f)); return; } f(n); for (const v of Object.values(n)) walk(v, f); }
const within = (leaf, state) => leaf === state || String(leaf).startsWith(state + '.');


// Propose a constant x-y per leaf when each path gives the same offset.
// These are candidates only: guards are ignored and Houdini checks the full IR.
function differenceOffsets(M, leaves, x, y, initial) {
  if (leaves.length < 2 || leaves.length > 32 || M.transitions.length > 128 ||
      M.states.some(st => !st.leaf || st.entry || st.exit) || !leaves.includes(M.initial)) return;
  const edges = new Map(leaves.map(l => [l, []]));
  let work = 0;
  for (const t of M.transitions) {
    const to = t.kind === 'internal' ? t.source : t.target;
    if (t.sourceKind !== 'state' || !edges.has(t.source) || !edges.has(to)) return;
    let delta = 0n;
    for (const a of t.action?.statements || []) {
      if (++work > 256 || a.kind !== 'AssignmentStatement') return;
      if (a.target !== x && a.target !== y) continue;
      const e = a.expression;
      if (name1(e?.left) !== a.target || !['+', '-'].includes(e.operator)) return;
      const k = intOf(M, e.right);
      if (k == null) return;
      const change = e.operator === '+' ? k : -k;
      delta += a.target === x ? change : -change;
    }
    edges.get(t.source).push({to, delta});
  }
  const offsets = new Map([[M.initial, initial]]);
  for (const [leaf, value] of offsets) {
    for (const {to, delta} of edges.get(leaf)) {
      const next = value + delta;
      if (offsets.has(to) && offsets.get(to) !== next) return;
      offsets.set(to, next);
    }
  }
  if (new Set(offsets.values()).size > 1) return offsets;
}

function candidates(M, E, s, opts = {}) {
  const SLT = (t) => (E && E.slotOf ? E.slotOf(t) : t); // (T7): the place (slot) of a timer
  const out = [], seen = new Set(), count = new Map();
  const more = new Set(opts.lemmas || []), add = (kind, text, from) => { if (!(KINDS.has(kind) || (OPTIONAL.has(kind) && more.has(kind))) || seen.has(text)) return; const n = count.get(kind) || 0; if (n >= CAP) { count.set(kind + '!', (count.get(kind + '!') || 0) + 1); return; } count.set(kind, n + 1); seen.add(text); out.push({ text, kind, from }); };
  const leaves = E.leaves, leafIn = (state) => { const ix = leaves.map((n, i) => [n, i]).filter(([n]) => within(n, state)).map(([, i]) => '(= ' + s.leaf + ' ' + i + ')'); return ix.length === 1 ? ix[0] : ix.length ? '(or ' + ix.join(' ') + ')' : null; };
  const states = new Map(M.states.map((x) => [x.name, x])), path = (n) => { const p = []; for (let x = states.get(n); x; x = x.parent ? states.get(x.parent) : null) p.push(x.name); return p; };
  const ints = M.values.filter((v) => v.storage === 'var' && v.type === 'int' && s[v.name]).map((v) => v.name);

  // A1
  for (const [i, leaf] of leaves.entries()) {
    const parts = [];
    for (const n of path(leaf)) { const iv = states.get(n) && states.get(n).invariant; if (!iv) continue; try { const [v, e] = E.exprAt(iv, s, []); parts.push(e === 'false' ? v : '(and (not ' + e + ') ' + v + ')'); } catch (e) { /* an invariant over what the configuration does not hold */ } }
    if (parts.length) add('A1', '(=> (and (= ' + s.phase + ' ' + IDLE + ') (= ' + s.leaf + ' ' + i + ')) ' + (parts.length === 1 ? parts[0] : '(and ' + parts.join(' ') + ')') + ')', leaf);
  }

  // B1 and B2: the constants of each integer
  const consts = new Map(ints.map((x) => [x, new Set()])), mods = new Map();
  for (const v of M.values) if (consts.has(v.name) && /^-?\d+$/.test(String(v.initial && v.initial.value))) consts.get(v.name).add(BigInt(v.initial.value));
  const nodes = [M.transitions, M.states];
  walk(nodes, (n) => {
    if (n.kind === 'AssignmentStatement' && consts.has(n.target)) { const k = intOf(M, n.expression); if (k != null) consts.get(n.target).add(k);
      const e = n.expression; if (e && e.kind === 'BinaryExpression' && e.operator === '%') { const N = intOf(M, e.right); if (N != null && N > 0n) { const m = mods.get(n.target) || new Set(); m.add(N); mods.set(n.target, m); } else mods.set(n.target, null); } }
    if (n.kind === 'BinaryExpression' && ['<', '<=', '>', '>=', '==', '!='].includes(n.operator)) {
      for (const [a, b] of [[n.left, n.right], [n.right, n.left]]) { const x = name1(a), k = intOf(M, b); if (x && consts.has(x) && k != null) { consts.get(x).add(k); consts.get(x).add(k - 1n); consts.get(x).add(k + 1n); } }
    }
  });
  for (const x of ints) {
    const vals = [...consts.get(x)].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
    for (const v of vals) { add('B1', '(>= ' + s[x] + ' ' + num(v) + ')', x); add('B1', '(<= ' + s[x] + ' ' + num(v) + ')', x); }
  }
  for (const [x, Ns] of mods) { if (!Ns) continue; for (const N of Ns) { add('B2', '(< ' + s[x] + ' ' + N + ')', x); add('B2', '(> ' + s[x] + ' (- ' + N + '))', x); add('B2', '(>= ' + s[x] + ' 0)', x); } }

  // C1 and E1: what the entry of a state does, within the state
  for (const st of M.states) {
    const inS = leafIn(st.name); if (!inS || !st.entry) continue;
    for (const a of (st.entry.kind === 'Block' ? st.entry.statements || [] : [st.entry])) {
      if (a.kind === 'AssignmentStatement' && s[a.target]) { const v = M.values.find((x) => x.name === a.target); let k = null;
        if (v && v.type === 'int') { const c = intOf(M, a.expression); if (c != null) k = num(c); }
        else if (v && v.type === 'bool' && a.expression && a.expression.kind === 'Literal' && a.expression.literalType === 'bool') k = String(a.expression.value) === 'true' ? 'true' : 'false';
        else if (v && a.expression) { try { const [t, e] = E.exprAt(a.expression, s, []); if (e === 'false' && !/\|/.test(t)) k = t; } catch (e) { k = null; } }
        if (k != null) add('C1', '(=> ' + inS + ' (= ' + s[a.target] + ' ' + k + '))', st.name + '.entry'); }
      if (a.kind === 'TimerStartStatement') { const t = SLT((a.timer || []).join('.')), run = s['run~' + t]; if (run) add('E1', '(=> ' + inS + ' ' + run + ')', st.name + '.entry'); }
    }
  }
  // C2 and C3
  const types = new Map(M.values.filter((v) => v.storage === 'var' && s[v.name]).map((v) => [v.name, v.type]));
  const constText = (e) => { try { const [t, err] = E.exprAt(e, s, []); return err === 'false' && !/\|/.test(t) ? t : null; } catch (x) { return null; } };
  const OPS = { '<': '<', '<=': '<=', '>': '>', '>=': '>=' };
  for (const st of M.states) {
    const inS = leafIn(st.name); if (!inS) continue;
    const given = new Map(), cmp = new Map(), pairs = new Set();
    const give = (x, t) => { if (!given.has(x)) given.set(x, new Set()); given.get(x).add(t); };
    const ways = [...(st.entry ? [st.entry] : []), ...(M.transitions || []).filter((t) => t.target && within(st.name, t.target) && !within(t.source, st.name)).map((t) => t.action)];
    walk(ways, (n) => { if (n.kind === 'AssignmentStatement' && types.has(n.target)) { const t = constText(n.expression); if (t != null) give(n.target, t); } });
    const own = (M.transitions || []).filter((t) => within(t.source, st.name) || within(st.name, t.source)).map((t) => t.guard);
    walk([own, st.invariant], (n) => {
      if (n.kind !== 'BinaryExpression' || !OPS[n.operator]) return;
      const a = name1(n.left), b = name1(n.right);
      if (a && b && types.get(a) === 'int' && types.get(b) === 'int' && a !== b) { pairs.add(a + ' ' + b); return; }
      for (const [x, e] of [[a, n.right], [b, n.left]]) { const k = x && types.get(x) === 'int' ? intOf(M, e) : null; if (k != null) { if (!cmp.has(x)) cmp.set(x, new Set()); for (const v of [k - 1n, k, k + 1n]) cmp.get(x).add(num(v)); } }
    });
    for (const [x, ts] of given) {
      const ty = types.get(x);
      if (ty === 'int') for (const t of new Set([...ts, ...(cmp.get(x) || [])])) { add('C2', '(=> ' + inS + ' (>= ' + s[x] + ' ' + t + '))', st.name); add('C2', '(=> ' + inS + ' (<= ' + s[x] + ' ' + t + '))', st.name); }
      else if (ty === 'bool' || (M.enums || []).some((e) => e.name === ty)) add('C2', '(=> ' + inS + ' ' + (ts.size === 1 ? '(= ' + s[x] + ' ' + [...ts][0] + ')' : '(or ' + [...ts].map((t) => '(= ' + s[x] + ' ' + t + ')').join(' ') + ')') + ')', st.name);
    }
    for (const [x, ts] of cmp) if (!given.has(x)) for (const t of ts) { add('C2', '(=> ' + inS + ' (>= ' + s[x] + ' ' + t + '))', st.name); add('C2', '(=> ' + inS + ' (<= ' + s[x] + ' ' + t + '))', st.name); }
    for (const p of pairs) { const [x, y] = p.split(' '); for (const op of ['<=', '<', '>=', '>']) { add('C3', '(=> ' + inS + ' (' + op + ' ' + s[x] + ' ' + s[y] + '))', st.name); add('C3', '(' + op + ' ' + s[x] + ' ' + s[y] + ')', st.name); } }
  }
  // A2, A3, A4
  const timerStates = new Set(); walk(M.states, (n) => { if (n.kind === 'TimerStartStatement') timerStates.add((n.timer || []).slice(0, -1).join('.')); });
  for (const t of E.timerNames || E.timers || []) { const nm = typeof t === 'string' ? t : t.name; if (nm && nm.includes('.')) timerStates.add(nm.slice(0, nm.lastIndexOf('.'))); }
  const isAuto = (t) => t.triggerKind === 'auto' || t.trigger === 'auto';
  const autoFrom = (leaf) => (M.transitions || []).filter((t) => isAuto(t) && within(leaf, t.source));
  // A unit countdown trades one counter value for one microstep. These
  // are candidates only: IC3 checks their initiation and preservation.
  for (const t of M.transitions.filter(isAuto)) {
    if (t.kind !== 'internal' && t.source !== t.target) continue;
    for (const a of t.action?.statements || []) {
      const e = a.expression;
      if (e?.operator !== '-' || name1(e.left) !== a.target ||
          intOf(M,e.right) !== 1n || !s[a.target]) continue;
      const x = s[a.target], max = M.limits.microsteps;
      if (!Number.isSafeInteger(max) || !s.micro) continue;
      add('A4', '(>= ' + x + ' 0)', a.target);
      for (const [i,leaf] of leaves.entries()) {
        const at = '(= ' + s.leaf + ' ' + i + ')';
        if (within(leaf,t.source)) {
          add('A4', '(=> ' + at + ' (<= (+ ' + x + ' ' + s.micro + ') ' + (max - 1) + '))', a.target);
          add('A4', '(=> ' + at + ' (= ' + s.phase + ' ' + AUTO + '))', leaf);
        } else add('A4', '(=> ' + at + ' (= ' + x + ' 0))', leaf);
      }
    }
  }
  const memo = new Map(), busy = new Set();
  const depth = (leaf) => { if (memo.has(leaf)) return memo.get(leaf); if (busy.has(leaf)) return Infinity; busy.add(leaf); let d = 0;
    for (const t of autoFrom(leaf)) { const to = t.kind === 'internal' || !t.target ? [leaf] : leaves.filter((n) => within(n, t.target)); for (const n of to) { const x = n === leaf && t.kind === 'internal' ? Infinity : depth(n); d = Math.max(d, x === Infinity ? Infinity : 1 + x); } }
    busy.delete(leaf); memo.set(leaf, d); return d; };
  for (const [i, leaf] of leaves.entries()) {
    const at = '(= ' + s.leaf + ' ' + i + ')';
    if (![...timerStates].some((o) => within(leaf, o))) add('A2', '(=> ' + at + ' (not (= ' + s.phase + ' ' + AUTO_ADV + ')))', leaf);
    const d = depth(leaf);
    if (d === 0) add('A3', '(=> (and ' + at + ' (= ' + s.phase + ' ' + AUTO + ')) (<= ' + s.micro + ' 1))', leaf);
    else if (d !== Infinity) for (const k of [d, d + 1]) add('A4', '(=> (and ' + at + ' (= ' + s.phase + ' ' + AUTO + ')) (<= ' + s.micro + ' ' + k + '))', leaf);
  }
  // B3, B4, B5, C4
  const all = M.values.filter((v) => v.storage === 'var' && s[v.name]), givenAll = new Map(all.map((v) => [v.name, new Set()])), other = new Set();
  const initialText = (v) => { const en = (M.enums || []).find((e) => e.name === v.type), x = v.initial && v.initial.value;
    if (en) { const i = (en.members || []).map((m) => (typeof m === 'string' ? m : m.name)).indexOf(typeof x === 'string' ? x : x && x.member); return i < 0 ? null : String(i); }
    if (v.type === 'bool') return x === true || x === 'true' ? 'true' : x === false || x === 'false' ? 'false' : null;
    if (v.type === 'int' && /^-?\d+$/.test(String(x))) return num(BigInt(x));
    return undefined; };
  for (const v of all) { if (v.initial == null) continue; const it = initialText(v); if (it === null) { other.add(v.name); continue; } if (it !== undefined) { givenAll.get(v.name).add(it); continue; } try { const t = constText(v.initial.ast || v.initial.expression || { kind: 'Literal', literalType: v.initial.type, value: v.initial.value }); if (t != null) givenAll.get(v.name).add(t); else other.add(v.name); } catch (e) { other.add(v.name); } }
  const blocks = []; walk(nodes, (n) => { if (n.kind === 'Block') blocks.push(n.statements || []); });
  walk(nodes, (n) => { if (n.kind === 'AssignmentStatement' && givenAll.has(n.target)) { const t = constText(n.expression); if (t != null) givenAll.get(n.target).add(t); else other.add(n.target); } });
  for (const v of all) {
    if (other.has(v.name)) continue; const g = givenAll.get(v.name), x = s[v.name];
    const en = (M.enums || []).find((e) => e.name === v.type);
    if (en) { const n = (en.members || en.values || []).length; for (let k = 0; k < n; k++) if (!g.has(String(k))) add('B3', '(not (= ' + x + ' ' + k + '))', v.name); }
    else if (v.type === 'bool' && g.size === 1) add('B3', '(= ' + x + ' ' + [...g][0] + ')', v.name);
    else if (v.type === 'duration' || (v.type === 'real' && E.sortKey(v.name) === 'Real')) { const kind = v.type === 'duration' ? 'B4' : 'B5'; for (const t of g) { add(kind, '(>= ' + x + ' ' + t + ')', v.name); add(kind, '(<= ' + x + ' ' + t + ')', v.name); } }
  }
  for (const v of all.filter((v) => v.type === 'real' && E.sortKey(v.name) === 'Real')) { let divides = false; walk(nodes, (n) => { if (n.kind === 'BinaryExpression' && n.operator === '/' && name1(n.right) === v.name) divides = true; }); if (divides) { add('B5', '(not (= ' + s[v.name] + ' 0.0))', v.name); add('B5', '(> ' + s[v.name] + ' 0.0)', v.name); } }
  for (const b of blocks) {
    const asg = b.filter((st) => st.kind === 'AssignmentStatement' && types.has(st.target));
    for (const fl of asg.filter((st) => types.get(st.target) === 'bool')) { const fv = constText(fl.expression); if (fv !== 'true' && fv !== 'false') continue;
      for (const nm of asg.filter((st) => ['int', 'duration'].includes(types.get(st.target)))) { const k = constText(nm.expression); if (k == null) continue;
        const cond = fv === 'true' ? s[fl.target] : '(not ' + s[fl.target] + ')';
        add('C4', '(=> ' + cond + ' (= ' + s[nm.target] + ' ' + k + '))', fl.target + ',' + nm.target); add('C4', '(=> ' + cond + ' (>= ' + s[nm.target] + ' ' + k + '))', fl.target + ',' + nm.target); add('C4', '(=> ' + cond + ' (<= ' + s[nm.target] + ' ' + k + '))', fl.target + ',' + nm.target); } }
  }
  // D2, D3
  const exprsAll = []; walk(nodes, (n) => { if (n.kind === 'BinaryExpression' || n.kind === 'AssignmentStatement') exprsAll.push(n); });
  const namesIn = (n) => { const out = new Set(); walk(n, (x) => { const v = name1(x); if (v && types.get(v) === 'int') out.add(v); }); return out; };
  const pairs2 = new Map();
  for (const n of exprsAll) { const vs = [...namesIn(n.kind === 'AssignmentStatement' ? [n.expression, { kind: 'NameExpression', parts: [n.target] }] : n)]; if (vs.length !== 2) continue; const k = vs.sort().join(' ');
    if (!pairs2.has(k)) pairs2.set(k, new Set()); walk(n, (x) => { const c = x && x.kind ? intOf(M, x) : null; if (c != null) pairs2.get(k).add(c); }); }
  const init = (x) => { const v = M.values.find((y) => y.name === x); return v && /^-?\d+$/.test(String(v.initial && v.initial.value)) ? BigInt(v.initial.value) : null; };
  for (const [k, cs] of pairs2) { const [x, y] = k.split(' '), x0 = init(x), y0 = init(y), vals = new Set([...cs].flatMap((c) => [c, -c]));
    if (x0 != null && y0 != null) { vals.add(x0 - y0); vals.add(x0 + y0); vals.add(y0 - x0); }
    for (const c of vals) { for (const [f, op] of [['(- ' + s[x] + ' ' + s[y] + ')', '<='], ['(- ' + s[x] + ' ' + s[y] + ')', '>='], ['(+ ' + s[x] + ' ' + s[y] + ')', '<='], ['(+ ' + s[x] + ' ' + s[y] + ')', '>=']]) add('D2', '(' + op + ' ' + f + ' ' + num(c) + ')', k); } }
  walk(nodes, (n) => { if (n.kind !== 'BinaryExpression' || n.operator !== '*') return; const a = name1(n.left), b = name1(n.right); if (!a || !b) return;
    for (const x of [a, b]) { if (!s[x] || !['int', 'duration'].includes(types.get(x))) continue; add('D3', '(>= ' + s[x] + ' 0)', x); add('D3', '(<= ' + s[x] + ' 0)', x); } });
  // D4: stage-dependent differences not retained by widening.
  if (ints.length === 2 && pairs2.has([...ints].sort().join(' '))) {
    const [x, y] = ints, a = init(x), b = init(y);
    const offsets = a != null && b != null && differenceOffsets(M, leaves, x, y, a - b);
    if (offsets) for (const [i, leaf] of leaves.entries()) {
      if (offsets.has(leaf)) add('D4', '(=> (= ' + s.leaf + ' ' + i + ') (= (- ' + s[x] + ' ' + s[y] + ') ' + num(offsets.get(leaf)) + '))', leaf);
    }
  }
  // E2
  // Resolve only literal and constant durations. A restart or conditional
  // entry can invalidate the order, so Houdini must check every candidate.
  const durationOf = e => {
    if (e?.kind !== 'Literal') {
      const name = name1(e);
      if (!name || !M.values.some(v => v.name === name && v.storage === 'const' && v.type === 'duration')) return null;
    }
    const text = constText(e);
    return text != null && /^\d+$/.test(text) ? BigInt(text) : null;
  };
  const tinfo = [];
  for (const st of M.states) { const started = []; walk(st.entry, (n) => { if (n.kind === 'TimerStartStatement') { const t = SLT((n.timer || []).join('.')), name = (n.timer || []).join('.'); const d = durationOf(n.duration); started.push({ t, d, name }); } });
    for (let i = 0; i < started.length; i++) for (let j = 0; j < started.length; j++) { const a = started[i], b = started[j]; if (i === j || a.t === b.t || a.d == null || b.d == null || !s['run~' + a.t] || !s['run~' + b.t]) continue;
      if (a.d <= b.d) add('E2', '(=> (and ' + s['run~' + a.t] + ' ' + s['run~' + b.t] + ') (<= ' + s['dl~' + a.t] + ' ' + s['dl~' + b.t] + '))', st.name); }
    for (const x of started) tinfo.push({ t: x.t, owner: x.name.slice(0, x.name.lastIndexOf('.')) }); }

  if (typeof process !== 'undefined' && process.env && process.env.SML_TIMER_E2APART === '1')
  for (let i = 0; i < tinfo.length; i++) for (let j = i + 1; j < tinfo.length; j++) { const a = tinfo[i], b = tinfo[j]; if (a.t === b.t || within(a.owner, b.owner) || within(b.owner, a.owner) || !s['run~' + a.t] || !s['run~' + b.t]) continue; add('E2', '(not (and ' + s['run~' + a.t] + ' ' + s['run~' + b.t] + '))', a.t + ',' + b.t); }
  // F1, F2: only with a monitor (--properties)
  if (s['mon~'] && Object.keys(E.keys ? Object.fromEntries(E.keys.map((k) => [k, 1])) : {}).includes('mon~')) {
    for (const key of E.keys.filter((k) => k.startsWith('pre~'))) { const x = key.slice(4), pv = s[key]; if (!pv) continue;
      for (const c of out.filter((c) => /^B[1-5]$/.test(c.kind) && c.from === x)) { const t = c.text.split(s[x]).join(pv); add('F1', t, key); add('F1', '(=> ' + s['mon~'] + ' ' + t + ')', key); } }
    if (s['rej~']) { add('F2', '(not (and ' + s['mon~'] + ' ' + s['rej~'] + '))', 'monitor'); add('F2', '(=> (= ' + s.phase + ' ' + IDLE + ') (not ' + s['rej~'] + '))', 'monitor'); }
  } else if (s['act~'] && E.keys && E.keys.includes('act~')) add('F2', '(=> (= ' + s.phase + ' ' + IDLE + ') (not ' + s['rl~'] + '))', 'monitor');
  // A5, A6, A7 (, Q_3.3, the prototype report 2.3): micro in each leaf is 0 (A5: true where no step leaves the leaf in a
  // phase of automatic transitions); a counter an automatic (or timeout) transition from a leaf back to itself raises by 1 bounds micro in
  // that leaf (A6); micro is at most 5, 10 (A7). Houdini keeps those that hold
  for (const [i] of leaves.entries()) add('A5', '(=> (= ' + s.leaf + ' ' + i + ') (= ' + s.micro + ' 0))', leaves[i]);
  for (const t of M.transitions || []) { if (!(isAuto(t) || t.triggerKind === 'timeout')) continue; const L = leaves.filter((n) => within(n, t.source)); if (L.length !== 1 || !(t.kind === 'internal' || t.target === t.source || t.target === L[0])) continue;
    const sts = !t.action ? [] : t.action.kind === 'Block' ? t.action.statements || [] : [t.action], i = leaves.indexOf(L[0]);
    for (const st of sts) { const e = st.expression; if (st.kind !== 'AssignmentStatement' || !s[st.target] || !ints.includes(st.target) || !e || e.kind !== 'BinaryExpression' || e.operator !== '+' || name1(e.left) !== st.target || intOf(M, e.right) !== 1n) continue;
      for (const u of [s[st.target], '(+ ' + s[st.target] + ' 1)']) add('A6', '(=> (= ' + s.leaf + ' ' + i + ') (<= ' + s.micro + ' ' + u + '))', t.id + ',' + st.target); } }
  for (const k of [5, 10]) add('A7', '(<= ' + s.micro + ' ' + k + ')', 'micro');
  // O1, O2 (, the Octagon seeds, octagon.cjs): the bounds of a forward analysis of the model in the octagon domain, of every leaf
  // (O1) and of one leaf when no operation is under way (O2, as A1: within an operation the leaf and the values change step by step)
  // SML_OCTAGON=0: none of them (as before )
  let octagon = null;
  if ((typeof process === 'undefined' || !process.env || process.env.SML_OCTAGON !== '0') && ['O1', 'O2', 'O3'].some((k) => KINDS.has(k) || more.has(k))) { try { const r = require('./octagon.cjs').candidates(M, E, s, { idle: s.phase != null ? '(= ' + s.phase + ' ' + IDLE + ')' : null, one: KINDS.has('O3') || more.has('O3'), stepped: true }); octagon = r.stats; for (const c of r.candidates) add(c.kind, c.text, c.from); } catch (e) { octagon = { error: String(e.message || e).slice(0, 120) }; } }
  const dropped = {}; for (const [k, v] of count) if (k.endsWith('!')) dropped[k.slice(0, -1)] = v;
  return { candidates: out, dropped, octagon };
}
module.exports = { candidates, KINDS, OPTIONAL, CAP };

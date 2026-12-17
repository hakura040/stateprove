'use strict';
// SMT-LIB2 transition system encoder for TransitionSystemIR (pure JS, browser-safe).
const IDLE = 0, AUTO = 1, ADV = 2, AUTO_ADV = 3, SAFE = '9007199254740991';
const fail = (code, detail, more = {}) => Object.assign(new Error(code), { code, detail, ...more });
// the order of the bytes of the UTF-8 text (Buffer.compare of node), also in a browser (prove runs in the Worker of the screen)
const utf8 = (t) => new TextEncoder().encode(t);
function byteOrder(a, b) { const x = utf8(a), y = utf8(b); for (let i = 0; i < Math.min(x.length, y.length); i++) if (x[i] !== y[i]) return x[i] - y[i]; return x.length - y.length; }
class Unsupported extends Error { constructor(why) { super(why); this.code = 'PROVE_NOT_SUPPORTED'; this.detail = why; } }

function sourceMatches(t, leaf) {
  if (t.sourceKind === 'state') return leaf === t.source || leaf.startsWith(t.source + '.');
  if (t.sourceKind === 'descendants') return leaf.startsWith(t.source.replace(/\.\*$/, '') + '.');
  return true; }

// ---- terms (SMT-LIB text) ----
const and = (xs) => { const y = xs.filter((x) => x !== 'true'); return y.includes('false') ? 'false' : !y.length ? 'true' : y.length === 1 ? y[0] : '(and ' + y.join(' ') + ')'; };
const or = (xs) => { const y = xs.filter((x) => x !== 'false'); return y.includes('true') ? 'true' : !y.length ? 'false' : y.length === 1 ? y[0] : '(or ' + y.join(' ') + ')'; };
const not = (x) => (x === 'true' ? 'false' : x === 'false' ? 'true' : '(not ' + x + ')');
const eq = (a, b) => '(= ' + a + ' ' + b + ')';
const int = (n) => { const s = String(n); return s.startsWith('-') ? '(- ' + s.slice(1) + ')' : s; };
const real = (v) => {
  const s = String(v).trim();
  const neg = s.startsWith('-'), b0 = neg ? s.slice(1) : s;
  const em = /^(\d+(?:\.\d+)?)[eE]([+-]?\d+)$/.exec(b0);
  let t;
  if (em) {
    const [i, f = ''] = em[1].split('.'), exp = Number(em[2]) - f.length;
    const digits = (i + f).replace(/^0+(?=\d)/, '') || '0';
    if (digits === '0') return '0.0';
    t = exp >= 0 ? (digits + '0'.repeat(exp) + '.0') : ('(/ ' + digits + ' 1' + '0'.repeat(-exp) + ')');
  } else {
    const [i, f = ''] = b0.split('.');
    t = f ? '(/ ' + ((i + f).replace(/^0+(?=\d)/, '') || '0') + ' 1' + '0'.repeat(f.length) + ')' : i + '.0';
  }
  return neg ? '(- ' + t + ')' : t;
};
const rcmp = (a, b) => (a[0] - b[0]) || (a[1] - b[1]) || (a[2] - b[2]);


const FP = '(_ FloatingPoint 11 53)';
function fpLit(v) { const x = Number(v); if (!Number.isFinite(x)) throw new Unsupported('a real that is not finite: ' + v); const ab = new ArrayBuffer(8), dv = new DataView(ab); dv.setFloat64(0, x, false); const hx = Array.from(new Uint8Array(ab), (c) => c.toString(16).padStart(2, '0')).join(''); return '((_ to_fp 11 53) #x' + hx + ')'; }
function fpValue(t) { // a value of Z3 for FloatingPoint 11 53 -> a double (null when it is not one)
  const s = String(t).trim(); if (/^\(_ \+zero/.test(s)) return 0; if (/^\(_ -zero/.test(s)) return -0; if (/^\(_ \+oo/.test(s)) return Infinity; if (/^\(_ -oo/.test(s)) return -Infinity; if (/^\(_ NaN/.test(s)) return NaN;
  const m = /^\(fp\s+(#b[01]+|#x[0-9a-fA-F]+)\s+(#b[01]+|#x[0-9a-fA-F]+)\s+(#b[01]+|#x[0-9a-fA-F]+)\s*\)$/.exec(s); if (!m) return null;
  const bits = (x) => (x.startsWith('#b') ? x.slice(2) : [...x.slice(2)].map((c) => parseInt(c, 16).toString(2).padStart(4, '0')).join(''));
  const all = bits(m[1]) + bits(m[2]).padStart(11, '0') + bits(m[3]).padStart(52, '0'); if (all.length !== 64) return null;
  const ab = new ArrayBuffer(8), u8 = new Uint8Array(ab), dv = new DataView(ab); for (let i = 0; i < 8; i++) u8[i] = parseInt(all.slice(i * 8, i * 8 + 8), 2); return dv.getFloat64(0, false); }
// (T7): the proof found with the slots, moved back to the timers. A slot of the members m1..mk is running when one of them is,
// and its deadline is theirs: each member not running has the deadline 0 (start, the tick, the exit of the owner and the cancel keep it,
// IC3ia's candidate "not run -> dl = 0"), so dl of the slot is the sum. The parts so moved are candidates of IC3ia on the encoding of the
// timers (with its own candidates "run -> a leaf of the owner"): PROVED there is the answer and the certificate, as for any other proof
function unslot(parts, Es) {
  if (!Es || !Es.slotMembers) return parts.slice();
  const rep = []; for (const [n, ms] of Es.slotMembers) { if (ms.length < 2) continue;
    for (const tag of ['a', 'b']) { rep.push(['|run~' + n + '#' + tag + '|', '(or ' + ms.map((m) => '|run~' + m + '#' + tag + '|').join(' ') + ')'], ['|dl~' + n + '#' + tag + '|', '(+ ' + ms.map((m) => '|dl~' + m + '#' + tag + '|').join(' ') + ')']); } }
  return parts.map((t) => rep.reduce((x, [a, b]) => x.split(a).join(b), t));
}
// not the default (measured: after SCOPE and MINDL the slots gave little and Symm121 lost PROVED): --search slot or SML_TIMER_SLOT=1
const slotOn = () => { const cur = require('./ic3ia.cjs').searchNow(); return !!(cur && cur.cti && cur.cti.slot); };

function b64q(v) { const x = Number(String(v).trim()); if (!Number.isFinite(x)) throw new Unsupported('a real that is not finite: ' + v); if (x === 0) return { n: 0n, d: 1n };
  const dv = new DataView(new ArrayBuffer(8)); dv.setFloat64(0, x); const bits = dv.getBigUint64(0), /* DataView: also in the screen Worker (no Buffer there) */ neg = (bits >> 63n) === 1n, e = Number((bits >> 52n) & 0x7ffn), f = bits & ((1n << 52n) - 1n);
  let m = e === 0 ? f : f | (1n << 52n), k = (e === 0 ? 1 : e) - 1075; while (k < 0 && m % 2n === 0n) { m /= 2n; k += 1; } // x = m 2^k
  return k >= 0 ? { n: (neg ? -m : m) << BigInt(k), d: 1n } : { n: neg ? -m : m, d: 1n << BigInt(-k) }; }
function b64(v) { const q = b64q(v), a = q.n < 0n ? -q.n : q.n, t = q.d === 1n ? a + '.0' : '(/ ' + a + ' ' + q.d + ')'; return q.n < 0n ? '(- ' + t + ')' : t; }
function encoder(M, { math = true, monitor = null, fp = false, safeIn = false, accel = null, bigStep = null, slot = false, rint = null } = {}) {
  // (Q_3): with --search accel (or accel: true), the loops of adapters/accel.cjs are steps of k rounds (not with a monitor
  // of a property: the requirement check reads each operation)
  if (accel === null) { const cur = require('./ic3ia.cjs').searchNow(); accel = !!(cur && cur.cti && cur.cti.accel); }
  const ACCEL = accel && !monitor && !fp ? require('./accel.cjs').loops(M) : { loops: [], skipped: [] }, ACC = ACCEL.loops;

  if (bigStep === null) { const cur = require('./ic3ia.cjs').searchNow(); bigStep = !!(cur && cur.cti && cur.cti.bigStep); }
  const BIG = !!bigStep && !monitor;
  if (rint && (BIG || monitor || fp || ACC.length)) throw new Unsupported('the binary64 interval with big-step, a monitor, fp or accel');
  const rnodes = new Map(); let rcur = null;
  if (rint) { const seen = new Set(), walk = (x) => { if (!x || typeof x !== 'object' || seen.has(x)) return; seen.add(x); if (x.kind === 'BinaryExpression' && ['+', '-', '*', '/'].includes(x.operator) && !rnodes.has(x)) rnodes.set(x, rnodes.size); for (const v of Object.values(x)) walk(v); }; walk(M); }
  const rname = (k, tag) => '|rerr#' + k + '#' + tag + '|', rdom = (x) => and(['(<= (- ' + rint.eps + ') ' + x + ')', '(<= ' + x + ' ' + rint.eps + ')']);
  const rfree = (tag) => (rint ? [...rnodes.values()].map((k) => [rname(k, tag), 'Real']) : []), rdoms = (tag) => (rint ? [...rnodes.values()].map((k) => rdom(rname(k, tag))) : []);
  const enums = Object.fromEntries(M.enums.map((e) => [e.name, (e.members || e.values || []).map((x) => (typeof x === 'string' ? x : x.name))]));
  const consts = Object.fromEntries(M.values.filter((v) => v.storage === 'const').map((v) => [v.name, v]));
  const vars = M.values.filter((v) => v.storage === 'var'), inputs = M.values.filter((v) => v.storage === 'input');
  for (const v of M.values) if (!['var', 'const', 'input'].includes(v.storage)) throw new Unsupported('a value of storage ' + v.storage);
  const clash = [...vars, ...inputs].filter((v) => /^(leaf|phase|micro|time|target)$/.test(v.name) || v.name.includes('|') || v.name.includes('~'));
  if (clash.length) throw new Unsupported('a value named like an internal key: ' + clash.map((v) => v.name).join(','));
  const states = new Map(M.states.map((s) => [s.name, s])), leaves = M.states.filter((s) => s.leaf).map((s) => s.name), leafIx = new Map(leaves.map((n, i) => [n, i]));
  const events = new Map(M.events.map((e) => [e.name, e])), limit = M.limits.microsteps;
  const timers = M.timers.map((t) => t.name).sort(byteOrder);

  const ownerOfT = new Map(M.timers.map((t) => [t.name, t.owner || null])), inside = (a, b) => a != null && b != null && (a === b || a.startsWith(b + '.'));
  const everywhere = new Set(); {
    const seen = new Map(), note = (blk, ctx) => { if (!blk) return; for (const q of blk.kind === 'Block' ? blk.statements : [blk]) if (q && q.kind === 'TimerStartStatement') { const t = q.timer.join('.'); seen.set(t, (seen.get(t) || 0) + 1); if (!inside(ctx, ownerOfT.get(t))) everywhere.add(t); } };
    for (const q of M.states) { note(q.entry, q.name); note(q.exit, q.name); }
    for (const tr of M.transitions) note(tr.action, tr.kind === 'internal' ? (tr.sourceKind === 'state' ? tr.source : null) : tr.target);
    const all = new Map(), walk = (x) => { if (!x || typeof x !== 'object') return; if (Array.isArray(x)) { x.forEach(walk); return; } if (x.kind === 'TimerStartStatement') { const t = x.timer.join('.'); all.set(t, (all.get(t) || 0) + 1); } for (const v of Object.values(x)) walk(v); };
    walk(M); for (const [t, n] of all) if ((seen.get(t) || 0) !== n) everywhere.add(t);
    for (const t of timers) if (!ownerOfT.get(t)) everywhere.add(t); }
  const timerScope = typeof process !== 'undefined' && process.env && process.env.SML_TIMER_SCOPE === '0' ? null : true;

  const timerMinDl = !(typeof process !== 'undefined' && process.env && process.env.SML_TIMER_MINDL === '0');
  const timersAt = (leaf) => (timerScope ? timers.filter((t) => everywhere.has(t) || inside(leaf, ownerOfT.get(t))) : timers);

  const slotName = new Map(), slotMembers = new Map(); let slots = timers;
  if (slot && timerScope) {
    // the colour of C-172 (greedy_proper, minimal: greedy_bound, clique_bound): the number of the timers outside t (an owner strictly
    // around t's, or the same owner and a name before); two timers of one colour have owners apart
    const groups = [], byColour = new Map(), scoped = timers.filter((t) => !everywhere.has(t));
    for (const t of timers) { if (everywhere.has(t)) { groups.push({ members: [t] }); continue; } const o = ownerOfT.get(t);
      const c = scoped.filter((u) => u !== t && (ownerOfT.get(u) === o ? byteOrder(u, t) < 0 : inside(o, ownerOfT.get(u)))).length;
      if (!byColour.has(c)) { const g = { members: [] }; byColour.set(c, g); groups.push(g); } byColour.get(c).members.push(t); }
    let k = 0; slots = groups.map((g) => { const n = g.members.length > 1 ? '~s' + k++ : g.members[0]; for (const u of g.members) slotName.set(u, n); slotMembers.set(n, g.members); return n; });
  }
  const SL = (t) => slotName.get(t) || t;
  for (const t of M.transitions) if (!['state', 'any', 'global', 'descendants'].includes(t.sourceKind)) throw new Unsupported('a source of kind ' + t.sourceKind);
  const sortOf = (t) => (t === 'bool' ? 'Bool' : t === 'real' ? (fp ? FP : 'Real') : 'Int');
  const ownOnly = new Set(); // functions only the own SMT takes (sqrt, sin, cos, tan, pow with any exponent): Z3 has no such names
  const strIds = new Map(), strList = [];
  const strId = (s) => { const k = String(s); if (strIds.has(k)) return strIds.get(k); const id = strList.length; strList.push(k); strIds.set(k, id); return id; };
  for (const v of [...M.values, ...M.events.flatMap((e) => e.parameters)]) if (!['bool', 'int', 'real', 'duration', 'string'].includes(v.type) && !enums[v.type]) throw new Unsupported('the type ' + v.type);
  const lit = (t, x) => { if (t === 'bool') return x ? 'true' : 'false'; if (t === 'real') return fp ? fpLit(x) : rint ? b64(x) : real(x); if (t === 'int' || t === 'duration') return int(x); if (t === 'string') return String(strId(x));
    const i = enums[t].indexOf(typeof x === 'string' ? x : x && x.member); if (i < 0) throw new Unsupported('an enum value ' + JSON.stringify(x)); return String(i); };
  const tdom = (t, x) => (t === 'real' && fp ? and(['(not (fp.isNaN ' + x + '))', '(not (fp.isInfinite ' + x + '))']) : enums[t] ? and(['(>= ' + x + ' 0)', '(< ' + x + ' ' + enums[t].length + ')']) : t === 'duration' ? '(>= ' + x + ' 0)' : t === 'int' && !math ? and(['(>= ' + x + ' (- ' + SAFE + '))', '(<= ' + x + ' ' + SAFE + ')']) : 'true');

  const tin = (t, x) => (safeIn && (t === 'int' || t === 'duration') ? and([tdom(t, x), '(>= ' + x + ' (- ' + SAFE + '))', '(<= ' + x + ' ' + SAFE + ')']) : tdom(t, x));
  // (proposal H stage 3): a monitor of a property of the requirement check: mon~ (the operation was the monitored event with its
  // condition true before it), rej~ (that event was rejected); both false after any other operation. They change nothing else
  // the other forms. monitor.kind 'response' (event_response: mon~, rej~, pre~X the values before the event that
  // require.expression reads as before.X; monitor.args the arguments of the event), 'forbid' (forbidden_transition: mon~ an accepted
  // operation taken where when held, by monitor.event or by any event or input), 'preserve' (preserve_until: act~ the trigger was seen
  // and not released, rl~ the operation was the release event accepted; act~ is updated at each commit as the F11.7 kernel does)
  const mk = monitor ? monitor.kind || 'response' : null;
  // require.code EVENT_UNHANDLED or EVENT_GUARD_REJECTED: rk~ (with rej~) says the rejection had no transition of the event from
  // the leaf (EVENT_UNHANDLED) rather than every guard false (EVENT_GUARD_REJECTED), as V53's resolution says (v53-engine.js resolve)
  const rkey = monitor && mk === 'response' && monitor.code && monitor.code !== 'OK';
  const mkeys = !monitor ? [] : mk === 'preserve' ? ['act~', 'rl~'] : ['mon~', 'rej~', ...(rkey ? ['rk~'] : []), ...(monitor.before || []).map((x) => 'pre~' + x)];
  const keys = ['leaf', 'phase', 'micro', 'time', 'target', ...vars.map((v) => v.name), ...inputs.map((v) => v.name), ...slots.flatMap((t) => ['run~' + t, 'dl~' + t]), ...mkeys];
  const sortKey = (k) => (k.startsWith('run~') || ['mon~', 'rej~', 'rk~', 'act~', 'rl~'].includes(k) ? 'Bool' : k.startsWith('dl~') || ['leaf', 'phase', 'micro', 'time', 'target'].includes(k) ? 'Int' : sortOf([...vars, ...inputs].find((v) => v.name === (k.startsWith('pre~') ? k.slice(4) : k)).type));
  const name = (k, tag) => '|' + k + '#' + tag + '|';
  const conf = (tag) => Object.fromEntries(keys.map((k) => [k, name(k, tag)]));
  const domain = (s) => and(['(>= ' + s.leaf + ' 0)', '(< ' + s.leaf + ' ' + leaves.length + ')', '(>= ' + s.phase + ' 0)', '(<= ' + s.phase + ' 3)', '(>= ' + s.micro + ' 0)', '(<= ' + s.micro + ' ' + limit + ')', '(>= ' + s.time + ' 0)', '(>= ' + s.target + ' ' + s.time + ')',
    // (① (b)): safeIn, the logical time within 0..2^53-1 us (prove does not count the end of the clock: the note clock of its answer)
    ...(safeIn ? ['(<= ' + s.time + ' ' + SAFE + ')'] : []),
    ...vars.map((v) => tdom(v.type, s[v.name])), ...inputs.map((v) => tin(v.type, s[v.name])), ...slots.map((t) => '(=> ' + s['run~' + t] + ' (>= ' + s['dl~' + t] + ' ' + s.time + '))')]);
  const arith = (r) => (math ? 'false' : or(['(> ' + r + ' ' + SAFE + ')', '(< ' + r + ' (- ' + SAFE + '))']));
  // (solver soundness report 2.6): in BigInt as ic3ia.cjs (before: Number, inexact above 2^53 us and written 1e+21 further up)
  const dur = (t) => { const m = /^(\d+)(us|ms|s|min)$/.exec(t); if (!m) throw new Unsupported('a duration ' + t); return String(BigInt(m[1]) * { us: 1n, ms: 1000n, s: 1000000n, min: 60000000n }[m[2]]); };
  // the type of an expression, as the language types it (a duration plus or minus a duration is a duration): needed for the failures
  // that depend on the type (EVAL_NEGATIVE_DURATION: a duration below 0, in every mode; it is not an overflow)
  let usesToReal = false;
  const ptypes = new Map(); for (const e of M.events) for (const q of e.parameters) { if (ptypes.has(q.name) && ptypes.get(q.name) !== q.type) throw new Unsupported('two event parameters ' + q.name + ' of different types'); ptypes.set(q.name, q.type); }
  const vtypes = new Map(M.values.map((v) => [v.name, v.type]));
  function typeOf(n, P) {
    const k = n.kind;
    if (k === 'Literal') return n.literalType;
    if (k === 'NameExpression') { const x = n.parts[0]; return Object.hasOwn(P, x) ? ptypes.get(x) : vtypes.get(x); }
    if (k === 'QualifiedNameExpression') return n.parts[0];
    if (k === 'UnaryExpression') return n.operator === 'NOT' ? 'bool' : typeOf(n.operand, P);
    if (k === 'CallExpression') return ['to_real', 'sqrt', 'sin', 'cos', 'tan', 'pow'].includes(n.callee) ? 'real' : ['floor', 'ceil', 'round'].includes(n.callee) ? 'int' : typeOf(n.args[0], P);
    if (k === 'BinaryExpression') return ['AND', 'OR', 'XOR', '<', '<=', '>', '>=', '==', '!='].includes(n.operator) ? 'bool' : typeOf(n.left, P);
    if (k === 'ConditionalExpression') return typeOf(n.consequent, P);
    return null; }
  // the value of an expression made of literals and consts only ({ n, d } a rational, d > 0), or null
  function constOf(n) {
    const k = n.kind, Q = (x) => { const t = String(x).trim(), m = /^(-?)(\d*)(?:\.(\d*))?$/.exec(t); if (!m) return null; const f = m[3] || '', nn = BigInt((m[1] ? '-' : '') + ((m[2] || '0') + f)), d = 10n ** BigInt(f.length); return { n: nn, d }; };
    const norm = (x) => { if (!x) return null; let g = x.n < 0n ? -x.n : x.n, h = x.d; while (h) [g, h] = [h, g % h]; g = g || 1n; return { n: x.n / g, d: x.d / g }; };
    if (k === 'Literal' && (n.literalType === 'int' || n.literalType === 'real')) return rint && n.literalType === 'real' ? b64q(n.value) : norm(Q(n.value));
    if (rint && k === 'NameExpression' && n.parts.length === 1 && consts[n.parts[0]] && consts[n.parts[0]].type === 'real') return b64q(consts[n.parts[0]].initial.value);
    if (k === 'NameExpression' && n.parts.length === 1 && consts[n.parts[0]] && ['int', 'real'].includes(consts[n.parts[0]].type)) return norm(Q(consts[n.parts[0]].initial.value));
    if (k === 'UnaryExpression' && n.operator === '-') { const x = constOf(n.operand); return x && { n: -x.n, d: x.d }; }
    if (k === 'BinaryExpression' && ['+', '-', '*'].includes(n.operator)) { if (rint && typeOf(n, {}) === 'real') return null; const x = constOf(n.left), y = constOf(n.right); if (!x || !y) return null;
      return norm(n.operator === '*' ? { n: x.n * y.n, d: x.d * y.d } : { n: n.operator === '+' ? x.n * y.d + y.n * x.d : x.n * y.d - y.n * x.d, d: x.d * y.d }); }
    return null; }
  // an expression: [term, the condition of an evaluation error]
  function expr(n, env, P) {
    if (!rint) return expr0(n, env, P);
    if (n.kind === 'CallExpression' && ['sqrt', 'sin', 'cos', 'tan', 'pow'].includes(n.callee)) throw new Unsupported('the function ' + n.callee + ' in the binary64 interval');
    const out = expr0(n, env, P);
    if (n.kind !== 'BinaryExpression' || !['+', '-', '*', '/'].includes(n.operator) || typeOf(n, P) !== 'real') return out;
    if (typeOf(n.left, P) !== typeOf(n.right, P)) throw new Unsupported('a real and an integer in one operation in the binary64 interval');
    if (!rnodes.has(n) || rcur == null) throw new Unsupported('a real operation outside an operation of the model (binary64 interval)');
    const [r, er] = out; return ['(+ ' + r + ' ' + rname(rnodes.get(n), rcur) + ')', or([er, '(> ' + r + ' ' + rint.B + ')', '(< ' + r + ' (- ' + rint.B + '))'])]; }
  function expr0(n, env, P) {
    const k = n.kind;
    if (k === 'Literal') { if (n.literalType === 'bool') return [n.value === true || n.value === 'true' ? 'true' : 'false', 'false']; if (n.literalType === 'real') { usesToReal = true; return [fp ? fpLit(n.value) : rint ? b64(n.value) : real(n.value), 'false']; }
      if (n.literalType === 'duration') return [typeof n.value === 'string' && !/^\d+$/.test(n.value) ? dur(n.value) : String(n.value), 'false']; if (n.literalType === 'int') return [int(n.value), 'false']; if (n.literalType === 'string') return [String(strId(n.value)), 'false']; throw new Unsupported('a literal ' + n.literalType); }
    if (k === 'NameExpression') { if (n.parts.length !== 1) throw new Unsupported('a name ' + n.parts.join('.')); const x = n.parts[0];
      if (Object.hasOwn(P, x)) return [P[x], 'false']; if (Object.hasOwn(env, x)) return [env[x], 'false']; if (consts[x]) return [lit(consts[x].type, consts[x].initial.value), 'false']; throw new Unsupported('a name ' + x); }
    if (k === 'QualifiedNameExpression') { const p = n.parts; if (p.length === 2 && enums[p[0]]) { const i = enums[p[0]].indexOf(p[1]); if (i >= 0) return [String(i), 'false']; } throw new Unsupported('a name ' + p.join('.')); }
    if (k === 'UnaryExpression') { const [a, e] = expr(n.operand, env, P); if (n.operator === 'NOT') return [not(a), e]; if (n.operator === '+') return [a, e]; if (n.operator === '-') return [fp && typeOf(n.operand, P) === 'real' ? '(fp.neg ' + a + ')' : '(- ' + a + ')', e]; throw new Unsupported('the operator ' + n.operator); }
    if (k === 'ConditionalExpression') {
      const [c, ec] = expr(n.test, env, P), [a, ea] = expr(n.consequent, env, P), [b, eb] = expr(n.alternate, env, P);
      return ['(ite ' + c + ' ' + a + ' ' + b + ')', or([ec, and([c, ea]), and([not(c), eb])])];
    }
    if (k === 'CallExpression') {
      if (n.callee === 'to_real' && n.args.length === 1) {
        if (fp) throw new Unsupported('the function to_real in binary64');
        usesToReal = true;
        const [a, ea] = expr(n.args[0], env, P);
        return ['(to_real ' + a + ')', ea];
      }
      if (n.callee === 'sqrt' && n.args.length === 1) {
        usesToReal = true;
        const [a, ea] = expr(n.args[0], env, P);
        if (fp) return ['(fp.sqrt RNE ' + a + ')', or([ea, '(fp.lt ' + a + ' (_ +zero 11 53))', '(fp.isNaN ' + a + ')'])];
        ownOnly.add('sqrt');
        return ['(sqrt ' + a + ')', or([ea, '(< ' + a + ' 0.0)'])];
      }
      if (['floor', 'ceil', 'round'].includes(n.callee) && n.args.length === 1) {
        if (fp) throw new Unsupported('the function ' + n.callee + ' in binary64');
        usesToReal = true;
        const [a, ea] = expr(n.args[0], env, P);
        let term;
        if (n.callee === 'floor') term = '(to_int ' + a + ')';
        else if (n.callee === 'ceil') term = '(- (to_int (- ' + a + ')))';
        else term = '(ite (>= ' + a + ' 0.0) (to_int (+ ' + a + ' 0.5)) (- (to_int (+ (- ' + a + ') 0.5))))';
        return [term, or([ea, arith(term)])];
      }
      if (['sin', 'cos', 'tan'].includes(n.callee) && n.args.length === 1) {
        if (fp) throw new Unsupported('the function ' + n.callee + ' in binary64');
        usesToReal = true;
        const [a, ea] = expr(n.args[0], env, P); ownOnly.add(n.callee);
        return ['(' + n.callee + ' ' + a + ')', ea];
      }
      if (n.callee === 'pow' && n.args.length === 2) {
        if (fp) throw new Unsupported('the function pow in binary64');
        usesToReal = true;
        const kv = constOf(n.args[1]);
        const [a, ea] = expr(n.args[0], env, P), tr = typeOf(n.args[0], P) === 'real';
        const ar = tr ? a : '(to_real ' + a + ')';
        if (kv && kv.d === 1n && kv.n >= 0n && kv.n <= 4n) {
          const p = Number(kv.n);
          if (p === 0) return ['1.0', ea];
          if (p === 1) return [ar, ea];
          let term = ar;
          for (let i = 1; i < p; i += 1) term = '(* ' + term + ' ' + ar + ')';
          return [term, ea];
        }
        if (kv && kv.d === 1n && kv.n >= -4n && kv.n <= -1n) {
          const p = Number(-kv.n);
          let denom = ar;
          for (let i = 1; i < p; i += 1) denom = '(* ' + denom + ' ' + ar + ')';
          return ['(/ 1.0 ' + denom + ')', or([ea, '(= ' + ar + ' 0.0)'])];
        }
        if (kv && kv.d === 2n && (kv.n === 1n || kv.n === 3n)) {
          const sq = '(sqrt ' + ar + ')'; ownOnly.add('sqrt');
          return [kv.n === 1n ? sq : '(* ' + ar + ' ' + sq + ')', or([ea, '(< ' + ar + ' 0.0)'])];
        }
        const [b, eb] = expr(n.args[1], env, P); ownOnly.add('pow');
        const br = typeOf(n.args[1], P) === 'real' ? b : '(to_real ' + b + ')';
        const domErr = or(['(and (= ' + ar + ' 0.0) (< ' + br + ' 0.0))', '(and (< ' + ar + ' 0.0) (not (= (to_real (to_int ' + br + ')) ' + br + ')))']);
        return ['(pow ' + ar + ' ' + br + ')', or([ea, eb, domErr])];
      }
      if (n.callee === 'abs' && n.args.length === 1) {
        const [a, ea] = expr(n.args[0], env, P), tr = typeOf(n.args[0], P) === 'real';
        if (fp && tr) return ['(fp.abs ' + a + ')', or([ea, '(fp.isNaN ' + a + ')'])];
        const z = tr ? '0.0' : '0', neg = '(- ' + a + ')';
        return ['(ite (>= ' + a + ' ' + z + ') ' + a + ' ' + neg + ')', or([ea, tr ? 'false' : arith(neg)])];
      }
      if (!['min', 'max'].includes(n.callee) || n.args.length < 2) throw new Unsupported('the function ' + n.callee);
      const fr = fp && typeOf(n.args[0], P) === 'real';
      let [acc, errAcc] = expr(n.args[0], env, P);
      for (let i = 1; i < n.args.length; i += 1) {
        const [b, eb] = expr(n.args[i], env, P);
        if (fr) {
          const z = '(_ +zero 11 53)', pick = '(ite (' + (n.callee === 'min' ? 'fp.leq' : 'fp.geq') + ' ' + acc + ' ' + b + ') ' + acc + ' ' + b + ')';
          acc = '(ite (and (fp.isZero ' + acc + ') (fp.isZero ' + b + ')) ' + z + ' ' + pick + ')';
          errAcc = or([errAcc, eb, '(fp.isNaN ' + acc + ')', '(fp.isNaN ' + b + ')']);
        } else {
          acc = '(ite (' + (n.callee === 'min' ? '<=' : '>=') + ' ' + acc + ' ' + b + ') ' + acc + ' ' + b + ')';
          errAcc = or([errAcc, eb]);
        }
      }
      return [acc, errAcc]; }
    if (k === 'BinaryExpression') { const op = n.operator, [a, ea] = expr(n.left, env, P);
      if (op === 'AND' || op === 'OR') { const [b, eb] = expr(n.right, env, P); // short circuit: the right side only when needed
        return op === 'AND' ? [and([a, b]), or([ea, and([not(ea), a, eb])])] : [or([a, b]), or([ea, and([not(ea), not(a), eb])])]; }

      if (op === 'XOR') { const [b, eb] = expr(n.right, env, P); return ['(not (= ' + a + ' ' + b + '))', or([ea, eb])]; }
      const [b, eb] = expr(n.right, env, P), e = or([ea, eb]);
      if (fp && (typeOf(n.left, P) === 'real' || typeOf(n.right, P) === 'real')) { // binary64 (C-38)
        if (typeOf(n.left, P) !== typeOf(n.right, P)) throw new Unsupported('a real and an integer in one operation in binary64');
        if (op === '+' || op === '-') { const r = '(' + (op === '+' ? 'fp.add' : 'fp.sub') + ' RNE ' + a + ' ' + b + ')'; return [r, or([e, '(fp.isInfinite ' + r + ')', '(fp.isNaN ' + r + ')'])]; }
        // * and / as V53 (binary64, round to nearest even); / by 0 EVAL_DIV_ZERO; a result not finite EVAL_NON_FINITE. In binary64
        // the operands may be any values (Z3 takes the products)
        if (op === '*' || op === '/') { const r = '(' + (op === '*' ? 'fp.mul' : 'fp.div') + ' RNE ' + a + ' ' + b + ')'; return [r, or([e, ...(op === '/' ? ['(fp.isZero ' + b + ')'] : []), '(fp.isInfinite ' + r + ')', '(fp.isNaN ' + r + ')'])]; }
        const F = { '>': 'fp.gt', '<': 'fp.lt', '>=': 'fp.geq', '<=': 'fp.leq', '==': 'fp.eq' }; if (F[op]) return ['(' + F[op] + ' ' + a + ' ' + b + ')', e]; if (op === '!=') return [not('(fp.eq ' + a + ' ' + b + ')'), e];
        throw new Unsupported('the operator ' + op + ' on reals in binary64'); }
      if (op === '+' || op === '-') { const r = '(' + op + ' ' + a + ' ' + b + ')'; return [r, or([e, typeOf(n, P) === 'real' ? 'false' : arith(r) /* reals do not stop at 2^53 in V53 */, typeOf(n, P) === 'duration' ? '(< ' + r + ' 0)' : 'false'])]; }

      if (op === '*' || op === '/' || op === '%') {
        const tl = typeOf(n.left, P), tr = typeOf(n.right, P);
        if (tl !== tr || !(tl === 'int' || tl === 'real') || (op === '/' && tl !== 'real') || (op === '%' && tl !== 'int')) throw new Unsupported('the operator ' + op + ' on ' + tl + ' and ' + tr);
        const kl = constOf(n.left), kr = constOf(n.right);
        if (op === '*') { /* (Q__設計案.md, approved): a product of two variables too; the own SMT linearizes it with lemmas (smt.cjs prodVar, nlRefine), Z3 takes it as NIA or NRA */ const r = '(* ' + a + ' ' + b + ')'; return [r, or([e, tl === 'real' ? 'false' : arith(r)])]; }

        if (kr === null) {
          if (op === '/') return ['(/ ' + a + ' ' + b + ')', or([e, '(= ' + b + ' 0.0)'])];
          const ab = '(ite (>= ' + b + ' 0) ' + b + ' (- ' + b + '))';
          return ['(ite (>= ' + a + ' 0) (mod ' + a + ' ' + ab + ') (- (mod (- ' + a + ') ' + ab + ')))', or([e, '(= ' + b + ' 0)'])]; }
        if (kr.n === 0n) return [tl === 'real' ? '0.0' : '0', 'true']; // EVAL_DIV_ZERO whenever it is evaluated
        if (op === '/') { const num = (x) => (x < 0n ? '(- ' + (-x) + '.0)' : x + '.0'); return ['(* ' + a + ' ' + (kr.n === 1n ? num(kr.d) : '(/ ' + num(kr.d) + ' ' + num(kr.n) + ')') + ')', e]; } // a / (n/d) = a * (d/n)
        const c = kr.n < 0n ? -kr.n : kr.n; // a % c: the remainder with the sign of a (BigInt %); |c| only matters
        return ['(ite (>= ' + a + ' 0) (mod ' + a + ' ' + c + ') (- (mod (- ' + a + ') ' + c + ')))', e]; }
      const C = { '>': '>', '<': '<', '>=': '>=', '<=': '<=', '==': '=' }; if (C[op]) return ['(' + C[op] + ' ' + a + ' ' + b + ')', e]; if (op === '!=') return [not(eq(a, b)), e];
      throw new Unsupported('the operator ' + op); }
    throw new Unsupported('an expression ' + k);
  }
  function block(b, env, P) { let err = 'false'; if (!b) return [env, err]; env = { ...env };
    for (const s of b.kind === 'Block' ? b.statements : [b]) {
      if (s.kind === 'AssignmentStatement') { const [v, e] = expr(s.expression, env, P); err = or([err, and([not(err), e])]); env[s.target] = v; }
      else if (s.kind === 'TimerStartStatement') { const t = SL(s.timer.join('.')), [v, e] = expr(s.duration, env, P); err = or([err, and([not(err), e])]); env['run~' + t] = 'true'; env['dl~' + t] = '(+ ' + env.time + ' ' + v + ')';   }
      else if (s.kind === 'TimerCancelStatement') { const t = SL(s.timer.join('.')); env['run~' + t] = 'false'; env['dl~' + t] = '0'; }
      else throw new Unsupported('a statement ' + s.kind); }
    return [env, err]; }
  const path = (n) => { const o = []; while (n != null) { o.unshift(n); n = states.get(n).parent; } return o; };
  function exitState(n, env, P) { const [e2, err] = block(states.get(n).exit, env, P); const e3 = { ...e2 }; for (const t of timers) if (t.startsWith(n + '.')) { e3['run~' + SL(t)] = 'false'; e3['dl~' + SL(t)] = '0'; } return [e3, err]; }
  const childOf = (n) => { const c = states.get(n).initialChild; return c == null ? null : states.has(c) ? c : n + '.' + c; };
  function fire(t, leaf, env, P) {
    if (t.kind === 'internal') { const [e2, err] = block(t.action, env, P); return [leaf, e2, err]; }
    const lp = leaf.split('.'), sp = t.sourceKind === 'state' ? t.source.split('.') : lp, tp = t.target.split('.'); let c = 0;
    while (c < sp.length && c < tp.length && sp[c] === tp[c]) c += 1; if (c === sp.length) c -= 1; const bd = Math.max(0, c); let err = 'false', e;
    for (let d = lp.length; d > bd; d -= 1) { [env, e] = exitState(lp.slice(0, d).join('.'), env, P); err = or([err, e]); }
    [env, e] = block(t.action, env, P); err = or([err, e]);
    for (let d = bd + 1; d <= tp.length; d += 1) { [env, e] = block(states.get(tp.slice(0, d).join('.')).entry, env, P); err = or([err, e]); }
    let target = tp.join('.'); for (let ch = childOf(target); ch; ch = childOf(target)) { target = ch; [env, e] = block(states.get(target).entry, env, P); err = or([err, e]); }
    return [target, env, err]; }
  function invariants(leaf, env) { let ok = 'true', err = 'false'; for (const n of path(leaf)) { const iv = states.get(n).invariant; if (iv) { const [v, e] = expr(iv, env, {}); ok = and([ok, v]); err = or([err, e]); } } return [ok, err]; }
  const matches = sourceMatches;
  const trig = (t) => (t.triggerKind === 'event' ? 'event:' + t.trigger : t.triggerKind === 'auto' || t.trigger === 'auto' ? 'auto' : 'timeout:' + t.trigger.slice('timeout('.length, -1));
  function choose(leaf, tg, env, P) { // [[transition, chosen]], none, failure (a guard error, a tie)
    const cs = M.transitions.filter((t) => trig(t) === tg && matches(t, leaf)); if (!cs.length) return [[], 'true', 'false'];
    let gerr = 'false'; const g = cs.map((t) => { if (!t.guard) return [t, 'true']; const [v, e] = expr(t.guard, env, P); gerr = or([gerr, e]); return [t, v]; });
    let fl = gerr; const out = [];
    for (const [t, en] of g) { const higher = g.filter(([u]) => rcmp(u.rank, t.rank) > 0).map(([, x]) => x), tie = g.filter(([u]) => u !== t && rcmp(u.rank, t.rank) === 0).map(([, x]) => x);
      let c = and([not(gerr), en, not(or(higher))]); if (tie.length) { fl = or([fl, and([c, or(tie)])]); c = and([c, not(or(tie))]); } out.push([t, c]); }
    return [out, and([not(gerr), not(or(g.map(([, x]) => x)))]), fl]; }
  const same = (s, s2, env) => and(keys.map((k) => eq(s2[k], Object.hasOwn(env, k) ? env[k] : s[k])));
  // the leaves with automatic transitions; depth 1: every automatic transition leads (not internal) to leaves without any
  const autoOf = new Map(leaves.map((l) => [l, M.transitions.filter((t) => trig(t) === 'auto' && matches(t, l))]));
  const hasAuto = (l) => autoOf.get(l).length > 0;
  const landing = (t) => { if (t.kind === 'internal' || !t.target) return null; let x = t.target; for (let ch = childOf(x); ch; ch = childOf(x)) x = ch; return x; };
  const depth1 = (l) => hasAuto(l) && autoOf.get(l).every((t) => { const x = landing(t); return x != null && leafIx.has(x) && !hasAuto(x); });
  const inline = (l) => BIG && (!hasAuto(l) || depth1(l));
  const noAutoOp = BIG && leaves.every((l) => !hasAuto(l) || depth1(l)) && !hasAuto((() => { let x = M.initial; for (let ch = childOf(x); ch; ch = childOf(x)) x = ch; return x; })());
  // the end of a step that leads to leaf nl with the values e2 in phase AUTO (toward a commit) or AUTO_ADV (toward the advance): as the
  // small steps after it would (the automatic transitions of nl, at most one when depth 1, then the commit with the invariants, or ADV)
  function settle(ok, bad, s, s2, guard, nl, e2, ph, m, label, mon) {
    const time = Object.hasOwn(e2, 'time') ? e2.time : s.time;
    const done = (l, e, mm, lab, g) => { if (ph === AUTO) { const [iok, ie] = invariants(l, e); bad(and([g, or([ie, not(iok)])]), 'invariant:' + lab);
        ok(l, and([g, iok, not(ie), same(s, s2, { ...e, leaf: String(leafIx.get(l)), phase: String(IDLE), micro: '0', target: Object.hasOwn(e, 'time') ? e.time : time, ...mon })]), lab); }
      else ok(l, and([g, same(s, s2, { ...e, leaf: String(leafIx.get(l)), phase: String(ADV), micro: mm, ...mon })]), lab); };
    if (!hasAuto(nl)) { done(nl, e2, m, label, guard); return; }
    const [cs, none, fl] = choose(nl, 'auto', e2, {}); bad(and([guard, fl]), 'guard:auto:' + label);
    for (const [t, c] of cs) { const [nl2, e3, fe] = fire(t, nl, e2, {}), m2 = '(+ ' + m + ' 1)', over = '(> ' + m2 + ' ' + limit + ')';
      bad(and([guard, c, or([fe, over])]), 'action or micro-steps:' + t.id); done(nl2, e3, m2, label + '>' + t.id, and([guard, c, not(fe), not(over)])); }
    done(nl, e2, m, label, and([guard, none])); }
  const whenOn = (c) => (monitor && monitor.when ? (monitor.when.ast ? onConf(monitor.when, c) : (() => { const [v, e] = expr(monitor.when, withIns(c, monitor.ins), {}); return and([not(e), v]); })()) : 'true');
  const ptypeOf = (ev, k) => { const q = events.get(ev).parameters.find((x) => x.name === k); if (!q) throw new Unsupported('the argument ' + ev + '.' + k); return q.type; };

  function micro(s, s2, op, sel = {}) {
    rcur = op.rerr == null ? null : op.rerr;
    const oks = [], rejs = [], bads = [], base = { ...s };
    for (const leaf of leaves) { if (sel.from != null && leafIx.get(leaf) !== sel.from) continue;
      // (compose.cjs): sel.byTo / sel.badBy collect the parts of the step by the leaf it ends in and the failures by the leaf it starts in,
      // in one call (the whole step is the or of the parts of every leaf: the same as without them)
      const ok = (nl, t, lab) => { if (sel.byTo) { const k = leafIx.get(nl == null ? leaf : nl); (sel.byTo[k] || (sel.byTo[k] = [])).push(t); } if (sel.to == null || leafIx.get(nl == null ? leaf : nl) === sel.to) { oks.push(t); if (sel.each) sel.each('step', lab, leaf, t); } };
      const bad = (t, lab) => { if (sel.noBad) return; bads.push(t); if (sel.badBy) { const k = leafIx.get(leaf); (sel.badBy[k] || (sel.badBy[k] = [])).push(t); } if (sel.each) sel.each('bad', lab, leaf, t); };
      const here = eq(s.leaf, leafIx.get(leaf));
      if (op.kind === 'event') { const env = { ...base, ...(op.inputs || {}) }, idle = and([here, eq(s.phase, IDLE)]), [cs, none, fl] = choose(leaf, 'event:' + op.event, env, op.params);
        // the monitor: the condition read before the event (the committed configuration, as the F11.7 kernel reads it)
        let mon = {}; if (monitor) {
          if (mk === 'preserve') mon = { 'rl~': op.event === monitor.release ? 'true' : 'false' };
          else { const hit = mk === 'forbid' ? !monitor.event || op.event === monitor.event : op.event === monitor.event; let mv = 'false';
            if (hit) { const cs0 = [whenOn(base)]; for (const [k, x] of Object.entries(monitor.args || {})) cs0.push(eq(op.params[k], lit(ptypeOf(op.event, k), x))); mv = and(cs0); }
            mon = { 'mon~': mv, 'rej~': 'false', ...Object.fromEntries((monitor.before || []).map((x) => ['pre~' + x, base[x]])) };
            // with another code than OK, the rejection is read as the kernel reads it: the values after are the committed ones
            // (before.X = X), and rk~ the kind of the rejection
            if (mk === 'response' && op.event === monitor.event) ok(null, and([idle, none, mv, same(s, s2, { 'mon~': 'false', 'rej~': 'true', ...(rkey ? { 'rk~': cs.length ? 'false' : 'true', ...Object.fromEntries((monitor.before || []).map((x) => ['pre~' + x, base[x]])) } : {}) })]), 'reject:' + op.event); } }
        rejs.push(and([idle, none])); bad(and([idle, fl]), 'guard:' + op.event);
        for (const [t, c] of cs) { const [nl, e2, fe] = fire(t, leaf, env, op.params); bad(and([idle, c, fe]), 'action:' + t.id); if (inline(nl)) settle(ok, bad, s, s2, and([idle, c, not(fe)]), nl, e2, AUTO, '1', t.id, mon); else ok(nl, and([idle, c, not(fe), same(s, s2, { ...e2, leaf: String(leafIx.get(nl)), phase: String(AUTO), micro: '1', ...mon })]), t.id); } }
      else if (op.kind === 'accel') { const l = ACC[op.loop]; if (leaf !== l.leaf) continue;
        // k rounds of the loop from the committed configuration: the guard at the first round (x) and at the last (x + (k - 1) d),
        // the invariants after the first and after the last (all convex: so at every round between); the numbers moved by k d, the values
        // the action sets to constants set, the rest the same; then phase AUTO (, below)
        const k = op.k, typeOf = (x) => vars.find((v) => v.name === x).type, idle = and([here, eq(s.phase, IDLE)]);
        const at = (j) => { const env = { ...base }; for (const [x, d] of Object.entries(l.delta)) { const r = sortOf(typeOf(x)) === 'Real'; env[x] = '(+ ' + s[x] + ' (* ' + (r ? real(d) : int(d)) + ' ' + (r ? '(to_real ' + j + ')' : j) + '))'; } return env; };
        const holds = (e, env) => { if (!e) return 'true'; const [v, er] = expr(e, env, {}); return and([v, not(er)]); };
        const c1 = at('1'), cl = at('(- ' + k + ' 1)'), ck = at(k), end = {}; for (const x of Object.keys(l.delta)) end[x] = ck[x];
        for (const [x, e] of Object.entries(l.sets)) { const [v, er] = expr(e, base, {}); if (er !== 'false') { end[x] = null; break; } end[x] = v; }
        if (Object.values(end).includes(null)) continue;

        const g = and([idle, holds(l.guard, base), holds(l.guard, cl), ...l.invariants.flatMap((iv) => [holds(iv, c1), holds(iv, cl)]), ...Object.keys(l.delta).map((x) => tdom(typeOf(x), ck[x]))]);
        if (inline(leaf)) settle(ok, bad, s, s2, g, leaf, { ...base, ...end }, AUTO, '1', 'accel:' + l.transition, {});
        else ok(null, and([g, same(s, s2, { ...end, phase: String(AUTO), micro: '1' })]), 'accel:' + l.transition); }
      else if (op.kind === 'set' || op.kind === 'advance') { const idle = and([here, eq(s.phase, IDLE)]), mon = !monitor ? {} : mk === 'preserve' ? { 'rl~': 'false' } : { 'mon~': mk === 'forbid' && !monitor.event && op.kind === 'set' ? whenOn(base) : 'false', 'rej~': 'false' };
        if (op.kind === 'set' && inline(leaf)) settle(ok, bad, s, s2, idle, leaf, { ...base, ...op.inputs }, AUTO, '0', 'set', mon);
        else ok(null, and([idle, same(s, s2, op.kind === 'set' ? { ...op.inputs, phase: String(AUTO), micro: '0', ...mon } : { target: '(+ ' + s.time + ' ' + op.d + ')', phase: String(ADV), micro: '0', ...mon })]), op.kind); }
      else if (op.kind === 'auto') {
        for (const [ph, after] of [[AUTO, IDLE], [AUTO_ADV, ADV]]) { const at = and([here, eq(s.phase, ph)]), [cs, none, fl] = choose(leaf, 'auto', base, {}); bad(and([at, fl]), 'guard:auto');
          for (const [t, c] of cs) { const [nl, e2, fe] = fire(t, leaf, base, {}), over = '(> (+ ' + s.micro + ' 1) ' + limit + ')';
            bad(and([at, c, or([fe, over])]), 'action or micro-steps:' + t.id); ok(nl, and([at, c, not(fe), not(over), same(s, s2, { ...e2, leaf: String(leafIx.get(nl)), micro: '(+ ' + s.micro + ' 1)' })]), t.id); }
          if (after === IDLE) { const [iok, ie] = invariants(leaf, base); bad(and([at, none, or([ie, not(iok)])]), 'invariant');
            // preserve_until: at the commit, active = (active and not released) or the trigger on the committed configuration
            const act = mk === 'preserve' ? { 'act~': or([and([s['act~'], not(s['rl~'])]), onConf(monitor.trigger, base)]), 'rl~': 'false' } : {};
            ok(null, and([at, none, iok, not(ie), same(s, s2, { phase: String(IDLE), micro: '0', target: s.time, ...act })]), 'commit'); }
          else ok(null, and([at, none, same(s, s2, { phase: String(ADV) })]), 'automatic transitions done (advance)'); } }
      else if (op.kind === 'tick') { const at = and([here, eq(s.phase, ADV)]), due = timersAt(leaf).map((t) => [t, and([s['run~' + SL(t)], '(<= ' + s['dl~' + SL(t)] + ' ' + s.target + ')'])]);
        const md = op.minDl && due.length >= 3 ? op.minDl : null, mdGuard = md ? and(due.map(([u, dd]) => '(=> ' + dd + ' (<= ' + md + ' ' + s['dl~' + SL(u)] + '))')) : 'true';
        due.forEach(([t, d], i) => { const earlier = md ? due.slice(0, i).map(([u, dd]) => and([dd, eq(s['dl~' + SL(u)], md)])) : due.filter(([u], j) => u !== t).map(([u, dd]) => and([dd, or(['(< ' + s['dl~' + SL(u)] + ' ' + s['dl~' + SL(t)] + ')', due.findIndex(([w]) => w === u) < i ? eq(s['dl~' + SL(u)], s['dl~' + SL(t)]) : 'false'])]));
          const first = md ? and([at, d, mdGuard, eq(s['dl~' + SL(t)], md), not(or(earlier))]) : and([at, d, not(or(earlier))]), env = { ...base, time: s['dl~' + SL(t)], ['run~' + SL(t)]: 'false', ['dl~' + SL(t)]: '0' }, [cs, none, fl] = choose(leaf, 'timeout:' + t, env, {});
          // prototype (compose): sel.noEarlier leaves out of the failures that no other timer is due earlier (a weaker failure, so
          // an unsat of it is an unsat of the failure); the steps keep it
          const firstB = sel.noEarlier ? and([at, d]) : first;
          bad(and([firstB, or([none, fl])]), 'timeout:' + t);
          for (const [tr, c] of cs) { const [nl, e2, fe] = fire(tr, leaf, env, {}), over = '(> (+ ' + s.micro + ' 1) ' + limit + ')';
            bad(and([firstB, c, or([fe, over])]), 'action or micro-steps:' + tr.id); if (inline(nl)) settle(ok, bad, s, s2, and([first, c, not(fe), not(over)]), nl, e2, AUTO_ADV, '(+ ' + s.micro + ' 1)', tr.id, {}); else ok(nl, and([first, c, not(fe), not(over), same(s, s2, { ...e2, leaf: String(leafIx.get(nl)), phase: String(AUTO_ADV), micro: '(+ ' + s.micro + ' 1)' })]), tr.id); } });
        if (inline(leaf)) settle(ok, bad, s, s2, and([at, not(or(due.map(([, d]) => d)))]), leaf, { ...base, time: s.target }, AUTO, s.micro, 'the time reaches the target', {});
        else ok(null, and([at, not(or(due.map(([, d]) => d))), same(s, s2, { time: s.target, phase: String(AUTO) })]), 'the time reaches the target'); }
    }
    if (sel.noJoin) return { ok: null, rej: null, bad: null }; // prototype: the caller reads sel.byTo / sel.badBy only
    return { ok: or(oks), rej: and([or(rejs), same(s, s2, monitor && mk !== 'preserve' ? { 'mon~': 'false' } : {})]), bad: or(bads) }; }
  // the operations (micro-steps) from a configuration, each with its free arguments: [{op, free: [[name, sort]], dom}]
  function ops(tag) {
    const out = [], ni = (t) => Object.fromEntries(inputs.map((v) => [v.name, '|in#' + v.name + '#' + t + '|'])), nfree = (o) => inputs.map((v) => [o[v.name], sortOf(v.type)]), ndom = (o) => and(inputs.map((v) => tin(v.type, o[v.name])));
    for (const e of M.events) { const P = Object.fromEntries(e.parameters.map((q) => [q.name, '|arg#' + e.name + '.' + q.name + '#' + tag + '|'])), pf = e.parameters.map((q) => [P[q.name], sortOf(q.type)]), pd = and(e.parameters.map((q) => tin(q.type, P[q.name])));
      out.push({ op: { kind: 'event', event: e.name, params: P, inputs: null }, free: pf, dom: pd });
      if (inputs.length) { const I = ni(e.name + tag); out.push({ op: { kind: 'event', event: e.name, params: P, inputs: I }, free: [...pf, ...nfree(I)], dom: and([pd, ndom(I)]) }); } }
    if (inputs.length) { const I = ni('set' + tag); out.push({ op: { kind: 'set', inputs: I }, free: nfree(I), dom: ndom(I) }); }
    if (timers.length) { const d = '|adv#' + tag + '|'; out.push({ op: { kind: 'advance', d }, free: [[d, 'Int']], dom: '(>= ' + d + ' 0)' }); }
    if (!noAutoOp) out.push({ op: { kind: 'auto' }, free: [], dom: 'true' }); if (timers.length) { if (timerMinDl) { const md = '|mindl#' + tag + '|'; out.push({ op: { kind: 'tick', minDl: md }, free: [[md, 'Int']], dom: 'true' }); } else out.push({ op: { kind: 'tick' }, free: [], dom: 'true' }); }
    ACC.forEach((l, i) => { const k = '|acc#' + i + '#' + tag + '|'; out.push({ op: { kind: 'accel', loop: i, event: l.event, transition: l.transition, k }, free: [[k, 'Int']], dom: '(>= ' + k + ' 1)' }); });
    if (rint) out.forEach((o, i) => { const t = tag + '.' + i; o.op.rerr = t; o.free = [...o.free, ...rfree(t)]; o.dom = and([o.dom, ...rdoms(t)]); });
    return out; }
  function start(s) { // the start: initial values, any inputs of their types, the initial path entered, then AUTO
    let env = Object.fromEntries(vars.map((v) => [v.name, lit(v.type, v.initial.value)])); const free = [...rfree('init')], dom = [...rdoms('init')]; rcur = rint ? 'init' : null;
    for (const v of inputs) { const x = '|init#' + v.name + '|'; env[v.name] = x; free.push([x, sortOf(v.type)]); dom.push(tin(v.type, x)); }
    env.time = '0'; env.target = '0'; for (const t of slots) { env['run~' + t] = 'false'; env['dl~' + t] = '0'; }
    let leaf = M.initial, err = 'false', e; for (const n of path(leaf)) { [env, e] = block(states.get(n).entry, env, {}); err = or([err, e]); }
    for (let ch = childOf(leaf); ch; ch = childOf(leaf)) { leaf = ch; [env, e] = block(states.get(leaf).entry, env, {}); err = or([err, e]); }
    env.leaf = String(leafIx.get(leaf)); env.phase = String(AUTO); env.micro = '0';
    // the initial leaf without automatic transitions commits at once: its invariants are a failure of the start
    // C-150 (math/SML_C_BigStep_Compression.lean) proposed start.ok and not start.err here; not taken: IC3ia and the graph
    // certificate find the failure of the start as start.ok and start.err (the free inputs shared), so it would hide it
    if (BIG && !hasAuto(leaf)) { const [iok, ie] = invariants(leaf, env); err = or([err, and([not(err), or([ie, not(iok)])])]); env.phase = String(IDLE); }
    if (monitor) { for (const k of mkeys) env[k] = k.startsWith('pre~') ? env[k.slice(4)] : 'false'; if (mk === 'forbid' && monitor.startCounts) env['mon~'] = 'true'; }
    return { ok: and([...dom, ...keys.map((k) => eq(s[k], env[k]))]), err: and([...dom, err]), free }; }
  // an expression of the model (an AST) on a configuration: [term, the condition of an evaluation error]
  const inLeaf = (c, st) => or(leaves.filter((l) => l === st || l.startsWith(st + '.')).map((l) => eq(c.leaf, String(leafIx.get(l)))));
  const withIns = (c, ins) => ({ ...c, ...Object.fromEntries((ins || []).map(([n, st]) => [n, inLeaf(c, st)])) });
  const exprAt = (n, c, ins) => expr(n, withIns(c, ins), {});
  // an expression of the property ({ ast, ins, before }) on a configuration; its value true only without an evaluation error
  function onConf(x, c) { if (!x) return 'true'; const env = withIns(c, x.ins); for (const v of x.before || []) env['SMLB_' + v] = c['pre~' + v]; const [v, e] = expr(x.ast, env, {}); return and([not(e), v]); }
  return { bigStep: BIG, noAutoOp, accel: ACCEL, keys, sortKey, conf, domain, micro, ops, start, leaves, enums, strList, ownOnly, constOf, vars, inputs, timers: slots, timerNames: timers, slotMembers: slotMembers.size && slots !== timers ? slotMembers : null, slotOf: SL, ownerOfTimer: (t) => ownerOfT.get(t) || null, timersAt, exprAt, onConf, inLeaf, leafIx, get hasReal() { return usesToReal || require('./uses-reals.cjs')(M); } };
}

module.exports = {
  IDLE, AUTO, ADV, AUTO_ADV, SAFE, fail, utf8, byteOrder, Unsupported,
  sourceMatches, and, or, not, eq, int, real, rcmp, FP, fpLit, fpValue,
  unslot, slotOn, encoder,
};

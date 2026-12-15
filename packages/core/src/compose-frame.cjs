'use strict';

function make({ Checker, parse, show, byLeaf }) {
// prototype, principle 26: one solve per shape of question. A question of the certificate (hyps => goal, about the step s -> t)
// is made leaf-free (leaf#a := s, leaf#b := t, simplified) and renamed: the timers of the anchor member (that of t, else of s) and of the
// members just before and after it become roles @0, @-1, @1; the numbers n-1, n, n+1 (n the number in the anchor's name) become
// |k@-1| |k@0| |k@1| with k@-1 = k@0 - 1, k@1 = k@0 + 1. The renamed question is unsat for every k only if each question it came from is
// (each is the renamed one with the roles and the k put back), so an unsat of the renamed question, checked from its record, answers them all
const isNum = (x) => typeof x === 'string' && /^-?\d+$/.test(x);
function simp(x, sub) {
  if (!Array.isArray(x)) return sub.has(x) ? sub.get(x) : x;
  const op = x[0], a = x.slice(1).map((y) => simp(y, sub));
  const B = (v) => (v ? 'true' : 'false'), N = (y) => (isNum(y) ? Number(y) : null);
  switch (op) {
    case 'and': { const y = []; for (const z of a) { if (z === 'false') return 'false'; if (z === 'true') continue; if (Array.isArray(z) && z[0] === 'and') y.push(...z.slice(1)); else y.push(z); } return !y.length ? 'true' : y.length === 1 ? y[0] : ['and', ...y]; }
    case 'or': { const y = []; for (const z of a) { if (z === 'true') return 'true'; if (z === 'false') continue; if (Array.isArray(z) && z[0] === 'or') y.push(...z.slice(1)); else y.push(z); } return !y.length ? 'false' : y.length === 1 ? y[0] : ['or', ...y]; }
    case 'not': return a[0] === 'true' ? 'false' : a[0] === 'false' ? 'true' : ['not', a[0]];
    case '=>': return a[0] === 'false' || a[1] === 'true' ? 'true' : a[0] === 'true' ? a[1] : a[1] === 'false' ? simp(['not', a[0]], sub) : ['=>', ...a];
    case 'ite': if (a[0] === 'true') return a[1]; if (a[0] === 'false') return a[2]; return ['ite', ...a];
    case '<=': case '>=': case '<': case '>': case '=': { const [p, q] = a.map(N); if (a.length === 2 && p != null && q != null) return B(op === '<=' ? p <= q : op === '>=' ? p >= q : op === '<' ? p < q : op === '>' ? p > q : p === q);
      if (op === '=' && a.length === 2 && a[0] === a[1]) return 'true'; if (op === '=' && a.length === 2 && (a[0] === 'true' || a[0] === 'false') && (a[1] === 'true' || a[1] === 'false')) return B(a[0] === a[1]); return [op, ...a]; }
    case '+': if (a.every((y) => N(y) != null)) return String(a.reduce((p, q) => p + Number(q), 0)); return [op, ...a];
    case '-': if (a.every((y) => N(y) != null)) return String(a.length === 1 ? -Number(a[0]) : Number(a[0]) - Number(a[1])); return [op, ...a];
    default: return [op, ...a];
  }
}
// F: the fold of compose.cjs (classes, classOf, top); E the encoder; s, t leaves
function makeCanon(E, F, indexVars = new Set()) {
  const leafA = E.conf('a').leaf, leafB = E.conf('b').leaf, num = (p) => { const m = /(\d+)$/.exec(p); return m ? Number(m[1]) : null; };
  const timerRe = /^\|(run|dl)~(.+)#([ab])\|$/, memo = new Map(), pm = new Map(), parseM = (x) => { let y = pm.get(x); if (!y) { y = parse(x); pm.set(x, y); } return y; };
  const canon = function canon(texts, s, t, far = null) {
    const sub = new Map([[leafA, String(s)], [leafB, String(t)]]);
    const ls = E.leaves[t], lt = E.leaves[s]; let anchor = F.top(ls); if (F.classOf.get(anchor) == null) anchor = F.top(lt); const ci = F.classOf.get(anchor);
    const ren = new Map(), decl = [];
    if (ci != null) { const g = F.members(ci), i = g.indexOf(anchor), n = num(anchor), roleOf = new Map();
      for (const d of [-1, 0, 1]) if (g[i + d]) roleOf.set(g[i + d], d); if (far && !roleOf.has(far) && F.classOf.get(far) === ci) roleOf.set(far, 'far');
      const strip = (x) => x.replace(/\d+/g, '#');
      // a timer or a member variable of a member (F.owned)
      const renAtom = (y) => { const o = F.owned(y); if (!o) return y; const top = o.top; if (!roleOf.has(top)) { if (F.classOf.get(top) != null) foreign = true; return y; } const z = '|' + o.kind + '~C' + ci + '@' + roleOf.get(top) + o.suffix + '#' + o.ab + '|'; orig.set(z, y); return z; };
      const nums = n == null ? new Map() : new Map([-1, 0, 1].map((d) => [String(n + d), '|k@' + d + '|']));
      let foreign = false, orig = new Map(); const all = new Map();
      const cmp = new Set(['=', '<=', '>=', '<', '>', 'distinct']);
      const hasIx = (x) => (Array.isArray(x) ? x.some(hasIx) : indexVars.has(x));
      const rn = (x, ix = false) => (Array.isArray(x) ? x.map((y) => rn(y, ix || (cmp.has(x[0]) && hasIx(x)))) : typeof x === 'string' && x[0] === '|' ? renAtom(x) : ix && nums.has(x) ? nums.get(x) : x);
      // a hypothesis loses its conjuncts (at and/or depth only) that name a member outside the window: weaker, so still sound
      const fx = (x) => { const was = foreign; foreign = false; rn(x); const f = foreign; foreign = was; return f; };
      const weaken = (x) => (Array.isArray(x) && (x[0] === 'and' || x[0] === 'or') ? simp([x[0], ...x.slice(1).map(weaken)], new Map()) : fx(x) ? 'true' : x);
      const out = [], foreignAt = []; let usesK = false;
      texts.forEach((x, i) => { const hyp = i < texts.length - 1, key = (hyp ? 'h' : 'g') + s + ',' + t + ',' + far + '\u0000' + x; let m = memo.get(key);
        if (!m) { let y = simp(parseM(x), sub); if (hyp) y = weaken(y); foreign = false; orig = new Map(); const z = show(rn(y)); const mine = [...orig];
          m = { z, foreign, k: z.includes('|k@'), orig: mine }; memo.set(key, m); }
        for (const [k, v] of m.orig) all.set(k, v); out.push(m.z); foreignAt.push(m.foreign); if (m.k) usesK = true; });
      const side = []; if (usesK) { for (const d of [-1, 0, 1]) decl.push('|k@' + d + '|'); side.push('(= |k@-1| (- |k@0| 1))', '(= |k@1| (+ |k@0| 1))'); }
      return { texts: out, foreign: foreignAt, side, ints: usesK ? decl : [], orig: all, shared: true };
    }
    return { texts: texts.map((x) => show(simp(parse(x), sub))), foreign: texts.map(() => false), side: [], ints: [], orig: new Map(), shared: false };
  };
  // the members of the window of (s, t), and the members of the class of its anchor a text names outside it
  canon.window = (s, t) => { let a = F.top(E.leaves[t]); if (F.classOf.get(a) == null) a = F.top(E.leaves[s]); const ci = F.classOf.get(a); if (ci == null) return null; const g = F.members(ci), i = g.indexOf(a); return { ci, set: new Set([g[i - 1], g[i], g[i + 1]].filter(Boolean)) }; };
  canon.outside = (text, w) => { const o = new Set(); for (const m of text.matchAll(/\|[^|]+\|/g)) { const x = F.owned(m[0]); if (x && F.classOf.get(x.top) != null && !w.set.has(x.top)) o.add(x.top); } return [...o].sort(); };
  return canon;
}
// (2): the renamed question built from pieces prepared once per (text, s, t). A prepared node knows the members outside the
// window it names (out) and its weakened form W (every literal naming one of them made true; and/or only, so a hypothesis only gets
// weaker). The question for the far member f takes W of every node that does not name f and walks only the nodes that do, so the work
// per question no longer grows with the size of the whole text (which grows with the number of parts).
const isList = Array.isArray, NONE = new Set();
function makeCanon2(E, F, indexVars = new Set()) {
  const leafA = E.conf('a').leaf, leafB = E.conf('b').leaf, num = (p) => { const m = /(\d+)$/.exec(p); return m ? Number(m[1]) : null; };
  const timerRe = /^\|(run|dl)~(.+)#([ab])\|$/, strip = (x) => x.replace(/\d+/g, '#'), cmp = new Set(['=', '<=', '>=', '<', '>', 'distinct']);
  const pm = new Map(), parseM = (x) => { let y = pm.get(x); if (!y) { y = parse(x); pm.set(x, y); } return y; };
  const winMemo = new Map(), prepMemo = new Map();
  // the window of (s, t): anchor, roles of its members, k numbers
  function win(s, t) { const key = s + ',' + t; let w = winMemo.get(key); if (w !== undefined) return w;
    let a = F.top(E.leaves[t]); if (F.classOf.get(a) == null) a = F.top(E.leaves[s]); const ci = F.classOf.get(a);
    if (ci == null) w = null; else { const g = F.members(ci), i = g.indexOf(a), n = num(a), roleOf = new Map(); for (const d of [-1, 0, 1]) if (g[i + d]) roleOf.set(g[i + d], d);
      w = { ci, roleOf, set: new Set(roleOf.keys()), nums: n == null ? new Map() : new Map([-1, 0, 1].map((d) => [String(n + d), '|k@' + d + '|'])), sub: new Map([[leafA, String(s)], [leafB, String(t)]]) }; }
    winMemo.set(key, w); return w; }
  // o = F.owned(id), a timer or a member variable; the sort of each role name of a variable is kept for its declaration
  const sorts = new Map(), keyOf = new Map(E.keys.map((k) => [E.conf('a')[k], k]).concat(E.keys.map((k) => [E.conf('b')[k], k])));
  const roleName = (w, o, role, id) => { const z = '|' + o.kind + '~C' + w.ci + '@' + role + o.suffix + '#' + o.ab + '|'; if (o.kind === 'v' && !sorts.has(z)) sorts.set(z, E.sortKey(keyOf.get(id))); return z; };
  const farOf = (y, f, w) => { if (typeof y !== 'string' || y[0] !== '|') return y; const o = F.owned(y); return o && o.top === f ? roleName(w, o, 'far', y) : y; };
  // window renaming of a tree, with the out set of each node; returns { x, out, W }
  function prep(x, w, ix = false) {
    if (!isList(x)) { if (typeof x === 'string' && x[0] === '|') { const m = F.owned(x); if (m) { const top = m.top;
          if (w.roleOf.has(top)) return { x: roleName(w, m, w.roleOf.get(top), x), out: NONE };
          if (F.classOf.get(top) === w.ci) return { x, out: new Set([top]) }; if (F.classOf.get(top) != null) return { x, out: new Set(['*' + top]) }; } return { x, out: NONE }; }
      return { x: ix && w.nums.has(x) ? w.nums.get(x) : x, out: NONE }; }
    const ix2 = ix || (cmp.has(x[0]) && hasIx(x));
    const kids = x.slice(1).map((y) => prep(y, w, ix2)); let out = NONE; for (const k of kids) if (k.out.size) { if (out === NONE) out = new Set(); for (const o of k.out) out.add(o); }
    return { op: x[0], kids, x: null, out };
  }
  const hasIx = (x) => (isList(x) ? x.some(hasIx) : indexVars.has(x));
  const tree = (n) => (n.op == null ? n.x : [n.op, ...n.kids.map(tree)]);
  // W: outside literals made true (and/or only)
  function W(n) { if (n.W !== undefined) return n.W; let r;
    if (!n.out.size) r = tree(n); else if (n.op === 'and' || n.op === 'or') r = simp([n.op, ...n.kids.map(W)], new Map()); else r = 'true';
    n.W = r; return r; }
  const shown = new WeakMap(), showM = (x) => { if (!isList(x)) return x; let y = shown.get(x); if (y === undefined) { y = show(x); shown.set(x, y); } return y; };
  function produce(n, f, w) {
    if (!n.out.has(f)) return W(n);
    if (n.op === 'and' || n.op === 'or') { if (!n.idx) { // the kids by the outside member they name, once per node
        n.idx = new Map(); n.stat = []; n.mixed = []; n.kids.forEach((k) => { if (!k.out.size) { const y = W(k); if (y !== 'true' || n.op === 'or') n.stat.push(y); return; }
          for (const o of k.out) { if (!n.idx.has(o)) n.idx.set(o, []); n.idx.get(o).push(k); } if (W(k) !== 'true') n.mixed.push(k); else (n.trueOut = n.trueOut || []).push(k); }); }
      // or: a kid that does not name f and weakens to true makes the whole or true
      if (n.op === 'or' && n.trueOut && n.trueOut.some((k) => !k.out.has(f))) return 'true';
      // the result depends only on what f's kids give (and which mixed kids f is in): built once per such key
      const fk = n.idx.get(f) || [], fo = fk.map((k) => produce(k, f, w)), mx = n.mixed.map((k) => (k.out.has(f) ? '1' : '0')).join('');
      const key = mx + '\u0001' + fo.map(showM).join('\u0001'); n.pm = n.pm || new Map(); let r = n.pm.get(key);
      if (r === undefined) { const xs = [...n.stat]; n.mixed.forEach((k) => { if (!k.out.has(f)) xs.push(W(k)); }); xs.push(...fo); r = simp([n.op, ...xs], new Map()); n.pm.set(key, r); }
      return r; }
    if (n.out.size > 1) return 'true';
    const r = (y) => (isList(y) ? y.map(r) : farOf(y, f, w));
    return r(tree(n));
  }
  // a hypothesis text prepared for (s, t)
  function prepared(x, s, t) { let inner = prepMemo.get(x); if (!inner) { inner = new Map(); prepMemo.set(x, inner); } const key = s + ',' + t; let p = inner.get(key); if (!p) { const w = win(s, t); p = prep(simp(parseM(x), w.sub), w); inner.set(key, p); } return p; }
  // the goal (not weakened): renamed with far f; foreign when it names any other member
  function goalOf(x, s, t, f) { const w = win(s, t), n = prep(simp(parseM(x), w.sub), w); let foreign = false; for (const o of n.out) if (o !== f) foreign = true;
    const r = (y) => (isList(y) ? y.map(r) : farOf(y, f, w));
    return { text: show(r(tree(n))), foreign }; }
  return { win, prepared, produce: (p, f, s, t) => showM(produce(p, f, win(s, t))), outOf: (p) => p.out, goalOf, sorts };
}
// prototype: the checks of compose.cjs cut by (source leaf, target leaf), with the frame:
// a lemma c, not trivial at s nor at t, with the same rest at s and t, whose variables every disjunct of the part (s,t) keeps
// (a top-level conjunct (= |x#b| |x#a|)), holds after the part because it held before. Only those (c,s,t) are not asked.
const and = (xs) => { const y = xs.filter((x) => x !== 'true'); return y.includes('false') ? 'false' : !y.length ? 'true' : y.length === 1 ? y[0] : '(and ' + y.join(' ') + ')'; };
const or = (xs) => { const y = xs.filter((x) => x !== 'false'); return y.includes('true') ? 'true' : !y.length ? 'false' : y.length === 1 ? y[0] : '(or ' + y.join(' ') + ')'; };
const conj = (x, o = []) => { if (Array.isArray(x) && x[0] === 'and') x.slice(1).forEach((y) => conj(y, o)); else o.push(x); return o; };
const ids = (x, o = new Set()) => { if (Array.isArray(x)) x.forEach((y) => ids(y, o)); else if (typeof x === 'string' && x[0] === '|') o.add(x); return o; };
class FrameChecker extends Checker {
  constructor(E, opts) {
    super(E, opts);
    const s = this.s, s2 = this.s2, keyOfB = new Map(E.keys.map((k) => [s2[k], k])), keyOfA = new Map(E.keys.map((k) => [s[k], k]));
    this.keyOfA = keyOfA; this.keyOfB = keyOfB;  this.st = { parts: 0, framed: 0, asked: 0 };
    const parts = new Map(); // t -> s -> { texts: [], keep: Set|null }
    for (const o of E.ops('p')) for (let l = 0; l < E.leaves.length; l++) { const byTo = {}; E.micro(s, s2, o.op, { from: l, byTo, noBad: true, noJoin: true });
      for (const [k, ts] of Object.entries(byTo)) { const t = Number(k); if (!parts.has(t)) parts.set(t, new Map()); const m = parts.get(t); if (!m.has(l)) m.set(l, { texts: [], keep: null });
        const P = m.get(l); P.texts.push(and([o.dom, or(ts)]));
        for (const d of ts) { const keep = new Set(); for (const c of conj(parse(d))) if (Array.isArray(c) && c[0] === '=' && c.length === 3 && keyOfB.get(c[1]) && s[keyOfB.get(c[1])] === c[2]) keep.add(keyOfB.get(c[1]));
          P.keep = P.keep == null ? keep : new Set([...P.keep].filter((x) => keep.has(x))); } } }
    this.parts = parts;
    if (opts.F) { // the index variables: set to the number of its member by a part from a leaf of every member of a class
      const F = opts.F, seen = new Map(), num = (p) => { const m = /(\d+)$/.exec(p); return m ? m[1] : null; };
      for (const [, m] of parts) for (const [l, P] of m) { const top = F.top(E.leaves[l]), ci = F.classOf.get(top); if (ci == null) continue; const n = num(top);
        for (const x of P.texts) for (const mm of x.matchAll(/\(= (\|[^|]+#b\|) (-?\d+)\)/g)) if (mm[2] === n) { const k = keyOfB.get(mm[1]); if (!k) continue; const key = ci + ' ' + k; if (!seen.has(key)) seen.set(key, new Set()); seen.get(key).add(top); } }
      const ix = new Set(); for (const [key, tops] of seen) { const [ci, k] = [Number(key.split(' ')[0]), key.slice(key.indexOf(' ') + 1)]; if (tops.size === F.members(ci).length) { ix.add(s[k]); ix.add(s2[k]); } }
      this.indexVars = ix; this.canon = makeCanon(E, F, ix); }
 for (const m of parts.values()) this.st.parts += m.size;
    this.leafRest = new Map(); this.reads = new Map();
  }
  info(c) { if (!this.leafRest.has(c)) { const L = byLeaf(this.E, c), r = new Map(); for (const [l, x] of L) { const k = show(x); r.set(l, k);
        if (!this.reads.has(k)) { const keys = new Set(); for (const v of ids(x)) { const q = this.keyOfA.get(v); keys.add(q == null ? '?' + v : q); } this.reads.set(k, keys); } }
      this.leafRest.set(c, r); }
    return this.leafRest.get(c); }
  framed(c, s, t, P) { const r = this.info(c); if (!r.has(s) || r.get(s) !== r.get(t)) return false; for (const k of this.reads.get(r.get(s))) if (k === 'leaf' ? s !== t : !P.keep.has(k)) return false; return true; }
  // the lemmas at s that share a variable with the goal (as at t) or with what the part writes; one round, no closure
  cone(hyps, goal, s, t, P) { const V = new Set(this.E.keys.filter((k) => !P.keep.has(k)));
    for (const c of goal) for (const k of this.reads.get(this.info(c).get(t))) V.add(k);
    return hyps.filter((c) => { for (const k of this.reads.get(this.info(c).get(s))) if (k !== 'leaf' && V.has(k)) return true; return false; }); }
  houdini(cands) {
    const st = { rounds: 0, asked: 0, contexts: 0, dropped: 0, framed: 0 }, S = new Map();
    for (const c of cands) { try { S.set(c, new Set(byLeaf(this.E, c).keys())); } catch { } }
    const I = this.fresh(); I.assert(I.parse(this.init)); let L = [];
    for (const c of S.keys()) { this.left(); I.push(); try { I.assert(I.parse('(not ' + c + ')')); st.asked++; if (I.check() === 'unsat') L.push(c); else st.dropped++; } finally { I.pop(); } }
    for (;;) { st.rounds++; const drop = new Set();
      for (const [t, m] of this.parts) { const atT = L.filter((c) => S.get(c).has(t)); if (!atT.length) continue;
        for (const [s, P] of m) { const list = atT.filter((c) => !drop.has(c) && !this.framed(c, s, t, P)); st.framed += atT.length - list.length; if (!list.length) continue; this.left();
          const T = this.fresh(); st.contexts++; T.assert(T.parse(this.dom)); const Hs = L.filter((c) => S.get(c).has(s)); for (const c of this.cone(Hs, list, s, t, P)) T.assert(T.parse(c)); T.assert(T.parse(or(P.texts))); T.assert(T.parse(this.leafAfter(t)));
          for (const c of list) { if (drop.has(c)) continue; T.push(); try { T.assert(T.parse('(not ' + this.primeText(c) + ')')); st.asked++; this.queries++; if (T.check() !== 'unsat') drop.add(c); } finally { T.pop(); } } } }
      if (!drop.size) break; st.dropped += drop.size; L = L.filter((c) => !drop.has(c)); }
    return { kept: L, stats: st, S };
  }
  validQuiet(hyps, goal) { const n = this.indep.length; const ok = this.valid(hyps, goal, true); if (!ok) { this.indep.length = n; this.indepWhy.length = Math.min(this.indepWhy.length, n); } return ok; }
  // the renamed question, solved once per shape (canon.cjs); true only on an unsat checked from its record
  shared(H, goal, s, t, P, far = null) { return this.sharedQ([this.dom, or(P.texts)], H, this.primeText(and(goal)), s, t, far); }
  sharedQ(pre, H, goalText, s, t, far) { const texts = [...pre, ...H, goalText], c = this.canon(texts, s, t, far);
    const hy = c.texts.slice(0, -1).filter((x, i) => !(i >= pre.length && c.foreign[i])), g = c.texts[c.texts.length - 1];
    const key = [...hy.slice(0, pre.length), ...hy.slice(pre.length).sort(), '=>', g, ...c.side].join('\n'); this.cache = this.cache || new Map();
    if (this.cache.has(key)) { this.st.reused = (this.st.reused || 0) + 1; return this.cache.get(key); }
    this.left(); const T = this.fresh(true); for (const k of c.ints) T.declare(k, 'Int'); for (const [z, y] of c.orig) { const k = this.keyOfA.get(y) || this.keyOfB.get(y); T.declare(z, this.E.sortKey(k)); }
    for (const h of [...hy, ...c.side]) T.assert(T.parse(h)); T.assert(T.parse('(not ' + g + ')')); this.queries++; this.st.solved = (this.st.solved || 0) + 1;
    let ok = T.check() === 'unsat'; if (ok) { const r = require('@stateprove/smt/check-unsat').checkProof(T.proofData(), { assumptions: [], deadline: this.deadline }); if (r.time) throw new Error('compose: time (the check of the record)'); this.indep.push(r.ok); if (!r.ok) this.indepWhy.push(r.unverified.slice(0, 2)); }
    this.cache.set(key, ok); return ok; }
  // a failure from s: the lemmas at s that share a variable with it, by groups of the members outside the window it names
  safeShared(H, b, s) { if (typeof b === 'function') b = b(); const w = this.canon.window(s, s); if (!w) return false; const V = new Set(); for (const v of ids(parse(b))) { const k = this.keyOfA.get(v); if (k && k !== 'leaf') V.add(k); }
    const Hc = H.filter((c) => { for (const k of this.reads.get(this.info(c).get(s))) if (V.has(k)) return true; return false; });
    // a disjunct of b names at most one member outside the window: (not b) is the and of (not d), each asked alone
    const dis = (x) => { if (Array.isArray(x) && x[0] === 'or') return x.slice(1).flatMap(dis);
      if (Array.isArray(x) && x[0] === 'and') { const i = x.findIndex((y, j) => j > 0 && Array.isArray(y) && y[0] === 'or'); if (i > 0) return dis(x[i]).flatMap((y) => dis(['and', ...x.slice(1, i), y, ...x.slice(i + 1)])); }
      return [x]; };
    const ds = dis(parse(b)).map(show);
    const farOf = (d) => { const x = parse(d), cs = Array.isArray(x) && x[0] === 'and' ? x.slice(1) : [x], u = new Set();
      for (const c of cs) { const o = this.canon.outside(show(c), w); if (o.length === 1) u.add(o[0]); } return [...u]; };
    const r = ds.every((d) => { const o0 = farOf(d); if (o0.length > 1) { this.st.safeWhole = (this.st.safeWhole || 0) + 1; return this.validQuiet([this.dom, and(H), d], 'false'); } return this.sharedQ([this.dom, '(= ' + this.s.leaf + ' ' + s + ')', d], Hc, 'false', s, s, o0.length === 1 ? o0[0] : null); }); this.st['safe' + r] = (this.st['safe' + r] || 0) + 1; this.st.safeDs = (this.st.safeDs || 0) + ds.length; return r; }
  badLeaves() { return [...this.badFrom.keys()]; }
  badOf(s) { return this.badFrom.get(s); }
  certificate(kept, S) {
    const part = (f) => { const t0 = Date.now(); this.indep = []; this.indepWhy = []; const ok = f(); (this.st.phaseMs = this.st.phaseMs || []).push(Date.now() - t0); return { ok, independent: ok && this.indep.length > 0 && this.indep.every(Boolean), why: this.indepWhy[0] }; };
    const I = and(kept); let framed = 0, asked = 0;
    const start = part(() => this.valid([this.init], '(not ' + this.initErr + ')', true));
    const init = part(() => start.ok && this.valid([this.init], I, true));
    const step = part(() => init.ok && [...this.parts].every(([t, m]) => [...m].every(([s, P]) => { const g = kept.filter((c) => S.get(c).has(t)), goal = g.filter((c) => !this.framed(c, s, t, P)); framed += g.length - goal.length;
      if (!goal.length) return true; asked++; const H = kept.filter((c) => S.get(c).has(s)), Hc = this.cone(H, goal, s, t, P); this.st.hypFull = (this.st.hypFull || 0) + H.length; this.st.hypCone = (this.st.hypCone || 0) + Hc.length;
      if (this.canon) { const w = this.canon.window(s, t); if (w) { const groups = new Map(); for (const c of goal) { const k = this.canon.outside(c, w).join(','); if (!groups.has(k)) groups.set(k, []); groups.get(k).push(c); }
          if (![...groups.keys()].some((k) => k.includes(',')) && [...groups].every(([k, g]) => this.shared(this.cone(H, g, s, t, P), g, s, t, P, k && !k.includes(',') ? k : null))) return true; } }
      if (Hc.length < H.length && this.validQuiet([this.dom, and(Hc), or(P.texts), this.leafAfter(t)], this.primeText(and(goal)))) return true;
      this.st.fallback = (this.st.fallback || 0) + 1; return this.valid([this.dom, and(H), or(P.texts), this.leafAfter(t)], this.primeText(and(goal)), true); })));
    const safe = part(() => step.ok && this.badLeaves().every((s) => (this.canon && this.safeShared(kept.filter((c) => S.get(c).has(s)), () => this.badOf(s), s)) || this.valid([this.dom, and(kept.filter((c) => S.get(c).has(s))), '(= ' + this.s.leaf + ' ' + s + ')'], '(not ' + this.badOf(s) + ')', true)));
    this.st.certFramed = framed; this.st.certAsked = asked;
    const cert = { init: start.ok && init.ok, step: step.ok, safe: safe.ok, independent: { init: start.independent && init.independent, step: step.independent, safe: safe.independent } };
    return { ok: start.ok && init.ok && step.ok && safe.ok, cert };
  }
}
// (2): FrameChecker with the questions built from pieces prepared once (canon2.cjs), and Houdini asking the same shared questions
const renRe = /\|(run|dl|v)~C\d+@[^|]*\|/g;
class FrameChecker2 extends FrameChecker {
  constructor(E, opts) { super(E, { ...opts, lazyBad: !!opts.F }); this.lazy = !!opts.F; this.F = opts.F; if (this.canon) { this.c2 = makeCanon2(E, opts.F, this.indexVars); const dk = E.keys.find((k) => k.startsWith('dl~')); this.dlSort = dk ? E.sortKey(dk) : 'Int';
      { const m = new Map(); for (const o of E.ops('p')) { const badBy = {}; E.micro(this.s, this.s2, o.op, { badBy, noEarlier: true, noJoin: true });
          for (const [k, ts] of Object.entries(badBy)) { const l = Number(k); if (!m.has(l)) m.set(l, []); m.get(l).push(and([o.dom, or(ts)])); } }
        this.badFromW = new Map([...m].map(([k, v]) => [k, or(v)])); } } }
  safeShared(H, b, s) { const bw = this.badFromW && this.badFromW.get(s);
    if (bw && super.safeShared(H, bw, s)) { this.st.weakBad = (this.st.weakBad || 0) + 1; return true; } this.st.strongBad = (this.st.strongBad || 0) + 1; return super.safeShared(H, b, s); }
  // with lazyBad the leaves that can fail are those of the weak failures (the same parts, each weaker), the full text built only when asked
  badLeaves() { return this.badFromW ? [...this.badFromW.keys()] : super.badLeaves(); }
  badOf(s) { if (!this.lazy) return super.badOf(s); this.badStrong = this.badStrong || new Map(); if (!this.badStrong.has(s)) { const xs = [];
      for (const o of this.E.ops('p')) { const badBy = {}; this.E.micro(this.s, this.s2, o.op, { from: s, badBy, noJoin: true }); if (badBy[s]) xs.push(and([o.dom, or(badBy[s])])); } this.badStrong.set(s, or(xs)); }
    return this.badStrong.get(s); }
  // outside members a text names (by the window of s, t)
  outsideOf(text, s, t) { const w = this.c2.win(s, t), o = new Set(); for (const m of text.matchAll(/\|[^|]+\|/g)) { const x = this.F.owned(m[0]); if (x && !w.set.has(x.top) && this.opts_F_class(x.top)) o.add(x.top); } return [...o].sort(); }
  opts_F_class(top) { return this.F.classOf.get(top) != null; }
  // the shared question: pre texts and lemmas H as hypotheses (weakened to the window and f), goal (renamed, not weakened)
  sharedQ2(pre, H, goalText, s, t, f, proof = true) {
    const c2 = this.c2, hy = [];
    for (const x of pre) { const y = c2.produce(c2.prepared(x, s, t), f, s, t); if (y !== 'true') hy.push(y); }
    const hs = []; for (const x of H) { const p = c2.prepared(x, s, t), o = p.out; if (o.size > 1 || (o.size === 1 && !o.has(f))) continue; const y = c2.produce(p, f, s, t); if (y !== 'true') hs.push(y); }
    const g = c2.goalOf(goalText, s, t, f); if (g.foreign) return false;
    hs.sort(); const usesK = [...hy, ...hs, g.text].some((x) => x.includes('|k@')), side = usesK ? ['(= |k@-1| (- |k@0| 1))', '(= |k@1| (+ |k@0| 1))'] : [];
    const key = (proof ? 'P' : 'H') + [...hy, ...hs, '=>', g.text, ...side].join('\n'); this.cache = this.cache || new Map();
    if (this.cache.has(key)) { this.st.reused = (this.st.reused || 0) + 1; return this.cache.get(key); }
    this.left(); const T = this.fresh(proof); if (usesK) for (const k of ['|k@-1|', '|k@0|', '|k@1|']) T.declare(k, 'Int');
    const decl = new Set(); for (const x of [...hy, ...hs, g.text]) for (const m of x.matchAll(renRe)) if (!decl.has(m[0])) { decl.add(m[0]); T.declare(m[0], m[1] === 'run' ? 'Bool' : m[1] === 'v' ? c2.sorts.get(m[0]) : this.dlSort); }
    for (const h of [...hy, ...hs, ...side]) T.assert(T.parse(h)); T.assert(T.parse('(not ' + g.text + ')')); this.queries++; this.st[proof ? 'solved' : 'hsolved'] = (this.st[proof ? 'solved' : 'hsolved'] || 0) + 1;
    const ok = T.check() === 'unsat';
    if (ok && proof) { const r = require('@stateprove/smt/check-unsat').checkProof(T.proofData(), { assumptions: [], deadline: this.deadline }); if (r.time) throw new Error('compose: time (the check of the record)'); this.indep.push(r.ok); if (!r.ok) this.indepWhy.push(r.unverified.slice(0, 2)); }
    this.cache.set(key, ok); return ok;
  }
  // the lemmas of hyps by the outside member they name (once per hyps array and (s, t)); a goal naming at most one outside member f
  // only needs the window lemmas and those of f (the others are dropped by the weakening anyway)
  cone(hyps, goal, s, t, P) {
    if (!this.c2 || !this.c2.win(s, t)) return super.cone(hyps, goal, s, t, P);
    const o = new Set(); for (const c of goal) for (const m of this.outsideOf(c, s, t)) o.add(m); if (o.size > 1) return super.cone(hyps, goal, s, t, P);
    this.bk = this.bk || new WeakMap(); let byST = this.bk.get(hyps); if (!byST) { byST = new Map(); this.bk.set(hyps, byST); }
    const key = s + ',' + t; let b = byST.get(key);
    if (!b) { b = { common: [], by: new Map() }; for (const c of hyps) { const out = this.c2.prepared(c, s, t).out; if (!out.size) b.common.push(c); else if (out.size === 1) { const f = [...out][0]; if (!b.by.has(f)) b.by.set(f, []); b.by.get(f).push(c); } } byST.set(key, b); }
    const f = [...o][0]; return super.cone(f ? [...b.common, ...(b.by.get(f) || [])] : b.common, goal, s, t, P); }
  primeAnd(goal) { this.pm = this.pm || new Map(); return and(goal.map((c) => { let y = this.pm.get(c); if (y === undefined) { y = this.primeText(c); this.pm.set(c, y); } return y; })); }
  partText(P) { if (P.orText === undefined) P.orText = or(P.texts); return P.orText; }
  shared(H, goal, s, t, P, far = null) { return this.sharedQ2([this.dom, this.partText(P)], H, this.primeAnd(goal), s, t, far); }
  sharedQ(pre, H, goalText, s, t, far) { return this.sharedQ2(pre, H, goalText, s, t, far); }
  houdini(cands) {
    if (!this.c2) return super.houdini(cands);
    const st = { rounds: 0, asked: 0, contexts: 0, dropped: 0, framed: 0, groups: 0, groupsOk: 0 }, S = new Map();
    for (const c of cands) { try { S.set(c, new Set(byLeaf(this.E, c).keys())); } catch { } }
    const I = this.fresh(); I.assert(I.parse(this.init)); let L = [];
    for (const c of S.keys()) { this.left(); I.push(); try { I.assert(I.parse('(not ' + c + ')')); st.asked++; if (I.check() === 'unsat') L.push(c); else st.dropped++; } finally { I.pop(); } }
    // from the second round on, a step (s, t) is asked again only when a lemma of its hypotheses (the cones it used) was dropped
    // in the round before (the other answers stand: the hypotheses are the same). SML_HOUDINI_INC=0 asks every step every round
    const inc = (typeof process !== 'undefined' && process.env ? process.env.SML_HOUDINI_INC : undefined) !== '0', used = new Map(); let last = null; st.skipped = 0;
    for (;;) { st.rounds++; const drop = new Set();
      for (const [t, m] of this.parts) { const atT = L.filter((c) => S.get(c).has(t)); if (!atT.length) continue;
        for (const [s, P] of m) { const uk = s + ',' + t; if (inc && last && used.has(uk) && ![...used.get(uk)].some((c) => last.has(c))) { st.skipped++; continue; }
          const list = atT.filter((c) => !drop.has(c) && !this.framed(c, s, t, P)); st.framed += atT.length - list.length; if (!list.length) continue;
          const U = new Set(); used.set(uk, U); const cone0 = this.cone.bind(this), cone = (H, g, s1, t1, P1) => { const r = cone0(H, g, s1, t1, P1); for (const c of r) U.add(c); return r; };
          const Hs = L.filter((c) => S.get(c).has(s)); let rest = list;
          if (this.c2.win(s, t)) { const groups = new Map(); for (const c of list) { const k = this.outsideOf(c, s, t).join(','); if (!groups.has(k)) groups.set(k, []); groups.get(k).push(c); }
            rest = []; for (const [k, g] of groups) { st.groups++; if (!k.includes(',') && this.sharedQ2([this.dom, this.partText(P)], cone(Hs, g, s, t, P), this.primeAnd(g), s, t, k || null, false)) { st.groupsOk++; continue; } rest.push(...g); } }
          if (!rest.length) continue; this.left();
          const T = this.fresh(); st.contexts++; T.assert(T.parse(this.dom)); for (const c of cone(Hs, rest, s, t, P)) T.assert(T.parse(c)); T.assert(T.parse(or(P.texts))); T.assert(T.parse(this.leafAfter(t)));
          for (const c of rest) { if (drop.has(c)) continue; T.push(); try { T.assert(T.parse('(not ' + this.primeText(c) + ')')); st.asked++; this.queries++; if (T.check() !== 'unsat') drop.add(c); } finally { T.pop(); } } } }
      if (!drop.size) break; st.dropped += drop.size; L = L.filter((c) => !drop.has(c)); last = drop; }
    return { kept: L, stats: st, S };
  }
}

  return { simp, makeCanon, makeCanon2, FrameChecker, FrameChecker2 };
}
module.exports = { make };

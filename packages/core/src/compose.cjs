'use strict';

const { Solver } = require('@stateprove/smt');
const and = (xs) => { const y = xs.filter((x) => x !== 'true'); return y.includes('false') ? 'false' : !y.length ? 'true' : y.length === 1 ? y[0] : '(and ' + y.join(' ') + ')'; };
const or = (xs) => { const y = xs.filter((x) => x !== 'false'); return y.includes('true') ? 'true' : !y.length ? 'false' : y.length === 1 ? y[0] : '(or ' + y.join(' ') + ')'; };

// ---------- the text of a lemma ----------
function parse(s) {
  let i = 0;
  const tok = () => { while (/\s/.test(s[i])) i++;
    if (s[i] === '(') { i++; const l = []; for (;;) { while (/\s/.test(s[i])) i++; if (s[i] === ')') { i++; return l; } if (i >= s.length) throw new Error('sexp'); l.push(tok()); } }
    if (s[i] === '|') { const j = s.indexOf('|', i + 1); const t = s.slice(i, j + 1); i = j + 1; return t; }
    let j = i; while (j < s.length && !/[\s()]/.test(s[j])) j++; const t = s.slice(i, j); i = j; return t; };
  return tok();
}
const show = (x) => (Array.isArray(x) ? '(' + x.map(show).join(' ') + ')' : x);
const ids = (x, o = new Set()) => { if (Array.isArray(x)) x.forEach((y) => ids(y, o)); else if (typeof x === 'string' && x[0] === '|') o.add(x); return o; };
// the value of x when only the leaf is known (undefined when it reads anything else)
// Integers are BigInt (a literal past 2^53 is not rounded) and every operator takes all of its arguments as SMT-LIB does: n-ary -,
// chained comparisons and =, right-associative =>. A sort mismatch or an unknown operator is undefined, so no obligation of the
// certificate is skipped on a wrong value (before: (- l 1 1) dropped the last 1, (= l 1 2) compared two, big literals were rounded)
function ev(x, leafVar, leaf) {
  if (!Array.isArray(x)) { if (x === leafVar) return BigInt(leaf); if (x === 'true') return true; if (x === 'false') return false; if (/^-?\d+$/.test(x)) return BigInt(x); return undefined; }
  const [op, ...a] = x, v = a.map((y) => ev(y, leafVar, leaf)); if (!v.length || v.some((y) => y === undefined)) return undefined;
  const ints = v.every((y) => typeof y === 'bigint'), bools = v.every((y) => typeof y === 'boolean');
  const chain = (f) => (ints && v.length >= 2 ? v.slice(1).every((y, i) => f(v[i], y)) : undefined);
  switch (op) {
    case '-': return !ints ? undefined : v.length === 1 ? -v[0] : v.slice(1).reduce((p, q) => p - q, v[0]);
    case '+': return ints ? v.reduce((p, q) => p + q, 0n) : undefined; case '*': return ints ? v.reduce((p, q) => p * q, 1n) : undefined;
    case '<=': return chain((p, q) => p <= q); case '>=': return chain((p, q) => p >= q); case '<': return chain((p, q) => p < q); case '>': return chain((p, q) => p > q);
    case '=': return v.length >= 2 && (ints || bools) ? v.slice(1).every((y, i) => y === v[i]) : undefined;
    case 'not': return bools && v.length === 1 ? !v[0] : undefined; case 'and': return bools ? v.every(Boolean) : undefined; case 'or': return bools ? v.some(Boolean) : undefined;
    case '=>': return bools && v.length >= 2 ? v.reduceRight((acc, p) => !p || acc) : undefined; default: return undefined; }
}
const lits = (x) => (Array.isArray(x) && x[0] === 'or' ? x.slice(1) : Array.isArray(x) && x[0] === '=>' && x.length === 3 ? [['not', x[1]], x[2]] : [x]);
// the leaves where the lemma is not true by the leaf alone, and what is left of it there
function byLeaf(E, lemma) {
  const L = lits(parse(lemma)), leafVar = E.conf('a').leaf, out = new Map();
  for (let l = 0; l < E.leaves.length; l++) { let triv = false; const rest = [];
    for (const x of L) { const v = ev(x, leafVar, l); if (v === true) { triv = true; break; } if (v === false) continue; rest.push(x); }
    if (!triv) out.set(l, rest); }
  return out;
}
function ranges(E, ix) { const s = [...ix].sort((a, b) => a - b), v = E.conf('a').leaf, out = [];
  for (let i = 0; i < s.length;) { let j = i; while (j + 1 < s.length && s[j + 1] === s[j] + 1) j++; out.push(s[i] === s[j] ? ['=', v, String(s[i])] : ['and', ['<=', String(s[i]), v], ['<=', v, String(s[j])]]); i = j + 1; }
  return out; }

// ---------- folding ----------
const strip = (s) => String(s).replace(/\d+/g, '#');
const natural = (a, b) => a.localeCompare(b, 'en', { numeric: true });
const clean = (x) => JSON.stringify(x === undefined ? null : x, (k, v) => (k === 'span' || k === 'file' ? undefined : v));
function fold(M, { min = 4 } = {}) {
  const parent = new Map(M.states.map((s) => [s.name, s.parent]));
  const rel = (n, p) => (n === p ? '' : n.slice(p.length + 1));
  const inPart = (n, p) => n === p || String(n).startsWith(p + '.');

  const composite = M.states.filter((s) => !s.leaf), byParent = new Map();
  for (const s of composite) { const k = s.parent || ''; if (!byParent.has(k)) byParent.set(k, []); byParent.get(k).push(s.name); }
  let classes = [], inside = new Map();
  const depth = (k) => (k ? k.split('.').length : 0), levels = [...byParent.keys()].sort((a, b) => depth(a) - depth(b));
  for (const lv of levels) { const cands = byParent.get(lv), ins = new Map();
    for (const p of cands) { const m = new Map(); let ok = true;
      for (const s of M.states) if (inPart(s.name, p)) { const k = 'S:' + strip(rel(s.name, p)); if (m.has(k)) ok = false; m.set(k, s.name); }
      for (const t of M.timers || []) if (inPart(t.owner, p)) { const k = 'T:' + strip(rel(t.name, p)); if (m.has(k)) ok = false; m.set(k, t.name); }
      if (ok) ins.set(p, m); }
    const sig = (p) => JSON.stringify([[...ins.get(p).keys()].sort(),
      M.states.filter((s) => inPart(s.name, p)).map((s) => [strip(rel(s.name, p)), s.leaf, s.initialChild ? strip(rel(s.initialChild, p)) : '', strip(clean(s.entry)), strip(clean(s.exit)), strip(clean(s.invariant))].join('|')).sort(),
      M.transitions.filter((t) => t.sourceKind === 'state' && inPart(t.source, p)).map((t) => [strip(rel(t.source, p)), t.triggerKind, strip(t.trigger), t.kind, t.target && inPart(t.target, p) ? 'IN:' + strip(rel(t.target, p)) : 'OUT', strip(clean(t.guard)), strip(clean(t.action))].join('|')).sort()]);
    const groups = new Map(); for (const p of ins.keys()) { const k = sig(p); if (!groups.has(k)) groups.set(k, []); groups.get(k).push(p); }
    const cl = [...groups.values()].filter((g) => g.length >= min).map((g) => g.sort(natural));
    if (cl.length) { classes = cl; inside = ins; break; } }
  if (!classes.length) return null;
  const memberSet = new Set(classes.flat());
  const memberOf = (n) => { let x = String(n); for (;;) { if (memberSet.has(x)) return x; const i = x.lastIndexOf('.'); if (i < 0) return null; x = x.slice(0, i); } };
  const topOf = (n) => memberOf(n) || String(n).split('.')[0];
  const classOf = new Map(), mapTo = new Map(), kept = [];
  classes.forEach((g, ci) => { for (const p of g) classOf.set(p, ci); const k = [g[0], g[1], g[g.length - 1]]; kept.push(k);
    g.forEach((p, i) => { if (!k.includes(p)) mapTo.set(p, k.find((q) => g.indexOf(q) > i)); }); });
  // a name in a member left out -> the name of the same role in the member it leads to
  const mapName = (n) => { const top = topOf(n), to = mapTo.get(top); if (!to) return n; if (n === top) return to; const r = n.slice(top.length + 1), m = inside.get(to);
    return m.get('S:' + strip(r)) || m.get('T:' + strip(r)) || n; };
  const rw = (x) => { if (Array.isArray(x)) { if (x.length && x.every((y) => typeof y === 'string') && mapTo.has(topOf(x.join('.')))) return mapName(x.join('.')).split('.'); return x.map(rw); }
    if (x && typeof x === 'object') { const o = {}; for (const [k, v] of Object.entries(x)) o[k] = rw(v); return o; }
    if (typeof x === 'string') { if (mapTo.has(topOf(x))) return mapName(x); const m = /^(\w+)\((.*)\)$/.exec(x); if (m && mapTo.has(topOf(m[2]))) return m[1] + '(' + mapName(m[2]) + ')'; }
    return x; };
  const gone = (n) => mapTo.has(topOf(n));
  const small = { ...M, name: M.name + '~folded', initial: mapName(M.initial),
    states: M.states.filter((s) => !gone(s.name)).map((s) => ({ ...s, entry: rw(s.entry), exit: rw(s.exit), invariant: rw(s.invariant) })),
    timers: (M.timers || []).filter((t) => !gone(t.owner)),
    transitions: M.transitions.filter((t) => !(t.sourceKind === 'state' && gone(t.source))).map((t) => ({ ...t, target: t.target ? mapName(t.target) : t.target, trigger: rw(t.trigger), guard: rw(t.guard), action: rw(t.action) })) };
  // the role of a name: its class and its place in the member, or the name itself outside the classes
  const role = (n) => { const top = topOf(n), ci = classOf.get(top); return ci == null ? 'N:' + n : 'C' + ci + ':' + strip(rel(n, top)); };

  const numOf = (p) => { const m = /(\d+)$/.exec(p); return m ? m[1] : null; }, varOwner = new Map(), varIn = new Map();
  const vnames = new Set(M.values.filter((v) => v.storage !== 'const').map((v) => v.name));
  classes.forEach((g, ci) => { const nums = g.map(numOf); if (nums.some((n) => n == null) || new Set(nums).size !== g.length) return;
    for (const v of vnames) { const parts = String(v).split(/(\d+)/); // the digit groups of the name at the odd places
      for (let i = 1; i < parts.length; i += 2) { const j = nums.indexOf(parts[i]); if (j < 0) continue;
        const at = (n) => parts.map((x, k) => (k === i ? n : x)).join(''); if (!nums.every((n) => vnames.has(at(n)))) continue;
        const base = 'C' + ci + ':' + parts.map((x, k) => (k === i ? '#' : x)).join('');
        if (varOwner.has(v)) { varOwner.set(v, null); continue; } // two readings: none
        varOwner.set(v, { top: g[j], base }); varIn.set(base + '@' + g[j], v); } } });
  for (const [v, o] of [...varOwner]) if (!o) varOwner.delete(v);
  // an identifier of the SMT owned by a member: a timer |run~P.x#a| / |dl~P.x#b| or a member variable |v#a| (P its member)
  const timerId = /^\|(run|dl)~(.+)#([ab])\|$/, varId = /^\|(.+)#([ab])\|$/;
  const owned = (id) => { let m = timerId.exec(id); if (m) { const top = topOf(m[2]); return { top, kind: m[1], suffix: strip(m[2].slice(top.length)), ab: m[3], key: m[1] + '~' + strip(m[2].slice(top.length)) }; }
    m = varId.exec(id); if (m) { const o = varOwner.get(m[1]); if (o) return { top: o.top, kind: 'v', suffix: '.' + o.base.slice(o.base.indexOf(':') + 1), ab: m[2], key: 'v~' + o.base, base: o.base }; }
    return null; };
  // the same identifier in member q (null when q has none)
  const ownedIn = (id, q) => { const o = owned(id); if (!o) return null; if (o.kind !== 'v') return null; const v = varIn.get(o.base + '@' + q); return v ? '|' + v + '#' + o.ab + '|' : null; };
  return { M: small, classes, kept, classOf, role, top: topOf, members: (ci) => classes[ci], owned, ownedIn, memberVars: varOwner };
}

// ---------- moving the lemmas ----------
function transfer(Es, lemmas, Eb, F) {
  const timerRe = /^\|(run|dl)~(.+)#a\|$/, tB = (Eb.timers || []).map((t) => (typeof t === 'string' ? t : t.name));
  const { role, top, classOf } = F, cls = (p) => classOf.get(p), keptOf = (ci) => F.kept[ci], membersOf = (ci) => F.members(ci);
  const leavesB = Eb.leaves, out = new Set(), st = { whole: 0, global: 0, grouped: 0, skipped: 0 };
  const timerIn = (t, q) => { const c = tB.filter((y) => role(y) === role(t) && top(y) === q); return c.length === 1 ? c[0] : null; };
  const rename = (x, from, to) => { let ok = true; const f = (y) => { if (Array.isArray(y)) return y.map(f); const m = typeof y === 'string' && timerRe.exec(y);
    if (!m) { // a member variable of from -> the same variable of to
      const o = typeof y === 'string' && y[0] === '|' && F.owned ? F.owned(y) : null; if (!o || o.kind !== 'v' || from == null || o.top !== from) return y;
      const u = F.ownedIn(y, to); if (!u) { ok = false; return y; } return u; }
    const t = m[2]; if (from == null || top(t) !== from) return y; const u = timerIn(t, to); if (!u) { ok = false; return y; } return '|' + m[1] + '~' + u + '#a|'; }; const r = f(x); return ok ? r : null; };
  // the members a text speaks of: by its timers and () its member variables, as names whose top is the member
  const timersOf = (x) => [...ids(x)].flatMap((y) => { const m = timerRe.exec(y); if (m) return [m[2]]; const o = F.owned ? F.owned(y) : null; return o && o.kind === 'v' ? [o.top] : []; });
  // the leaves of the large model: of member q with a role in R; of the other members of class ci with a role in R2; outside the classes by name
  const pick = ({ q = null, ci = null, inQ = new Set(), inOthers = new Set(), byRole = new Set(), byName = new Set() }) => { const S = new Set();
    leavesB.forEach((l, b) => { const p = top(l), c = cls(p); if (q != null && p === q) { if (inQ.has(role(l))) S.add(b); } else if (ci != null && c === ci) { if (inOthers.has(role(l))) S.add(b); } else if (c != null) { if (byRole.has(role(l))) S.add(b); } else if (byName.has(l)) S.add(b); });
    return S; };
  const leftOver = [];
  for (const lem of lemmas) {
    let L; try { L = byLeaf(Es, lem); } catch { st.skipped++; continue; }
    const restKeys = new Set([...L.values()].map(show));
    if (restKeys.size !== 1) { leftOver.push([lem, L]); continue; }
    const rest = [...L.values()][0]; if (!rest.length) { st.skipped++; continue; }
    const T = Es.leaves.filter((_, l) => !L.has(l));
    // the member it speaks of: its timers, or a member whose leaves in T are not those of the other members of its class
    const anchors = new Set(timersOf(rest).map(top).filter((p) => cls(p) != null));
    const rolesIn = (p) => T.filter((l) => top(l) === p).map(role).sort().join();
    for (const [ci, ks] of F.kept.entries()) for (const p of ks) if (ks.some((q) => q !== p && rolesIn(q) !== rolesIn(p)) && ks.filter((q) => q !== p).every((q) => rolesIn(q) === rolesIn(ks.find((z) => z !== p)))) anchors.add(p);
    if (anchors.size > 1) { leftOver.push([lem, L]); continue; }
    const a = [...anchors][0], ca = a != null ? cls(a) : null;
    const base = { byRole: new Set(T.filter((l) => cls(top(l)) != null && (ca == null || cls(top(l)) !== ca)).map(role)), byName: new Set(T.filter((l) => cls(top(l)) == null)) };
    if (a == null) { const S = pick(base); const r = show(['or', ...ranges(Eb, S), ...rest]); out.add(r); st.global++; continue; }
    const inQ = new Set(T.filter((l) => top(l) === a).map(role)), inOthers = new Set(T.filter((l) => cls(top(l)) === ca && top(l) !== a).map(role));
    for (const q of membersOf(ca)) { const r2 = rest.map((x) => rename(x, a, q)); if (r2.some((x) => x == null)) { st.skipped++; continue; }
      out.add(show(['or', ...ranges(Eb, pick({ ...base, q, ci: ca, inQ, inOthers })), ...r2])); st.whole++; }
  }
  // the lemmas whose rest differs from leaf to leaf: each rest with the leaves where it is, grouped by role
  const at = new Map();
  for (const [, L] of leftOver) for (const [l, rest] of L) { if (!rest.length) continue; const c = rest.length === 1 ? rest[0] : ['or', ...rest], k = show(c); if (!at.has(k)) at.set(k, { c, leaves: new Set() }); at.get(k).leaves.add(Es.leaves[l]); }
  for (const { c, leaves } of at.values()) {
    const tp = new Set(timersOf(c).map(top).filter((p) => cls(p) != null)); if (tp.size > 1) { st.skipped++; continue; }
    const a = [...tp][0], ca = a != null ? cls(a) : null, inQ = new Set(), byRole = new Set(), byName = new Set(); let consistent = true;
    for (const l of leaves) { const p = top(l); if (a != null && p === a) inQ.add(role(l)); else if (cls(p) != null) byRole.add(role(l)); else byName.add(l); }
    // a role of a class: in every member kept (the anchor apart) or in none
    for (const r of byRole) { const ci = Number(r.slice(1, r.indexOf(':'))), ks = keptOf(ci).filter((p) => p !== a); if (!ks.every((p) => [...leaves].some((l) => top(l) === p && role(l) === r))) consistent = false; }
    if (!consistent) { st.skipped++; continue; }
    const qs = a != null ? membersOf(ca) : [null];
    for (const q of qs) { const S = pick({ q, ci: null, inQ, byRole, byName }); if (!S.size) continue; const c2 = q == null ? c : rename(c, a, q); if (c2 == null) { st.skipped++; continue; }
      const notS = ranges(Eb, new Set(leavesB.map((_, b) => b).filter((b) => !S.has(b)))); out.add(show(['or', ...notS, c2])); st.grouped++; }
  }
  return { cands: [...out], stats: st };
}

// ---------- the checks cut by leaf ----------
class Checker {
  constructor(E, opts) { const { deadline } = opts;
    this.E = E; this.deadline = deadline; this.s = E.conf('a'); this.s2 = E.conf('b'); this.queries = 0; this.indep = []; this.indepWhy = [];
    const st = E.start(this.s), O = E.ops('p'), free = new Map(); for (const [n, so] of st.free) free.set(n, so); for (const o of O) for (const [n, so] of o.free) free.set(n, so);
    this.free = [...free]; this.dom = E.domain(this.s); this.init = st.ok; this.initErr = st.err;
    const into = new Map(), badFrom = new Map(), push = (m, k, x) => { if (!m.has(k)) m.set(k, []); m.get(k).push(x); };
    for (const o of O) { const byTo = {}, badBy = {}; E.micro(this.s, this.s2, o.op, opts.lazyBad ? { byTo, noBad: true, noJoin: true } : { byTo, badBy }); // prototype: lazyBad, the failures by leaf only when asked (badOf)
      for (const [k, ts] of Object.entries(byTo)) push(into, Number(k), and([o.dom, or(ts)])); for (const [k, ts] of Object.entries(badBy)) push(badFrom, Number(k), and([o.dom, or(ts)])); }
    this.into = new Map([...into].map(([k, v]) => [k, or(v)])); this.badFrom = new Map([...badFrom].map(([k, v]) => [k, or(v)]));
  }
  left() { if (Date.now() > this.deadline) throw new Error('compose: time'); }
  fresh(proof = false) { const E = this.E, T = new Solver({ deadline: this.deadline, proof }); for (const k of E.keys) { T.declare(this.s[k], E.sortKey(k)); T.declare(this.s2[k], E.sortKey(k)); } for (const [n, so] of this.free) T.declare(n, so); return T; }
  // one pass over the names (|x#a| -> |x#b|) and a cache, in place of one split and join per key (13.6 s of 84 s on Het60)
  primeText(t) { if (!this.primeMap) { this.primeMap = new Map(this.E.keys.map((k) => [this.s[k], this.s2[k]])); this.primeAll = [...this.primeMap.keys()].every((x) => /^\|[^|]+\|$/.test(x)); this.primeCache = new Map(); }
    if (!this.primeAll) { let out = t; for (const k of this.E.keys) out = out.split(this.s[k]).join(this.s2[k]); return out; }
    let out = this.primeCache.get(t); if (out === undefined) { out = t.replace(/\|[^|]+\|/g, (m) => this.primeMap.get(m) || m); if (this.primeCache.size < 200000) this.primeCache.set(t, out); } return out; }
  leafAfter(t) { return '(= ' + this.s2.leaf + ' ' + t + ')'; }
  // hyps => goal, each unsat checked again from the record when proof (independent only when every one was)
  valid(hyps, goal, proof = false) { this.left(); const T = this.fresh(proof); for (const h of hyps) T.assert(T.parse(h)); T.assert(T.parse('(not ' + goal + ')')); this.queries++; const r = T.check();
    if (proof && r === 'unsat') { const c = require('@stateprove/smt/check-unsat').checkProof(T.proofData(), { assumptions: [], deadline: this.deadline }); if (c.time) throw new Error('compose: time (the check of the record)'); this.indep.push(c.ok); if (!c.ok) this.indepWhy.push(c.unverified.slice(0, 2)); }
    return r === 'unsat'; }
  houdini(cands) {
    const st = { rounds: 0, asked: 0, contexts: 0, dropped: 0 }, S = new Map();
    for (const c of cands) { try { S.set(c, new Set(byLeaf(this.E, c).keys())); } catch { /* not a lemma of this form: left out */ } }
    const I = this.fresh(); I.assert(I.parse(this.init)); let L = [];
    for (const c of S.keys()) { this.left(); I.push(); try { I.assert(I.parse('(not ' + c + ')')); st.asked++; if (I.check() === 'unsat') L.push(c); else st.dropped++; } finally { I.pop(); } }
    for (;;) { st.rounds++; const drop = new Set();
      for (const [t, step] of this.into) { const list = L.filter((c) => S.get(c).has(t)); if (!list.length) continue; this.left();
        const T = this.fresh(); st.contexts++; T.assert(T.parse(this.dom)); for (const c of L) T.assert(T.parse(c)); T.assert(T.parse(step)); T.assert(T.parse(this.leafAfter(t)));
        for (const c of list) { if (drop.has(c)) continue; T.push(); try { T.assert(T.parse('(not ' + this.primeText(c) + ')')); st.asked++; this.queries++; if (T.check() !== 'unsat') drop.add(c); } finally { T.pop(); } } }
      if (!drop.size) break; st.dropped += drop.size; L = L.filter((c) => !drop.has(c)); }
    return { kept: L, stats: st, S };
  }
  // the three checks of the certificate, cut by leaf; false at the first that fails
  certificate(kept, S) {
    const I = and(kept), part = (f) => { this.indep = []; this.indepWhy = []; const ok = f(); return { ok, independent: ok && this.indep.length > 0 && this.indep.every(Boolean), why: this.indepWhy[0] }; };
    const start = part(() => this.valid([this.init], '(not ' + this.initErr + ')', true));
    const init = part(() => start.ok && this.valid([this.init], I, true));
    const step = part(() => init.ok && [...this.into].every(([t, st]) => { const goal = and(kept.filter((c) => S.get(c).has(t))); return goal === 'true' || this.valid([this.dom, I, st, this.leafAfter(t)], this.primeText(goal), true); }));
    const safe = part(() => step.ok && [...this.badFrom].every(([, b]) => this.valid([this.dom, I], '(not ' + b + ')', true)));
    const cert = { init: start.ok && init.ok, step: step.ok, safe: safe.ok, independent: { init: start.independent && init.independent, step: step.independent, safe: safe.independent } };
    const why = [start, init, step, safe].map((x) => x.why).find(Boolean); if (why) cert.notIndependent = why;
    return { ok: start.ok && init.ok && step.ok && safe.ok, cert };
  }
}

// ---------- the whole ----------
// encoder, ic3prove: those of prove-smt.cjs; deadline: the end of the main proof. Answers { result, ... } as ic3prove does when PROVED,
// else { kept } (the lemmas Houdini kept, for IC3ia) and info
function run(M, Em, { encoder, ic3prove, deadline, autoSlice = false }) {
  const t0 = Date.now(), info = { meaning: 'the parts of one shape folded to three, the lemmas of that small model moved to every part, checked by leaf (compose.cjs)' };
  const F = fold(M);
  // (compose-slice.cjs): a model with no parts of one shape, each part proved alone (SML_COMPOSE_SLICE=0 off)
  if (!F) { const no = { ...info, folded: false, why: 'no four or more top states of one shape' };
    if ((typeof process !== 'undefined' && process.env ? process.env.SML_COMPOSE_SLICE : undefined) === '0') return { info: no };
    const r = require('./compose-slice.cjs').make({ Checker, parse, show, byLeaf, ranges, and, or }).run(M, Em, { encoder, ic3prove, deadline, autoSlice });
    return { ...r, info: { ...no, slice: r.info } }; }
  info.classes = F.classes.map((g, i) => ({ members: g.length, kept: F.kept[i] }));
  let Es, rs; const t1 = Date.now();
  try { Es = encoder(F.M, { math: true }); rs = ic3prove(Es, F.M, { deadline: Math.min(deadline, t1 + Math.max(1000, (deadline - t1) / 4)) }); }
  catch (e) { return { info: { ...info, small: 'NOT_SUPPORTED', why: String(e && (e.detail || e.message)).slice(0, 200) } }; }
  info.small = { result: rs.result, ms: Date.now() - t1, states: F.M.states.length, lemmas: (rs.invariantParts || []).length };
  if (rs.result !== 'PROVED') return { info };
  const tr = transfer(Es, rs.invariantParts || [], Em, F); info.candidates = tr.cands.length; info.moved = tr.stats;

  const share = (typeof process !== 'undefined' && process.env ? process.env.SML_COMPOSE_SHARE : undefined) !== '0', t2 = Date.now();
  const cEnd = share ? Math.min(deadline, t2 + Math.max(1000, Math.floor((deadline - t2) * 2 / 3))) : deadline; let C, h;
  // (compose-frame.cjs): the frame, the cone and the reuse of questions by shape; SML_COMPOSE_FRAME=0 the checks of
  const frame = (typeof process !== 'undefined' && process.env ? process.env.SML_COMPOSE_FRAME : undefined) !== '0'; info.frame = frame;
  try { C = frame ? new (require('./compose-frame.cjs').make({ Checker, parse, show, byLeaf }).FrameChecker2)(Em, { deadline: cEnd, F }) : new Checker(Em, { deadline: cEnd }); h = C.houdini(tr.cands); }
  catch (e) { if (!/compose: time|Budget|time/.test(String(e && e.message))) throw e; info.houdini = 'TIME'; return share ? { kept: tr.cands, info } : { info }; }
  info.kept = h.kept.length; info.houdini = { ms: Date.now() - t2, ...h.stats };
  const t3 = Date.now(); let c;
  try { c = C.certificate(h.kept, h.S); } catch (e) { if (!/compose: time|Budget|time/.test(String(e && e.message))) throw e; info.certificate = 'TIME'; return { kept: h.kept, info }; }
  info.certificate = { ok: c.ok, ms: Date.now() - t3 }; info.ms = Date.now() - t0;
  if (C.st) info.reuse = { solved: (C.st.solved || 0) + (C.st.hsolved || 0), reused: C.st.reused || 0, framed: (h.stats.framed || 0) + (C.st.certFramed || 0) };
  if (!c.ok) return { kept: h.kept, info };
  return { result: 'PROVED', invariant: and(h.kept), invariantParts: h.kept, cert: c.cert, queries: C.queries, preds: 0, lemmas: [], kept: h.kept, info };
}
// not the default until measured: --search compose, or SML_COMPOSE=1 (no process in the Worker of the screen)
const on = () => { if ((typeof process !== 'undefined' && process.env ? process.env.SML_COMPOSE : undefined) === '1') return true;
  const cur = require('./ic3ia.cjs').searchNow(); return !!(cur && cur.cti && cur.cti.compose); };
module.exports = { fold, transfer, Checker, run, on, byLeaf, parse, show };

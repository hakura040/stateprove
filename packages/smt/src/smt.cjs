'use strict';

const R = require('./rational.cjs');
const { cdclInitial, cdclStep } = require('./cdcl-loop-machine.cjs');
const { Simplex } = require('./simplex.cjs');
const BV = require('./bitvec.cjs');

// a numeral as the terms keep it (R.str: n or n/d)
const numOf = (x) => { const [n, d = '1'] = String(x).split('/'); return R.q(n, d); };

const { Unsupported, sexprs, runText: runScript } = require('./smt-lib.cjs');
// ---------------- the heap of VSIDS ----------------
class Heap {
  constructor(act) { this.act = act; this.h = []; this.pos = []; }
  less(a, b) { return this.act[a] > this.act[b]; }
  has(v) { return this.pos[v] >= 0 && this.pos[v] !== undefined; }
  up(i) { const h = this.h, v = h[i]; while (i > 0) { const p = (i - 1) >> 1; if (!this.less(v, h[p])) break; h[i] = h[p]; this.pos[h[i]] = i; i = p; } h[i] = v; this.pos[v] = i; }
  down(i) { const h = this.h, v = h[i], n = h.length; for (;;) { let c = 2 * i + 1; if (c >= n) break; if (c + 1 < n && this.less(h[c + 1], h[c])) c++; if (!this.less(h[c], v)) break; h[i] = h[c]; this.pos[h[i]] = i; i = c; } h[i] = v; this.pos[v] = i; }
  insert(v) { if (this.has(v)) return; this.h.push(v); this.up(this.h.length - 1); }
  pop() { const h = this.h, v = h[0], last = h.pop(); this.pos[v] = -1; if (h.length) { h[0] = last; this.pos[last] = 0; this.down(0); } return v; }
  bump(v) { if (this.has(v)) this.up(this.pos[v]); }
  get size() { return this.h.length; }
}


const E_SCALE = 1n << 64n;
const PI_LO = R.q(3141592653589793238462643383279502884197n, 10n ** 39n), PI_HI = R.add(PI_LO, R.q(1n, 10n ** 39n)); // pi in [PI_LO, PI_HI]
const bits = (x) => (x < 0n ? -x : x).toString(2).length;
function outward(lo, hi) { // the same interval with denominators 2^64, widened
  const f = (x, up) => { const n = x.n * E_SCALE, t = n / x.d; return R.q(up ? (n > t * x.d ? t + 1n : t) : (n < t * x.d ? t - 1n : t), E_SCALE); };
  return [f(lo, false), f(hi, true)];
}
function taylorSinCos(op, r) { // |r| <= 4: the partial sum and the bound of the remainder |r|^(n+1)/(n+1)!
  let term = op === 'sin' ? r : R.ONE, sum = R.ZERO, n = op === 'sin' ? 1 : 0;
  for (let i = 0; i < 80; i += 1) {
    sum = R.add(sum, term);
    const next = R.div(R.mul(R.mul(term, r), r), R.q(BigInt((n + 1) * (n + 2))));
    n += 2; term = R.neg(next);
    const rem = R.sign(next) < 0 ? R.neg(next) : next; // the series alternates with terms falling from |r| <= 4 on once n >= 4
    if (n > 6 && R.cmp(rem, R.q(1n, 1n << 70n)) < 0) return [R.sub(sum, rem), R.add(sum, rem)];
  }
  return null;
}
function encloseSinCos(op, a) {
  if (bits(a.n) > 4096 || bits(a.d) > 4096) return null;
  const abs = R.sign(a) < 0 ? R.neg(a) : a; if (R.cmp(abs, R.q(1n << 40n)) > 0) return null;
  // a = r + 2 k pi with k = round(a / 2 pi); r lies in [a - 2k PI_HI, a - 2k PI_LO] (k >= 0) or the other way (k < 0)
  const k = R.floor(R.add(R.div(a, R.mul(R.q(2n), PI_LO)), R.q(1n, 2n))).n;
  const r1 = R.sub(a, R.mul(R.q(2n * k), PI_LO)), r2 = R.sub(a, R.mul(R.q(2n * k), PI_HI));
  const [rl, rh] = R.cmp(r1, r2) <= 0 ? [r1, r2] : [r2, r1];
  // the point r: rl rounded down to the grid 2^-64; |sin r' - sin r''| <= |r' - r''|, so the width rh - rl plus 2^-64 is added
  const rp = outward(rl, rl)[0], w = R.add(R.sub(rh, rp), R.q(1n, E_SCALE));
  if (R.cmp(R.sign(rp) < 0 ? R.neg(rp) : rp, R.q(4n)) > 0) return null;
  const t = taylorSinCos(op, rp); if (!t) return null;
  let lo = R.sub(t[0], w), hi = R.add(t[1], w);
  if (R.cmp(lo, R.MINUS_ONE) < 0) lo = R.MINUS_ONE; if (R.cmp(hi, R.ONE) > 0) hi = R.ONE;
  return outward(lo, hi);
}
function rootDown(t, qd) { // the largest y on the grid 2^-64 with y^qd <= t (t >= 0), by bisection with exact comparisons
  let lo = R.ZERO, hi = R.cmp(t, R.ONE) > 0 ? t : R.ONE;
  const pw = (y) => { let x = R.ONE; for (let i = 0; i < qd; i += 1) x = R.mul(x, y); return x; };
  for (let i = 0; i < 140; i += 1) { const mid = outward(R.div(R.add(lo, hi), R.q(2n)), R.ZERO)[0]; if (R.cmp(pw(mid), t) <= 0) lo = mid; else hi = mid; if (R.cmp(R.sub(hi, lo), R.q(1n, E_SCALE)) <= 0) break; }
  return [lo, hi]; // lo^qd <= t < hi^qd when the loop ended by the width; else [lo, hi] still holds the root
}
function enclosePow(a, b) { // a^b with b = p / q, q <= 16, |p| <= 64; a < 0 only with an integer b; 0^b with b <= 0 is not computed
  if (bits(a.n) > 512 || bits(a.d) > 512 || b.d > 16n || (b.n < 0n ? -b.n : b.n) > 64n) return null;
  if (R.isZero(a)) return R.sign(b) > 0 ? [R.ZERO, R.ZERO] : null;
  if (R.sign(a) < 0 && b.d !== 1n) return null;
  let t = R.ONE; const p = b.n < 0n ? -b.n : b.n, ab = R.sign(a) < 0 ? R.neg(a) : a;
  for (let i = 0n; i < p; i += 1n) t = R.mul(t, ab);
  if (b.n < 0n) t = R.div(R.ONE, t);
  let lo, hi;
  if (b.d === 1n) { lo = t; hi = t; } else { const qd = Number(b.d); [lo, hi] = rootDown(t, qd); }
  if (R.sign(a) < 0 && (p % 2n === 1n)) [lo, hi] = [R.neg(hi), R.neg(lo)];
  return outward(lo, hi);
}
function enclose(op, a, b) {
  try {
    if (op === 'sin' || op === 'cos') return encloseSinCos(op, a);
    if (op === 'tan') { const s = encloseSinCos('sin', a), c = encloseSinCos('cos', a); if (!s || !c || (R.sign(c[0]) <= 0 && R.sign(c[1]) >= 0)) return null;
      const qs = [R.div(s[0], c[0]), R.div(s[0], c[1]), R.div(s[1], c[0]), R.div(s[1], c[1])].sort(R.cmp); return outward(qs[0], qs[3]); }
    if (op === 'pow') return enclosePow(a, b);
  } catch (e) { return null; }
  return null;
}
// a finite double as the rational it is (its value in the model of a sat answer; never a lemma)
function fromDouble(x) {
  if (!Number.isFinite(x)) return R.ZERO; if (x === 0) return R.ZERO;
  const dv = new DataView(new ArrayBuffer(8)); dv.setFloat64(0, x); const hi = dv.getUint32(0), lo = dv.getUint32(4);
  const sgn = hi >>> 31 ? -1n : 1n, ex = (hi >>> 20) & 0x7ff, man = (BigInt(hi & 0xfffff) << 32n) | BigInt(lo);
  const m = ex ? man | (1n << 52n) : man, e = (ex ? ex : 1) - 1075;
  return e >= 0 ? R.q(sgn * (m << BigInt(e))) : R.q(sgn * m, 1n << BigInt(-e));
}

class Solver {
  constructor(opts = {}) {
    this.maxConflicts = opts.maxConflicts ?? Infinity; this.maxBranches = opts.maxBranches ?? 10000; this.deadline = opts.deadline ?? Infinity;
    // terms
    this.terms = []; this.key = new Map(); this.names = new Map(); // name -> term id
    // SAT
    this.nv = 0; this.assign = [0]; this.level = [0]; this.reason = [null]; this.act = [0]; this.phase = [false]; this.watch = [[], []];
    this.clauses = []; this.trail = []; this.trailLim = []; this.qhead = 0; this.inc = 1; this.heap = new Heap(this.act); this.ok = true;
    // theory
    this.S = new Simplex(); this.atomOf = []; this.forms = new Map(); this.varOf = new Map(); this.arithVars = [];

    this.cuts = 0; this.cutsHere = 0; this.intCalls = 0; this.maxCuts = opts.maxCuts ?? 32; this.cutEvery = opts.cutEvery ?? 8; // measured (int, knapsack): more cuts did not help this.gomory = opts.gomory !== false;
    this.funs = new Map(); this.defs = new Map(); this.ufApps = []; this.eagerAckermann = opts.eagerAckermann === true; this.ufPairs = new Set(); this.ufRounds = 0;
    // "large" is opt-in: preserve the plain scan on short lists, and the
    // caller's explicit true/false choice even under a process-wide setting.
    this.largeScan = opts.sortedScan === 'large' || (opts.sortedScan === undefined &&
      typeof process !== 'undefined' && !!process.env && process.env.SML_SORTED_SCAN === 'large');
    this.atomsOn = []; this.boundIndex = []; this.looked = 0; this.sortedScan = opts.sortedScan === true || (opts.sortedScan === undefined && typeof process !== 'undefined' && !!process.env && process.env.SML_SORTED_SCAN === '1');   this.learnts = []; this.nextReduce = opts.reduceAt ?? 2000; this.theoryProp = opts.theoryProp !== false; this.realProp = opts.realProp === true; this.rowProp = opts.rowProp === true; this.rowImplied = 0; this.rowMaxLen = opts.rowMaxLen ?? 6; this.rowIntOnly = opts.rowIntOnly !== false; this.rowPureInt = opts.rowPureInt !== false; this.rowCap = opts.rowCap ?? Infinity; this.rowHere = 0; this.realCap = opts.realCap ?? Infinity; this.prods = []; this.trigs = []; this.divNames = new Map(); this.nlDone = new Set(); this.nlRounds = opts.nlRounds ?? 200; this.nlRoundsHere = 0; this.nlAdded = 0; this.nlLogSkip = false; this.nlViolated = 0; this.realHere = 0; this.realImplied = 0; this.rowSkipped = 0; this.branchOrder = opts.branchOrder || 'fraction'; this.implied = 0; this.reduced = 0; this.scanned = new WeakMap(); this.skippedScans = 0; this.scanSkip = opts.scanSkip !== false;

    this.minimize = opts.minimize !== false; this.minimized = 0; this.popRemoved = 0;
    this.tvar = new Map(); // term id -> SAT var (booleans)
    this.intRows = new Map(); // simplex variable of an integer form -> its definition over the simplex variables of integer terms
    this.lvls = []; // activation literals of push levels
    // (solver analysis report 3.5): the clauses that have the literal -a of an activation a, by a (registered when they are made),
    // so that pop marks only those instead of reading every clause; the watch lists drop marked clauses as propagation meets them, and
    // the clause lists are compacted once half of them are marked
    this.byAct = new Map(); this.popMarked = 0;
    this.conflicts = 0; this.decisions = 0; this.branches = 0; this.stats = {};

    this.proof = opts.proof ? { log: [], atoms: {}, ints: {} } : null; this.impliedLogged = new Set();
  }
  // (solver analysis report 3.1): a theory lemma from a simplex conflict carries the Farkas multipliers of its literals (farkas, as
  // strings, in the order of lits), so that check-unsat can add them up in linear time instead of the elimination
  plog(k, lits, farkas) { if (this.proof) { const e = { k, lits: lits.slice() }; if (farkas) e.farkas = farkas; this.proof.log.push(e); } }
  theoryLemma(conf) { const c = conf.map((l) => -l); this.plog('theory', c, conf.farkas && conf.complete ? conf.farkas.map((k) => R.str(k)) : undefined); return c; }
  proofData() { return this.proof; }

  // ---------------- terms ----------------
  mk(op, args = [], sort, extra) {
    // a number keeps its sort in the key (before: 2.0 and 2 were one term 'num||2', and the sort of the first one made stayed: after
    // 2.0, (div x 2) was refused as div of a Real)
    const k = op + '|' + args.join(',') + '|' + (extra === undefined ? '' : String(extra)) + (op === 'num' ? '|' + sort : '');
    let t = this.key.get(k); if (t !== undefined) return t;
    t = this.terms.length; this.terms.push({ op, args, sort, extra }); this.key.set(k, t); return t;
  }

  declareFun(name, args, sort) { if (this.funs.has(name)) return; this.funs.set(name, { args, sort, apps: [] }); }
  app(name, A) {
    const f = this.funs.get(name);
    if (A.length !== f.args.length) throw new Unsupported('the function ' + name + ' with ' + A.length + ' arguments');
    // the sort of each argument is the declared one (before: (f true) of (declare-fun f (Int) Int) was taken); Int for Real is taken
    // as the solver mixes them in arithmetic
    A.forEach((a, i) => { const so = this.sortOf(a), want = f.args[i];
      if (so !== want && !(so === 'Int' && want === 'Real')) throw new Unsupported('the function ' + name + ': argument ' + (i + 1) + ' of sort ' + so + ', declared ' + want); });
    const key = 'app|' + name + '|' + A.join(','); if (this.key.has(key)) return this.key.get(key);
    const v = this.mk('var', [], f.sort, '#uf' + this.terms.length + '|' + name); this.key.set(key, v);
    // (solver analysis report 3.3): the clauses are added when a model needs them (ufRefine), unless opts.eagerAckermann
    if (this.eagerAckermann) for (const o of f.apps) this.congruence({ args: A, v }, o);
    f.apps.push({ args: A, v }); this.ufApps.push([this.terms[v].extra, v]);
    return v;
  }
  // the clause (a1 = b1 and .. and an = bn) -> (f a = f b) of two applications of one function (an input clause: it holds for every f)
  congruence(p, o) {
    const eq = (x, y) => (this.sortOf(x) === 'Bool' ? this.mk('iff', [x, y], 'Bool') : this.mk('=', [x, y], 'Bool'));
    const same = p.args.map((x, i) => (x === o.args[i] ? null : this.lit(eq(x, o.args[i])))).filter((l) => l !== null);
    this.addClause([...same.map((l) => -l), this.lit(eq(p.v, o.v))]);
  }
  // (solver analysis report 3.3, lazy Ackermann): before, every two applications of f had their clause when the second was made
  // (m applications: m(m-1)/2 clauses, each with equality atoms and simplex rows; m = 80 took over 5 s). Now after a sat answer the
  // applications are grouped by the values of their arguments in the model; two of one group with different values get their clause
  // (at level 0), and the question is asked again. A sat answer is given only when no such pair is left, so the values of the
  // applications define f where it is applied: the same answers as before. Returns the number of clauses added (0: the model holds)
  ufRefine() {
    if (this.eagerAckermann || !this.ufApps.length) return 0;
    const m = this.auxModel(), key = (t) => { const v = this.evalTerm(t, m); return v && typeof v === 'object' ? R.str(v) : String(v); };
    let added = 0;
    for (const f of this.funs.values()) {
      if (f.apps.length < 2) continue; const groups = new Map();
      for (const o of f.apps) {
        const k = o.args.map(key).join('|'), first = groups.get(k); if (!first) { groups.set(k, o); continue; }
        if (key(o.v) === key(first.v)) continue;
        const pk = first.v + ' ' + o.v; if (this.ufPairs.has(pk)) continue; this.ufPairs.add(pk);
        this.congruence(o, first); added++; if (!this.ok) return added;
      }
    }
    this.ufRounds += added ? 1 : 0; return added;
  }

  nlTier() { const v = typeof process !== 'undefined' && process.env ? process.env.SML_NRA_TIER : undefined; const n = v === undefined || v === '' ? 4 : Number(v); return Number.isInteger(n) && n >= 0 && n <= 4 ? n : 4; }
  // the value of each term in a snapshot of the simplex (the infinitesimal taken small enough for every bound)
  snapVal(sn) { const pairs = []; for (let x = 0; x < sn.val.length; x++) { if (sn.lo[x]) pairs.push([sn.lo[x], sn.val[x]]); if (sn.hi[x]) pairs.push([sn.val[x], sn.hi[x]]); }
    // the integer solution of utvpiModel (sn.over) is the model said: its values first (before: the fractional values of the simplex
    // were checked, 2 x = 1 over the integers was sat with x = 1/2 checked and x = 0 said)
    const d = R.deltaFor(pairs); return (t) => { const x = this.varOf.get(t); return x === undefined ? R.ZERO : sn.over && sn.over.has(x) ? sn.over.get(x) : sn.val[x] === undefined ? null : R.dvalue(sn.val[x], d); }; }
  // Tier 1: the model of the linear part breaks m = x y for some products. Ask again with each such product fixed at a point of it
  // (x = a, y = b, m = a b; for a quotient q = m / y of reals, y and m kept and q = m / y; mode 1 keeps m and moves one real factor). The
  // answer sat is taken only when that model satisfies every product exactly (and the functions of ufRefine); else the snapshot of the
  // model is put back (the setter of modelVals would clear it: the report's note 1) and nlRefine goes on. The fixed values are
  // assumptions of this one question: nothing of them stays
  nlComplete(ls) {
    if (!this.prods.length || this.trigs.length) return false;
    const sn = this.modelSnap; if (!sn) return false;
    const val = this.snapVal(sn), eqLit = (t, v) => this.bound({ m: new Map([[t, R.ONE]]), c: R.neg(v) }, '=');
    const fixOf = (mode) => { const fix = []; let broken = false;
      for (const p of this.prods) { const a = val(p.x), b = val(p.y), c = val(p.m); if (a === null || b === null || c === null) return null; if (R.eq(c, R.mul(a, b))) continue; broken = true;
        if (p.div && p.q !== undefined && p.dvar !== undefined) { const dv = val(p.dvar); if (dv === null) return null;
          if (R.isZero(dv)) fix.push(eqLit(p.dvar, R.ZERO), eqLit(p.m, R.ZERO));
          else if (this.sortOf(p.q) === 'Real') fix.push(eqLit(p.dvar, dv), eqLit(p.m, c), eqLit(p.q, R.div(c, dv)));
          else fix.push(eqLit(p.x, a), eqLit(p.y, b), eqLit(p.m, R.mul(a, b))); }
        else if (mode === 1 && p.x !== p.y && this.sortOf(p.y) === 'Real' && !R.isZero(a)) fix.push(eqLit(p.x, a), eqLit(p.m, c), eqLit(p.y, R.div(c, a)));
        else if (mode === 1 && p.x !== p.y && this.sortOf(p.x) === 'Real' && !R.isZero(b)) fix.push(eqLit(p.y, b), eqLit(p.m, c), eqLit(p.x, R.div(c, b)));
        else fix.push(eqLit(p.x, a), eqLit(p.y, b), eqLit(p.m, R.mul(a, b))); }
      return broken ? fix : true; };
    const keepSnap = this.modelSnap, keepCache = this.modelCache, keepMax = this.maxConflicts;
    for (const mode of [0, 1]) {
      const fix = fixOf(mode); if (fix === true) return true; if (!fix) continue;
      this.maxConflicts = Math.min(keepMax, 200); let r2; try { r2 = this.solve([...(ls || []), ...fix]); } finally { this.maxConflicts = keepMax; }
      if (r2 === 'sat' && !this.ufRefine() && this.modelSnap) { const v2 = this.snapVal(this.modelSnap);
        if (this.prods.every((p) => { const a = v2(p.x), b = v2(p.y), c = v2(p.m); return a !== null && b !== null && c !== null && R.eq(c, R.mul(a, b)); })) return true; }
      this.modelSnap = keepSnap; this.modelCache = keepCache;
      if (!this.ok) return false;
      // the question with the fixed values may give a factor its first variable of the simplex (after the snapshot): the old model has no
      // value for it, so ask again for a model of the whole (coi45m/Divide: 100 % d lost its FAILS when nlRefine read null there)
      { const v0 = this.snapVal(keepSnap); if (this.prods.some((p) => v0(p.x) === null || v0(p.y) === null || v0(p.m) === null)) return 'again'; }
      if (mode === 0 && !this.prods.some((p) => !p.div && p.x !== p.y)) break; }
    return false;
  }
  solveUF(ls) { const tier = this.nlTier(); this.nlRoundsHere = 0; let again = 0; for (;;) { const r = this.solve(ls); if (r !== 'sat' || this.ufRefine()) { if (r !== 'sat') return r; continue; }
      if (tier >= 1 && this.prods.length && !this.trigs.length) { const c = this.nlComplete(ls); if (c === true) return 'sat'; if (c === 'again' && this.ok && ++again <= 8) continue; }
      if (!this.ok) return 'unsat';
      if (!this.nlRefine()) { if (this.nlViolated) { this.unknown = true; return 'unknown'; } return r; } if (this.nlRoundsHere > this.nlRounds || Date.now() > this.deadline) { this.unknown = true; return 'unknown'; } } }
  // (solver soundness report 2.3): only the sorts the solver has (before: any other sort, (Array Int Int) say, became a number)
  // (fuzzing report 3.2): a bit-vector width is a whole number above 0 (before: (_ BitVec 0) was taken)
  static okSort(so) { return ['Int', 'Real', 'Bool'].includes(so) || (typeof so === 'string' && /^BV[1-9]\d*$/.test(so)); }
  declare(name, sort) { sort = BV.sortName(sort); if (!Solver.okSort(sort)) throw new Unsupported('the sort ' + JSON.stringify(sort));
    if (this.names.has(name)) return this.names.get(name); const t = this.mk('var', [], sort, name); this.names.set(name, t); return t; }
  sortOf(t) { return this.terms[t].sort; }

  // an s-expression to a term
  term(e, env = new Map()) {
    if (typeof e === 'string') {
      if (env.has(e)) return env.get(e);
      if (e === 'true') return this.mk('true', [], 'Bool'); if (e === 'false') return this.mk('false', [], 'Bool');
      if (/^-?\d+$/.test(e)) return this.mk('num', [], 'Int', R.str(R.parse(e)));
      if (/^-?\d+\.\d+$/.test(e)) return this.mk('num', [], 'Real', R.str(R.parse(e)));
      if (e[0] === '#') { const b = this.bvLiteral(e); if (b !== null) return b; }
      if (this.names.has(e)) return this.names.get(e);
      if (this.defs.has(e)) return this.define(e, [], env);
      throw new Error('smt: unknown name ' + e);
    }
    const [h, ...a] = e;
    // bit-vectors (bitvec.cjs): (_ bvK n) and the indexed functions ((_ extract i j) x)
    if (h === '_' && /^bv\d+$/.test(a[0])) return this.bvConst(BigInt(a[0].slice(2)), Number(a[1]));
    if (Array.isArray(h) && h[0] === '_') return this.bvTerm(h[1], a.map((x) => this.term(x, env)), h.slice(2).map(Number));
    if (h === 'let') { const env2 = new Map(env); for (const [n, v] of a[0]) env2.set(n, this.term(v, env)); return this.term(a[1], env2); }
    if (h === '!') return this.term(a[0], env);
    const A = a.map((x) => this.term(x, env));
    // (fuzzing report 3.3): the number of arguments of each operator (before: (not false true) read only false, (= x) was true,
    // (+) and (ite c x) threw a TypeError)
    const ARITY = { not: [1, 1], and: [1, Infinity], or: [1, Infinity], '=>': [2, Infinity], xor: [2, Infinity], ite: [3, 3], '=': [2, Infinity], distinct: [2, Infinity],
      '<=': [2, Infinity], '<': [2, Infinity], '>=': [2, Infinity], '>': [2, Infinity], '+': [1, Infinity], '-': [1, Infinity], '*': [1, Infinity], '/': [2, Infinity], to_real: [1, 1], to_int: [1, 1], sqrt: [1, 1], sin: [1, 1], cos: [1, 1], tan: [1, 1], pow: [2, 2], abs: [1, 1] };
    if (typeof h === 'string' && Object.hasOwn(ARITY, h) && !this.defs.has(h)) { const [lo, hi] = ARITY[h]; if (A.length < lo || A.length > hi) throw new Unsupported(h + ' of ' + A.length + ' argument' + (A.length === 1 ? '' : 's') + ' (' + (lo === hi ? lo : lo + ' or more') + ' expected)'); }
    // (solver soundness report 2.3): the sorts of the arguments are checked (before: a Bool given to arithmetic or compared with a
    // number was read as a number, so (= x b) with x Int and b Bool was sat)
    const bools = () => { for (const x of A) if (this.sortOf(x) !== 'Bool') throw new Unsupported('the function ' + h + ' of a ' + this.sortOf(x) + ' argument (Bool expected)'); };
    const nums = () => { for (const x of A) { const so = this.sortOf(x); if (so !== 'Int' && so !== 'Real') throw new Unsupported('the function ' + h + ' of a ' + so + ' argument (Int or Real expected)'); } };
    if (typeof h === 'string' && this.defs.has(h)) return this.define(h, A, env);
    switch (h) {
      case 'not': bools(); if (A.length !== 1) throw new Error('smt: not needs one argument'); return this.mk('not', A, 'Bool');
      case 'and': bools(); return A.length === 1 ? A[0] : this.mk('and', A, 'Bool');
      case 'or': bools(); return A.length === 1 ? A[0] : this.mk('or', A, 'Bool');
      // => is right associative and xor left associative over more than two arguments (SMT-LIB); before only the first
      // two were read
      case '=>': bools(); return A.slice(0, -1).reduceRight((acc, x) => this.mk('or', [this.mk('not', [x], 'Bool'), acc], 'Bool'), A[A.length - 1]);
      case 'xor': bools(); return A.slice(1).reduce((acc, x) => this.mk('not', [this.mk('iff', [acc, x], 'Bool')], 'Bool'), A[0]);
      case 'ite': if (this.sortOf(A[0]) !== 'Bool') throw new Unsupported('ite of a ' + this.sortOf(A[0]) + ' condition');
        if (this.sortOf(A[1]) !== this.sortOf(A[2]) && !(['Int', 'Real'].includes(this.sortOf(A[1])) && ['Int', 'Real'].includes(this.sortOf(A[2])))) throw new Unsupported('ite of a ' + this.sortOf(A[1]) + ' and a ' + this.sortOf(A[2]) + ' branch');
        return this.mk('ite', A, this.sortOf(A[1]) === 'Bool' ? 'Bool' : BV.isBV(this.sortOf(A[1])) ? this.sortOf(A[1]) : this.joinSort(A[1], A[2]));
      // (solver soundness report 2.1): a chain of Bool terms is a chain of iff (before: (= a b c) of Bools made the arithmetic =, a
      // wrong sat); the sorts must agree (Int and Real may meet)
      case '=': if (A.length < 2) throw new Error('smt: = needs two arguments');
        return A.length === 2 ? this.eq2(A[0], A[1]) : this.mk('and', A.slice(1).map((x, i) => this.eq2(A[i], x)), 'Bool');
      case 'distinct': { const ps = []; for (let i = 0; i < A.length; i++) for (let j = i + 1; j < A.length; j++) ps.push(this.mk('not', [this.term(['=', a[i], a[j]], env)], 'Bool')); return ps.length === 1 ? ps[0] : this.mk('and', ps, 'Bool'); }
      // a chain (<= a b c) is (and (<= a b) (<= b c)) (SMT-LIB :chainable); before the arguments after the second were
      // dropped, so (<= 0 x 3) said only 0 <= x (a wrong sat)
      case '<=': case '<': case '>=': case '>': if (A.length < 2) throw new Error('smt: ' + h + ' needs two arguments'); nums();
        return A.length === 2 ? this.mk(h, A, 'Bool') : this.mk('and', A.slice(1).map((x, i) => this.mk(h, [A[i], x], 'Bool')), 'Bool');
      case '+': nums(); return this.mk('+', A, this.joinSort(...A));
      case '-': nums(); return A.length === 1 ? this.mk('neg', A, this.sortOf(A[0])) : this.mk('-', A, this.joinSort(...A));
      case '*': nums(); return this.mk('*', A, this.joinSort(...A));
      // (solver soundness report 2.2): / is left associative: (/ a b c) is (/ (/ a b) c) (before: c was dropped)
      case '/': nums(); if (A.length < 2) throw new Error('smt: / needs two arguments'); return A.slice(1).reduce((acc, x) => this.mk('/', [acc, x], 'Real'), A[0]);
      case 'to_real': nums(); return this.mk('to_real', A, 'Real');
      case 'to_int': nums(); return this.mk('to_int', A, 'Int');
      case 'sqrt': nums(); return this.mk('sqrt', A, 'Real');
      case 'sin': case 'cos': case 'tan': nums(); return this.mk(h, A, 'Real');
      case 'pow': nums(); return this.mk('pow', A, 'Real');

      case 'div': case 'mod': if (A.length !== 2 || A.some((x) => this.sortOf(x) !== 'Int')) throw new Unsupported('the function ' + h + ' (two Int arguments)');
        return this.mk(h, A, 'Int');
      case 'abs': { if (A.length !== 1) throw new Unsupported('abs of ' + A.length + ' arguments'); const z = this.mk('num', [], this.sortOf(A[0]), '0');
        return this.mk('ite', [this.mk('>=', [A[0], z], 'Bool'), A[0], this.mk('neg', [A[0]], this.sortOf(A[0]))], this.sortOf(A[0])); }
      // (solver analysis report 3.8): bvsdiv, bvsrem and bvsmod as SMT-LIB defines them (QF_BV), by the signs, bvneg and
      // bvudiv / bvurem (before: Unsupported)
      case 'bvsdiv': case 'bvsrem': case 'bvsmod': {
        if (A.length !== 2 || !BV.isBV(this.sortOf(A[0])) || this.sortOf(A[0]) !== this.sortOf(A[1])) throw new Unsupported('the function ' + h + ' of sorts ' + A.map((x) => this.sortOf(x)).join(' '));
        const n = Number(this.sortOf(A[0]).slice(2)), z = ['_', 'bv0', String(n)], env2 = new Map([['%s', A[0]], ['%t', A[1]]]);
        const ns = ['bvslt', '%s', z], nt = ['bvslt', '%t', z], neg = (x) => ['bvneg', x], abs = (x, nx) => ['ite', nx, neg(x), x];
        let e;
        if (h === 'bvsdiv') { const q = ['bvudiv', abs('%s', ns), abs('%t', nt)]; e = ['ite', ['xor', ns, nt], neg(q), q]; }
        else if (h === 'bvsrem') { const r = ['bvurem', abs('%s', ns), abs('%t', nt)]; e = ['ite', ns, neg(r), r]; }
        else { const u = ['bvurem', abs('%s', ns), abs('%t', nt)];
          e = ['ite', ['=', u, z], u, ['ite', ['and', ['not', ns], ['not', nt]], u, ['ite', ['and', ns, ['not', nt]], ['bvadd', neg(u), '%t'], ['ite', ['and', ['not', ns], nt], ['bvadd', u, '%t'], neg(u)]]]]; }
        return this.term(e, env2);
      }
      default: if (this.funs.has(h)) return this.app(h, A); if (BV.OPS.has(h)) return this.bvTerm(h, A); if (BV.PREDS.has(h)) return this.bvPredTerm(h, A);
        throw new Unsupported('the function ' + h);
    }
  }
  joinSort(...ts) {
    for (const t of ts) { const so = this.sortOf(t); if (so !== 'Int' && so !== 'Real') throw new Unsupported('a ' + so + ' term where a number is expected'); }
    return ts.some((t) => this.sortOf(t) === 'Real') ? 'Real' : 'Int';
  }
  // two terms equal: iff for Bool, = for numbers (Int and Real may meet) and for bit-vectors of one width; other pairs are refused
  eq2(x, y) {
    const sx = this.sortOf(x), sy = this.sortOf(y), num = (so) => so === 'Int' || so === 'Real';
    if (sx === 'Bool' && sy === 'Bool') return this.mk('iff', [x, y], 'Bool');
    if ((num(sx) && num(sy)) || (BV.isBV(sx) && sx === sy)) return this.mk('=', [x, y], 'Bool');
    throw new Unsupported('= of a ' + sx + ' and a ' + sy + ' term');
  }
  // (solver soundness report 2.5): (define-fun f ((x S) ..) R body): an application is the body with the parameters bound to the
  // arguments (as let); the body sees only its parameters and the declared names. The sorts of the arguments and of the body are checked
  defineFun(name, params, sort, body) {
    if (this.defs.has(name) || this.names.has(name) || this.funs.has(name)) throw new Error('smt: ' + name + ' is defined already');
    const d = { params: params.map(([n, so]) => [n, BV.sortName(so)]), sort: BV.sortName(sort), body };
    for (const so of [d.sort, ...d.params.map((x) => x[1])]) if (!Solver.okSort(so)) throw new Unsupported('the sort ' + JSON.stringify(so));
    this.defs.set(name, d);
  }
  define(name, A, env) {
    const d = this.defs.get(name), num = (so) => so === 'Int' || so === 'Real';
    if (A.length !== d.params.length) throw new Error('smt: ' + name + ' takes ' + d.params.length + ' arguments (got ' + A.length + ')');
    const ok = (so, want) => so === want || (want === 'Real' && so === 'Int');
    const env2 = new Map(); d.params.forEach(([n, so], i) => { if (!ok(this.sortOf(A[i]), so)) throw new Unsupported('the argument ' + n + ' of ' + name + ' is a ' + this.sortOf(A[i]) + ', not a ' + so); env2.set(n, A[i]); });
    const t = this.term(d.body, env2); if (!ok(this.sortOf(t), d.sort) && !(num(this.sortOf(t)) && num(d.sort))) throw new Unsupported('the body of ' + name + ' is a ' + this.sortOf(t) + ', not a ' + d.sort);
    return t;
  }

  // a numeric term as a linear form { m: Map(term var -> rational), c: rational }
  lin(t) {
    const T = this.terms[t];
    switch (T.op) {
      case 'num': return { m: new Map(), c: numOf(T.extra) };
      case 'var': return { m: new Map([[t, R.ONE]]), c: R.ZERO };
      case 'to_real': return this.lin(T.args[0]);
      case 'neg': return this.scale(this.lin(T.args[0]), R.MINUS_ONE);
      case '+': return T.args.map((a) => this.lin(a)).reduce((x, y) => this.addLin(x, y));
      case '-': return T.args.slice(1).reduce((x, a) => this.addLin(x, this.scale(this.lin(a), R.MINUS_ONE)), this.lin(T.args[0]));
      case '*': { let k = R.ONE, rest = null; for (const a of T.args) { const l = this.lin(a); if (l.m.size === 0) k = R.mul(k, l.c); else if (rest) rest = this.mulLin(rest, l); else rest = l; }
        return rest ? this.scale(rest, k) : { m: new Map(), c: k }; }
      case '/': { if (T.args.length !== 2) throw new Error('smt: / of ' + T.args.length + ' arguments'); const d = this.lin(T.args[1]); if (d.m.size) return { m: new Map([[this.divReal(T.args[0], T.args[1]), R.ONE]]), c: R.ZERO }; if (R.isZero(d.c)) throw new Unsupported('a division by 0'); return this.scale(this.lin(T.args[0]), R.div(R.ONE, d.c)); }
      case 'ite': return { m: new Map([[this.iteVar(t), R.ONE]]), c: R.ZERO };
      case 'to_int': return { m: new Map([[this.toIntVar(t), R.ONE]]), c: R.ZERO };
      case 'sqrt': return { m: new Map([[this.sqrtVar(t), R.ONE]]), c: R.ZERO };
      case 'sin': case 'cos': case 'tan': return { m: new Map([[this.trigVar(T.op, t), R.ONE]]), c: R.ZERO };
      case 'pow': return { m: new Map([[this.powVar(t), R.ONE]]), c: R.ZERO };
      case 'div': case 'mod': { const d = this.divVars(T.args[0], T.args[1]); return { m: new Map([[T.op === 'div' ? d.q : d.r, R.ONE]]), c: R.ZERO }; }
      default: throw new Unsupported('a numeric term ' + T.op);
    }
  }
  scale(l, k) { const m = new Map(); if (!R.isZero(k)) for (const [x, c] of l.m) m.set(x, R.mul(c, k)); return { m, c: R.mul(l.c, k) }; }
  addLin(a, b) { const m = new Map(a.m); for (const [x, c] of b.m) { const v = R.add(m.get(x) || R.ZERO, c); if (R.isZero(v)) m.delete(x); else m.set(x, v); } return { m, c: R.add(a.c, b.c) }; }

  // a numeric ite: a new variable v with (c -> v = a) and (not c -> v = b)
  iteVar(t) {
    const k = 'itev|' + t; if (this.key.has(k)) return this.key.get(k);
    const T = this.terms[t], v = this.mk('var', [], T.sort, '#ite' + t); this.key.set(k, v);
    const c = this.lit(T.args[0]), ea = this.lit(this.mk('=', [v, T.args[1]], 'Bool')), eb = this.lit(this.mk('=', [v, T.args[2]], 'Bool'));
    this.addClause([-c, ea]); this.addClause([c, eb]);
    return v;
  }
  // (PRV-03): to_int(r) = floor(r) by a new Int v with to_real(v) <= r < to_real(v) + 1 (input clauses: v is new, they only name it)
  toIntVar(t) {
    const k = 'tointv|' + t; if (this.key.has(k)) return this.key.get(k);
    const T = this.terms[t], v = this.mk('var', [], 'Int', '#toint' + t); this.key.set(k, v);
    const vr = this.mk('to_real', [v], 'Real'), one = this.mk('num', [], 'Real', '1');
    const c1 = this.lit(this.mk('<=', [vr, T.args[0]], 'Bool'));
    const c2 = this.lit(this.mk('<', [T.args[0], this.mk('+', [vr, one], 'Real')], 'Bool'));
    this.addClause([c1]); this.addClause([c2]);
    return v;
  }

  sqrtVar(t) {
    const k = 'sqrtv|' + t; if (this.key.has(k)) return this.key.get(k);
    const T = this.terms[t], y = this.mk('var', [], 'Real', '#sqrt' + t); this.key.set(k, y);
    const z = this.mk('num', [], 'Real', '0');
    const neg = this.lit(this.mk('<', [T.args[0], z], 'Bool'));
    const yge = this.lit(this.mk('>=', [y, z], 'Bool'));
    const m = this.prodVar({ m: new Map([[y, R.ONE]]), c: R.ZERO }, { m: new Map([[y, R.ONE]]), c: R.ZERO });
    const eq = this.bound(this.addLin({ m: new Map([[m, R.ONE]]), c: R.ZERO }, this.scale(this.lin(T.args[0]), R.MINUS_ONE)), '=');
    this.addClause([yge]);
    this.addClause([neg, eq]);
    return y;
  }

  trigVar(op, t) {
    const T = this.terms[t], arg = T.args[0];
    const k = 'trig|' + op + '|' + arg; if (this.key.has(k)) return this.key.get(k);
    const v = this.mk('var', [], 'Real', '#' + op + arg); this.key.set(k, v);
    const z = this.mk('num', [], 'Real', '0'), one = this.mk('num', [], 'Real', '1'), mone = this.mk('neg', [one], 'Real');
    const x = this.factorVar(this.lin(arg));
    if (op === 'sin') {
      this.addClause([this.lit(this.mk('>=', [v, mone], 'Bool'))]);
      this.addClause([this.lit(this.mk('<=', [v, one], 'Bool'))]);
      // |sin(x)| <= |x|: x < 0 or sin(x) <= x; x > 0 or sin(x) >= x
      this.addClause([this.lit(this.mk('<', [x, z], 'Bool')), this.lit(this.mk('<=', [v, x], 'Bool'))]);
      this.addClause([this.lit(this.mk('>', [x, z], 'Bool')), this.lit(this.mk('>=', [v, x], 'Bool'))]);
      this.trigs.push({ op, v, x }); if (this.proof) this.proof.log.push({ k: 'fun', op, v, x });
      const ck = 'trig|cos|' + arg;
      if (this.key.has(ck)) {
        const c = this.key.get(ck);
        const s2 = this.prodVar({ m: new Map([[v, R.ONE]]), c: R.ZERO }, { m: new Map([[v, R.ONE]]), c: R.ZERO });
        const c2 = this.prodVar({ m: new Map([[c, R.ONE]]), c: R.ZERO }, { m: new Map([[c, R.ONE]]), c: R.ZERO });
        this.addClause([this.bound({ m: new Map([[s2, R.ONE], [c2, R.ONE]]), c: R.MINUS_ONE }, '=')]);
      }
    } else if (op === 'cos') {
      this.addClause([this.lit(this.mk('>=', [v, mone], 'Bool'))]);
      this.addClause([this.lit(this.mk('<=', [v, one], 'Bool'))]);
      this.addClause([this.lit(this.mk('<', [x, z], 'Bool')), this.lit(this.mk('>', [x, z], 'Bool')), this.lit(this.mk('=', [v, one], 'Bool'))]);
      this.trigs.push({ op, v, x }); if (this.proof) this.proof.log.push({ k: 'fun', op, v, x });
      const sk = 'trig|sin|' + arg;
      if (this.key.has(sk)) {
        const s = this.key.get(sk);
        const s2 = this.prodVar({ m: new Map([[s, R.ONE]]), c: R.ZERO }, { m: new Map([[s, R.ONE]]), c: R.ZERO });
        const c2 = this.prodVar({ m: new Map([[v, R.ONE]]), c: R.ZERO }, { m: new Map([[v, R.ONE]]), c: R.ZERO });
        this.addClause([this.bound({ m: new Map([[s2, R.ONE], [c2, R.ONE]]), c: R.MINUS_ONE }, '=')]);
      }
    } else if (op === 'tan') {
      const st = this.mk('sin', [arg], 'Real'), ct = this.mk('cos', [arg], 'Real');
      const s = this.trigVar('sin', st), c = this.trigVar('cos', ct);
      const prod = this.prodVar({ m: new Map([[v, R.ONE]]), c: R.ZERO }, { m: new Map([[c, R.ONE]]), c: R.ZERO });
      this.addClause([this.bound({ m: new Map([[c, R.ONE]]), c: R.ZERO }, '='), this.bound({ m: new Map([[prod, R.ONE], [s, R.MINUS_ONE]]), c: R.ZERO }, '=')]);
      this.trigs.push({ op, v, x }); if (this.proof) this.proof.log.push({ k: 'fun', op, v, x });
    }
    return v;
  }
  powVar(t) {
    const T = this.terms[t], a = T.args[0], b = T.args[1];
    const k = 'powv|' + a + '|' + b; if (this.key.has(k)) return this.key.get(k);
    const v = this.mk('var', [], 'Real', '#pow' + t); this.key.set(k, v);
    const z = this.mk('num', [], 'Real', '0');
    const xa = this.factorVar(this.lin(a)), xb = this.factorVar(this.lin(b));
    // Sound axiom: a > 0 => pow(a, b) > 0
    this.addClause([this.lit(this.mk('<=', [xa, z], 'Bool')), this.lit(this.mk('>', [v, z], 'Bool'))]);
    this.trigs.push({ op: 'pow', v, x: xa, y: xb }); if (this.proof) this.proof.log.push({ k: 'fun', op: 'pow', v, x: xa, y: xb }); // (C-161)
    return v;
  }


  mulLin(a, b) { let r = { m: new Map(), c: R.mul(a.c, b.c) };
    for (const [x, kx] of a.m) for (const [y, ky] of b.m) r = this.addLin(r, { m: new Map([[this.prodVar({ m: new Map([[x, R.ONE]]), c: R.ZERO }, { m: new Map([[y, R.ONE]]), c: R.ZERO }), R.mul(kx, ky)]]), c: R.ZERO });
    r = this.addLin(r, this.scale({ m: b.m, c: R.ZERO }, a.c)); return this.addLin(r, this.scale({ m: a.m, c: R.ZERO }, b.c)); }
  factorVar(l) { if (l.m.size === 1 && R.isZero(l.c)) { const [[x, k]] = [...l.m]; if (R.eq(k, R.ONE)) return x; }
    const key = 'fac|' + [...l.m].sort((a, b) => a[0] - b[0]).map(([x, k]) => x + '*' + R.str(k)).join('+') + '+' + R.str(l.c); if (this.key.has(key)) return this.key.get(key);
    const int = [...l.m.keys()].every((x) => this.sortOf(x) === 'Int') && [...l.m.values(), l.c].every((k) => R.isInt(k)), f = this.mk('var', [], int ? 'Int' : 'Real', '#f' + this.terms.length); this.key.set(key, f);
    this.addClause([this.bound(this.addLin(l, { m: new Map([[f, R.MINUS_ONE]]), c: R.ZERO }), '=')]); return f; }
  prodVar(a, b) {
    let x = this.factorVar(a), y = this.factorVar(b); if (y < x) [x, y] = [y, x];
    const key = 'prod|' + x + '|' + y; if (this.key.has(key)) return this.key.get(key);
    const int = this.sortOf(x) === 'Int' && this.sortOf(y) === 'Int', m = this.mk('var', [], int ? 'Int' : 'Real', '#m' + x + '|' + y); this.key.set(key, m);
    const p = { m, x, y }; this.prods.push(p); if (this.proof) this.proof.log.push({ k: 'prod', m, x, y });
    if (x === y) this.nlAdd({ kind: 'sq', a: R.ZERO, b: R.ZERO, lits: [[{ m: new Map([[m, R.ONE]]), c: R.ZERO }, '>=']] }, p);
    return m; }
  // after a sat answer: every product whose value in the model is not x y gets lemmas that hold for every x, y with m = x y and that the
  // model breaks or that cut around its point (a, b) (the values of x and y): the slices x = a -> m = a y and y = b -> m = b x (as two
  // inequalities each) and the four tangent planes, from the sign of (x - a)(y - b) = m - b x - a y + a b. They are logged as nl with
  // their kind and a, b (check-unsat checks each is an instance of its kind). At most nlRounds rounds in a check, then unknown
  nlRefine() {
    if (!this.prods.length && !this.trigs.length) return 0;
    const sn = this.modelSnap; if (!sn) return 0;
    const pairs = []; for (let x = 0; x < sn.val.length; x++) { if (sn.lo[x]) pairs.push([sn.lo[x], sn.val[x]]); if (sn.hi[x]) pairs.push([sn.val[x], sn.hi[x]]); }
    const d = R.deltaFor(pairs), val = (t) => { const x = this.varOf.get(t); return x === undefined ? R.ZERO : sn.over && sn.over.has(x) ? sn.over.get(x) : sn.val[x] === undefined ? null : R.dvalue(sn.val[x], d); };
    const tier = this.nlTier(); let added = 0; this.nlViolated = 0;
    // Tier 3: the variables the bounds in force name (directly, or in a bounded form): a product whose result is among them first
    let active = null;
    if (tier >= 3 && this.prods.length > 1) { active = new Set(); for (const [t, x] of this.varOf) if (sn.lo[x] || sn.hi[x]) active.add(t);
      for (const [fk, form] of this.forms) { if (!sn.lo[form.x] && !sn.hi[form.x]) continue; for (const part of fk.split('+')) { const i = part.indexOf('*'); if (i > 0) active.add(Number(part.slice(0, i))); } } }
    const broken = [];
    for (const p of this.prods) { const a = val(p.x), b = val(p.y), c = val(p.m); if (a === null || b === null || c === null) { this.nlViolated++; continue; } if (R.eq(c, R.mul(a, b))) continue; this.nlViolated++;
      broken.push({ p, a, b, c, on: !active || active.has(p.div && p.q !== undefined ? p.q : p.m) }); }
    // a clause of atoms l op 0 true in the model (Tier 2 adds a lemma only when the model breaks it)
    const holds = ([l, op]) => { let v = l.c; for (const [t, k] of l.m) { const vt = val(t); if (vt === null) return false; v = R.add(v, R.mul(k, vt)); } const g = R.sign(v);
      return op === '<=' ? g <= 0 : op === '<' ? g < 0 : op === '>=' ? g >= 0 : op === '>' ? g > 0 : op === '=' ? g === 0 : false; };
    const refine = (list) => { for (const { p, a, b, c } of list) {
      // the point of the model, then the corners of the bounds of x and y in force (the lemmas there are McCormick's envelopes); Tier 4
      // takes the rational of a bound without its infinitesimal (x > 12 at 12: m1..m4 hold at any point, C-173); not for x*x, whose lemmas
      // (sq, t1..t4) are strict on the bound and would not move a model a little inside it (v53full45t/24_TrigRangeSafe looped)
      const bd = (t) => { const x = this.varOf.get(t), out = []; if (x === undefined || sn.val[x] === undefined) return out; for (const e of [sn.lo[x], sn.hi[x]]) if (e) out.push(tier >= 4 && p.x !== p.y ? e.r : R.dvalue(e, d)); return out; };
      const pts = [[a, b]];
      if (p.x === p.y) {
        const xs = [a, R.ZERO, ...bd(p.x)]; if (this.trigs.some((tr) => tr.v === p.x && (tr.op === 'sin' || tr.op === 'cos'))) xs.push(R.q(3n, 5n), R.q(4n, 5n), R.q(-3n, 5n), R.q(-4n, 5n));
        if (R.sign(c) > 0) {
          const cf = Number(c.n) / Number(c.d);
          if (Number.isFinite(cf) && cf >= 0) {
            const sr = Math.round(Math.sqrt(cf));
            if (sr > 0) xs.push(R.q(BigInt(sr), 1n), R.q(BigInt(-sr), 1n));
          }
        }
        for (const u of xs) pts.push([u, u]);
        for (const u of xs) for (const v of xs) if (R.cmp(u, v) < 0) pts.push([u, v]);
      }
      else { for (const u of [a, ...bd(p.x)]) for (const v of [b, ...bd(p.y)]) pts.push([u, v]); }
      if (tier >= 2 && p.x !== p.y) pts.unshift([R.ZERO, R.ZERO]); // Tier 2: the origin first (the signs)
      // the product of a quotient and its divisor: also the points where one factor is 0 (a bound of the quotient x / y comes from
      // the sign of x and the bounds of y: the tangent planes at (0, lo y) say m >= lo y * d for d >= 0; without them the cuts only move
      // the model's point a little each round, as when x / y <= c is asked). Tier 4: for every product
      if ((p.div || tier >= 4) && p.x !== p.y) for (const [u, v] of [[R.ZERO, b], [a, R.ZERO], ...bd(p.y).map((v) => [R.ZERO, v]), ...bd(p.x).map((u) => [u, R.ZERO])]) pts.push([u, v]);
      let forP = 0; const err = R.cmp(c, R.mul(a, b)); // > 0: m above x y (the upper lemmas t1 t2 m1 m2), < 0: below (t3 t4 m3 m4)
      for (const [u, v] of pts) {
        if (tier < 2) { const k = R.str(u) + '|' + R.str(v) + '|' + p.m; if (this.nlDone.has(k)) continue; this.nlDone.add(k);
          for (const L of this.nlLemmas(p, u, v, false)) { this.nlAdd(L, p); added++; forP++; if (!this.ok) return false; } continue; }
        const origin = R.isZero(u) && R.isZero(v), atModel = R.eq(u, a) && R.eq(v, b); let hit = false;
        for (const L of this.nlLemmas(p, u, v, tier >= 4)) { const k = R.str(u) + '|' + R.str(v) + '|' + p.m + '|' + L.kind; if (this.nlDone.has(k)) continue;
          const side = atModel && (err > 0 ? ['t1', 't2', 'm1', 'm2'] : ['t3', 't4', 'm3', 'm4']).includes(L.kind);
          if (!side && L.lits.some(holds)) continue;
          this.nlDone.add(k); this.nlAdd(L, p); added++; forP++; if (origin) hit = true; if (!this.ok) return false; }
        if (origin && hit) break; } // Tier 2: the signs at the origin alone first
      // the definitions in force: a form fixed by its bounds (lo = hi) that names x (or y); x = l gives m = x y = l y multiplied out
      // (the clause x != l or m = l y: the lemma kind sub, true for every value). Tier 2: only when nothing else was added for p and the
      // products are few (each definition makes new products: RealDivSafe 4 -> 29 products in 3 s, the report §2); for x*x and integer products as
      // before (the squares of sin and cos in v53full45t/24_TrigRangeSafe: 3 s -> 11 s without them; mul44q/Area 0.8 -> 5 s)
      if (tier < 2 || ((forP === 0 || p.x === p.y || this.sortOf(p.m) !== 'Real') && this.prods.length < 24)) {
        const dx = this.nlDefs(p.x, sn), dy = p.x === p.y ? null : this.nlDefs(p.y, sn), id = (t) => ({ m: new Map([[t, R.ONE]]), c: R.ZERO });
        for (const lx of [null, ...dx]) for (const ly of (p.x === p.y ? [lx] : [null, ...dy])) { if (!lx && !ly) continue;
          const k = 'sub|' + p.m + '|' + (lx ? lx.key : '') + '|' + (ly ? ly.key : ''); if (this.nlDone.has(k)) continue; this.nlDone.add(k);
          const ex = this.mulLin(lx ? lx.l : id(p.x), ly ? ly.l : id(p.y)), D = this.addLin(id(p.m), this.scale(ex, R.MINUS_ONE)), ne = []; if (!D.m.size) continue; // m = l y is the same form (x = -y and y = -x): nothing to say
          for (const [t, dd] of [[p.x, lx], [p.y, p.x === p.y ? null : ly]]) if (dd) { const e = this.addLin(id(t), this.scale(dd.l, R.MINUS_ONE)); ne.push([e, '<'], [e, '>']); }
          for (const op of ['<=', '>=']) { this.nlAdd({ kind: 'sub' + op, a: R.ZERO, b: R.ZERO, lits: [...ne, [D, op]], lx: lx && lx.l, ly: ly && (p.x === p.y ? lx.l : ly.l) }, p); added++; if (!this.ok) return false; } } } }
      return true; };
    // Tier 3: the products of the bounded part; the others only when those gave nothing
    const first = tier >= 3 && broken.some((x) => x.on) ? broken.filter((x) => x.on) : broken;
    if (!refine(first)) return added;
    if (!added && first.length < broken.length && !refine(broken.filter((x) => !x.on))) return added;

    for (const tr of this.trigs) {
      if (this.abstractPeriodicFunctions && (tr.op === 'sin' || tr.op === 'cos')) continue;
      const a = val(tr.x), fv = val(tr.v), b = tr.op === 'pow' ? val(tr.y) : null;
      if (a === null || fv === null || (tr.op === 'pow' && b === null)) { this.nlViolated++; continue; }
      const iv = enclose(tr.op, a, b); if (!iv) { this.nlViolated++; continue; }
      if (R.cmp(iv[0], fv) <= 0 && R.cmp(fv, iv[1]) <= 0) continue;
      this.nlViolated++;
      if (this.nlRoundsHere >= 3) continue;
      const tk = tr.op + '|' + tr.v + '|' + R.str(a) + (b ? '|' + R.str(b) : ''); if (this.nlDone.has(tk)) continue; this.nlDone.add(tk);
      const X = { m: new Map([[tr.x, R.ONE]]), c: R.neg(a) }, guards = [this.bound(X, '<'), this.bound(X, '>')];
      if (b) { const Y = { m: new Map([[tr.y, R.ONE]]), c: R.neg(b) }; guards.push(this.bound(Y, '<'), this.bound(Y, '>')); }
      const llo = this.bound({ m: new Map([[tr.v, R.ONE]]), c: R.neg(iv[0]) }, '>='), lhi = this.bound({ m: new Map([[tr.v, R.ONE]]), c: R.neg(iv[1]) }, '<=');
      for (const g of guards) this.phase[Math.abs(g)] = g < 0;
      this.phase[Math.abs(llo)] = llo > 0; this.phase[Math.abs(lhi)] = lhi > 0;

      const enc = (lits, side, bound) => { if (this.proof) this.proof.log.push({ k: 'enc', lits: lits.slice(), op: tr.op, v: tr.v, x: tr.x, a: R.str(a), ...(b ? { y: tr.y, b: R.str(b) } : {}), side, bound: R.str(bound) }); this.nlLogSkip = true; try { this.addClause(lits); } finally { this.nlLogSkip = false; } };
      enc([...guards, llo], 'lo', iv[0]); enc([...guards, lhi], 'hi', iv[1]); added += 2;
      if (!this.ok) return added;
    }
    if (added) this.nlRoundsHere++;
    return added;
  }
  // the forms fixed in the model (bounds lo = hi, no delta) that name t, as t = l (l without t and without product variables); at most 4
  nlDefs(t, sn) { const out = [];
    for (const [fk, form] of this.forms) { const lo = sn.lo[form.x], hi = sn.hi[form.x]; if (!lo || !hi || !R.isZero(lo.k) || !R.isZero(hi.k) || !R.eq(lo.r, hi.r)) continue;
      const m = new Map(fk.split('+').map((s) => { const i = s.indexOf('*'); const v = s.slice(i + 1), j = v.indexOf('/'); return [Number(s.slice(0, i)), j < 0 ? R.parse(v) : R.q(BigInt(v.slice(0, j)), BigInt(v.slice(j + 1)))]; }));
      if (!m.has(t) || m.size > 4 || [...m.keys()].some((y) => y !== t && this.prods.some((q) => q.m === y))) continue;
      const kt = m.get(t), l = { m: new Map(), c: R.div(lo.r, kt) }; for (const [y, k] of m) if (y !== t) l.m.set(y, R.neg(R.div(k, kt)));
      out.push({ key: fk + '=' + R.str(lo.r), l }); if (out.length >= 4) break; }
    return out; }
  // the lemmas at (a, b) for m = x y: [{ kind, a, b, lits: [[linear form, op], ...] }] (a clause of atoms l op 0)
  nlLemmas(p, a, b, mc = false) {
    const X = (k) => ({ m: new Map([[p.x, R.ONE]]), c: R.neg(k) }), Y = (k) => ({ m: new Map([[p.y, R.ONE]]), c: R.neg(k) });
    const tp = { m: new Map([[p.m, R.ONE], [p.x, R.neg(b)], [p.y, R.neg(a)]]), c: R.mul(a, b) }; // m - b x - a y + a b
    const sx = { m: new Map([[p.m, R.ONE], [p.y, R.neg(a)]]), c: R.ZERO }, sy = { m: new Map([[p.m, R.ONE], [p.x, R.neg(b)]]), c: R.ZERO };
    if (p.x === p.y) { sx.m = new Map([[p.m, R.ONE], [p.x, R.neg(R.add(a, a))]]); sx.c = R.mul(a, a); } // x x: the tangent at a, m - 2 a x + a a >= 0
    const fix = (l) => { const m = new Map(); for (const [v, k] of l.m) { const w = R.add(m.get(v) || R.ZERO, k); if (R.isZero(w)) m.delete(v); else m.set(v, w); } return { m, c: l.c }; };
    const out = [];
    if (p.x === p.y) {
      if (!R.eq(a, b)) { const tpSq = { m: new Map([[p.m, R.ONE], [p.x, R.neg(R.add(a, b))]]), c: R.mul(a, b) }; out.push({ kind: 't1', a, b, lits: [[X(a), '<='], [Y(b), '>='], [fix(tpSq), '<']] }); return out; }
      const sl = { m: new Map([[p.m, R.ONE]]), c: R.neg(R.mul(a, a)) }; // x x: the tangent at a and the slice x = a -> m = a a
      out.push({ kind: 'sq', a, b: a, lits: [[fix(sx), '>=']] }, { kind: 'sqx<=', a, b: a, lits: [[X(a), '<'], [X(a), '>'], [sl, '<=']] }, { kind: 'sqx>=', a, b: a, lits: [[X(a), '<'], [X(a), '>'], [sl, '>=']] }); return out; }
    // (Tier 4): McCormick's lemmas with the bounds: (x - a)(y - b) <= 0 when x >= a and y <= b (m1) or x <= a and y >= b (m2),
    // >= 0 when x <= a and y <= b (m3) or x >= a and y >= b (m4): true at every point, the bounds included (t1..t4 are strict there)
    if (mc) out.push({ kind: 'm1', a, b, lits: [[X(a), '<'], [Y(b), '>'], [fix(tp), '<=']] }, { kind: 'm2', a, b, lits: [[X(a), '>'], [Y(b), '<'], [fix(tp), '<=']] },
      { kind: 'm3', a, b, lits: [[X(a), '>'], [Y(b), '>'], [fix(tp), '>=']] }, { kind: 'm4', a, b, lits: [[X(a), '<'], [Y(b), '<'], [fix(tp), '>=']] });
    out.push({ kind: 'sx<=', a, b, lits: [[X(a), '<'], [X(a), '>'], [fix(sx), '<=']] }, { kind: 'sx>=', a, b, lits: [[X(a), '<'], [X(a), '>'], [fix(sx), '>=']] });
    out.push({ kind: 'sy<=', a, b, lits: [[Y(b), '<'], [Y(b), '>'], [fix(sy), '<=']] }, { kind: 'sy>=', a, b, lits: [[Y(b), '<'], [Y(b), '>'], [fix(sy), '>=']] });
    out.push({ kind: 't1', a, b, lits: [[X(a), '<='], [Y(b), '>='], [fix(tp), '<']] }, { kind: 't2', a, b, lits: [[X(a), '>='], [Y(b), '<='], [fix(tp), '<']] });
    out.push({ kind: 't3', a, b, lits: [[X(a), '<='], [Y(b), '<='], [fix(tp), '>']] }, { kind: 't4', a, b, lits: [[X(a), '>='], [Y(b), '>='], [fix(tp), '>']] });
    return out;
  }
  nlAdd(L, p) { const ls = L.lits.map(([l, op]) => this.bound(l, op)); if (L.kind === 'sqx<=' || L.kind === 'sqx>=') { const l0 = ls[0], l1 = ls[1], l2 = ls[2]; this.phase[Math.abs(l0)] = l0 < 0; this.phase[Math.abs(l1)] = l1 < 0; this.phase[Math.abs(l2)] = l2 > 0; } if (this.proof) { const e = { k: 'nl', lits: ls.slice(), kind: L.kind, m: p.m, x: p.x, y: p.y, a: R.str(L.a), b: R.str(L.b) }; const lt = (l) => ({ m: [...l.m].map(([t, k]) => [t, R.str(k)]), c: R.str(l.c) }); if (L.lx) e.lx = lt(L.lx); if (L.ly) e.ly = lt(L.ly); this.proof.log.push(e); } this.nlLogSkip = true; try { this.addClause(ls); } finally { this.nlLogSkip = false; } this.nlAdded++; }


  divReal(a, b) {
    const key = 'rdiv|' + a + '|' + b; if (this.key.has(key)) return this.key.get(key);
    const y = this.lin(b), d = this.mk('var', [], 'Real', '#d' + a + '|' + b); this.key.set(key, d); this.divNames.set(a + '|' + b, '#d' + a + '|' + b);
    const m = this.prodVar({ m: new Map([[d, R.ONE]]), c: R.ZERO }, y);
    // the quotient and the divisor named (prodVar orders the factors by number: the quotient, made last, is y there; note 2)
    const dp = this.prods.find((p) => p.m === m); dp.div = true; dp.q = d; dp.dvar = this.factorVar(y);
    this.addClause([this.bound(y, '='), this.bound(this.addLin({ m: new Map([[m, R.ONE]]), c: R.ZERO }, this.scale(this.lin(a), R.MINUS_ONE)), '=')]);
    return d;
  }
  divVars(a, b) {
    const key = 'divv|' + a + '|' + b; if (this.key.has(key)) return this.key.get(key);
    const kd = this.lin(b);
    if (kd.m.size) { const q = this.mk('var', [], 'Int', '#q' + a + '|' + b), r = this.mk('var', [], 'Int', '#r' + a + '|' + b), d = { q, r }; this.key.set(key, d); this.divNames.set(a + '|' + b, d);
      const id = (t) => ({ m: new Map([[t, R.ONE]]), c: R.ZERO }), m = this.prodVar(id(q), kd), z = [this.bound(kd, '=')]; // y = 0, or the clause
      this.prods.find((p) => p.m === m).div = true;
      this.addClause([...z, this.bound(this.addLin(this.lin(a), this.scale(this.addLin(id(m), id(r)), R.MINUS_ONE)), '=')]);
      this.addClause([...z, this.bound(id(r), '>=')]);
      this.addClause([this.bound(kd, '<='), this.bound(this.addLin(this.addLin(id(r), this.scale(kd, R.MINUS_ONE)), { m: new Map(), c: R.ONE }), '<=')]);
      this.addClause([this.bound(kd, '>='), this.bound(this.addLin(this.addLin(id(r), kd), { m: new Map(), c: R.ONE }), '<=')]);
      return d; }
    if (!R.isInt(kd.c)) throw new Unsupported('a div or mod by a term that is not an integer');
    if (R.isZero(kd.c)) throw new Unsupported('a div or mod by 0');
    const k = kd.c, ak = R.sign(k) < 0 ? R.neg(k) : k, q = this.mk('var', [], 'Int', '#q' + a + '|' + b), r = this.mk('var', [], 'Int', '#r' + a + '|' + b);
    const d = { q, r }; this.key.set(key, d);
    const def = this.addLin(this.lin(a), this.addLin(this.scale({ m: new Map([[q, R.ONE]]), c: R.ZERO }, R.neg(k)), { m: new Map([[r, R.MINUS_ONE]]), c: R.ZERO }));
    this.addClause([this.bound(def, '=')]);
    this.addClause([this.bound({ m: new Map([[r, R.ONE]]), c: R.ZERO }, '>=')]);
    this.addClause([this.bound({ m: new Map([[r, R.ONE]]), c: R.sub(R.ONE, ak) }, '<=')]);
    return d;
  }

  // the simplex variable of a term variable
  svar(t) { let x = this.varOf.get(t); if (x === undefined) { x = this.S.newVar(this.sortOf(t) === 'Int'); this.varOf.set(t, x); this.arithVars.push([t, x]); } return x; }

  // an atom (sum <= c, or >= c) as a SAT literal
  bound(l, op) {
    // l op 0, op in <=, <, >=, >, =
    if (op === '=') { const a = this.bound(l, '<='), b = this.bound(l, '>='); return this.andLit([a, b]); }
    let m = l.m, c = R.neg(l.c); // sum m <= c etc.
    if (m.size === 0) { const v = R.cmp(R.ZERO, c); const holds = op === '<=' ? v <= 0 : op === '<' ? v < 0 : op === '>=' ? v >= 0 : v > 0; return holds ? this.trueLit() : -this.trueLit(); }
    // normalize: the first variable (by term id) has coefficient +1
    const first = Math.min(...m.keys()), f = m.get(first), intVars = [...m.keys()].every((x) => this.sortOf(x) === 'Int');
    // the scale: over the integers, integer coefficients with gcd 1 (the GCD test: 2x - 2y = 1 is x - y = 1/2, its two rounded bounds
    // conflict); else the first coefficient 1. In both the first coefficient is positive
    let scale;
    if (intVars) { let l = 1n, g = 0n; for (const k of m.values()) l = l / R.gcd(l, k.d) * k.d; for (const k of m.values()) g = R.gcd(g, k.n * (l / k.d)); scale = R.q(R.sign(f) < 0 ? -l : l, g); }
    else scale = R.div(R.ONE, f);
    m = new Map([...m].map(([x, k]) => [x, R.mul(k, scale)])); c = R.mul(c, scale);
    if (R.sign(f) < 0) op = { '<=': '>=', '<': '>', '>=': '<=', '>': '<' }[op];
    const allInt = intVars && [...m.values()].every((k) => R.isInt(k));
    // integer forms: the value of the form is an integer, so the bound is rounded (and a strict bound is one more or less)
    if (allInt) { if (op === '<') { op = '<='; c = R.sub(R.ceil(c), R.ONE); } else if (op === '>') { op = '>='; c = R.add(R.floor(c), R.ONE); } else if (op === '<=') c = R.floor(c); else c = R.ceil(c); }
    const fk = [...m].sort((a, b) => a[0] - b[0]).map(([x, k]) => x + '*' + R.str(k)).join('+');
    let form = this.forms.get(fk);
    if (!form) {
      let x; if (m.size === 1 && R.eq(m.get(first), R.ONE)) x = this.svar(first);
      else { const row = new Map(); for (const [y, k] of m) row.set(this.svar(y), k); x = this.S.addRow(row); this.S.isInt[x] = allInt; if (allInt) this.intRows.set(x, row); }
      form = { x, allInt, atoms: new Map() }; this.forms.set(fk, form);
    }
    // the atom: x <= c (upper) or x >= c (lower); strict ones with δ
    const ak = op + R.str(c); let v = form.atoms.get(ak);
    if (v === undefined) {
      v = this.newVar();
      const strict = op === '<' || op === '>';
      this.atomOf[v] = { x: form.x, upper: op === '<=' || op === '<', c: R.D(c, strict ? (op === '<' ? R.MINUS_ONE : R.ONE) : R.ZERO), allInt, cRaw: c };
      if (this.proof) { this.proof.atoms[v] = { lin: [...m].map(([t, k]) => [t, R.str(k)]), op, c: R.str(c), allInt }; for (const t of m.keys()) this.proof.ints[t] = this.sortOf(t) === 'Int'; }
      form.atoms.set(ak, v); const on = this.atomsOn[form.x] || (this.atomsOn[form.x] = []); this.atomOf[v].pos = on.length; on.push(v);
      // Only maintain an index after this variable has actually been scanned in sorted order.
      const so = this.boundIndex[form.x];
      if (so) this.insertBound(so, v);
    }
    return v;
  }

  // ---------------- Tseitin ----------------
  trueLit() { if (!this._true) { this._true = this.newVar(); this.addClause([this._true]); } return this._true; }
  andLit(ls) { const v = this.newVar(); for (const l of ls) this.addClause([-v, l]); this.addClause([v, ...ls.map((l) => -l)]); return v; }
  orLit(ls) { const v = this.newVar(); for (const l of ls) this.addClause([v, -l]); this.addClause([-v, ...ls]); return v; }
  lit(t) {
    const T = this.terms[t];
    if (this.tvar.has(t)) return this.tvar.get(t);
    let v;
    switch (T.op) {
      case 'true': v = this.trueLit(); break;
      case 'false': v = -this.trueLit(); break;
      case 'var': v = this.newVar(); break;
      case 'not': v = -this.lit(T.args[0]); break;
      case 'and': v = this.andLit(T.args.map((a) => this.lit(a))); break;
      case 'or': v = this.orLit(T.args.map((a) => this.lit(a))); break;
      case 'iff': { const a = this.lit(T.args[0]), b = this.lit(T.args[1]); v = this.newVar(); this.addClause([-v, -a, b]); this.addClause([-v, a, -b]); this.addClause([v, a, b]); this.addClause([v, -a, -b]); break; }
      case 'ite': { if (T.sort !== 'Bool') throw new Error('smt: numeric ite as a formula'); const c = this.lit(T.args[0]), a = this.lit(T.args[1]), b = this.lit(T.args[2]); v = this.newVar();
        this.addClause([-v, -c, a]); this.addClause([-v, c, b]); this.addClause([v, -c, -a]); this.addClause([v, c, -b]); break; }
      case 'bvult': case 'bvule': case 'bvugt': case 'bvuge': case 'bvslt': case 'bvsle': case 'bvsgt': case 'bvsge': v = this.bvLit(T); break;
      case '<=': case '<': case '>=': case '>': case '=': {
        if (BV.isBV(this.sortOf(T.args[0]))) { v = this.bvLit(T); break; }
        const l = this.addLin(this.lin(T.args[0]), this.scale(this.lin(T.args[1]), R.MINUS_ONE));
        v = this.bound(l, T.op); break; }
      default: throw new Unsupported('a formula ' + T.op);
    }
    this.tvar.set(t, v); return v;
  }

  // ---------------- SAT ----------------
  newVar() { const v = ++this.nv; this.assign.push(0); this.level.push(0); this.reason.push(null); this.act.push(0); this.phase.push(false); this.watch.push([], []); this.heap.pos[v] = -1; this.heap.insert(v); return v; }
  wi(l) { return 2 * Math.abs(l) + (l < 0 ? 1 : 0); }
  val(l) { const a = this.assign[Math.abs(l)]; return l > 0 ? a : -a; }
  get dl() { return this.trailLim.length; }

  addClause(ls) {
    // at level 0 only (the solver is at level 0 between checks)
    if (!this.ok) return false;
    if (!this.nlLogSkip) this.plog('input', ls);
    if (!Array.isArray(ls)) ls = Array.from(ls);
    // Scan the original prefix for short clauses, including level-zero
    // literals filtered out of out. Keep linear hashing for long clauses.
    const seen = ls.length > 8 ? new Set() : null; const out = [];
    for (let i = 0; i < ls.length; i++) {
      const l = ls[i];
      if (seen) {
        if (seen.has(-l)) return true;
        if (seen.has(l)) continue;
        seen.add(l);
      } else if (i > 1) {
        let duplicate = false;
        for (let j = 0; j < i; j++) {
          if (ls[j] === -l) return true;
          if (ls[j] === l) { duplicate = true; break; }
        }
        if (duplicate) continue;
      } else if (i) {
        if (ls[0] === -l) return true;
        if (ls[0] === l) continue;
      }
      const v = this.val(l);
      if (v > 0 && this.level[Math.abs(l)] === 0) return true;
      if (v < 0 && this.level[Math.abs(l)] === 0) continue;
      out.push(l);
    }
    if (out.length === 0) { this.ok = false; return false; }
    if (out.length === 1) { if (!this.enqueue(out[0], null)) { this.ok = false; return false; } const c = this.propagateAll(); if (c) { this.ok = false; return false; } return true; }
    const c = { lits: out, pair: out.length === 2 ? out[0] + out[1] : null, learnt: false };
    this.clauses.push(c); this.watch[this.wi(-out[0])].push(c); this.watch[this.wi(-out[1])].push(c); this.byLevel(c);
    return true;
  }

  enqueue(l, why) {
    const v = Math.abs(l), cur = this.val(l);
    if (cur !== 0) return cur > 0;
    this.assign[v] = l > 0 ? 1 : -1; this.level[v] = this.dl; this.reason[v] = why; this.trail.push(l); return true;
  }

  // unit propagation; then the bounds of the new atoms; returns a conflict clause (array of literals) or null
  propagate() {
    while (this.qhead < this.trail.length) {
      const p = this.trail[this.qhead++];
      // the theory: the bound of p
      const at = this.atomOf[Math.abs(p)];
      if (at) {
        const pos = p > 0, up = at.upper === pos, S = this.S, before = up ? S.hi[at.x] : S.lo[at.x]; let conf;
        if (up) conf = S.assertUpper(at.x, pos ? at.c : this.flip(at, true), p);
        else conf = S.assertLower(at.x, pos ? at.c : this.flip(at, false), p);
        if (conf) return this.theoryLemma(conf);

        if (this.theoryProp && (at.allInt || (this.realProp && this.realHere < this.realCap))) {
          const now = up ? S.hi[at.x] : S.lo[at.x], list = this.atomsOn[at.x], n = list ? list.length : 0;
          if (!this.scanSkip || now !== before || at.allInt === false || this.scanned.get(now) !== n) { this.impliedBy(at, up, pos ? at.c : this.flip(at, at.upper), p, !at.allInt, before && now !== before && this.scanned.get(before) === n ? before : null); if (now !== before && at.allInt) this.scanned.set(now, n); }
          else this.skippedScans++;
        }

        if (this.rowProp && !S.isBasic(at.x) && (at.allInt || !this.rowIntOnly)) for (const im of S.impliedRows(at.x, (b, row) => this.rowWorth(b, row))) this.impliedRow(im);
      }

      const A = this.assign, W = this.watch, ws = W[p > 0 ? 2 * p : -2 * p + 1]; let keep = 0;
      // Only moved or deleted watches leave a gap. Preserve the original reason
      // order, including the unread suffix on conflict.
      if (!ws.length) continue;
      for (let i = 0; i < ws.length; i++) {
        const c = ws[i];
        if (c.deleted) continue; // dropped by reduceDB
        // Binary watches never move. With -p false the partner is the
        // sum of the two signed literals plus p (no 32-bit truncation).
        // Only materialize the reason in propagation order when needed.
        let l0;
        if (c.pair !== null) l0 = c.pair + p;
        else {
          const L = c.lits;
          l0 = L[0] === -p ? L[1] : L[0];
        }
        const value = l0 > 0 ? A[l0] : -A[-l0];
        if (value > 0) {
          if (keep !== i) ws[keep] = c;
          keep++;
          continue;
        }
        // A satisfied partner blocks the clause without touching its order.
        const L = c.lits;
        if (L[0] === -p) { L[0] = l0; L[1] = -p; }
        if (c.pair === null) {
          let found = false;
          for (let k = 2; k < L.length; k++) { const lk = L[k]; if ((lk > 0 ? A[lk] : -A[-lk]) >= 0) { L[1] = lk; L[k] = -p; W[lk > 0 ? 2 * lk + 1 : -2 * lk].push(c); found = true; break; } }
          if (found) continue;
        }
        if (keep !== i) ws[keep] = c;
        keep++;
        if (value < 0) {
          if (keep !== i + 1) {
            for (let j = i + 1; j < ws.length; j++) ws[keep++] = ws[j];
            ws.length = keep;
          }
          this.qhead = this.trail.length;
          return L.slice();
        }
        this.enqueue(l0, c);
      }
      if (keep !== ws.length) ws.length = keep;
    }
    return null;
  }
  // the atoms of the same simplex variable that the bound just asserted (x <= c when upper, else x >= c, by the literal p)
  // decides: each such literal is set with the clause [it, -p] as its reason, a theory lemma of two bounds of one variable (logged for
  // check-unsat, which shows it by Fourier-Motzkin as any other). Exact: x <= c and c <= d give x <= d; x <= c and c < d give not x >= d
  // nearest (the reals, ): of the atoms set true and of those set false only the one whose bound is nearest c; it sets the next
  // when it is asserted, so a chain of K atoms takes K steps of two atoms each (before, with every atom at once, Eighth.dpp and Acc.dpp
  // timed out)
  rowWorth(b, row) {
    if (this.rowHere >= this.rowCap) { this.rowSkipped++; return false; }
    if (row.size > this.rowMaxLen) { this.rowSkipped++; return false; }
    if (this.rowPureInt && (!this.S.isInt[b] || [...row.keys()].some((k) => !this.S.isInt[k]))) { this.rowSkipped++; return false; }
    const list = this.atomsOn[b]; if (!list) { this.rowSkipped++; return false; }
    for (const v of list) if (this.assign[v] === 0 && (!this.rowIntOnly || this.atomOf[v].allInt)) return true;
    this.rowSkipped++; return false; }
  impliedRow(im) {
    const list = this.atomsOn[im.x]; if (!list) return;
    for (const v of list) {
      if (this.assign[v] !== 0) continue; const a = this.atomOf[v]; let lit = 0; if (this.rowIntOnly && !a.allInt) continue;
      if (im.upper) { if (a.upper) { if (R.dcmp(im.c, a.c) <= 0) lit = v; } else if (R.dcmp(im.c, a.c) < 0) lit = -v; }
      else { if (a.upper) { if (R.dcmp(im.c, a.c) > 0) lit = -v; } else if (R.dcmp(im.c, a.c) >= 0) lit = v; }
      if (!lit) continue;
      const cl = [lit, ...im.why.map(([w]) => -w)];
      if (cl.slice(1).some((l) => this.val(l) >= 0)) continue; // every reason must be set now
      if (this.proof) this.plog('theory', cl, ['1', ...im.why.map(([, k]) => R.str(k))]);
      this.enqueue(lit, { lits: cl, learnt: false }); this.rowImplied++; this.rowHere++;
    }
  }
  // Registration order is the tie breaker, including atoms added after push/pop.
  insertBound(so, v) {
    const a = this.atomOf[v], arr = so[a.upper ? 0 : 1];
    let lo = 0, hi = arr.length;
    if (!hi || R.dcmp(this.atomOf[arr[hi - 1]].c, a.c) <= 0) { arr.push(v); return; }
    while (lo < hi) {
      const mid = (lo + hi) >> 1;
      if (R.dcmp(this.atomOf[arr[mid]].c, a.c) <= 0) lo = mid + 1; else hi = mid;
    }
    arr.splice(lo, 0, v);
  }
  boundsFor(x) {
    if (this.boundIndex[x]) return this.boundIndex[x];
    const so = [[], []];
    for (const v of this.atomsOn[x]) so[this.atomOf[v].upper ? 0 : 1].push(v);
    for (const arr of so) arr.sort((a, b) => R.dcmp(this.atomOf[a].c, this.atomOf[b].c) || this.atomOf[a].pos - this.atomOf[b].pos);
    return this.boundIndex[x] = so;
  }
  // Diagnostics can still request the complete index, including unscanned variables.
  get sortedOn() {
    this.atomsOn.forEach((list, x) => { if (list) this.boundsFor(x); });
    return this.boundIndex;
  }
  implyBound(lit, p) {
    const cl = [lit, -p];
    if (this.proof) {
      const k = lit + ' ' + p;
      if (!this.impliedLogged.has(k)) { this.impliedLogged.add(k); this.plog('theory', cl, ['1', '1']); }
    }
    this.enqueue(lit, { lits: cl, learnt: false }); this.implied++;
  }
  impliedBy(at, upper, c, p, nearest = false, prev = null) {
    const list = this.atomsOn[at.x]; if (!list || list.length < 2) return;
    let pick = null;
    if (nearest) {
      const best = [0, 0]; // [true kind, false kind]: the variable
      for (const v of list) {
        if (this.assign[v] !== 0) continue; const a = this.atomOf[v]; let lit = 0;
        if (upper) { if (a.upper) { if (R.dcmp(c, a.c) <= 0) lit = v; } else if (R.dcmp(c, a.c) < 0) lit = -v; }
        else { if (a.upper) { if (R.dcmp(c, a.c) > 0) lit = -v; } else if (R.dcmp(c, a.c) >= 0) lit = v; }
        if (!lit) continue; const i = lit > 0 ? 0 : 1, b = best[i];
        // upper: the implied bounds are above c, the nearest is the least; lower: below c, the greatest
        if (!b || (upper ? R.dcmp(a.c, this.atomOf[b].c) < 0 : R.dcmp(a.c, this.atomOf[b].c) > 0)) best[i] = v;
      }
      pick = new Set(best.filter((v) => v));
      if (!pick.size) return;
    }

    if (!pick && (this.sortedScan || (this.largeScan && list.length >= 1024))) {
      const so = this.boundsFor(at.x), A = this.assign, found = [];
      const first = (arr, pred) => { let lo = 0, hi = arr.length; while (lo < hi) { const mid = (lo + hi) >> 1; if (pred(this.atomOf[arr[mid]].c)) hi = mid; else lo = mid + 1; } return lo; };
      // prev (): the bound in force before this one, when its scan saw every atom of the variable there now. Its own run was set
      // then, at its level or before, and stays set while it is in force (to undo a literal of that run undoes the bound too): only the
      // atoms between the two bounds can be unset, so only they are looked at. The same literals as the whole run
      const [U, Lw] = so;
      if (upper) {
        for (let i = first(U, (d) => R.dcmp(c, d) <= 0), e = prev ? first(U, (d) => R.dcmp(prev, d) <= 0) : U.length; i < e; i++) { const v = U[i]; this.looked++; if (A[v] === 0) found.push(v); }
        for (let i = first(Lw, (d) => R.dcmp(c, d) < 0), e = prev ? first(Lw, (d) => R.dcmp(prev, d) < 0) : Lw.length; i < e; i++) { const v = Lw[i]; this.looked++; if (A[v] === 0) found.push(-v); }
      } else {
        for (let i = prev ? first(U, (d) => R.dcmp(prev, d) <= 0) : 0, e = first(U, (d) => R.dcmp(c, d) <= 0); i < e; i++) { const v = U[i]; this.looked++; if (A[v] === 0) found.push(-v); }
        for (let i = prev ? first(Lw, (d) => R.dcmp(prev, d) < 0) : 0, e = first(Lw, (d) => R.dcmp(c, d) < 0); i < e; i++) { const v = Lw[i]; this.looked++; if (A[v] === 0) found.push(v); }
      }
      if (found.length > 1) found.sort((x, y) => this.atomOf[Math.abs(x)].pos - this.atomOf[Math.abs(y)].pos);
      for (const lit of found) {
        this.implyBound(lit, p);
      }
      return;
    }
    const candidates = pick ? Array.from(pick) : list;
    const assigned = this.assign, atoms = this.atomOf;
    this.looked += candidates.length;
    for (let i = 0; i < candidates.length; i++) {
      const v = candidates[i];
      if (assigned[v] !== 0) continue;
      const a = atoms[v]; let lit = 0;
      if (upper) { if (a.upper) { if (R.dcmp(c, a.c) <= 0) lit = v; } else if (R.dcmp(c, a.c) < 0) lit = -v; }
      else { if (a.upper) { if (R.dcmp(c, a.c) > 0) lit = -v; } else if (R.dcmp(c, a.c) >= 0) lit = v; }
      if (!lit) continue;
      // (solver analysis report 3.5): logged once (check-unsat keeps every logged clause), with the multipliers 1 and 1
      this.implyBound(lit, p); if (nearest) { this.realHere++; this.realImplied++; }
    }
  }
  // the bound of the negation of an atom: not(x <= c) is x >= c + 1 (integers) or x > c (x >= c + δ)
  flip(at, upperAtom) {
    // upperAtom: the atom is x <= c (negation: lower bound) — called with the side that is asserted
    if (at.allInt) return R.D(at.upper ? R.add(at.cRaw, R.ONE) : R.sub(at.cRaw, R.ONE));
    // x <= c (k = 0) negated: x >= c + δ ; x < c (k = -1) negated: x >= c ; x >= c negated: x <= c - δ ; x > c negated: x <= c
    return R.D(at.c.r, R.isZero(at.c.k) ? (at.upper ? R.ONE : R.MINUS_ONE) : R.ZERO);
  }
  propagateAll() { const c = this.propagate(); if (c) return c; const t = this.theoryCheck(); return t; }
  theoryCheck() { const r = this.S.check(); if (r === null) return null; if (r === 'unknown') { this.unknown = true; return null; } return this.theoryLemma(r); }

  newLevel() { this.trailLim.push(this.trail.length); this.S.push(); }
  cancelUntil(lv) {
    while (this.dl > lv) {
      const lim = this.trailLim.pop();
      while (this.trail.length > lim) { const l = this.trail.pop(), v = Math.abs(l); this.phase[v] = l > 0; this.assign[v] = 0; this.reason[v] = null; this.heap.insert(v); }
      this.S.pop();
    }
    this.qhead = Math.min(this.qhead, this.trail.length);
  }

  bumpVar(v) { this.act[v] += this.inc; if (this.act[v] > 1e100) { for (let i = 1; i <= this.nv; i++) this.act[i] *= 1e-100; this.inc *= 1e-100; } this.heap.bump(v); }

  // 1-UIP: the learned clause (asserting literal first) and the level to go back to
  analyze(confl) {
    const seen = new Uint8Array(this.nv + 1), learnt = [0]; let pathC = 0, p = 0, idx = this.trail.length - 1, lits = confl;
    for (;;) {
      for (const q of lits) {
        if (q === p) continue; const v = Math.abs(q);
        if (!seen[v] && this.level[v] > 0) { seen[v] = 1; this.bumpVar(v); if (this.level[v] >= this.dl) pathC++; else learnt.push(q); }
      }
      while (!seen[Math.abs(this.trail[idx])]) idx--;
      p = this.trail[idx]; idx--; const v = Math.abs(p); seen[v] = 0; pathC--;
      if (pathC <= 0) { learnt[0] = -p; break; }
      const r = this.reason[v];
      lits = r.lits ? r.lits.map((x) => x) : r; // a clause, or the literals of a theory reason (all false but p)
    }
    // recursive minimization (MiniSat, Sorensson and Biere 2009): a literal of a lower level is dropped when its reason's other
    // literals are in the clause, at level 0, or dropped in the same way. Every reason is a clause of the record (input, theory, int or
    // learned), so the smaller clause still follows from them by reverse unit propagation: check-unsat.cjs and interpolate.cjs check it so
    if (this.minimize && learnt.length > 2) {
      let abs = 0; for (let i = 1; i < learnt.length; i++) abs |= 1 << (this.level[Math.abs(learnt[i])] & 31);
      const clear = [];
      const redundant = (p0) => {
        const st = [p0], top = clear.length;
        while (st.length) {
          const q = st.pop(), r = this.reason[Math.abs(q)];
          for (const l of (r.lits || r)) {
            const v = Math.abs(l); if (v === Math.abs(q) || seen[v] || this.level[v] === 0) continue;
            if (this.reason[v] && (abs & (1 << (this.level[v] & 31)))) { seen[v] = 1; st.push(l); clear.push(v); }
            else { while (clear.length > top) seen[clear.pop()] = 0; return false; }
          }
        }
        return true;
      };
      let j = 1; for (let i = 1; i < learnt.length; i++) { const l = learnt[i]; if (this.reason[Math.abs(l)] == null || !redundant(l)) learnt[j++] = l; }
      this.minimized += learnt.length - j; learnt.length = j;
    }
    let bt = 0, bi = 1; for (let i = 1; i < learnt.length; i++) { const lv = this.level[Math.abs(learnt[i])]; if (lv > bt) { bt = lv; bi = i; } }
    if (learnt.length > 1) { const t = learnt[1]; learnt[1] = learnt[bi]; learnt[bi] = t; }
    this.inc *= 1.05;
    return { learnt, bt };
  }

  // the core over the assumptions when p (an assumption) is false: the assumptions it depends on (MiniSat analyzeFinal)
  analyzeFinal(p, assumptionSet) {
    const out = [p]; if (this.dl === 0) return out;
    const seen = new Uint8Array(this.nv + 1); seen[Math.abs(p)] = 1;
    for (let i = this.trail.length - 1; i >= this.trailLim[0]; i--) {
      const l = this.trail[i], v = Math.abs(l); if (!seen[v]) continue;
      const r = this.reason[v];
      if (r == null) { if (assumptionSet.has(l)) out.push(-l); }
      else for (const q of (r.lits || r)) if (Math.abs(q) !== v && this.level[Math.abs(q)] > 0) seen[Math.abs(q)] = 1;
      seen[v] = 0;
    }
    return out;
  }

  // ---------------- the search ----------------
  // assumptions: literals; returns 'sat' | 'unsat' | 'unknown'
  solve(assumptions = []) {
    this.unknown = false; this.coreLits = null; this.modelVals = null;
    // PROVE-6: CdclLoop owns the next phase. Only the trail, clauses and arithmetic live here.
    let state = cdclInitial;
    const trace = this.tracing ? (this.lastTrace = []) : null;
    const T = (event, args) => {
      state = cdclStep(state, event, args);
      if (trace) trace.push([event, args || {}]);
      return state;
    };
    const answer = () => {
      if (state === 'Unsat') return 'unsat';
      if (state === 'Sat') return 'sat';
      if (state === 'OutOfBudget') return 'unknown';
      throw Error('CdclLoop did not finish: ' + state);
    };
    if (T('START', { unsat: !this.ok }) === 'Unsat') { this.coreLits = []; this.plog('final', []); return answer(); }
    const asm = [...this.lvls, ...assumptions], aset = new Set(asm);
    let restartAt = 100, luby = 1, conflictsHere = 0, budget = this.maxConflicts;
    for (;;) {
      if (Date.now() > this.deadline) { T('BUDGET'); this.cancelUntil(0); return answer(); }
      if (state !== 'Run.Propagating') throw Error('Expected propagation, got ' + state);
      let confl = this.propagate();
      if (T('PROPAGATED', { conflict: !!confl }) === 'Run.TheoryCheck') {
        confl = this.theoryCheck();
        if (this.unknown) { T('BUDGET'); this.cancelUntil(0); return answer(); }
        T('THEORY', { conflict: !!confl });
      }
      if (state === 'Run.Analyzing') {
        this.conflicts++; conflictsHere++; if (--budget < 0) { T('BUDGET'); this.cancelUntil(0); return answer(); }
        if (this.dl === 0) { T('ANALYZED', { top: true }); this.ok = false; this.coreLits = []; this.plog('final', []); return answer(); }
        // the theory conflict literals need reasons: a theory clause is its own reason for the literal it implies
        let hi = 0; for (const l of confl) hi = Math.max(hi, this.level[Math.abs(l)]);
        if (hi === 0) { T('ANALYZED', { top: true }); this.ok = false; this.coreLits = []; this.plog('final', []); return answer(); }
        this.resolveConflict(confl);
        T('ANALYZED', { top: !this.ok });
        if (state === 'Unsat') { this.coreLits = []; this.plog('final', []); return answer(); }
        continue;
      }
      if (state !== 'Run.Choosing') throw Error('Expected choice, got ' + state);
      if (conflictsHere >= restartAt) { conflictsHere = 0; luby++; restartAt = 100 * lubySeq(luby); this.cancelUntil(0); if (this.learnts.length >= this.nextReduce) this.reduceDB(); T('RESTARTED'); continue; }
      // the assumptions first
      let next = 0;
      while (this.dl < asm.length) {
        const a = asm[this.dl], v = this.val(a);
        if (v > 0) { this.newLevel(); continue; }
        if (v < 0) { T('ASSUMPTION_FALSE'); this.coreLits = this.analyzeFinal(-a, aset).map((l) => -l).filter((l) => assumptions.includes(l)); this.cancelUntil(0); this.plog('final', asm.map((l) => -l)); return answer(); }
        next = a; break;
      }
      if (!next) {
        let v = 0; while (this.heap.size) { const u = this.heap.pop(); if (this.assign[u] === 0) { v = u; break; } }
        if (!v) {
          // every variable assigned and the theory consistent: integers
          const b = this.branch();

          if (b && b.model) { T('COMPLETE'); this.snapModel(b.model); this.cancelUntil(0); return answer(); }
          if (b === 'unknown') { T('BUDGET'); this.cancelUntil(0); return answer(); }
          if (b && b.conflict) { this.plog('int', b.conflict); this.conflicts++; if (b.conflict.every((l) => this.level[Math.abs(l)] === 0)) { T('BRANCHED', { conflict: true, top: true }); this.ok = false; this.coreLits = []; this.plog('final', []); return answer(); } this.resolveConflict(b.conflict); T('BRANCHED', { conflict: true, top: !this.ok }); if (state === 'Unsat') { this.coreLits = []; this.plog('final', []); return answer(); } continue; }
          if (b) { T('BRANCHED', { conflict: false, top: false }); continue; }
          T('COMPLETE'); this.snapModel(); this.cancelUntil(0); return answer();
        }
        next = this.phase[v] ? v : -v;
      }
      T('DECIDED'); this.decisions++; this.newLevel(); this.enqueue(next, null);
    }
  }
  // the learned clauses of LBD above 2 sorted by LBD; the worse half dropped unless it is the reason of a set literal. Every
  // learned clause is a consequence of the others (checked by RUP in check-unsat, which keeps them all), so dropping one changes no answer
  reduceDB() {
    const locked = (c) => { const v = Math.abs(c.lits[0]); return this.assign[v] !== 0 && this.reason[v] === c; };
    const cand = this.learnts.filter((c) => !c.deleted && c.lbd > 2 && !locked(c)).sort((a, b) => b.lbd - a.lbd);
    const drop = new Set(cand.slice(0, cand.length >> 1)); for (const c of drop) c.deleted = true;
    this.learnts = this.learnts.filter((c) => !drop.has(c)); this.clauses = this.clauses.filter((c) => !drop.has(c));
    this.reduced += drop.size; this.nextReduce = this.learnts.length + 2000 + 300 * (++this.reductions || (this.reductions = 1));
  }
  resolveConflict(confl) {
    let hi = 0; for (const l of confl) hi = Math.max(hi, this.level[Math.abs(l)]);
    if (hi < this.dl) this.cancelUntil(hi);
    const { learnt, bt } = this.analyze(confl);
    this.plog('learned', learnt);
    this.cancelUntil(bt);
    if (learnt.length === 1) { this.cancelUntil(0); if (!this.enqueue(learnt[0], null)) this.ok = false; return; }
    const lv = new Set(); for (const l of learnt) lv.add(this.level[Math.abs(l)]);
    const c = { lits: learnt, pair: learnt.length === 2 ? learnt[0] + learnt[1] : null, learnt: true, lbd: lv.size }; this.clauses.push(c); this.learnts.push(c); this.byLevel(c);
    this.watch[this.wi(-learnt[0])].push(c); this.watch[this.wi(-learnt[1])].push(c);
    this.enqueue(learnt[0], c);
  }
  // an integer variable with a value that is not an integer: a new atom x <= floor(value) (decided by the search)
  branch() {
    const eq = this.integerEqualities(); if (eq) return eq;
    // patching: a nonbasic integer variable with a value that is not an integer is moved to an integer within its bounds (no new
    // constraint); if the simplex still holds every bound, the values may be integers without a branch
    let moved = false;
    for (const [t, x] of this.arithVars) {
      if (this.sortOf(t) !== 'Int' || this.S.isBasic(x)) continue;
      const v = this.S.val[x]; if (R.isZero(v.k) && R.isInt(v.r)) continue;
      const lo = this.S.lo[x], hi = this.S.hi[x], down = R.D(R.floor(v.r)), up = R.D(R.ceil(R.isZero(v.k) ? v.r : R.add(v.r, R.ONE)));
      const fits = (w) => (!lo || R.dcmp(w, lo) >= 0) && (!hi || R.dcmp(w, hi) <= 0);
      if (fits(down)) { this.S.update(x, down); moved = true; } else if (fits(up)) { this.S.update(x, up); moved = true; }
    }
    if (moved) { const r = this.S.check(); if (r !== null) { /* a conflict here cannot be: the bounds did not change; take it as no patch */ } }
    const vals = this.S.values();

    if (this.utvpi !== false && this.arithVars.some(([t, x]) => this.sortOf(t) === 'Int' && !R.isInt(vals[x]))) {
      const u = this.utvpiModel(); if (u) { this.utvpiHits = (this.utvpiHits || 0) + 1; return { model: u }; } }
    // a Gomory cut at every cutEvery-th call (the others branch), at most maxCuts in one check
    if (this.gomory !== false && this.cutsHere < this.maxCuts && (++this.intCalls % this.cutEvery) === 0) { const g = this.gomoryCut(vals); if (g) { this.cutsHere++; this.cuts++; return g; } }
    // (solver analysis report 3.6): the variable to branch on is the one whose fraction is nearest 1/2 (most fractional; ties: the
    // first declared), not the first declared one; opts.branchOrder 'first' keeps the old order
    let order = this.arithVars;
    if (this.branchOrder !== 'first') {
      let best = null, bd = null; const half = R.q(1, 2);
      for (const [t, x] of this.arithVars) { if (this.sortOf(t) !== 'Int' || R.isInt(vals[x])) continue;
        const fr = R.sub(vals[x], R.floor(vals[x])), d = R.sub(fr, half), ad = R.sign(d) < 0 ? R.neg(d) : d;
        if (bd === null || R.cmp(ad, bd) < 0) { best = [t, x]; bd = ad; } }
      if (best) order = [best, ...this.arithVars];
    }
    for (const [t, x] of order) {
      if (this.sortOf(t) !== 'Int' || R.isInt(vals[x])) continue;
      if (++this.branches > this.maxBranches) return 'unknown';
      const l = this.bound({ m: new Map([[t, R.ONE]]), c: R.neg(R.floor(vals[x])) }, '<=');
      // the new atom is unassigned: the heap has it; the search decides it
      // the side nearer to the value first (x <= floor when the fraction is below 1/2)
      if (this.assign[Math.abs(l)] === 0) { const fr = R.sub(vals[x], R.floor(vals[x])); this.phase[Math.abs(l)] = (l > 0) === (R.cmp(fr, R.q(1, 2)) < 0); this.heap.insert(Math.abs(l)); return true; }
    }
    // the rows of integer forms are integral when their variables are
    return false;
  }

  gomoryCut(vals) {
    const S = this.S, termOf = this.termOfSvar || (this.termOfSvar = new Map());
    if (termOf.size !== this.arithVars.length) for (const [t, x] of this.arithVars) termOf.set(x, t);
    const exact = (d) => R.isZero(d.k), formOf = (x) => (termOf.has(x) ? new Map([[termOf.get(x), R.ONE]]) : this.intRows.has(x) ? new Map([...this.intRows.get(x)].map(([y, k]) => [termOf.get(y), k])) : null);
    let best = null;
    for (const [b, row] of S.rows) {
      if (!S.isInt[b] || !exact(S.val[b]) || R.isInt(S.val[b].r) || !formOf(b)) continue;
      const fb = R.sub(S.val[b].r, R.floor(S.val[b].r)), score = R.abs ? R.abs(R.sub(fb, R.q(1, 2))) : (R.cmp(fb, R.q(1, 2)) < 0 ? R.sub(R.q(1, 2), fb) : R.sub(fb, R.q(1, 2)));
      if (best && R.cmp(score, best.score) >= 0) continue;
      const parts = []; let ok = true;
      for (const [k, a] of row) {
        if (!S.isInt[k] || !exact(S.val[k]) || !R.isInt(S.val[k].r) || !formOf(k)) { ok = false; break; }
        const atLo = S.lo[k] && R.dcmp(S.val[k], S.lo[k]) === 0 && S.loWhy[k] != null, atHi = S.hi[k] && R.dcmp(S.val[k], S.hi[k]) === 0 && S.hiWhy[k] != null;
        if (!atLo && !atHi) { ok = false; break; }
        parts.push({ k, a, lower: atLo, bound: S.val[k].r, why: atLo ? S.loWhy[k] : S.hiWhy[k] });
      }
      if (ok) best = { b, parts, score, beta: S.val[b].r };
    }
    if (!best) return null;
    // E = b - sum floor(abar) y, y = s (k - bound), s = +1 at the lower bound, -1 at the upper: E = b - sum s floor(abar) k + sum s floor(abar) bound
    let m = new Map(), c = R.ZERO; const addForm = (x, k) => { for (const [t, q] of formOf(x)) { const v = R.add(m.get(t) || R.ZERO, R.mul(q, k)); if (R.isZero(v)) m.delete(t); else m.set(t, v); } };
    addForm(best.b, R.ONE);
    for (const p of best.parts) { const s = p.lower ? R.ONE : R.MINUS_ONE, fl = R.floor(R.mul(s, p.a)); if (R.isZero(fl)) continue; addForm(p.k, R.neg(R.mul(s, fl))); c = R.add(c, R.mul(R.mul(s, fl), p.bound)); }
    if (!m.size) return null;
    const lc = this.bound({ m, c: R.sub(c, R.ceil(best.beta)) }, '>='), clause = [lc, ...best.parts.map((p) => -p.why)];
    this.plog('int', clause);
    if (this.val(lc) < 0) return { conflict: clause };
    if (this.val(lc) > 0) return null;
    let hi = 1; for (let i = 2; i < clause.length; i++) if (this.level[Math.abs(clause[i])] > this.level[Math.abs(clause[hi])]) hi = i;
    if (clause.length > 1) { const t = clause[1]; clause[1] = clause[hi]; clause[hi] = t; }
    const cl = { lits: clause, pair: clause.length === 2 ? clause[0] + clause[1] : null, learnt: true, lbd: 2 }; this.clauses.push(cl); this.learnts.push(cl); this.byLevel(cl);
    this.watch[this.wi(-clause[0])].push(cl); if (clause.length > 1) this.watch[this.wi(-clause[1])].push(cl);
    this.enqueue(lc, cl);
    return true;
  }
  // (OP-5): the asserted bounds as rows s·u + t·w <= c over the simplex variables of the integer terms; null when one is not of
  // that form (or not an integer form). The solution (a Map simplex variable -> integer) only when every asserted bound holds on it
  utvpiModel() {
    const rows = [], vars = new Map(), idx = (x) => { if (!vars.has(x)) vars.set(x, vars.size); return vars.get(x); }, asserted = [];
    const formOf = (x) => this.intRows.get(x) || new Map([[x, R.ONE]]); // a form has a row of term variables; else x is a term variable
    for (let v = 1; v < this.atomOf.length; v++) {
      const a = this.atomOf[v]; if (!a || this.assign[v] === 0) continue;
      if (!a.allInt || !R.isZero(a.c.k) || !R.isInt(a.c.r)) return null;
      const f = formOf(a.x); if (!f || f.size > 2) return null;
      for (const [y, k] of f) { if (!(R.eq(k, R.ONE) || R.eq(k, R.MINUS_ONE)) || !this.S.isInt[y] || this.intRows.has(y)) return null; }
      // the literal: x <= c, x >= c, or their negations over the integers (not x <= c is x >= c + 1)
      let upper = a.upper, c = a.c.r.n; if (this.assign[v] < 0) { upper = !upper; c = a.upper ? c + 1n : c - 1n; }
      const terms = [...f].map(([y, k]) => [idx(y), (upper ? 1n : -1n) * (R.eq(k, R.ONE) ? 1n : -1n)]), rhs = upper ? c : -c;
      if (terms.length === 1) rows.push([terms[0][0], terms[0][1], terms[0][0], terms[0][1], 2n * rhs]); else rows.push([terms[0][0], terms[0][1], terms[1][0], terms[1][1], rhs]);
      asserted.push([f, upper, c]);
    }
    if (!rows.length) return null;
    const sol = utvpiSolve(vars.size, rows); if (!sol) return null;
    const out = new Map(); for (const [x, i] of vars) out.set(x, R.q(sol[i]));
    // a basic variable of a form is the sum of its row; check every asserted bound on the solution
    for (const [f, upper, c] of asserted) { let s = 0n; for (const [y, k] of f) { if (!out.has(y)) return null; s += (R.eq(k, R.ONE) ? 1n : -1n) * out.get(y).n; } if (upper ? s > c : s < c) return null; }
    // the other variables keep an integer value (no asserted bound reads them); the forms get the sums of their rows
    const vals = this.S.values();
    for (const [, x] of this.arithVars) if (!out.has(x)) out.set(x, this.S.isInt[x] ? R.floor(vals[x]) : vals[x]);
    for (const [x, row] of this.intRows) { let s = R.ZERO; for (const [y, k] of row) { const w = out.get(y); if (!w) return null; s = R.add(s, R.mul(k, w)); } out.set(x, s); }
    return out;
  }
  // the integer equalities together (Hermite normal form by column operations of the extended gcd): every integer variable or integer
  // form whose bounds are equal is an equation over the integer variables; if the system has no integer solution, the bounds of those
  // equations conflict (exact: such equations cannot hold together). 2x0 - v - x1 = 1 with v - x1 = 0: no integer solution
  integerEqualities() {
    const S = this.S, eqs = [];
    const fixed = (x) => S.lo[x] && S.hi[x] && R.isZero(S.lo[x].k) && R.isZero(S.hi[x].k) && R.eq(S.lo[x].r, S.hi[x].r) && R.isInt(S.lo[x].r);
    for (const [t, x] of this.arithVars) if (this.sortOf(t) === 'Int' && fixed(x)) eqs.push({ row: new Map([[x, 1n]]), c: S.lo[x].r.n, why: [S.loWhy[x], S.hiWhy[x]] });
    for (const [x, row] of this.intRows) if (fixed(x)) eqs.push({ row: new Map([...row].map(([y, k]) => [y, k.n])), c: S.lo[x].r.n, why: [S.loWhy[x], S.hiWhy[x]] });
    if (eqs.length < 2) return null;
    const cols = [...new Set(eqs.flatMap((e) => [...e.row.keys()]))], n = cols.length, ix = new Map(cols.map((x, j) => [x, j]));
    const A = eqs.map((e) => { const r = new Array(n).fill(0n); for (const [y, k] of e.row) r[ix.get(y)] = k; return r; }), c = eqs.map((e) => e.c);
    const egcd = (a, b) => { let [r0, r1, s0, s1, t0, t1] = [a, b, 1n, 0n, 0n, 1n]; while (r1 !== 0n) { const q = r0 / r1; [r0, r1] = [r1, r0 - q * r1]; [s0, s1] = [s1, s0 - q * s1]; [t0, t1] = [t1, t0 - q * t1]; } return r0 < 0n ? [-r0, -s0, -t0] : [r0, s0, t0]; };
    // column operations (unimodular) to make A lower triangular: A U = H; then A x = c has an integer solution iff H y = c has one, and
    // every integer solution is x = U y with y_0..y_{col-1} fixed and the other y free (U is kept for the bounds below)
    const U = cols.map((_, j) => cols.map((__, k) => (j === k ? 1n : 0n)));
    let col = 0; const y = [];
    for (let i = 0; i < A.length; i++) {
      if (col < n) {
        for (let j = col + 1; j < n; j++) {
          const a = A[i][col], b = A[i][j]; if (b === 0n) continue;
          const [g, s1, t1] = egcd(a, b), p = a / g, q = b / g;
          for (const r of A) { const u = r[col], v = r[j]; r[col] = s1 * u + t1 * v; r[j] = -q * u + p * v; }
          for (const r of U) { const u = r[col], v = r[j]; r[col] = s1 * u + t1 * v; r[j] = -q * u + p * v; }
        }
      }
      // the equation i: sum_{k < col} H[i][k] y_k + H[i][col] y_col = c_i
      let rest = c[i]; for (let k = 0; k < Math.min(col, y.length); k++) rest -= A[i][k] * y[k];
      if (col < n && A[i][col] !== 0n) { if (rest % A[i][col] !== 0n) return { conflict: eqs.slice(0, i + 1).flatMap((e) => e.why).filter((l) => l != null).map((l) => -l) }; y[col] = rest / A[i][col]; col++; }
      else if (rest !== 0n) return { conflict: eqs.slice(0, i + 1).flatMap((e) => e.why).filter((l) => l != null).map((l) => -l) };
    }
    // the bounds through the solution: a variable x_j = c_j + u * y_k of one free parameter y_k (u != 0) with bounds gives an interval of
    // y_k; the intervals of every such variable of the same y_k must meet in an integer (2,000,000 t with 1 <= 2,000,000 t <= 1,999,999:
    // none). Else the equations and those bounds conflict (exact: the solutions of the equations are exactly these x = U y)
    const ceilDiv = (a, b) => { const q = a / b, r = a % b; return r !== 0n && ((r > 0n) === (b > 0n)) ? q + 1n : q; }, floorDiv = (a, b) => { const q = a / b, r = a % b; return r !== 0n && ((r > 0n) !== (b > 0n)) ? q - 1n : q; };
    const lowInt = (b) => (R.isZero(b.k) ? R.ceil(b.r) : R.sign(b.k) > 0 ? R.add(R.floor(b.r), R.ONE) : R.ceil(b.r)).n, highInt = (b) => (R.isZero(b.k) ? R.floor(b.r) : R.sign(b.k) < 0 ? R.sub(R.ceil(b.r), R.ONE) : R.floor(b.r)).n;
    const per = new Map(); // k -> { lo, hi, why }
    for (let j = 0; j < n; j++) {
      const x = cols[j], lo = S.lo[x], hi = S.hi[x]; if (!lo && !hi) continue;
      const fr = []; for (let k = col; k < n; k++) if (U[j][k] !== 0n) fr.push(k); if (fr.length !== 1) continue;
      const k = fr[0], u = U[j][k]; let c0 = 0n; for (let kk = 0; kk < col; kk++) c0 += U[j][kk] * y[kk];
      // lo <= c0 + u t <= hi
      let tl = null, th = null;
      if (lo) { const v = lowInt(lo) - c0; if (u > 0n) tl = ceilDiv(v, u); else th = floorDiv(v, u); }
      if (hi) { const v = highInt(hi) - c0; if (u > 0n) th = floorDiv(v, u); else tl = ceilDiv(v, u); }
      const e = per.get(k) || { lo: null, hi: null, why: [] };
      if (tl != null && (e.lo == null || tl > e.lo)) e.lo = tl; if (th != null && (e.hi == null || th < e.hi)) e.hi = th;
      e.why.push(S.loWhy[x], S.hiWhy[x]); per.set(k, e);
      if (e.lo != null && e.hi != null && e.lo > e.hi) return { conflict: [...eqs.flatMap((q) => q.why), ...e.why].filter((l) => l != null).map((l) => -l) };
    }
    return null;
  }

  snapModel(over = null) { const S = this.S; this.modelSnap = { assign: this.assign.slice(), val: S.val.slice(), lo: S.lo.slice(), hi: S.hi.slice(), over }; this.modelCache = null; }
  get modelVals() {
    if (this.modelCache == null && this.modelSnap) {
      const sn = this.modelSnap, pairs = [];
      for (let x = 0; x < sn.val.length; x++) { if (sn.lo[x]) pairs.push([sn.lo[x], sn.val[x]]); if (sn.hi[x]) pairs.push([sn.val[x], sn.hi[x]]); }
      const d = R.deltaFor(pairs), vals = sn.val.map((v) => R.dvalue(v, d)), keep = this.assign;
      this.assign = sn.assign; try { this.modelCache = this.readModel(sn.over, vals); } finally { this.assign = keep; }
    }
    return this.modelCache;
  }
  set modelVals(v) { this.modelCache = v; this.modelSnap = null; }
  // the model with the values of the internal variables too (#d, #q, #sqrt, #trig, #pow ..), which evalTerm reads for x / 0, div x 0,
  // sqrt and the functions: ufRefine compares the arguments of applications on it (before: those read 0 from modelVals, which has the
  // names only, and (f (div x 0)) and (f 1) were taken as different arguments; no congruence clause, sat)
  auxModel() {
    const base = this.modelVals, sn = this.modelSnap; if (!sn) return base;
    const m = new Map(base), pairs = []; for (let x = 0; x < sn.val.length; x++) { if (sn.lo[x]) pairs.push([sn.lo[x], sn.val[x]]); if (sn.hi[x]) pairs.push([sn.val[x], sn.hi[x]]); }
    const d = R.deltaFor(pairs), keep = this.assign; this.assign = sn.assign;
    try {
      for (let t = 0; t < this.terms.length; t++) { const T = this.terms[t]; if (T.op !== 'var' || typeof T.extra !== 'string' || !T.extra.startsWith('#') || m.has(T.extra)) continue;
        if (T.sort === 'Bool') { const v = this.tvar.get(t); m.set(T.extra, v === undefined ? false : this.val(v) > 0); continue; }
        if (BV.isBV(T.sort)) continue;
        const x = this.varOf.get(t); if (x === undefined) continue; m.set(T.extra, sn.over && sn.over.has(x) ? sn.over.get(x) : sn.val[x] === undefined ? R.ZERO : R.dvalue(sn.val[x], d)); }
    } finally { this.assign = keep; }
    return m;
  }
  readModel(over = null, given = null) {
    const vals = given || this.S.values(), m = new Map(); if (over) for (const [x, v] of over) vals[x] = v;
    for (const [name, t] of this.names) {
      const T = this.terms[t];
      if (T.sort === 'Bool') { const v = this.tvar.get(t); m.set(name, v === undefined ? false : this.val(v) > 0); }
      else if (BV.isBV(T.sort)) m.set(name, this.bvValue(name, t));
      else { const x = this.varOf.get(t); m.set(name, x === undefined ? R.ZERO : vals[x]); }
    }
    for (const [name, t] of this.ufApps) {
      if (this.sortOf(t) === 'Bool') { const v = this.tvar.get(t); m.set(name, v === undefined ? false : this.val(v) > 0); }
      else if (BV.isBV(this.sortOf(t))) m.set(name, this.bvValue(name, t));
      else { const x = this.varOf.get(t); m.set(name, x === undefined ? R.ZERO : vals[x]); }
    }
    return m;
  }

  // ---------------- the interface ----------------
  assert(t) { const l = this.lit(t); if (this.lvls.length) this.addClause([-this.lvls[this.lvls.length - 1], l]); else this.addClause([l]); }
  push() { const a = this.newVar(); this.lvls.push(a); this.byAct.set(a, []); }

  assertOr(ts) { const ls = ts.map((t) => this.lit(t)); if (this.lvls.length) this.addClause([-this.lvls[this.lvls.length - 1], ...ls]); else this.addClause(ls); }

  byLevel(c) { if (!this.lvls.length) return; for (const l of c.lits) if (l < 0 && this.byAct.has(-l)) this.byAct.get(-l).push(c); }
  pop() {
    const a = this.lvls.pop(), list = this.byAct.get(a) || []; this.byAct.delete(a); this.addClause([-a]); if (!this.ok) return;
    let n = 0; for (const c of list) if (!c.deleted) { c.deleted = true; n++; }
    if (!n) return; this.popRemoved += n; this.popMarked += n;
    if (2 * this.popMarked > this.clauses.length) { this.clauses = this.clauses.filter((c) => !c.deleted); this.learnts = this.learnts.filter((c) => !c.deleted); this.popMarked = 0; }
  }
  check(assumptionTerms = []) {
    const ls = assumptionTerms.map((t) => this.lit(t)); this.lastAsm = new Map(ls.map((l, i) => [l, assumptionTerms[i]]));
    this.branches = 0; this.cutsHere = 0; this.rowHere = 0; this.realHere = 0; let r = this.solveUF(ls);
    // branch and bound may not end when integers have no bounds (a row with fractional coefficients moves the fraction from one
    // variable to the next). Then the same question inside a box -B <= x <= B of every integer variable, B growing: inside a box branch
    // and bound ends. A model found there is a model of the question (the box only restricts), so sat is said; unsat inside a box says
    // nothing about the question, so it stays unknown
    if (r === 'unknown' && this.branches > this.maxBranches && Date.now() < this.deadline) {
      const ints = this.arithVars.filter(([t]) => this.sortOf(t) === 'Int' && this.terms[t].op === 'var');
      for (const B of [16n, 256n, 65536n, 4294967296n]) {
        const box = ints.flatMap(([t]) => [this.bound({ m: new Map([[t, R.ONE]]), c: R.q(-B) }, '<='), this.bound({ m: new Map([[t, R.ONE]]), c: R.q(B) }, '>=')]);
        this.branches = 0; const rb = this.solveUF([...ls, ...box]);
        if (rb === 'sat') { this.boxed = B; r = 'sat'; break; }
        if (Date.now() >= this.deadline) break;
      }
      if (r !== 'sat') { this.coreLits = null; }
    }
    return r;
  }
  core() { return (this.coreLits || []).map((l) => this.lastAsm.get(l)).filter((t) => t !== undefined); }
  model() { return this.modelVals; }
  // a term with some term variables replaced (map: term id -> term id); shared subterms are rebuilt once
  subst(t, map, memo = new Map()) {
    if (map.has(t)) return map.get(t); if (memo.has(t)) return memo.get(t);
    const T = this.terms[t]; let r = t;
    if (T.args.length) { const a = T.args.map((x) => this.subst(x, map, memo)); if (a.some((x, i) => x !== T.args[i])) r = this.mk(T.op, a, T.sort, T.extra); }
    memo.set(t, r); return r;
  }
  // the term variables of a term (declared names, not the variables made for ite)
  freeVars(t, out = new Set(), seen = new Set()) {
    if (seen.has(t)) return out; seen.add(t); const T = this.terms[t];
    if (T.op === 'var' && !String(T.extra).startsWith('#')) out.add(t); for (const a of T.args) this.freeVars(a, out, seen); return out;
  }
  // a term from SMT-LIB text (one expression)
  parse(text) { return this.term(sexprs(text)[0]); }
  // evaluate a term in the model (for the checks of the answers)
  evalTerm(t, m = this.modelVals) {
    const T = this.terms[t], E = (x) => this.evalTerm(x, m);
    switch (T.op) {
      case 'true': return true; case 'false': return false;
      case 'num': return numOf(T.extra);
      case 'var': { if (String(T.extra).startsWith('#ite')) return E(this.terms[Number(String(T.extra).slice(4))].args[0]) ? E(this.terms[Number(String(T.extra).slice(4))].args[1]) : E(this.terms[Number(String(T.extra).slice(4))].args[2]);
        return m.get(T.extra) ?? (T.sort === 'Bool' ? false : R.ZERO); }
      case 'not': return !E(T.args[0]); case 'and': return T.args.every(E); case 'or': return T.args.some(E);
      case 'iff': return E(T.args[0]) === E(T.args[1]); case 'ite': return E(T.args[0]) ? E(T.args[1]) : E(T.args[2]);
      case '=': { const so = this.sortOf(T.args[0]); return BV.isBV(so) || so === 'Bool' ? E(T.args[0]) === E(T.args[1]) : R.eq(E(T.args[0]), E(T.args[1])); }
      case '<=': return R.cmp(E(T.args[0]), E(T.args[1])) <= 0; case '<': return R.cmp(E(T.args[0]), E(T.args[1])) < 0;
      case '>=': return R.cmp(E(T.args[0]), E(T.args[1])) >= 0; case '>': return R.cmp(E(T.args[0]), E(T.args[1])) > 0;
      case '+': return T.args.map(E).reduce(R.add); case '-': return T.args.slice(1).map(E).reduce(R.sub, E(T.args[0]));
      case 'neg': return R.neg(E(T.args[0])); case '*': return T.args.map(E).reduce(R.mul); case '/': { const y = E(T.args[1]); if (R.isZero(y) && T.args.length === 2) { const n = this.divNames && this.divNames.get(T.args[0] + '|' + T.args[1]); return (n && m.get(n)) || R.ZERO; } return T.args.slice(1).map(E).reduce(R.div, E(T.args[0])); }
      case 'to_real': return E(T.args[0]);
      case 'to_int': return R.floor(E(T.args[0]));
      case 'sqrt': { const sv = this.key.get('sqrtv|' + t); if (sv !== undefined && m.has(this.terms[sv].extra)) return m.get(this.terms[sv].extra); const x = E(T.args[0]); return R.sign(x) >= 0 ? fromDouble(Math.sqrt(Number(x.n) / Number(x.d))) : R.ZERO; }
      case 'sin': case 'cos': case 'tan': { const sv = this.key.get('trig|' + T.op + '|' + T.args[0]); if (sv !== undefined && m.has(this.terms[sv].extra)) return m.get(this.terms[sv].extra); const x = E(T.args[0]); const xf = Number(x.n) / Number(x.d); return fromDouble(Math[T.op](xf)); }
      case 'pow': { const sv = this.key.get('powv|' + T.args[0] + '|' + T.args[1]); if (sv !== undefined && m.has(this.terms[sv].extra)) return m.get(this.terms[sv].extra); const x = E(T.args[0]), y = E(T.args[1]); return fromDouble(Math.pow(Number(x.n) / Number(x.d), Number(y.n) / Number(y.d))); }
      case 'div': case 'mod': { const x = E(T.args[0]), k = E(T.args[1]); if (R.isZero(k)) { const d = this.divNames && this.divNames.get(T.args[0] + '|' + T.args[1]); return (d && m.get(this.terms[T.op === 'div' ? d.q : d.r].extra)) || R.ZERO; } const ak = R.sign(k) < 0 ? R.neg(k) : k, r = R.sub(x, R.mul(ak, R.floor(R.div(x, ak))));
        return T.op === 'mod' ? r : R.div(R.sub(x, r), k); }
      default: if (BV.OPS.has(T.op) || BV.PREDS.has(T.op) || T.op === 'bvconst') return this.bvEval(T, E); throw new Error('eval ' + T.op);
    }
  }
}
BV.install(Solver, Unsupported);
// (OP-5): rows [i, si, j, sj, c] (si·xi + sj·xj <= c, a unary row twice its variable and twice c) over BigInt: the potentials of
// the difference graph of the signed variables (a negative cycle: no rational solution), the half-integer solution, then each variable
// rounded down or up as a 2-SAT of the rows (math/tests/utvpi-rounding.cjs). An integer solution, or null
function utvpiSolve(n, rows) {
  const sg = (i, s) => 2 * i + (s < 0n ? 1 : 0), D = [];
  for (const [x, sx, y, sy, c] of rows) { D.push([sg(y, -sy), sg(x, sx), c]); D.push([sg(x, -sx), sg(y, sy), c]); }
  const pot = Array(2 * n).fill(0n);
  for (let sweep = 0; ; sweep++) { let ch = false; for (const [a, b, w] of D) if (pot[a] + w < pot[b]) { pot[b] = pot[a] + w; ch = true; } if (!ch) break; if (sweep >= 2 * n) return null; }
  const twice = Array.from({ length: n }, (_, i) => pot[2 * i] - pot[2 * i + 1]);
  const fl = (v) => (v >= 0n ? v / 2n : -((-v + 1n) / 2n)), pick = (i, up) => fl(twice[i] + (up ? 1n : 0n));
  const G = Array.from({ length: 2 * n }, () => []), Rv = Array.from({ length: 2 * n }, () => []), ix = (i, b) => 2 * i + b;
  const imp = (a, b) => { G[a].push(b); Rv[b].push(a); };
  for (const [x, sx, y, sy, c] of rows) for (const a of [0, 1]) for (const b of [0, 1]) if (sx * pick(x, a) + sy * pick(y, b) > c) { imp(ix(x, a), ix(y, 1 - b)); imp(ix(y, b), ix(x, 1 - a)); }
  // strongly connected components (Kosaraju, iterative)
  const seen = new Uint8Array(2 * n), order = [];
  for (let s = 0; s < 2 * n; s++) { if (seen[s]) continue; const st = [[s, 0]]; seen[s] = 1; while (st.length) { const top = st[st.length - 1]; if (top[1] < G[top[0]].length) { const w = G[top[0]][top[1]++]; if (!seen[w]) { seen[w] = 1; st.push([w, 0]); } } else { order.push(top[0]); st.pop(); } } }
  const comp = new Int32Array(2 * n).fill(-1); let k = 0;
  for (let p = order.length - 1; p >= 0; p--) { const s = order[p]; if (comp[s] !== -1) continue; const st = [s]; comp[s] = k; while (st.length) { const v = st.pop(); for (const w of Rv[v]) if (comp[w] === -1) { comp[w] = k; st.push(w); } } k++; }
  const sol = [];
  for (let i = 0; i < n; i++) { if (comp[ix(i, 0)] === comp[ix(i, 1)]) return null; sol.push(pick(i, comp[ix(i, 1)] > comp[ix(i, 0)])); }
  for (const [x, sx, y, sy, c] of rows) if (sx * sol[x] + sy * sol[y] > c) return null;
  return sol;
}
function lubySeq(i) { let k = 1; while ((1 << k) - 1 < i) k++; while ((1 << (k - 1)) - 1 !== i - 1 && i !== (1 << k) - 1) { i -= (1 << (k - 1)) - 1; k = 1; while ((1 << k) - 1 < i) k++; } return 1 << (k - 1); }

function runText(text, opts = {}) { return runScript(Solver, text, opts); }
module.exports = { Solver, runText, sexprs, Unsupported, utvpiSolve, enclose };

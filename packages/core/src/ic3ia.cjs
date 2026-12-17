'use strict';

const { Solver, runText, sexprs } = require('@stateprove/smt');
const R = require('@stateprove/smt/rational');
const Stuck = require('./ic3stuck.cjs'); // where the search was at UNKNOWN (counted only)
const IDLE = 0, AUTO = 1, ADV = 2, AUTO_ADV = 3;

// the time a question of Houdini may take in the shared SMT before it is asked again in a fresh one
// read only where there is a process (the Worker of the screen, tools/screen/prove_bundle.cjs, has none: the defaults)
const envOf = (k) => (typeof process !== 'undefined' && process.env ? process.env[k] : undefined);
const HOUDINI_ASK = Number(envOf('SML_HOUDINI_ASK')) || 600; // 600 ms (2000 before; 247 models -1.4 %, the same answers); SML_HOUDINI_ASK for measuring
// the most time of a question asked again in a fresh SMT (null: until the deadline, as before); SML_HOUDINI_AGAIN for measuring
const houdiniTiers = () => envOf('SML_HOUDINI_TIERS') !== '0';
const houdiniAgain = () => { const v = envOf('SML_HOUDINI_AGAIN'); return v === 'none' ? null : v ? Number(v) : 6000; };
class Budget extends Error { constructor(why) { super(why); this.why = why; } }
const and = (xs) => { const y = xs.filter((x) => x !== 'true'); return y.includes('false') ? 'false' : !y.length ? 'true' : y.length === 1 ? y[0] : '(and ' + y.join(' ') + ')'; };
// (the Spacer report 3.4 and the speed of IC3ia: concrete() parsed each step twice, once alone and once inside the whole
// disjunction): the term of or(xs) from the terms of xs already parsed. The terms are shared (mk), so this is the term T.parse(or(xs))
// gives (the same filtering of 'true' and 'false' as or())
const orOf = (T, xs, ts) => { const keep = []; for (let i = 0; i < xs.length; i++) { if (xs[i] === 'true') return T.parse('true'); if (xs[i] !== 'false') keep.push(ts[i]); }
  return !keep.length ? T.parse('false') : keep.length === 1 ? keep[0] : T.mk('or', keep, 'Bool'); };
const or = (xs) => { const y = xs.filter((x) => x !== 'false'); return y.includes('true') ? 'true' : !y.length ? 'false' : y.length === 1 ? y[0] : '(or ' + y.join(' ') + ')'; };

// the constants of a model (int and duration literals and initial values, one more and one less), the reals apart; pairs of numeric
// names that occur in one assignment or one comparison
function modelFacts(M) {
  const ints = new Set([0n, 1n, -1n]), reals = new Set(), pairs = new Set(), numeric = new Set(M.values.filter((v) => v.type === 'int' || v.type === 'duration').map((v) => v.name));
  const dur = (t) => { const m = /^(\d+)(us|ms|s|min)$/.exec(String(t)); return m ? BigInt(m[1]) * { us: 1n, ms: 1000n, s: 1000000n, min: 60000000n }[m[2]] : null; };
  const names = (n, acc) => { if (n && typeof n === 'object') { if (n.kind === 'NameExpression' && n.parts && n.parts.length === 1 && numeric.has(n.parts[0])) acc.add(n.parts[0]); for (const v of Object.values(n)) names(v, acc); } return acc; };
  const walk = (n) => {
    if (!n || typeof n !== 'object') return; if (Array.isArray(n)) { n.forEach(walk); return; }
    if (n.kind === 'Literal') { if (n.literalType === 'int') try { ints.add(BigInt(n.value)); } catch { } if (n.literalType === 'duration') { const d = typeof n.value === 'string' && !/^\d+$/.test(n.value) ? dur(n.value) : BigInt(n.value); if (d != null) ints.add(d); } if (n.literalType === 'real') reals.add(String(n.value)); }
    if (n.kind === 'AssignmentStatement' && numeric.has(n.target)) { const acc = names(n.expression, new Set([n.target])); const a = [...acc].sort(); for (let i = 0; i < a.length; i++) for (let j = i + 1; j < a.length; j++) pairs.add(a[i] + '\u0000' + a[j]); }
    if (n.kind === 'BinaryExpression' && ['<', '<=', '>', '>=', '==', '!='].includes(n.operator)) { const a = [...names(n, new Set())].sort(); for (let i = 0; i < a.length; i++) for (let j = i + 1; j < a.length; j++) pairs.add(a[i] + '\u0000' + a[j]); }
    for (const v of Object.values(n)) walk(v);
  };
  walk(M.transitions); walk(M.states);
  for (const v of M.values) if (v.initial) { if (v.type === 'int' || v.type === 'duration') { try { ints.add(BigInt(v.initial.value)); } catch { } } if (v.type === 'real') reals.add(String(v.initial.value)); }
  for (const c of [...ints]) { ints.add(c + 1n); ints.add(c - 1n); }
  return { ints: [...ints].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0)), reals: [...reals], pairs: [...pairs].map((p) => p.split('\u0000')) };
}

// Range and identity constraints over-approximate sin/cos during discovery.
// Concrete path checks and all three certificate obligations use Solver,
// so an abstract SAT answer cannot be reported as a witness or proof.
class DiscoverySolver extends Solver {
  get abstractPeriodicFunctions() { return true; }

  // The transition is fixed within one IC3 run. Reuse only its S-expression,
  // never term IDs, definitions, assumptions or clauses from another solver.
  parse(text) {
    const shared = this.transitionSyntax;
    if (!shared || text !== shared.text) return super.parse(text);
    return this.term(shared.tree ??= sexprs(text)[0]);
  }
}

class IC3ia {
  constructor(E, M, { deadline = Date.now() + 120000, maxPreds = 6000, rounds = 8, roundCap = 60, bad = null, trace = false, interpolation = true, candidates = null, cti = {}, stuck = true, sm = true, stall = null } = {}) {

    this.stall = stall; this.stallT0 = Date.now(); this.inHoudini = 0;
    // (the Spacer report 3-1, 3-2 and 3-5): down-generalization, the subsumption of the clauses of a frame, the lift for every
    // input; each can be turned off (cti: { down: false, subsume: false, lift: false }) to compare. The order of the literals tried (the
    // least frequent first) is off unless asked (order: true): with the subsumption it made numeric/Acc UNKNOWN (66 refinements, PROVED
    // in 2 s before) and regions/RetryBug UNKNOWN (FAILS before); without it, the same answers on the 141 fixtures, 185 -> 170 s
    this.cti = { down: cti.down !== false, order: cti.order === true, subsume: cti.subsume !== false, lift: cti.lift !== false, itp: cti.itp === undefined ? 'off' : cti.itp, chc: cti.chc === true, keepLeaf: cti.keepLeaf === true, widen: cti.widen === true, widen2: cti.widen2 === true /* */, farkas: cti.farkas === true, guidance: cti.guidance === true, combine: cti.combine === true, template: cti.template === true /* */, iceEq: cti.iceEq === true, iceTree: cti.iceTree === true, freqhorn: cti.freqhorn === true /* */ }; this.act = new Map();
    this.chcAsked = 0; this.pend = []; this.stepItps = 0; this.stepItpAdded = 0; // the predicates of the interpolants of single steps, added after the blocking
    this.extraCands = candidates || [];
    this.trace = trace ? [] : null; this.badGiven = bad; this.E = E; this.M = M; this.deadline = deadline; this.maxPreds = maxPreds; this.queries = 0; this.refines = 0;
    this.interpolation = interpolation; this.itp = null; this.itpAdded = 0; this.itpUsed = 0; // Craig interpolation in refine()
    const S = this.S = new DiscoverySolver({ deadline, maxConflicts: 2000000 });
    this.s = E.conf('a'); this.s2 = E.conf('b');
    for (const k of E.keys) { S.declare(this.s[k], E.sortKey(k)); S.declare(this.s2[k], E.sortKey(k)); }
    const st = E.start(this.s); for (const [n, so] of st.free) S.declare(n, so);
    const steps = [], bads = [], O = E.ops('p');
    this.inputs = [];
    // (P4, Q_prove全体の時間_調査.md 2): making the step of a model of many parts takes seconds (Factory302Gen: about 20 s); past the
    // deadline it stops here (UNKNOWN from ic3prove), not after the whole step is made
    for (const o of O) { if (Date.now() > deadline) throw new Budget('the time ran out while the step was made'); for (const [n, so] of o.free) { S.declare(n, so); this.inputs.push(n); } const m = E.micro(this.s, this.s2, o.op); steps.push(and([o.dom, m.ok])); bads.push(and([o.dom, m.bad])); }
    this.text = { init: st.ok, initErr: this.badGiven ? 'false' : st.err, T: and([E.domain(this.s), or(steps)]), bad: and([E.domain(this.s), this.badGiven ? this.badGiven(this.s) : or(bads)]), dom: E.domain(this.s) };
    // Capture declarations before activation literals or query-local symbols.
    this.baseDeclarations = Array.from(S.names, ([name, id]) => [name, S.sortOf(id)]);
    // Bound retained syntax for large products. Proof solvers parse independently.
    if (this.text.T.length <= 1024 * 1024) {
      this.transitionSyntax = S.transitionSyntax = {text:this.text.T, tree:null};
    }
    this.Init = S.parse(st.ok); this.InitErr = S.parse(st.err); this.T = S.parse(this.text.T); this.Bad = S.parse(this.text.bad); this.Dom = S.parse(this.text.dom);
    this.v = E.keys.map((k) => S.names.get(this.s[k])); this.v2 = E.keys.map((k) => S.names.get(this.s2[k]));
    this.sub = new Map(this.v.map((x, i) => [x, this.v2[i]]));
    // the parts, each behind an activation literal
    this.aT = S.declare('|act#T|', 'Bool'); this.aBad = S.declare('|act#Bad|', 'Bool'); this.aInit = S.declare('|act#Init|', 'Bool');
    S.assert(S.parse('(=> |act#T| ' + this.text.T + ')')); S.assert(S.parse('(=> |act#Bad| ' + this.text.bad + ')')); S.assert(S.parse('(=> |act#Init| ' + st.ok + ')'));
    S.assert(this.Dom);

    this.aInto = new Map(); this.aFrom = new Map(); this.leafLit = new Map(); this.ops = O;
    this.preds = []; this.pkey = new Map(); this.b = []; this.b2 = [];

    this.smIc3 = sm && envOf('SML_SM_IC3') !== '0'; this.smSeen = new Map(); this.smKept = new Map(); this.smTries = 0; this.smHits = 0;
    this.facts = modelFacts(M); this.rounds = rounds; this.roundCap = roundCap;
    this.lemmas = []; this.L = null;
    this.st = Stuck.init(stuck); this.where = 'search'; Stuck.wrap(this); // counted only (adapters/ic3stuck.cjs)
  }
  left() { if (Date.now() > this.deadline) throw new Budget('time');
    if (this.stall && !this.stall.used && !this.inHoudini && this.queries >= this.stall.queries && Date.now() - this.stallT0 >= this.stall.ms) { const st = this.stall; st.used = true; this.stall = null; /* once for every IC3ia it is given to */ const hit = st.run(); if (hit) throw Object.assign(new Budget('time'), { stallHit: hit }); } } // why 'time': every catch that lets the time limit pass lets it pass (ice.cjs)
  ev(event, args = {}) { if (this.trace) this.trace.push([event, args]); }

  // ---------- terms ----------
  num(c) { return c < 0n ? '(- ' + (-c) + ')' : String(c); }
  // a canonical predicate for an integer comparison: V <= c, the first variable of V with a positive coefficient (x >= c is not(x <= c-1))
  canonical(t) {
    const S = this.S, T = S.terms[t];
    if (!['<=', '<', '>=', '>'].includes(T.op)) return t;
    let l; try { l = S.addLin(S.lin(T.args[0]), S.scale(S.lin(T.args[1]), R.MINUS_ONE)); } catch { return t; }
    if (l.m.size === 0 || ![...l.m.keys()].every((x) => S.sortOf(x) === 'Int') || ![...l.m.values()].every((k) => R.isInt(k))) return t;
    // (found with the list of SOLVER-05): a variable the solver made itself (#ite of min/max, #q/#r of div/mod, #uf) has no name
    // the parser knows, so leq() could not write it back as text (smt: unknown name #ite53): such a predicate is kept as it is
    if ([...l.m.keys()].some((x) => S.terms[x].op !== 'var' || String(S.terms[x].extra).startsWith('#'))) return t;
    // L op 0 with L = sum + c0: sum <= -c0 (op <=), sum < -c0 -> sum <= -c0 - 1, sum >= -c0 -> -sum <= c0, sum > -c0 -> -sum <= c0 - 1
    let m = l.m, bound = R.neg(l.c);
    if (T.op === '<') bound = R.sub(bound, R.ONE);
    if (T.op === '>=' || T.op === '>') { m = new Map([...m].map(([x, k]) => [x, R.neg(k)])); bound = R.neg(bound); if (T.op === '>') bound = R.sub(bound, R.ONE); }
    const g = [...m.values()].reduce((a, k) => R.gcd(a, k.n), 0n); m = new Map([...m].map(([x, k]) => [x, R.q(k.n / g)])); bound = R.floor(R.div(bound, R.q(g)));
    const first = Math.min(...m.keys()); if (R.sign(m.get(first)) < 0) {
      // -W <= b  is  W >= -b  is  not(W <= -b - 1): the predicate W <= -b - 1 (its negation is the fact)
      return S.mk('not', [this.leq(new Map([...m].map(([x, k]) => [x, R.neg(k)])), R.sub(R.neg(bound), R.ONE))], 'Bool');
    }
    return this.leq(m, bound);
  }
  leq(m, c) { const S = this.S, parts = [...m].sort((a, b) => a[0] - b[0]).map(([x, k]) => (R.eq(k, R.ONE) ? S.terms[x].extra : '(* ' + this.num(k.n) + ' ' + S.terms[x].extra + ')')); return S.parse('(<= ' + (parts.length === 1 ? parts[0] : '(+ ' + parts.join(' ') + ')') + ' ' + this.num(c.n) + ')'); }
  linearAtom(t) {
    const S = this.S, T = S.terms[t]; if (!['<=', '<', '>=', '>', '='].includes(T.op)) return false;
    let l; try { l = S.addLin(S.lin(T.args[0]), S.scale(S.lin(T.args[1]), R.MINUS_ONE)); } catch { return false; }
    return l.m.size >= 1 && l.m.size <= 3 && [...l.m.keys()].every((x) => S.terms[x].op === 'var' && !String(S.terms[x].extra).startsWith('#'));
  }
  // (the Craig interpolation report, phase 2): x' = x + c in every step for a set of integers (a translation): an equality
  // sum k_i x_i = sum k_i x_i(start) with sum k_i c_i = 0 in every step holds in every run (x + y + z = 10 when one unit moves; y - 2x = 0
  // when x grows by 1 and y by 2). Two or three variables, coefficients 1, 2, -1, -2; Houdini keeps only those true at every start and
  // kept by every step, so a wrong guess costs a check, never an answer
  affineCandidates() {
    const S = this.S, out = []; if (this.ask([this.aInit]) !== 'sat') return out;
    const m = S.model(), ups = this.updates(); if (!ups.length || ups.length >= 2000) return out; // (D1): 300 -> 2000; above 300 only the pairs that move together (below)
    // (after phase 3: an interpolant of a short spurious path speaks of its length, x <= 1, 2, 3, ..., not of the relation that
    // stops the path, x = y): what each step does to an integer: { d } x' = x + d (d a constant, 0 when not written), { e } x' = x + e (e
    // linear, without x: an input step), { c } x' = c (a constant: a reset)
    const vs = [];
    for (const v of this.E.vars) {
      if (v.type !== 'int' && v.type !== 'duration') continue;
      const x = S.names.get(this.s[v.name]), x2 = S.names.get(this.s2[v.name]), x0 = m.get(this.s[v.name]); if (!x0 || !R.isInt(x0)) continue;
      const d = []; let ok = true;
      for (const u of ups) { const e = u.get(x2); if (e === undefined) { d.push({ d: 0n }); continue; } let l; try { l = S.lin(e); } catch { ok = false; break; }
        if (l.m.size === 0 && R.isInt(l.c)) d.push({ c: l.c.n });
        else if (l.m.has(x) && R.eq(l.m.get(x), R.ONE)) { if (l.m.size === 1 && R.isInt(l.c)) d.push({ d: l.c.n }); else if (![...l.m.keys()].some((y) => y !== x && this.keyOf(y))) d.push({ e: true }); else { ok = false; break; } }
        else { ok = false; break; } }
      if (ok && d.some((x) => (x.d !== undefined && x.d !== 0n) || x.e || x.c !== undefined)) vs.push({ name: v.name, x0: x0.n, d });
    }
    if (vs.length < 2) return out;
    // (D1 of the lemma roadmap, Q_approved): a large model (more than 12 such integers, or 300 operations and more) is no longer
    // skipped as a whole: only the pairs of integers that one operation changes together are tried (a relation between two integers no
    // operation changes together is kept by every step only if each is kept alone: B1 gives those), at most 120
    const large = vs.length > 12 || ups.length >= 300, cap = large ? 120 : 60;
    const moves = (v, u) => { const x = v.d[u]; return x.c !== undefined || x.e || (x.d !== undefined && x.d !== 0n); };
    const together = (a, b) => { for (let u = 0; u < ups.length; u++) if (moves(a, u) && moves(b, u)) return true; return false; };
    const K = [1n, 2n, 3n, -1n, -2n, -3n], seen = new Set();
    const tryOne = (sel, ks) => {
      if (ks[0] < 0n) return; let g = 0n; for (const k of ks) g = R.gcd(g, k); if (g !== 1n) return;
      let k0 = 0n; for (let i = 0; i < sel.length; i++) k0 += ks[i] * sel[i].x0;
      let eqOk = true, leOk = true, geOk = true;
      for (let u = 0; u < ups.length; u++) {
        const st = sel.map((v) => v.d[u]), assigned = st.filter((x) => x.c !== undefined).length;
        if (assigned === sel.length) { let a = 0n; for (let i = 0; i < sel.length; i++) a += ks[i] * st[i].c; if (a !== k0) eqOk = false; if (a > k0) leOk = false; if (a < k0) geOk = false; continue; }
        if (assigned) { if (st.every((x, i) => x.c !== undefined || x.d === 0n)) { /* a reset of some, the others kept: the sum moves by an unknown amount */ eqOk = false; continue; } return; }
        if (st.some((x) => x.e)) { eqOk = false; continue; } // an input step: the sign is Houdini's to find
        let sum = 0n; for (let i = 0; i < sel.length; i++) sum += ks[i] * st[i].d; if (sum !== 0n) eqOk = false; if (sum > 0n) leOk = false; if (sum < 0n) geOk = false;
      }
      const lhs = '(+ ' + sel.map((v, i) => '(* ' + this.num(ks[i]) + ' ' + this.s[v.name] + ')').join(' ') + ')';
      for (const [ok, op] of eqOk ? [[true, '=']] : [[leOk, '<='], [geOk, '>=']]) { if (!ok) continue; const t = '(' + op + ' ' + lhs + ' ' + this.num(k0) + ')'; if (!seen.has(t)) { seen.add(t); out.push(t); } }
    };
    for (let a = 0; a < vs.length && out.length < cap; a++) for (let b = a + 1; b < vs.length; b++) {
      if (large && !together(vs[a], vs[b])) continue;
      for (const ka of K) for (const kb of K) tryOne([vs[a], vs[b]], [ka, kb]);
      for (let c = b + 1; c < vs.length && vs.length <= 6; c++) for (const ka of K.slice(0, 2).concat([-1n, -2n])) for (const kb of [1n, 2n, -1n, -2n]) for (const kc of [1n, 2n, -1n, -2n]) tryOne([vs[a], vs[b], vs[c]], [ka, kb, kc]);
    }
    return out.slice(0, cap);
  }
  // a key of the configuration other than an input (an input is set by each operation: x' = x + k with k an input is an input step)
  keyOf(t) {
    this.stateNames ??= require('./proof-index.cjs').stateSymbols(this.E, this.s, this.s2);
    return this.stateNames.has(this.S.terms[t]?.extra);
  }
  octagonal(t) {
    const S = this.S, T = S.terms[t]; if (!['<=', '<', '>=', '>', '='].includes(T.op)) return false;
    let l; try { l = S.addLin(S.lin(T.args[0]), S.scale(S.lin(T.args[1]), R.MINUS_ONE)); } catch { return false; }
    if (l.m.size < 1 || l.m.size > 2) return false; const ks = [...l.m.values()]; return ks.every((k) => R.eq(k, R.ONE) || R.eq(k, R.MINUS_ONE)) || (ks.length === 1);
  }
  onS(t) { const vs = this.S.freeVars(t); const set = new Set(this.v); for (const x of vs) if (!set.has(x)) return false; return vs.size > 0; }

  // ---------- predicates ----------
  addPred(t) {
    const S = this.S; let p = this.canonical(t); if (S.terms[p].op === 'not') p = S.terms[p].args[0];
    if (['true', 'false'].includes(S.terms[p].op) || this.pkey.has(p) || this.preds.length >= this.maxPreds) return false;
    const i = this.preds.length; this.preds.push(p); this.pkey.set(p, i);
    const b = S.declare('|b#' + i + '|', 'Bool'), b2 = S.declare('|c#' + i + '|', 'Bool'); this.b.push(b); this.b2.push(b2);
    S.assert(S.mk('iff', [b, p], 'Bool')); S.assert(S.mk('iff', [b2, S.subst(p, this.sub)], 'Bool'));
    return true;
  }
  seed() {
    const S = this.S, E = this.E, s = this.s, k2t = (k) => S.names.get(s[k]);
    const nums = E.keys.filter((k) => E.sortKey(k) === 'Int' && !/^(leaf|phase)$/.test(k) && !k.startsWith('run~'));
    const reals = E.keys.filter((k) => E.sortKey(k) === 'Real'), bools = E.keys.filter((k) => E.sortKey(k) === 'Bool');
    for (let l = 0; l < E.leaves.length; l++) if (this.addPred(S.parse('(= ' + s.leaf + ' ' + l + ')'))) this.leafLit.set(this.b[this.b.length - 1], l);
    for (const ph of [IDLE, AUTO, ADV, AUTO_ADV]) this.addPred(S.parse('(= ' + s.phase + ' ' + ph + ')'));
    for (const k of bools) this.addPred(S.names.get(s[k]));
    for (const v of [...E.vars, ...E.inputs]) { const en = E.enums[v.type]; if (en) for (let i = 0; i < en.length; i++) this.addPred(S.parse('(= ' + s[v.name] + ' ' + i + ')')); }

    this.modelAtoms = this.atomsOf(S.mk('and', [this.Bad, this.T], 'Bool')).filter((a) => this.octagonal(a) || this.linearAtom(a));
    for (const a of this.modelAtoms) this.addPred(a);
    for (const k of nums) for (const c of this.facts.ints) { this.addPred(S.parse('(<= ' + s[k] + ' ' + this.num(c) + ')')); }
    const realC = [...new Set([...this.facts.ints.map((c) => R.q(c)), ...this.facts.reals.map((x) => R.parse(x))].map((r) => R.str(r)))];
    for (const k of reals) for (const c of realC) { const [n, d = '1'] = c.split('/'), r = d === '1' ? this.num(BigInt(n)) : '(/ ' + this.num(BigInt(n)) + ' ' + d + ')'; this.addPred(S.parse('(<= ' + s[k] + ' ' + r + ')')); this.addPred(S.parse('(>= ' + s[k] + ' ' + r + ')')); }
    const P = [...this.facts.pairs.filter(([a, b]) => s[a] && s[b]), ...E.timers.flatMap((t) => [['dl~' + t, 'time'], ['dl~' + t, 'target']]), ['target', 'time']];
    for (const [a, b] of P) for (const c of this.facts.ints) { this.addPred(S.parse('(<= (- ' + s[a] + ' ' + s[b] + ') ' + this.num(c) + ')')); this.addPred(S.parse('(>= (- ' + s[a] + ' ' + s[b] + ') ' + this.num(c) + ')')); }
    for (const [a, b] of P) for (const c of this.facts.ints) { this.addPred(S.parse('(<= (+ ' + s[a] + ' ' + s[b] + ') ' + this.num(c) + ')')); this.addPred(S.parse('(>= (+ ' + s[a] + ' ' + s[b] + ') ' + this.num(c) + ')')); }
    // a few rounds back: the preimages of the atoms of the model, then of the new one-variable bounds; each new bound also one more and one less
    let frontier = this.modelAtoms;
    for (let r = 0; r < this.rounds && frontier.length; r++) {
      const fresh = [];
      for (const a of this.preimages(frontier)) { if (!this.octagonal(a)) continue; for (const q of this.near(a)) { const before = this.preds.length; if (this.addPred(q) && q === this.near(a)[0]) fresh.push(this.preds[before]); } }
      if (this.preds.length >= this.maxPreds) break;
      frontier = fresh.filter((q) => this.S.freeVars(q).size === 1).slice(0, this.roundCap);
    }
    this.seeded = this.preds.length;
  }
  near(a) { const S = this.S, c = this.canonical(a), p = S.terms[c].op === 'not' ? S.terms[c].args[0] : c, P = S.terms[p];
    if (P.op !== '<=' || S.terms[P.args[1]].op !== 'num') return [a];
    const k = BigInt(String(S.terms[P.args[1]].extra)); const lhs = S.terms[P.args[0]]; const txt = (x) => '(<= ' + this.toText(P.args[0]) + ' ' + this.num(x) + ')';
    return [p, S.parse(txt(k - 1n)), S.parse(txt(k + 1n))]; }
  atomsOf(t) {
    const S = this.S, out = [], seen = new Set(), sv = new Set(this.v);
    const walk = (x) => { if (seen.has(x)) return; seen.add(x); const X = S.terms[x];
      if (['<=', '<', '>=', '>', '='].includes(X.op) && S.sortOf(X.args[0]) !== 'Bool') { const fv = S.freeVars(x); if (fv.size && [...fv].every((y) => sv.has(y))) out.push(x); }
      for (const a of X.args) walk(a); };
    walk(t); return out;
  }
  // the updates of the transitions: maps s2 variable -> its expression over s (an 'and' with an equality for every key)
  updates() {
    if (this._upd) return this._upd;
    const S = this.S, s2 = new Set(this.v2), ups = [], seen = new Set();
    const walk = (x) => { if (seen.has(x) || ups.length >= 300) return; seen.add(x); const X = S.terms[x];
      if (X.op === 'and') { const eqs = new Map(); for (const c of X.args) { const C = S.terms[c]; if (C.op === '=' || C.op === 'iff') { /* a boolean key is an iff */ if (s2.has(C.args[0])) eqs.set(C.args[0], C.args[1]); else if (s2.has(C.args[1])) eqs.set(C.args[1], C.args[0]); } }
        if (eqs.size === this.v2.length) { ups.push(eqs); return; } }
      if (X.op === 'and' || X.op === 'or') for (const a of X.args) walk(a); };
    walk(this.T); this._upd = ups; return ups;
  }
  preimages(P) {
    const S = this.S, out = [], sv = new Set(this.v);
    for (const p of P) { const p2 = S.subst(p, this.sub); for (const u of this.updates()) { const q = S.subst(p2, u); const fv = S.freeVars(q); if (fv.size && [...fv].every((x) => sv.has(x))) out.push(q); } }
    return out;
  }
  toText(t) {
    const S = this.S, T = S.terms[t];
    switch (T.op) {
      case 'var': return String(T.extra).startsWith('#ite') ? this.toText(Number(String(T.extra).slice(4))) : T.extra;
      case 'num': { const [n, d] = String(T.extra).split('/'); const x = this.num(BigInt(n)); return d ? '(/ ' + x + ' ' + d + ')' : x; }
      case 'true': case 'false': return T.op;
      case 'iff': return '(= ' + T.args.map((a) => this.toText(a)).join(' ') + ')';
      case 'neg': return '(- ' + this.toText(T.args[0]) + ')';
      default: return '(' + T.op + ' ' + T.args.map((a) => this.toText(a)).join(' ') + ')';
    }
  }

  // ---------- lemmas from the language (Houdini) ----------
  // the candidates of retry-lemmas.cjs that Houdini kept, with the transitions they come from
  retryKept() { const m = this.retryFrom || new Map(); const all = new Set((this.lemmas || []).filter((c) => typeof c === 'string' && m.has(c))), b = this.retryBase || new Map(); const kept = [...all].filter((c) => !(b.has(c) && all.has(b.get(c)))).map((c) => ({ lemma: c, from: m.get(c) })); /* a lemma within the leaves of a state is left out when the same without the leaves is kept */ const mk = []; for (const c of this.lemmas || []) if (typeof c === 'string' && this.modelFrom && this.modelFrom.has(c)) mk.push({ lemma: c, ...this.modelFrom.get(c) });
    return { ...(kept.length ? { retryLemmas: kept } : {}), ...(mk.length ? { modelLemmas: mk } : {}), ...(this.modelDropped ? { lemmasDropped: this.modelDropped } : {}) }; }
  languageCandidates() {
    const E = this.E, s = this.s, out = [];
    for (const t of E.timers) {
      // (T7): a slot of several timers (E.slotMembers) runs only inside the owner of one of them; its deadline within the longest start
      const members = (E.slotMembers && E.slotMembers.get(t)) || [t], run = s['run~' + t], dl = s['dl~' + t];
      const owners = members.map((u) => (E.ownerOfTimer ? E.ownerOfTimer(u) : null) || (u.includes('.') ? u.slice(0, u.lastIndexOf('.')) : null));
      if (owners.every(Boolean)) { const inside = E.leaves.map((n, i) => [n, i]).filter(([n]) => owners.some((owner) => n === owner || n.startsWith(owner + '.'))).map(([, i]) => '(= ' + s.leaf + ' ' + i + ')'); out.push('(=> ' + run + ' ' + or(inside) + ')'); }
      out.push('(=> (not ' + run + ') (= ' + dl + ' 0))');
      const ds = members.map((u) => this.startBound(u)); if (ds.every((d) => d != null)) { const d = ds.reduce((a, b) => (BigInt(b) > BigInt(a) ? b : a)); out.push('(=> ' + run + ' (<= ' + dl + ' (+ ' + s.time + ' ' + d + ')))'); }
    }
    out.push('(=> (= ' + s.phase + ' ' + IDLE + ') (= ' + s.micro + ' 0))');
    out.push('(=> (or (= ' + s.phase + ' ' + IDLE + ') (= ' + s.phase + ' ' + AUTO + ')) (= ' + s.target + ' ' + s.time + '))');
    out.push('(=> (or (= ' + s.phase + ' ' + ADV + ') (= ' + s.phase + ' ' + AUTO_ADV + ')) (<= ' + s.time + ' ' + s.target + '))');
    // (Q_): a timer that starts itself again and counts its retries: one linear bound of micro for every value of the counter
    if (this.M && this.M.transitions) { this.retryFrom = new Map(); this.retryBase = new Map(); try { for (const c of require('./retry-lemmas.cjs').candidates(this.M, s, E.leaves)) { this.retryFrom.set(c.text, c.from); if (c.base) (this.retryBase || (this.retryBase = new Map())).set(c.text, c.base); out.push(c.text); } } catch (e) { this.retryFrom = new Map(); } }

    this.modelFrom = new Map(); this.modelDropped = null;
    if (this.lemmaEngine && this.M && this.M.states && E.exprAt) { try { const r = require('./model-lemmas.cjs').candidates(this.M, E, s, { lemmas: (SEARCH && SEARCH.lemmas) || [] }); for (const c of r.candidates) { if (this.modelFrom.has(c.text) || out.includes(c.text)) continue; this.modelFrom.set(c.text, { kind: c.kind, from: c.from }); out.push(c.text); } if (Object.keys(r.dropped).length) this.modelDropped = r.dropped; } catch (e) { this.modelFrom = new Map(); } }
    return out;
  }
  startBound(t) {
    const found = [], walk = (n) => { if (!n || typeof n !== 'object') return; if (Array.isArray(n)) { n.forEach(walk); return; } if (n.kind === 'TimerStartStatement' && (n.timer || []).join('.') === t) found.push(n.duration); for (const v of Object.values(n)) walk(v); };
    walk(this.M.transitions); walk(this.M.states);
    const vals = [];
    for (const e of found) { if (e.kind !== 'Literal' || e.literalType !== 'duration') { const c = e.kind === 'NameExpression' && this.M.values.find((v) => v.storage === 'const' && v.name === e.parts[0]); if (!c) return null; const m = /^(\d+)(us|ms|s|min)$/.exec(String(c.initial.value)); vals.push(m ? BigInt(m[1]) * { us: 1n, ms: 1000n, s: 1000000n, min: 60000000n }[m[2]] : BigInt(c.initial.value)); continue; }
      const m = /^(\d+)(us|ms|s|min)$/.exec(String(e.value)); vals.push(m ? BigInt(m[1]) * { us: 1n, ms: 1000n, s: 1000000n, min: 60000000n }[m[2]] : BigInt(e.value)); }
    return vals.length ? vals.reduce((a, b) => (a > b ? a : b)) : null;
  }
  // congruences of the variables of the model: (x - x0) a multiple of g, with x0 the value at the start and g the gcd of the steps of
  // the updates (a constant c: c - x0; x + k: k). Only candidates: they are kept when the checks below say so
  congruences() {
    const S = this.S, out = [];
    if (this.ask([this.aInit]) !== 'sat') return out;
    const m = S.model(), ups = this.updates();
    for (const v of this.E.vars) {
      if (v.type !== 'int' && v.type !== 'duration') continue;
      const x = S.names.get(this.s[v.name]), x2 = S.names.get(this.s2[v.name]), x0 = m.get(this.s[v.name]); if (!x0 || !R.isInt(x0)) continue;
      let g = 0n, ok = true;
      for (const u of ups) { const e = u.get(x2); if (e === undefined) continue; let l; try { l = S.lin(e); } catch { ok = false; break; }
        if (l.m.size === 0 && R.isInt(l.c)) { g = R.gcd(g, l.c.n - x0.n); continue; }
        if (l.m.size === 1 && l.m.has(x) && R.eq(l.m.get(x), R.ONE) && R.isInt(l.c)) { g = R.gcd(g, l.c.n); continue; }
        ok = false; break; }
      if (ok && g > 1n) out.push({ kind: 'cong', name: v.name, x0: x0.n, g });
    }
    return out;
  }
  linearCongruences() {
    const S = this.S, out = []; if (envOf('SML_LIN_CONG') === '0') return out;
    const byTerm = new Map(); for (const v of this.E.vars) if (v.type === 'int' || v.type === 'duration') { const t = S.names.get(this.s[v.name]); if (t !== undefined) byTerm.set(t, v.name); }
    if (byTerm.size < 2) return out;
    const forms = new Map(), seen = new Set();
    const walk = (t) => { if (seen.has(t) || forms.size >= 16) return; seen.add(t); const T = S.terms[t];
      if (['=', '<=', '<', '>=', '>', 'distinct'].includes(T.op) && T.args.length === 2 && T.sort === 'Bool') { let l = null; try { l = S.addLin(S.lin(T.args[0]), S.scale(S.lin(T.args[1]), R.MINUS_ONE)); } catch { l = null; }
        if (l && l.m.size >= 2 && [...l.m.keys()].every((k) => byTerm.has(k)) && [...l.m.values()].every((a) => R.isInt(a))) {
          let g = 0n; for (const a of l.m.values()) g = R.gcd(g, a.n);
          let lin = [...l.m].map(([k, a]) => [byTerm.get(k), a.n / g]).sort((p, q) => (p[0] < q[0] ? -1 : p[0] > q[0] ? 1 : 0)); if (lin[0][1] < 0n) lin = lin.map(([n, a]) => [n, -a]);
          const key = lin.map(([n, a]) => a + '*' + n).join('+'); if (!forms.has(key)) forms.set(key, lin); } }
      for (const a of T.args || []) walk(a); };
    try { walk(S.parse(this.text.bad)); } catch (e) { return out; }
    if (!forms.size || this.ask([this.aInit]) !== 'sat') return out;
    const m = S.model(), ups = this.updates(); let i = 0;
    for (const lin of forms.values()) {
      let L0 = 0n, ok = true; for (const [n, a] of lin) { const v = m.get(this.s[n]); if (!v || !R.isInt(v)) { ok = false; break; } L0 += a * v.n; } if (!ok) continue;
      let g = 0n;
      for (const u of ups) { let E = { m: new Map(), c: R.ZERO }, L = { m: new Map(), c: R.ZERO };
        try { for (const [n, a] of lin) { const x = S.names.get(this.s[n]), e = u.get(S.names.get(this.s2[n])); const ra = R.q(a);
          E = S.addLin(E, S.scale(e === undefined ? S.lin(x) : S.lin(e), ra)); L = S.addLin(L, S.scale(S.lin(x), ra)); } } catch { ok = false; break; }
        if (E.m.size === 0 && R.isInt(E.c)) { g = R.gcd(g, E.c.n - L0); continue; }
        const D = S.addLin(E, S.scale(L, R.MINUS_ONE)); if (D.m.size === 0 && R.isInt(D.c)) { g = R.gcd(g, D.c.n); continue; }
        ok = false; break; }
      if (ok && g > 1n) out.push({ kind: 'cong', name: '@lin' + i++, lin, x0: L0, g });
    }
    return out;
  }
  // a congruence as linear text: x = x0 + g q (q a new integer); its negation: x = x0 + g q + r with 1 <= r <= g - 1
  congTerm(c, side) { const K = side === 'b' ? this.s2 : this.s; if (!c.lin) return K[c.name];
    const ts = c.lin.map(([n, a]) => (a === 1n ? K[n] : '(* ' + this.num(a) + ' ' + K[n] + ')')); return ts.length === 1 ? ts[0] : '(+ ' + ts.join(' ') + ')'; }
  congMod(c) { return '(= (mod (- ' + this.congTerm(c, 'a') + ' ' + this.num(c.x0) + ') ' + c.g + ') 0)'; }
  congText(c, side, tag) { const x = this.congTerm(c, side), q = '|q#' + tag + '#' + c.name + '#' + side + '|';
    return { vars: [q], text: '(= ' + x + ' (+ ' + this.num(c.x0) + ' (* ' + c.g + ' ' + q + ')))' }; }
  congNot(c, side, tag) { const x = this.congTerm(c, side), q = '|nq#' + tag + '#' + c.name + '#' + side + '|', r = '|nr#' + tag + '#' + c.name + '#' + side + '|';
    return { vars: [q, r], text: '(and (= ' + x + ' (+ ' + this.num(c.x0) + ' (* ' + c.g + ' ' + q + ') ' + r + ')) (>= ' + r + ' 1) (<= ' + r + ' ' + (c.g - 1n) + '))' }; }
  // a fresh instance of the SMT with the configuration (both copies), the free variables of the start and of the operations
  fresh(proof = false) {
    const T = new (proof ? Solver : DiscoverySolver)({ deadline: this.deadline + 60000, proof });
    for (const [name, sort] of this.baseDeclarations) T.declare(name, sort);
    if (!proof) T.transitionSyntax = this.transitionSyntax;
    return T;
  }
  // hyps: texts or { vars, text }; goal: a text (valid?) or { vars, text } (the negation of the goal, given as a formula: unsat?)
  // proof: (OP-10): the answer unsat is also checked from the record of the SMT by adapters/smt/check-unsat.cjs, a checker that does
  // not use the code of the SMT; the result of that check is kept in this.indep (true only when every lemma and clause was shown)
  // capMs (): the question gets at most capMs; no answer within it gives null (the caller drops the candidate)
  valid(hyps, goal, neg = null, proof = false, capMs = null) {
    const T = this.fresh(proof), add = (h) => { if (typeof h === 'string') T.assert(T.parse(h)); else { for (const v of h.vars) T.declare(v, 'Int'); T.assert(T.parse(h.text)); } };
    hyps.forEach(add); if (neg) add(neg); else T.assert(T.parse('(not ' + goal + ')'));
    if (capMs != null) T.deadline = Math.min(T.deadline, Date.now() + capMs);
    this.queries++; const t0 = Date.now(), r = T.check(); Stuck.noteAsk(this, t0, hyps.length);
    if (r === 'unknown' && capMs != null && Date.now() <= this.deadline) return null;
    if (r === 'unknown') { if (this.st) this.st.smt = Stuck.smtWhy(T); throw new Budget('the SMT gave no answer (a check)'); }
    if (proof && r === 'unsat') { const c = require('@stateprove/smt/check-unsat').checkProof(T.proofData(), { assumptions: [] }) /* (OP-10): no assumptions: the empty clause */; this.indep.push(c.ok); if (!c.ok) this.indepWhy.push(c.unverified.slice(0, 2)); }
    return r === 'unsat';
  }

  houdini(...a) { this.inHoudini++; try { return this.houdini0(...a); } finally { this.inHoudini--; } }
  houdini0(cands, { assume = [], budgetMs = null, againMs = houdiniAgain() } = {}) {
    const st = this.houdiniStats || (this.houdiniStats = { asked: 0, again: 0, dropped: 0, overBudget: 0 }), until = budgetMs == null ? Infinity : Date.now() + budgetMs;
    const OVER = {}, pace = () => { this.left(); if (Date.now() > until) throw OVER; };
    const ask = (hyps, c, neg, goal) => { const cap = Math.max(1, Math.min(againMs == null ? Infinity : againMs, until - Date.now())); const r = this.valid(hyps, goal, neg, false, Number.isFinite(cap) ? cap : null); if (r === null) { st.dropped++; return false; } return r; };
    const batch = (hyps, items, goal, before) => { const add = (T, h) => { if (typeof h === 'string') T.assert(T.parse(h)); else { for (const v of h.vars) T.declare(v, 'Int'); T.assert(T.parse(h.text)); } };
      const make = () => { const T = this.fresh(); hyps.forEach((h) => add(T, h)); return T; }; let T = make(); const kept = [];
      for (const c of items) { pace(); const g = goal(c); let r; T.push();
        try { if (typeof g === 'string') T.assert(T.parse('(not ' + g + ')')); else add(T, g); this.queries++; st.asked++; const t0 = Date.now(), dl = T.deadline; T.deadline = Math.min(dl, t0 + HOUDINI_ASK, until); r = T.check(); T.deadline = dl; Stuck.noteAsk(this, t0, hyps.length); }
        finally { T.pop(); }
        if (r === 'unknown') { pace(); st.again++; T = make(); if (before(c)) kept.push(c); } else if (r === 'unsat') kept.push(c); }
      return kept; };
    const as = assume.map((c) => (c.kind === 'cong' ? this.congText(c, 'a', 'g') : c));
    try {
      let L = batch([this.text.init], cands, (c) => (c.kind === 'cong' ? this.congNot(c, 'a', 'h0') : c), (c) => (c.kind === 'cong' ? ask([this.text.init], c, this.congNot(c, 'a', 'h0'), null) : ask([this.text.init], c, null, c)));
      for (;;) {
        pace();
        const hyp = [this.text.dom, this.text.T, ...as, ...L.map((c) => (c.kind === 'cong' ? this.congText(c, 'a', 'h') : c))];
        const next = batch(hyp, L, (c) => (c.kind === 'cong' ? this.congNot(c, 'b', 'h1') : this.primeText(c)), (c) => (c.kind === 'cong' ? ask(hyp, c, this.congNot(c, 'b', 'h1'), null) : ask(hyp, c, null, this.primeText(c))));
        if (next.length === L.length) return L; L = next;
      }
    } catch (e) { if (e !== OVER) throw e; st.overBudget++; return []; }
  }
  primeText(t) { let out = t; for (const k of this.E.keys) out = out.split(this.s[k]).join(this.s2[k]); return out; }

  // ---------- the questions ----------
  ask(asm, extra = null) {
    this.left(); this.queries++; const t0 = Date.now();
    const S = this.S; let a = null;
    if (extra != null) { a = S.declare('|q#' + this.queries + '|', 'Bool'); S.assert(S.mk('or', [S.mk('not', [a], 'Bool'), extra], 'Bool')); }
    const r = S.check(a == null ? asm : [...asm, a]); Stuck.noteAsk(this, t0, asm.length);
    if (a != null) S.assert(S.mk('not', [a], 'Bool'));
    if (r === 'unknown') { if (this.st) this.st.smt = Stuck.smtWhy(S); throw new Budget('the SMT gave no answer'); }
    return r;
  }

  askNotAll(asm, cube) {
    this.left(); this.queries++; const t0 = Date.now();
    const S = this.S, neg = cube.map((l) => (S.terms[l].op === 'not' ? S.terms[l].args[0] : S.mk('not', [l], 'Bool')));
    S.push(); S.assertOr(neg); const r = S.check(asm); S.pop(); Stuck.noteAsk(this, t0, asm.length + cube.length);
    if (r === 'unknown') { if (this.st) this.st.smt = Stuck.smtWhy(S); throw new Budget('the SMT gave no answer'); }
    return r;
  }
  cubeAt(m, primed = false) { const bs = primed ? this.b2 : this.b; return bs.map((b) => (m.get(this.S.terms[b].extra) ? b : this.S.mk('not', [b], 'Bool'))); }
  prime(l) { const S = this.S, T = S.terms[l]; if (T.op === 'not') return S.mk('not', [this.b2[this.idx(T.args[0])]], 'Bool'); return this.b2[this.idx(l)]; }
  idx(b) { return Number(String(this.S.terms[b].extra).slice(3, -1)); }
  frame(i) { return this.lv.slice(i); }
  notCube(c) { const S = this.S; return S.mk('or', c.map((l) => (S.terms[l].op === 'not' ? S.terms[l].args[0] : S.mk('not', [l], 'Bool'))), 'Bool'); }
  // (3.5): a clause at level i makes every clause of a level <= i that contains all of its literals useless (the frames are
  // the clauses of their level and above). Those are taken off the lists (not pushed again, not in the invariant); in the SMT they stay,
  // implied by the new one, so no answer of the SMT changes
  subsume(cl, i) {
    if (this.cti.subsume) require('./proof-index.cjs').subsume(this.F, i, cl, this.clauseMasks ??= new WeakMap());
  }
  addClause(cl, i) { const S = this.S; this.subsume(cl, i); this.F[i].push(cl); for (const l of cl) this.act.set(l, (this.act.get(l) || 0) + 1); S.assert(S.mk('or', [S.mk('not', [this.lv[i]], 'Bool'), S.mk('or', cl, 'Bool')], 'Bool')); }
  coreIds() { return new Set(this.S.core()); }
  // the step for a cube: into[L] (or from[L] with start) when the cube has the literal leaf = L, with that literal; else T
  stepFor(cube, start = false) { if (this.cti.chc) for (const l of cube) { const L = this.leafLit.get(l); if (L !== undefined) { this.chcAsked++; return [this.leafStep(L, start), l]; } } return [this.aT, null]; }
  // keep is one literal (IC3ia: leaf = L) or a list of them (IC3lemma: the bounds of leaf in the cube)
  isKeep(l, keep) { return keep !== null && keep !== undefined && (keep === l || (Array.isArray(keep) && keep.includes(l))); }
  isLeafLit(l) { return this.leafLit.has(l); }
  leafStep(L, start) { const m = start ? this.aFrom : this.aInto; if (m.has(L)) return m.get(L);
    const S = this.S, E = this.E, tag = (start ? 'from' : 'to') + L, a = S.declare('|act#T' + tag + '|', 'Bool'), sel = start ? { from: L } : { to: L };
    S.assert(S.parse('(=> |act#T' + tag + '| ' + and([E.domain(this.s), or(this.ops.map((o) => and([o.dom, E.micro(this.s, this.s2, o.op, sel).ok])))]) + ')')); m.set(L, a); return a; }

  run() {
    try { return this._run(); }
    catch (e) { if (e instanceof Budget && e.stallHit) throw e; if (e instanceof Budget) { this.ev('BUDGET'); return { result: 'UNKNOWN', why: e.why, stuck: Stuck.report(this, e.why) }; } this.ev('ERROR'); throw e; }
  }
  _run() {
    const S = this.S;
    // a failure at the start
    this.ev('START');
    S.push(); S.assert(this.Init); S.assert(this.InitErr); const r0 = S.check(); S.pop();
    if (r0 === 'sat') { this.ev('BAD', { found: true }); this.ev('REACHED_INIT'); this.ev('CONCRETE', { actual: true }); return { result: 'FAILS', depth: 0, why: 'the start fails' }; }
    this.seed();
    // the lemmas
    // the candidates given (the parts of an invariant proved for another encoding of the same model) are tried as the others:
    // Houdini keeps those true at every start and kept by every step of this encoding, so nothing is taken on trust
    const given = this.extraCands.filter((c) => { try { S.parse(c); return true; } catch { return false; } });
    // two tiers (tiersOn): the structural candidates (given, of the model) with at most a quarter of the time left (12 s at most),
    // then the numeric ones (congruences, affine) given the first tier's lemmas, with at most 3 s: past its budget a tier keeps none of its
    // own, the first tier's lemmas stay. One tier: as before
    let kept0;
    if (houdiniTiers()) { const t1 = this.houdini([...given, ...this.languageCandidates()], { budgetMs: Math.min(12000, Math.max(0, (this.deadline - Date.now()) / 4)) });
      const t2 = this.houdini([...this.congruences(), ...this.linearCongruences(), ...this.affineCandidates()], { assume: t1, budgetMs: 3000 }); kept0 = [...t1, ...t2]; }
    else kept0 = this.houdini([...given, ...this.congruences(), ...this.linearCongruences(), ...this.languageCandidates(), ...this.affineCandidates()]);
    const pruned = module.exports.impliedPrune(kept0) /* through the exports: a test may put another in its place */, lemmas = pruned.kept; if (pruned.implied) this.modelDropped = { ...(this.modelDropped || {}), implied: pruned.implied }; //
    this.lemmas = lemmas;
    for (const c of lemmas) { if (c.kind === 'cong') { const t = this.congText(c, 'a', 'L'); for (const v of t.vars) S.declare(v, 'Int'); S.assert(S.parse(t.text)); } else S.assert(S.parse(c)); }
    // (Q_4): the lemmas learned from data (ice.cjs), each kept only when its Houdini keeps it given the lemmas above
    const ice = [...(this.cti.iceEq ? ['eq'] : []), ...(this.cti.iceTree ? ['tree'] : []), ...(this.cti.freqhorn ? ['freq'] : [])];
    // not in the proves of the overflow check and the bounds (they are given candidates): the time there is the check's
    if (ice.length && !this.extraCands.length) { const r = require('./ice.cjs').learn(this, ice, lemmas); this.iceStats = r.stats; for (const c of r.kept) { lemmas.push(c); S.assert(S.parse(c)); } }
    // Init and Bad at once
    if (this.ask([this.aInit, this.aBad]) === 'sat') { this.ev('BAD', { found: true }); this.ev('REACHED_INIT'); this.ev('CONCRETE', { actual: true }); return { result: 'FAILS', depth: 1, why: 'a start configuration fails' }; }
    this.F = [[], []]; this.lv = [S.declare('|lv#0|', 'Bool'), S.declare('|lv#1|', 'Bool')];
    let k = 1;
    for (;;) {
      for (;;) {
        this.where = 'bad'; if (this.ask([this.aBad, ...this.frame(k)]) === 'unsat') { this.ev('BAD', { found: false }); break; }
        this.ev('BAD', { found: true }); const badId = Stuck.noteBad(this, S.model());
        const c = this.cubeAt(S.model()); this.where = 'search';
        const cex = this.block(c, k, badId);
        for (const t of this.pend.splice(0)) if (this.addPred(t)) this.stepItpAdded++;
        if (cex) { const real = this.concrete(cex); this.ev('CONCRETE', { actual: real }); if (real) return { result: 'FAILS', depth: cex.length, witness: this.witness };
          const added = this.refine(cex); this.ev('REFINED', { added }); if (!added) return { result: 'UNKNOWN', why: 'refinement found no new predicate', stuck: Stuck.report(this, 'refinement found no new predicate') }; }
      }
      k++; this.F.push([]); this.lv.push(S.declare('|lv#' + k + '|', 'Bool'));
      this.where = 'propagate';
      for (let i = 1; i < k; i++) {
        for (const cl of this.F[i].slice()) {
          const r = this.ask([this.aT, ...this.frame(i)], S.mk('not', [S.mk('or', cl.map((l) => this.prime(l)), 'Bool')], 'Bool'));
          if (r === 'unsat') { const x = this.F[i].indexOf(cl); if (x >= 0) this.F[i].splice(x, 1); this.addClause(cl, i + 1); }
        }
        if (!this.F[i].length) {
          this.ev('PROPAGATED', { fixed: true });
          const inv = this.F.slice(i + 1).flat();
          return this.certificate(inv) ? { result: 'PROVED', k, clauses: inv.length, invariant: this.invariantText(inv), invariantParts: this.invariantParts(inv), ...this.retryKept() } : { result: 'CERT_FAILED', k };
        }
      }
      this.ev('PROPAGATED', { fixed: false }); this.where = 'search';
    }
  }
  block(c, k, badId = null) {
    const S = this.S, heap = [[k, 0, c, null, badId]]; let n = 0;
    // (solver analysis report 3.9): a binary heap by (level, number) (before: a scan and a splice for each pop); the numbers are
    // unique, so the order of the obligations is the same as before
    const less = (a, b) => a[0] < b[0] || (a[0] === b[0] && a[1] < b[1]);
    const put = (x) => { heap.push(x); let i = heap.length - 1; while (i > 0) { const p = (i - 1) >> 1; if (!less(heap[i], heap[p])) break; [heap[i], heap[p]] = [heap[p], heap[i]]; i = p; } };
    const pop = () => { const top = heap[0], last = heap.pop(); if (heap.length) { heap[0] = last; let i = 0; for (;;) { const l = 2 * i + 1, r = l + 1; let m = i;
      if (l < heap.length && less(heap[l], heap[m])) m = l; if (r < heap.length && less(heap[r], heap[m])) m = r; if (m === i) break; [heap[i], heap[m]] = [heap[m], heap[i]]; i = m; } } return top; };
    while (heap.length) {
      const [i, , cube, parent, oid] = pop();
      const path = () => { const p = []; let nd = [cube, parent]; while (nd) { p.push(nd[0]); nd = nd[1]; } return p; };
      if (i === 0 || this.ask([this.aInit, ...cube]) === 'sat') { this.ev('REACHED_INIT'); return path(); }
      if (this.ask([...this.frame(i), ...cube]) === 'unsat') { this.ev('LEARNED', { more: heap.length > 0 }); continue; }
      const pre = this.predecessor(cube, i);
      if (!pre) {
        const g = this.generalize(cube, i); let lvl = i;
        while (lvl < k && this.inductive(g, lvl + 1)) lvl++;
        this.addClause(g.map((l) => (S.terms[l].op === 'not' ? S.terms[l].args[0] : S.mk('not', [l], 'Bool'))), lvl);
        if (this.cti.itp !== 'off' && i > 1 && (this.cti.itp === 'all' || g.length === cube.length)) this.stepPreds(g, i);
        Stuck.noteBlocked(this, oid); if (lvl < k) put([lvl + 1, ++n, cube, parent, oid]);
        this.ev('LEARNED', { more: heap.length > 0 });
      } else { put([i - 1, ++n, pre, [cube, parent], this.st ? this.st.lastPre : null]); put([i, ++n, cube, parent, oid]); this.ev('PREDECESSOR'); }
    }
    return null;
  }

  stepPreds(g, i) {
    let T; try {
      this.stepItps++; T = this.fresh(true); const S = this.S, txt = (l) => this.litText(l);
      T.assert(T.parse(this.text.dom)); T.assert(T.parse(this.text.T));
      for (let j = i - 1; j < this.F.length; j++) for (const cl of this.F[j]) T.assert(T.parse(or(cl.map(txt))));
      for (const c of this.lemmas) if (c.kind !== 'cong') T.assert(T.parse(c));
      T.assert(T.parse('(not ' + and(g.map(txt)) + ')'));
      T.assert(T.parse(this.primeText(and(g.map(txt)))));
      if (T.check() !== 'unsat') return;
      const vo = new Map(); for (const k of this.E.keys) { const a = T.names.get(this.s[k]), b = T.names.get(this.s2[k]); if (a !== undefined) vo.set(String(a), { state: 0, key: k }); if (b !== undefined) vo.set(String(b), { state: 1, key: k }); }
      for (const [n] of this.E.start(this.s).free) { const t = T.names.get(n); if (t !== undefined) vo.set(String(t), { part: 0 }); }
      for (const n of this.inputs) { const t = T.names.get(n); if (t !== undefined) vo.set(String(t), { part: 0 }); }
      const r = require('./interpolate.cjs').cutPredicates(T.proofData(), 2, (x) => vo.get(x) || null, { maxPerCut: 6 });
      for (const p of r.preds) { try { this.pend.push(S.parse(this.interpolantText(p))); } catch { /* a key the parser does not take */ } }
    } catch (e) { if (e instanceof Budget) throw e; /* no record or no interpolant: nothing added */ }
  }
  predecessor(cube, i) {
    const S = this.S, cp = cube.map((l) => this.prime(l)), [aT] = this.stepFor(cube);
    const r = i - 1 === 0 ? this.ask([this.aInit, aT, ...cp]) : this.askNotAll([aT, ...this.frame(i - 1), ...cp], cube);
    if (r !== 'sat') return null;
    const m = S.model(); Stuck.notePre(this, m); const pc = this.cubeAt(m);
    return this.lift(pc, m, cube);
  }
  // the literals of pc that, with the same inputs (the values of every variable that is not of the configuration), force the step into cube
  lift(pc, m, cube) {
    const S = this.S;
    const pins = this.inputs.filter((n) => m.has(n)).map((n) => { const v = m.get(n); return S.parse(typeof v === 'boolean' ? (v ? n : '(not ' + n + ')') : '(= ' + n + ' ' + (R.isInt(v) ? this.num(v.n) : '(/ ' + this.num(v.n) + ' ' + v.d + ')') + ')'); });
    const notCube = S.mk('not', [S.mk('and', cube.map((l) => this.prime(l)), 'Bool')], 'Bool'), [aT, keep] = this.stepFor(pc, true);
    // (3-1): first for every input (the states of pc whose every step goes into cube); only when not, with the inputs fixed
    if (this.cti.lift && pins.length && this.ask([aT, ...pc], notCube) === 'unsat') { const core = this.coreIds(), lifted = pc.filter((l) => core.has(l) || this.isKeep(l, keep)); return lifted.length ? lifted : pc; }
    const r = this.ask([aT, ...pc, ...pins], notCube);
    if (r !== 'unsat') return pc;
    const core = this.coreIds(), lifted = pc.filter((l) => core.has(l) || this.isKeep(l, keep));
    return lifted.length ? lifted : pc;
  }
  inductive(cube, i) {
    if (this.ask([this.aInit, ...cube]) === 'sat') return false;
    const cp = cube.map((l) => this.prime(l)), [aT] = this.stepFor(cube);
    if (i - 1 === 0) return this.ask([this.aInit, aT, ...cp]) === 'unsat';
    return this.askNotAll([aT, ...this.frame(i - 1), ...cp], cube) === 'unsat';
  }
  generalize(cube, i) {
    const cp = cube.map((l) => this.prime(l)), [aT, keep] = this.stepFor(cube);
    const r = i - 1 === 0 ? this.ask([this.aInit, aT, ...cp]) : this.askNotAll([aT, ...this.frame(i - 1), ...cp], cube);
    let g = cube;
    if (r === 'unsat') { const core = this.coreIds(); const h = cube.filter((l, j) => core.has(cp[j]) || this.isKeep(l, keep)); if (h.length && this.ask([this.aInit, ...h]) === 'unsat') g = h; }
    // (3.2): the literals whose negations are in few clauses already are tried first (they are the least likely to be needed; the
    // order of Bradley's IC3 implementation). The literals of the clauses are the negations of the cube's
    const neg = (l) => (this.S.terms[l].op === 'not' ? this.S.terms[l].args[0] : this.S.mk('not', [l], 'Bool'));
    if (this.smIc3) {
      for (const l of g) this.smSeen.set(l, (this.smSeen.get(l) || 0) + 1);
      if (g.length >= 4) {
        const score = (l) => { const seen = this.smSeen.get(l) || 0; return seen < 3 ? 0 : -Math.log(((this.smKept.get(l) || 0) + 0.1) / (seen + 0.5)); };
        const masked = g.filter((l) => !this.isKeep(l, keep) && !this.isLeafLit(l) && score(l) > 2.5);
        if (masked.length >= 2 && masked.length < g.length) {
          this.smTries++; const m = new Set(masked), dd = this.cti.down; this.cti.down = false; let t;
          try { t = this.down(g.filter((x) => !m.has(x)), i); } finally { this.cti.down = dd; }
          if (t) { this.smHits++; g = t; }
        }
      }
    }
    const order = this.cti.order ? g.slice().sort((a, b) => (this.act.get(neg(a)) || 0) - (this.act.get(neg(b)) || 0)) : g.slice();
    for (const l of order) {
      if (g.length <= 1) break; if (!g.includes(l) || (this.cti.chc && this.cti.keepLeaf && this.isLeafLit(l))) continue; // (keepLeaf): the leaf literal stays
      const t = this.down(g.filter((x) => x !== l), i);
      if (t) g = t;
    }
    if (this.smIc3) for (const l of g) this.smKept.set(l, (this.smKept.get(l) || 0) + 1);
    return g;
  }
  // t inductive relative to frame i - 1, or (, 3.2: down of Bradley, 2011, SAT-based model checking without unrolling) a cube of
  // fewer literals that is: while not, the predecessor s the SMT gives (in frame i - 1, outside t, a step into t) is taken into t (t keeps
  // only its literals true in s), so that step is no longer a counterexample. At most 3 rounds; null when none is found or t meets the start
  down(t, i) {
    for (let round = 0; ; round++) {
      if (!t.length || this.ask([this.aInit, ...t]) === 'sat') return null;
      const cp = t.map((l) => this.prime(l)), [aT, keep] = this.stepFor(t);
      const r = i - 1 === 0 ? this.ask([this.aInit, aT, ...cp]) : this.askNotAll([aT, ...this.frame(i - 1), ...cp], t);
      if (r === 'unsat') { const core = this.coreIds(); const u = t.filter((l, j) => core.has(cp[j]) || this.isKeep(l, keep)); return u.length && u.length < t.length && this.ask([this.aInit, ...u]) === 'unsat' ? u : t; }
      if (!this.cti.down || round >= 3 || i - 1 === 0) return null;
      const s = new Set(this.cubeAt(this.S.model())), u = t.filter((l) => s.has(l));
      if (u.length === t.length || !u.length) return null;
      t = u;
    }
  }
  // an abstract path (cubes from the start to a bad cube): is it a real run? (unrolled, with fresh copies of the configuration)
  concrete(path) {
    // (Craig interpolation, phase 3): the record of the SMT is kept (proof) so that an unsat path gives the predicates of its
    // sequence interpolant (adapters/interpolate.cjs); vo names the part of each variable (the configuration X_j, or the free variables of
    // the start, of step j, of the failing step)
    const E = this.E, n = path.length, T = new Solver({ deadline: this.deadline, proof: this.interpolation }), X = [], vo = new Map();
    const opsOf = [...Array(n)].map(() => []), stepTerms = []; let badTerms = null; // the steps, to read the path of a model back
    const tag = (nm, f) => { const t = T.names.get(nm); if (t !== undefined) vo.set(String(t), f); };
    for (let j = 0; j < n; j++) { X.push(E.conf('u' + j)); for (const k of E.keys) { T.declare(X[j][k], E.sortKey(k)); tag(X[j][k], { state: j, key: k }); } }
    const st = E.start(X[0]); for (const [nm, so] of st.free) { T.declare(nm, so); tag(nm, { part: 0 }); } T.assert(T.parse(st.ok));
    const ren = (txt, j) => { let o = txt; for (const k of E.keys) o = o.split(this.s[k]).join(X[j][k]); return o; };
    for (let j = 0; j < n; j++) {
      T.assert(T.parse(E.domain(X[j])));
      for (const l of path[j]) T.assert(T.parse(ren(this.litText(l), j)));
      if (j + 1 < n) { const steps = []; for (const o of E.ops('v' + j)) { for (const [nm, so] of o.free) { T.declare(nm, so); tag(nm, { part: j }); } steps.push(and([o.dom, E.micro(X[j], X[j + 1], o.op).ok])); opsOf[j].push(o.op); } const ts = steps.map((x) => T.parse(x)); stepTerms[j] = ts; T.assert(orOf(T, steps, ts)); }
    }
    // with bad configurations given (a property, or an integer outside the safe integers), the last one of the path must be one
    // of them; before, the failing steps were asked here in every case, so a real path to a given bad configuration was never real
    if (this.badGiven) T.assert(T.parse(this.badGiven(X[n - 1])));
    else { const bads = [], wops = []; for (const o of E.ops('w')) { for (const [nm, so] of o.free) T.declare(nm, so); bads.push(and([o.dom, E.micro(X[n - 1], E.conf('zz'), o.op).bad])); wops.push(o.op); }
      for (const k of E.keys) T.declare(E.conf('zz')[k], E.sortKey(k));
      badTerms = { ops: wops, terms: bads.map((x) => T.parse(x)) }; T.assert(orOf(T, bads, badTerms.terms)); }
    this.queries++;
    const r = T.check(); if (r === 'unknown') throw new Budget('the SMT gave no answer (a path)');
    this.itp = null; this.witness = null;

    if (r === 'sat') { try { const m = T.model(), steps = [];
      const pick = (ops, terms) => { const k = terms.findIndex((t) => T.evalTerm(t, m) === true); return k < 0 ? null : ops[k]; };
      for (let j = 0; j + 1 < n; j++) { const o = pick(opsOf[j], stepTerms[j]); if (!o) throw new Error('no step ' + j); steps.push(o); }
      if (badTerms) { const o = pick(badTerms.ops, badTerms.terms); if (!o) throw new Error('no failing step'); steps.push(o); }
      this.witness = { model: m, path: steps.map((op, i) => ({ op, i })).filter((x) => x.op.kind !== 'auto' && x.op.kind !== 'tick'), depth: n - 1 }; } catch (e) { this.witness = null; } }
    if (r === 'unsat' && this.interpolation) { try { this.itp = require('./interpolate.cjs').cutPredicates(T.proofData(), n, (x) => vo.get(x) || null); } catch (e) { this.itp = { preds: [], why: String(e.message) }; } }
    return r === 'sat';
  }
  litText(l) { const S = this.S, T = S.terms[l]; return T.op === 'not' ? '(not ' + this.toText(this.preds[this.idx(T.args[0])]) + ')' : this.toText(this.preds[this.idx(l)]); }
  // the predicates of the sequence interpolant of the last spurious path (): sum a x <= c over the configuration
  interpolantText(p) {
    const ints = p.lin.every(([k]) => ['Int'].includes(this.E.sortKey(k)));
    let c = p.c, strict = p.strict; if (ints) { c = R.floor(c); if (strict && R.eq(c, p.c)) c = R.sub(c, R.ONE); strict = false; }
    const lhs = p.lin.map(([k, a]) => (a === 1n ? this.s[k] : '(* ' + this.num(a) + ' ' + this.s[k] + ')')), cs = R.isInt(c) ? this.num(c.n) : '(/ ' + this.num(c.n) + ' ' + c.d + ')';
    return '(' + (strict ? '<' : '<=') + ' ' + (lhs.length === 1 ? lhs[0] : '(+ ' + lhs.join(' ') + ')') + ' ' + cs + ')';
  }
  refine(path) {
    this.refines++; const before = this.preds.length, S = this.S;
    if (this.itp && this.itp.preds.length) { // the interpolant first; the preimages when it gives nothing new
      for (const p of this.itp.preds) { try { this.addPred(S.parse(this.interpolantText(p))); this.itpAdded++; } catch { /* a key the parser does not take */ } }
      this.itp = null; if (this.preds.length > before) { this.itpUsed++; return true; } }
    const used = new Set(path.flat().map((l) => this.idx(S.terms[l].op === 'not' ? S.terms[l].args[0] : l)));
    const pre = this.preimages([...used].map((i) => this.preds[i]));
    for (const a of pre) if (this.octagonal(a)) this.addPred(a);
    if (this.preds.length === before) for (const a of pre) this.addPred(a);
    return this.preds.length > before;
  }

  // ---------- the certificate: checked anew by other instances of the SMT, from text ----------
  // I = the clauses and the lemmas of text; C = the congruences (x = x0 + g q). Init => I and Init => C; I and C and a step => I' and C';
  // I and C => no failing step
  clausesText(inv) { return and([...inv.map((cl) => or(cl.map((l) => this.litText(l)))), ...this.lemmas.filter((c) => c.kind !== 'cong')]); }
  // the same invariant as a list of formulas (each clause, each lemma), for Houdini of another encoding
  invariantParts(inv) { return [...inv.map((cl) => or(cl.map((l) => this.litText(l)))), ...this.lemmas.map((c) => (c.kind === 'cong' ? this.congMod(c) : c))]; }
  invariantText(inv) { return and([this.clausesText(inv), ...this.lemmas.filter((c) => c.kind === 'cong').map((c) => this.congMod(c))]); }
  certificate(inv) {
    const I = this.clausesText(inv), C = this.lemmas.filter((c) => c.kind === 'cong'), Cs = C.map((c) => this.congText(c, 'a', 'c'));
    // each of the three checks with the record of the SMT, checked again by check-unsat.cjs (independent: true when all its answers were)
    const part = (f) => { this.indep = []; this.indepWhy = []; const ok = f(); return { ok, independent: ok && this.indep.length > 0 && this.indep.every(Boolean), why: this.indepWhy[0] }; };
    const init = part(() => this.valid([this.text.init], I, null, true) && C.every((c) => this.valid([this.text.init], null, this.congNot(c, 'a', 'c0'), true)));
    const hyp = [this.text.dom, I, ...Cs, this.text.T];
    const step = part(() => this.valid(hyp, this.primeText(I), null, true) && C.every((c) => this.valid(hyp, null, this.congNot(c, 'b', 'c1'), true)));
    const safe = part(() => this.valid([this.text.dom, I, ...Cs], '(not ' + this.text.bad + ')', null, true));
    this.cert = { init: init.ok, step: step.ok, safe: safe.ok, independent: { init: init.independent, step: step.independent, safe: safe.independent } };
    const why = [init, step, safe].map((x) => x.why).find(Boolean); if (why) this.cert.notIndependent = why;
    return init.ok && step.ok && safe.ok;
  }
}

// theme 9 of math/ (a constant increment): for each integer variable whose every update is x + k (k >= 0) or a constant, the largest
// increment and the largest value it can start from (its initial value, the constants it is set to). One operation fires at most
// limits.microsteps transitions, so x grows by at most microsteps * kMax per operation: going past SAFE needs at least
// ceil((SAFE - start) / (microsteps * kMax)) operations. Else null (no bound of the growth is shown)
// (Q_3.2, the prototype report 4-1): the lemmas Houdini kept that another one of them gives by its text alone are left
// out (no SMT): of two bounds of one term under the same premise the stronger stays (x <= 3 before x <= 4); (=> P t) goes when t is kept
// alone or under fewer premises ((=> (and Q P) t) when (=> P t) is kept). What is left out follows from what is kept: the same invariant
function sexp(t) { let i = 0; const rd = () => { while (t[i] === ' ') i++; if (t[i] === '(') { i++; const a = []; for (;;) { while (t[i] === ' ') i++; if (t[i] === ')') { i++; return a; } if (i >= t.length) throw new Error('sexp'); a.push(rd()); } }
  let j = i; while (i < t.length && t[i] !== ' ' && t[i] !== '(' && t[i] !== ')') i++; if (t[j] === '|') { i = t.indexOf('|', j + 1) + 1; } return t.slice(j, i); };
  const r = rd(); return r; }
const stext = (x) => (Array.isArray(x) ? '(' + x.map(stext).join(' ') + ')' : x);
function numOfS(x) { if (typeof x === 'string' && /^-?\d+$/.test(x)) return BigInt(x); if (Array.isArray(x) && x.length === 2 && x[0] === '-' && typeof x[1] === 'string' && /^\d+$/.test(x[1])) return -BigInt(x[1]); return null; }
function impliedPrune(lemmas) {
  const info = lemmas.map((c) => { if (typeof c !== 'string') return null; let e; try { e = sexp(c); } catch { return null; }
    let prem = [], body = e; if (Array.isArray(e) && e[0] === '=>' && e.length === 3) { prem = Array.isArray(e[1]) && e[1][0] === 'and' ? e[1].slice(1).map(stext) : [stext(e[1])]; body = e[2]; }
    let bound = null; if (Array.isArray(body) && body.length === 3 && ['<=', '<', '>=', '>'].includes(body[0])) { const k = numOfS(body[2]); if (k !== null) bound = { term: stext(body[1]), up: body[0][0] === '<', k, strict: body[0].length === 1 }; } // the sort is not in the text: x < 4 is not x <= 3 for a real
    return { prem: new Set(prem), body: stext(body), bound }; });
  const sub = (a, b) => [...a].every((x) => b.has(x));
  const drop = new Set();
  for (let i = 0; i < info.length; i++) { const a = info[i]; if (!a) continue;
    for (let j = 0; j < info.length && !drop.has(i); j++) { if (i === j || drop.has(j)) continue; const b = info[j]; if (!b || !sub(b.prem, a.prem)) continue;
      // b's premises are a part of a's: b gives a when its body gives a's body
      if (b.body === a.body) { if (b.prem.size < a.prem.size || j < i) drop.add(i); continue; }
      if (a.bound && b.bound && a.bound.term === b.bound.term && a.bound.up === b.bound.up) { const A = a.bound, B = b.bound, tighter = A.up ? B.k < A.k : B.k > A.k;
        if (tighter || (B.k === A.k && B.strict && !A.strict) || (B.k === A.k && B.strict === A.strict && (b.prem.size < a.prem.size || j < i))) drop.add(i); } } }
  return { kept: lemmas.filter((_, i) => !drop.has(i)), implied: drop.size };
}

function growth(E, M, names = null, deadline = Date.now() + 30000) {
  // a group G of integer variables with a start and a step K such that every start has each member <= start and no transition makes a
  // member greater than both start and (some member) + K: then the largest member grows by at most K per transition. Found by trying
  // candidates (the start: the largest constant or initial value of the model; K: the non-negative constants of the model, the
  // smallest first) and shown by the SMT for each candidate (validity checks); nothing is read from the formulas by syntax
  let p; try { p = new IC3ia(E, M, { deadline }); } catch (e) { if (e instanceof Budget) return {}; throw e; } const out = {}; // (P4): past the deadline, nothing shown
  const ints = E.vars.filter((v) => v.type === 'int' || v.type === 'duration').map((v) => v.name).filter((n) => !names || names.includes(n));
  const consts = p.facts.ints.filter((c) => c >= 0n), start = consts.reduce((a, b) => (a > b ? a : b), 0n);
  const shows = (G, K) => { try {
      return G.every((n) => p.valid([p.text.init], '(<= ' + p.s[n] + ' ' + p.num(start) + ')'))
        && G.every((n) => p.valid([p.text.T], or(['(<= ' + p.s2[n] + ' ' + p.num(start) + ')', ...G.map((y) => '(<= ' + p.s2[n] + ' (+ ' + p.s[y] + ' ' + K + '))')]))); } catch { return false; } };
  // (the overflow report, 3.3): each integer alone first, then the group of those not shown alone. Before, the group of all came
  // first: an integer that never grows (a constant written) was given the K of the group (EvCharger: chargePowerKw with faultCount, K 1)
  // the group step is shown on the group of all (as before: an integer may grow only with another, History: count with at) and given
  // to those not shown alone; the K of the group bounds the members shown alone too, so the largest of the group grows by K at most
  for (const G of [...ints.map((n) => [n]), ints]) {
    const rest = G.filter((n) => !out[n]); if (!rest.length) continue;
    for (const K of consts.slice(0, 40)) { if (Date.now() > deadline) break; if (shows(G, K)) { for (const n of rest) out[n] = { kMax: K, start, group: G }; break; } }
  }
  for (const n of ints) if (!out[n]) out[n] = null;
  return out;
}
// IC3 with lemmas of the theory (adapters/ic3lemma.cjs) is the default; opts.engine 'pred' is the engine with predicates (IC3ia)
let IC3lemmaC = null; const lemmaClass = () => IC3lemmaC || (IC3lemmaC = require('./ic3lemma.cjs').lemmaEngine(IC3ia));
// (prove --search, adapters/prove-search.cjs): the ways of the search asked for one prove, given to every IC3ia of that prove (the
// main proof, the overflow, the properties); the options a caller gives itself come first
let SEARCH = null;
function withSearch(set, fn) { const before = SEARCH; SEARCH = set && (set.engine || Object.keys(set.cti || {}).length || (set.lemmas || []).length) ? set : null; try { return fn(); } finally { SEARCH = before; } }
function ic3prove(E, M, opts = {}) { if (SEARCH) opts = { ...opts, engine: opts.engine || SEARCH.engine, cti: { ...(SEARCH.cti || {}), ...(opts.cti || {}) } }; const t0 = Date.now(); let p; try { p = (opts.engine || 'lemma') === 'lemma' ? new (lemmaClass())(E, M, opts) : new IC3ia(E, M, { sm: false, ...opts }); } catch (e) { if (e instanceof Budget) return { result: 'UNKNOWN', why: e.why, queries: 0, preds: 0, ms: Date.now() - t0 }; throw e; } let r; try { r = p.run(); } catch (e) { if (e && e.stallHit) return { result: 'UNKNOWN', why: e.why, stallHit: e.stallHit, queries: p.queries, preds: p.preds.length, ms: Date.now() - t0 }; throw e; } return { ...r, queries: p.queries, preds: p.preds.length, seeded: p.seeded, lemmas: p.lemmas, refines: p.refines, stepItp: { asked: p.stepItps, added: p.stepItpAdded }, chc: p.cti.chc ? { asked: p.chcAsked } : undefined, lemmaEngine: p.lemmaEngine ? { cubes: p.cubesMade, projected: p.projected } : undefined, guidance: p.ggStats, ice: p.iceStats, /* */ interpolation: { used: p.itpUsed, added: p.itpAdded }, cert: p.cert, trace: p.trace, ms: Date.now() - t0 }; }

// (the overflow report, 3.2 and 4.1): before IC3ia, two short questions for each integer n (outside: n > SAFE or n < -SAFE):
//   - out: a start, or a start and one step, with n outside (a model of the formulas: n can leave the safe integers);
//   - in: no start with n outside, and inside is kept by every step (1-inductive), or the invariant proved for the model (checked by the
//     certificate: init, step, safe) has n inside. Each "in" is a validity shown by the SMT with its record checked by check-unsat.
// An integer with neither answer (or the SMT out of time) is left to the questions after (IC3ia for it, the lasso) as before
function quickBounds(E, M, names, SAFE, { invariant = null, deadline = Date.now() + 2000 } = {}) {

  const out = {}, rest = [];
  if (invariant) { const s = E.conf('a'), dom = E.domain(s);
    for (const n of names) {
      if (Date.now() > deadline) { rest.push(n); continue; }
      let ok = false;
      try { const T = new Solver({ deadline, proof: true }); for (const k of E.keys) T.declare(s[k], E.sortKey(k));
        T.assert(T.parse(dom)); T.assert(T.parse(invariant)); T.assert(T.parse('(or (> ' + s[n] + ' ' + SAFE + ') (< ' + s[n] + ' (- ' + SAFE + ')))'));
        ok = T.check() === 'unsat' && require('@stateprove/smt/check-unsat').checkProof(T.proofData(), { assumptions: [] }).ok; } catch (e) { ok = false; }
      if (ok) out[n] = 'in'; else rest.push(n); }
    names = rest; if (!names.length) return out; }
  let p; try { p = new IC3ia(E, M, { deadline }); } catch (e) { if (e instanceof Budget) return out; throw e; } const safe = p.num(BigInt(SAFE)); // (P4)
  const outside = (s, n) => '(or (> ' + s[n] + ' ' + safe + ') (< ' + s[n] + ' (- ' + safe + ')))';
  for (const n of names) {
    if (Date.now() > deadline) break;
    try {
      if (!p.valid([p.text.init], '(not ' + outside(p.s, n) + ')') || !p.valid([p.text.init, p.text.T], '(not ' + outside(p.s2, n) + ')')) { out[n] = 'out'; continue; }
      p.indep = []; p.indepWhy = [];
      const ok = p.valid([p.text.init], '(not ' + outside(p.s, n) + ')', null, true)
        && (p.valid([p.text.dom, '(not ' + outside(p.s, n) + ')', p.text.T], '(not ' + outside(p.s2, n) + ')', null, true)
          || (!!invariant && p.valid([p.text.dom, invariant], '(not ' + outside(p.s, n) + ')', null, true)));
      if (ok && p.indep.length && p.indep.every(Boolean)) out[n] = 'in';
    } catch (e) { /* the SMT gave no answer: left to the questions after */ }
  }
  return out;
}


function constantsOf(M, SAFE) {
  const safe = BigInt(SAFE), out = new Set([0n]);
  const add = (k) => { for (const d of [-1n, 0n, 1n]) { const x = k + d; if (x >= -safe && x <= safe) out.add(x); } };
  const walk = (n) => { if (!n || typeof n !== 'object') return; if (Array.isArray(n)) { n.forEach(walk); return; }
    if (n.kind === 'Literal' && n.literalType === 'int' && /^-?\d+$/.test(String(n.value))) { add(BigInt(n.value)); add(-BigInt(n.value)); }
    for (const v of Object.values(n)) walk(v); };
  for (const v of M.values) if (v.type === 'int' && v.initial && /^-?\d+$/.test(String(v.initial.value))) { add(BigInt(v.initial.value)); add(-BigInt(v.initial.value)); }
  walk(M.transitions); walk(M.states);
  return [...out].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
}
function invRanges(E, M, names, SAFE, invariant, { deadline = Date.now() + 2000 } = {}) {
  if (!invariant || !names.length) return {};
  const out = new Map();
  const cs = constantsOf(M, SAFE), s = E.conf('a'), dom = E.domain(s), num = (k) => (k < 0n ? '(- ' + (-k) + ')' : String(k));
  const solver = (proof) => { const T = new Solver({ deadline, proof }); for (const k of E.keys) T.declare(s[k], E.sortKey(k)); T.assert(T.parse(dom)); T.assert(T.parse(invariant)); return T; };
  let T; try { T = solver(false); } catch (e) { return {}; }
  const ask = (q) => { T.push(); try { T.assert(T.parse(q)); return T.check(); } finally { T.pop(); } };
  const checked = (q) => { try { const U = solver(true); U.assert(U.parse(q)); return U.check() === 'unsat' && require('@stateprove/smt/check-unsat').checkProof(U.proofData(), { assumptions: [] }).ok; } catch (e) { return false; } };
  // the least index i with outside(cs[i]) unsat (up) or the greatest (down); -1 when none
  const least = (q) => { let lo = 0, hi = cs.length - 1, best = -1; while (lo <= hi) { if (Date.now() > deadline) return -1; const m = (lo + hi) >> 1; if (ask(q(cs[m])) === 'unsat') { best = m; hi = m - 1; } else lo = m + 1; } return best; };
  const most = (q) => { let lo = 0, hi = cs.length - 1, best = -1; while (lo <= hi) { if (Date.now() > deadline) return -1; const m = (lo + hi) >> 1; if (ask(q(cs[m])) === 'unsat') { best = m; lo = m + 1; } else hi = m - 1; } return best; };
  // Discovery may propose several bounds. A checked refutation of the
  // disjunction of their violations certifies each one under the same
  // domain and invariant. Never publish a proposal on discovery alone.
  const pending = [];
  const flush = () => {
    if (!pending.length) return;
    const joint = pending.length > 1 && checked(or(pending.map(b => b.violation)));
    for (const b of pending) {
      if (!joint && (Date.now() > deadline || !checked(b.violation))) continue;
      if (!out.has(b.name)) out.set(b.name, [null, null]);
      out.get(b.name)[b.side] = b.value;
    }
    pending.length = 0;
  };
  for (const n of names) {
    if (Date.now() > deadline) break;
    try {
      const up = (c) => '(> ' + s[n] + ' ' + num(c) + ')', dn = (c) => '(< ' + s[n] + ' ' + num(c) + ')';
      const iu = least(up), il = most(dn);
      if (iu >= 0) pending.push({name:n, side:1, value:cs[iu], violation:up(cs[iu])});
      if (il >= 0) pending.push({name:n, side:0, value:cs[il], violation:dn(cs[il])});
    } catch (e) { /* no answer: no range */ }
    if (pending.length >= 7) flush();
  }
  if (Date.now() <= deadline) flush();
  return Object.fromEntries(out);
}

function oneStepSafe(E, M, invariant, { deadline = Date.now() + 5000 } = {}) {
  const st0 = { ops: 0, ms: 0 }, t0 = Date.now(); if (!invariant) return { ok: false, why: 'no invariant', ...st0 };
  const s = E.conf('a'), s2 = E.conf('b'), dom = E.domain(s), check = require('@stateprove/smt/check-unsat');
  const unsat = (free, hyps) => { const T = new Solver({ deadline, proof: true }); for (const k of E.keys) { T.declare(s[k], E.sortKey(k)); T.declare(s2[k], E.sortKey(k)); } for (const [n, so] of free) T.declare(n, so);
    for (const h of hyps) T.assert(T.parse(h)); return T.check() === 'unsat' && check.checkProof(T.proofData(), { assumptions: [] }).ok; };
  try {
    const st = E.start(s); if (!unsat(st.free, [st.ok, st.err])) return { ok: false, why: 'the start', ...st0, ms: Date.now() - t0 };
    for (const o of E.ops('p')) {
      if (Date.now() > deadline) return { ok: false, why: 'time', ...st0, ms: Date.now() - t0 };
      const m = E.micro(s, s2, o.op); if (m.bad === 'false') continue; st0.ops++;
      if (!unsat(o.free, [dom, invariant, o.dom, m.bad])) return { ok: false, why: 'an operation', ...st0, ms: Date.now() - t0 };
    }
  } catch (e) { return { ok: false, why: String(e && e.message || e).slice(0, 120), ...st0, ms: Date.now() - t0 }; }
  return { ok: true, ...st0, ms: Date.now() - t0 };
}

function durationsOf(M) {
  const out = new Set(), us = (v) => { if (/^\d+$/.test(String(v))) return BigInt(v); const m = /^(\d+)(us|ms|s|min)$/.exec(String(v)); return m ? BigInt(m[1]) * { us: 1n, ms: 1000n, s: 1000000n, min: 60000000n }[m[2]] : null; };
  for (const v of M.values) if (v.storage === 'const' && v.type === 'duration') { const x = us(v.initial.value); if (x) out.add(x); }
  const walk = (n) => { if (!n || typeof n !== 'object') return; if (Array.isArray(n)) { n.forEach(walk); return; } if (n.kind === 'Literal' && n.literalType === 'duration') { const x = us(n.value); if (x) out.add(x); } for (const v of Object.values(n)) walk(v); };
  walk(M.transitions); walk(M.states);
  return [...out].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
}
// Houdini with one question a round: some candidate false (at a start; after a step from all of them), each candidate named by a new
// Boolean equal to it, so one model drops every candidate it makes false (the same set as IC3ia.houdini: the largest inductive subset)
function houdiniAtOnce(p, cands) {
  // the start: one SMT, each candidate named; the step: one SMT, each candidate a hypothesis under its own literal (a#i => c_i) and named
  // after the step (b#i = c_i'); a round asks, under push/pop, whether some b#i of those left is false with every a#i of those left
  const named = (side, hyps, both) => {
    // This optional time-bound search must not spend the extra minute
    // reserved by fresh() for proof checks. On timeout discard the candidates.
    const T = p.fresh();
    T.deadline = Math.min(T.deadline, p.deadline);
    for (const h of hyps) T.assert(T.parse(h));
    const as = [], bs = cands.map((c, i) => { const b = '|hb#' + side + '#' + i + '|'; T.declare(b, 'Bool'); T.assert(T.parse('(= ' + b + ' ' + (side === 'b' ? p.primeText(c) : c) + ')'));
      if (both) { const a = '|ha#' + i + '|'; T.declare(a, 'Bool'); T.assert(T.parse('(=> ' + a + ' ' + c + ')')); as.push(T.parse(a)); } return b; });
    return { T, as, bs }; };
  const rounds = ({ T, as, bs }) => { let L = cands.map((c, i) => i);
    for (;;) { if (!L.length) return L; p.left(); p.queries++;
      T.push(); T.assert(T.parse(or(L.map((i) => '(not ' + bs[i] + ')')))); const r = T.check(as.length ? L.map((i) => as[i]) : []);
      if (r === 'unknown') { T.pop(); throw new Budget('the SMT gave no answer (Houdini)'); }
      if (r === 'unsat') { T.pop(); return L; }
      const m = T.model(), n = L.filter((i) => m.get(bs[i]) === true); T.pop();
      if (n.length === L.length) return []; L = n; } };
  const i0 = new Set(rounds(named('a', [p.text.init], false)));
  cands = cands.filter((c, i) => i0.has(i)); if (!cands.length) return [];
  return rounds(named('b', [p.text.dom, p.text.T], true)).map((i) => cands[i]);
}
function timeBounds(E, M, names, SAFE, { deadline = Date.now() + 5000, maxDurations = 4, given = null } = {}) {
  const out = {}; if (!E.timers.length || !names.length) return out;
  const ds = durationsOf(M).slice(0, maxDurations); if (!ds.length) return out;
  let p; try { p = new IC3ia(E, M, { deadline }); } catch (e) { if (e instanceof Budget) return out; throw e; } const s = p.s, safe = p.num(BigInt(SAFE)), n0 = (x) => p.num(BigInt(x)); // (P4)
  let m; try { if (p.ask([p.aInit]) !== 'sat') return out; m = p.S.model(); } catch (e) { return out; }
  const terms = [['true', s.time], ...E.timers.map((t) => [s['run~' + t], s['dl~' + t]])];
  const conds = ['true', ...E.leaves.map((l, i) => '(= ' + s.leaf + ' ' + i + ')')];
  const cands = [];
  for (const n of names) { const v0 = m.get(s[n]); if (!v0 || !R.isInt(v0)) continue;
    // the leaf alone only with the time and c the start (the counts not yet made up for there); the others in every leaf
    for (const d of ds) for (const k of [0n, 1n]) for (const [run, tm] of terms) for (const c of conds) { if (c !== 'true' && (k !== 0n || run !== 'true')) continue;
      const body = '(<= (* ' + n0(d) + ' (- ' + s[n] + ' ' + n0(v0.n + k) + ')) ' + tm + ')', pre = [run, c].filter((x) => x !== 'true');
      cands.push(pre.length ? '(=> ' + (pre.length > 1 ? '(and ' + pre.join(' ') + ')' : pre[0]) + ' ' + body + ')' : body); } }
  if (!cands.length) return out;
  try {
    // with them, the parts of the invariant proved for the model (given; Houdini checks them again here) and the lemmas of the language
    const g = (given || []).filter((c) => { try { p.S.parse(c); return true; } catch { return false; } });
    let L = houdiniAtOnce(p, [...g, ...p.languageCandidates(), ...cands]); if (!L.length) return out;
    // the three checks again, each answer unsat checked from the record of the SMT
    p.indep = []; p.indepWhy = [];
    const inv = '(and ' + L.join(' ') + ')';
    if (!p.valid([p.text.init], inv, null, true) || !p.valid([p.text.dom, inv, p.text.T], p.primeText(inv), null, true)) return out;
    const base = p.indep.length && p.indep.every(Boolean);
    for (const nm of names) { if (Date.now() > deadline) break; p.indep = [];
      if (p.valid([p.text.dom, inv], '(and (<= ' + s[nm] + ' ' + safe + ') (>= ' + s[nm] + ' (- ' + safe + ')))', null, true) && base && p.indep.every(Boolean)) out[nm] = 'in'; }
    // what Houdini kept, for the questions after (candidates there: checked again by their own Houdini)
    if (Object.keys(out).length) Object.defineProperty(out, 'lemmas', { value: L, enumerable: false });
  } catch (e) { /* the SMT gave no answer: left to the questions after */ }
  return out;
}
module.exports = { impliedPrune, IC3ia, Budget, ic3prove, withSearch, searchNow: () => SEARCH, setSearch: (set) => { SEARCH = set && (set.engine || Object.keys(set.cti || {}).length || (set.lemmas || []).length) ? set : null; }, get IC3lemma() { return lemmaClass(); }, modelFacts, growth, quickBounds, invRanges, constantsOf, oneStepSafe, timeBounds, durationsOf, orOf };

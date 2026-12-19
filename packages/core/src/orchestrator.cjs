'use strict';
const shapes=require('./proof-shapes.cjs');
// Core verification orchestrator: IC3ia + Houdini + Concrete Search + 53-bit Overflow + Property Proving.
// Zero dependency on V53 or .dpp — operates purely on TransitionSystemIR (M) and StepEngineFactory.
const {
  IDLE, AUTO, ADV, AUTO_ADV, SAFE, fail, Unsupported,
  sourceMatches, and, or, not, eq, int, real, unslot, slotOn, encoder,
} = require('./smt-encoder.cjs');
const {
  horn, unroll, unrollPrefix, z3run, z3version, ownRun, witnessOf, incUnroll,
  counterexample, shallow, loopOf, autoLoop, binary64Search,
} = require('./bmc-and-runners.cjs');
const { replay } = require('./replay.cjs');
const {
  evaluationBound, bigW, partsAtEveryBoundary, guardBoundsOf, staticExprsInSafe,
} = require('./bounds-analysis.cjs');

function proveSlot(Em, M, opts, out, hardEnd, auto = false) {
  const { ic3prove } = require('./ic3ia.cjs');
  let Es = null; if ((auto || slotOn()) && Em.timers.length > 1 && !Em.bigStep && !(Em.accel && Em.accel.loops.length)) { try { Es = encoder(M, { math: true, slot: true }); } catch (e) { if (!(e instanceof Unsupported)) throw e; Es = null; } if (Es && !Es.slotMembers) Es = null; }
  if (!Es) return ic3prove(Em, M, opts);
  const t1 = Date.now(), rs = ic3prove(Es, M, auto ? { ...opts, deadline: t1 + Math.floor((opts.deadline - t1) * 0.7) } : opts), info = { timers: Em.timers.length, slots: Es.timers.length, places: Object.fromEntries([...Es.slotMembers].filter(([, ms]) => ms.length > 1)), result: rs ? rs.result : 'UNKNOWN', ms: Date.now() - t1,
    meaning: 'IC3ia on the encoding where timers that never run together share one place (run~ and dl~ of a slot); a PROVED there is moved back to the timers and proved again on the encoding of the timers (checked), a FAILS is replayed on V53; places: the timers of each slot ~sK (the names stuck may show)' };
  if (out) out.slot = info;
  if (auto && !rs) return ic3prove(Em, M, opts);
  if (!rs || rs.result === 'FAILS') { if (rs) Object.defineProperty(rs, 'slotE', { value: Es, enumerable: false }); return rs; }
  if (rs.result === 'PROVED') {
    // the parts moved back, with what the slot stood for (a member runs only inside its owner; not running, its deadline is 0), checked
    // on Em by the checks of compose.cjs cut by leaf (Houdini, then the certificate: start, step into each leaf, no failure; each unsat
    // checked again from the record). Short of that, IC3ia on Em with them as candidates
    const t2 = Date.now(), s = Em.conf('a'), facts = [];
    for (const [, ms] of Es.slotMembers) { if (ms.length < 2) continue; for (const m of ms) { const o = Es.ownerOfTimer(m), lv = Em.leaves.map((n, i) => [n, i]).filter(([n]) => n === o || n.startsWith(o + '.')).map(([, i]) => '(= ' + s.leaf + ' ' + i + ')');
      facts.push('(=> ' + s['run~' + m] + ' ' + or(lv) + ')', '(=> (not ' + s['run~' + m] + ') (= ' + s['dl~' + m] + ' 0))'); } }
    const cands = [...new Set([...facts, ...unslot(rs.invariantParts || [], Es)])], end = Math.min(hardEnd || Infinity, Math.max(opts.deadline, Date.now() + 3000));
    // OP-142: the parts moved back with E1 and Z are expected inductive as they are (C-172 slot_bisim): the certificate first, Houdini
    // only when it fails
    try { const CP = require('./compose.cjs'), C = new CP.Checker(Em, { deadline: end }), S0 = new Map(); for (const c of cands) { try { S0.set(c, new Set(CP.byLeaf(Em, c).keys())); } catch { /* not of the form: Houdini */ } }
      let h = { kept: [...S0.keys()], S: S0, direct: true }, c = S0.size === cands.length ? C.certificate(h.kept, h.S) : { ok: false };
      if (!c.ok) { h = C.houdini(cands); c = C.certificate(h.kept, h.S); }
      info.recheck = { result: c.ok ? 'PROVED' : 'NOT_CERTIFIED', candidates: cands.length, kept: h.kept.length, ...(h.direct ? { houdini: false } : {}), ms: Date.now() - t2, by: 'the checks of compose.cjs cut by leaf' };
      if (c.ok) return { result: 'PROVED', invariant: and(h.kept), invariantParts: h.kept, cert: c.cert, queries: (rs.queries || 0) + C.queries, preds: rs.preds || 0, lemmas: [] };
    } catch (e) { if (!/compose: time|Budget|time/.test(String(e && e.message))) throw e; info.recheck = { result: 'TIME', ms: Date.now() - t2 }; }
    if (Date.now() < end - 500) { const rb = ic3prove(Em, M, { ...opts, candidates: [...(opts.candidates || []), ...cands], deadline: end }); info.recheck.ic3ia = rb ? rb.result : 'UNKNOWN'; if (rb && (rb.result === 'PROVED' || rb.result === 'FAILS')) return rb; }
  }
  if (Date.now() < opts.deadline - 500) return ic3prove(Em, M, opts);
  return rs.result === 'PROVED' ? { ...rs, result: 'UNKNOWN', why: 'the proof with the slots was not proved again on the timers in time' } : rs;
}


const capOf = (timeoutMs) => (ms) => (timeoutMs > 120000 ? Math.ceil(ms * timeoutMs / 120000) : ms);

const envSet = (k) => (typeof globalThis !== 'undefined' && globalThis.process && globalThis.process.env ? globalThis.process.env[k] : undefined);
const reserveShare = () => { const v = typeof process !== 'undefined' && process.env ? process.env.SML_OVERFLOW_RESERVE : undefined; const x = v === undefined || v === '' ? NaN : Number(v); return Number.isFinite(x) && x >= 0 && x <= 0.5 ? x : 0.2; };
function coupledCounters(M) {
  const vars = M.values.filter(v => v.storage === 'var');
  if (vars.length !== 2 || vars.some(v => v.type !== 'int') || M.states.length > 3) return false;
  const names = new Set(vars.map(v => v.name));
  return M.transitions.some(t => t.action?.statements?.some(a => {
    const e = a.expression;
    // Only select the learner. Keep the original expression for proof and replay.
    if (e?.operator !== '+') return false;
    const left = e.left?.parts?.[0], right = e.right?.parts?.[0];
    return left !== right && ((left === a.target && names.has(right)) ||
      (right === a.target && names.has(left)));
  }));
}

function proveOwn(M, engineFactory, Em, ev, { timeoutMs, depth, skipOverflow = false, stallProbe = true, onPhase1 = null, concreteLassoMs = 400, candidates = null, ablation = null }) {
  const cap = capOf(timeoutMs);
  // the answer is the state the model ProveRun reaches (design/sml/model/ProveRun.dpp, its machine core/prove-run-machine.cjs): PROVED
  // only after the three checks of the certificate, FAILS only after the engine failed in the same run, UNKNOWN at a limit
  const { ic3prove, growth, quickBounds, invRanges, timeBounds } = require('./ic3ia.cjs'), PR = require('./prove-run-machine.cjs'), m = new PR.ProveRun(); m.start();
  const step = (event, args = {}) => { const x = m.dispatch(event, args); if (!x.ok) throw Object.assign(new Error('STATE_MODEL_MISMATCH: ProveRun takes no ' + event + ' in ' + m.state + ' (' + x.code + ')'), { code: 'STATE_MODEL_MISMATCH' }); };
  const t0 = Date.now(), out = { model: M.name, solver: 'own (IC3ia, adapters/smt)', ms: 0 };
  step('START', { supported: true });
  let r;
  try {
    // (SOLVER-03): a short search for an automatic loop first (a tenth of the time, at most 5 s); a failure V53 shows is the answer
    // (the report on the search for counterexamples, 2.4): the same short search looks for a shallow failing step too
    const automatic = !ablation && !candidates && !require('./ic3ia.cjs').searchNow() && !slotOn();
    const early = automatic && timeoutMs>=2000 && shapes.probeFirst(M)
      ? require('./concrete-search.cjs').run(engineFactory,M,{timeoutMs,t0}) : null;
    const lp = early?.found ? null : shallow(engineFactory, M, Em, { deadline: t0 + Math.min(5000, Math.ceil(timeoutMs / 10)) });
    const CS = require('./concrete-search.cjs'); let cs = null;

    const hasInts = [...Em.vars, ...Em.inputs].some((v) => v.type === 'int' || v.type === 'duration');
    const reserveMs = hasInts && !skipOverflow ? Math.ceil(timeoutMs * reserveShare()) : 0, mainEnd = t0 + timeoutMs - reserveMs;
    if (lp) { step('TRACE', { found: true }); out.replay = lp.steps; out.code = lp.code; out.message = lp.message;
      if (lp.kind === 'loop') out.loop = loopOf(lp);
      else out.shallow = { depth: lp.depth, meaning: 'a failing step found by a short unrolling before IC3ia, replayed on V53' };
      step('REPLAYED', { failed: true }); }
    // (concrete-search.cjs): a breadth-first search on V53 itself (1/40 of the time, 1 to 3 s); its list of operations is the
    // answer only when a fresh V53 session fails on it too
    else if ((cs = early || (CS.on() ? CS.run(engineFactory, M, { timeoutMs }) : null)) && cs.found) {
      step('TRACE', { found: true }); out.replay = cs.replay.steps; out.code = cs.replay.code; out.message = cs.replay.message;
      out.concrete = { ...cs.info, meaning: 'a failing list of operations found by a breadth-first search on V53 (the events with the values of the guards, the inputs, the deadlines of the timers and a long advance), replayed on a fresh V53 session' };
      // an integer past the safe integers of V53: the same answer as the second proof of the overflow gives when V53 repeats its path
      if (cs.replay.code === 'EVAL_OVERFLOW') out.overflow = { result: 'FOUND', expressions: 'an expression leaves the safe integers of V53 on the operations of replay (a runtime error of V53, found by the breadth-first search)' };
      step('REPLAYED', { failed: true }); }
    else {
      if (cs) out.concrete = cs.info;

      const stall = cs || !stallProbe || Em.hasReal || require('./ic3ia.cjs').searchNow() || envSet('SML_STALL_PROBE') === '0' ? null : { queries: 400, ms: 600, run: () => {
        const sr = CS.search(engineFactory, M, { deadline: Math.min(mainEnd, Date.now() + 300) }); out.stallProbe = { states: sr.states, depth: sr.depth, ms: sr.ms, found: !!sr.found };
        if (!sr.found) return null; const rp = CS.replayPath(engineFactory, sr.path);
        if (!rp.failed || ['EVAL_OVERFLOW', 'EVAL_NON_FINITE'].includes(rp.code)) { out.stallProbe.notTaken = rp.failed ? rp.code : 'not replayed'; return null; }
        return { replay: rp, operations: sr.path.length }; } };
      // (coi.cjs): IC3ia first on the model without the vars and inputs nothing that matters reads; its invariant is then given to
      // IC3ia on the whole model as candidates (Houdini keeps those true there): PROVED is always the certificate of the whole model, and
      // when the reduced model is not PROVED (or its invariant does not hold on the whole one) the whole model is proved as before
      // (compose.cjs, --search compose): a model with four or more parts of one shape: the lemmas of a model with three of each,
      // moved to every part and checked cut by leaf; PROVED only with the certificate of this model (init, each leaf a step ends in, each
      // leaf a failure starts in, every unsat checked again from the record). Short of that, the lemmas it kept are candidates of IC3ia
      const extraCands = Array.isArray(candidates) ? candidates : [];
      const abOpts = ablation ? {
        ...(ablation.interpolation === false ? { interpolation: false } : {}),
        cti: {
          ...(ablation.ice === false ? { ice: false } : {}),
          ...(ablation.widening === false ? { widen: false } : {}),
        },
      } : {};
      // A counter updated from another growing counter often requires
      // quadratic equalities. ICE proposes them; IC3 validates them.
      if (!ablation && !require('./ic3ia.cjs').searchNow() && (coupledCounters(M) || shapes.hiddenSquare(M))) {
        abOpts.cti = {iceEq:true};
      }
      const CP = require('./compose.cjs'); let composed = [];
      const manualCompose = CP.on(), now = Date.now();
      const plan = manualCompose || slotOn() || ablation || candidates || require('./ic3ia.cjs').searchNow() ||
        envSet('SML_COMPOSE') != null || envSet('SML_SLOT') != null || envSet('SML_TIMER_PLAN') === '0'
        ? null : require('./timer-plan.cjs').timerPlan(M, Em, mainEnd - now);
      if (automatic && !manualCompose && !plan) {
        r=shapes.leafCertificate(M,Em,CP,and,mainEnd);
        if (r) out.leafGraph={leaves:Em.leaves.length};
      }
      const autoSlice = plan === 'slice' && envSet('SML_COMPOSE_SLICE') !== '0';
      if ((manualCompose || plan === 'compose' || autoSlice) && !Em.bigStep) {
        const budget = mainEnd - now;
        const deadline = manualCompose ? mainEnd : now + (autoSlice
          ? Math.min(32000, Math.floor(budget / 2)) : Math.floor(budget * 0.7));
        const cr = CP.run(M, Em, { encoder, ic3prove, deadline, autoSlice });
        out.compose = cr.info;
        if (cr.result === 'PROVED') r = cr;
        else if (!autoSlice && cr.kept) composed = cr.kept;
      }
      const COI = require('./coi.cjs'), C = r || !(COI.on() && !Em.bigStep) ? { dropped: [] } : COI.slice(M);
      if (r) { /* proved by compose */ }
      else if (C.dropped.length) {
        const tc = Date.now(); let rc = null; try { rc = ic3prove(encoder(C.M, { math: true }), C.M, { deadline: mainEnd, ...abOpts }); } catch (e) { if (!(e && e.why !== undefined) && !(e instanceof Unsupported)) throw e; }
        const reducedMs = Date.now() - tc, reduced = rc ? rc.result : 'UNKNOWN', given = reduced === 'PROVED' && rc.invariantParts ? rc.invariantParts : [];
        const allCands = [...given, ...composed, ...extraCands];
        r = ic3prove(Em, M, { deadline: mainEnd, stall, ...abOpts, ...(allCands.length ? { candidates: allCands } : {}) });
        // (PRV-02): IC3ia stopped UNKNOWN early with clauses repeated one value at a time: once more with accel, within mainEnd
        if (r && r.result === 'UNKNOWN' && !r.stallHit && Date.now() < mainEnd - 1000 && !Em.accel.loops.length && r.stuck && Array.isArray(r.stuck.repeated) && r.stuck.repeated.length) {
          const Ea = encoder(M, { math: true, accel: true });
          if (Ea.accel && Ea.accel.loops.length) { const ra = ic3prove(Ea, M, { deadline: mainEnd }); out.accelRetry = { result: ra ? ra.result : 'UNKNOWN', loops: Ea.accel.loops.length }; if (ra && (ra.result === 'PROVED' || ra.result === 'FAILS')) { r = ra; Em = Ea; } }
        }
        out.coi = { dropped: C.dropped, kept: C.kept, reduced, reducedMs, checkedOnFull: true,
          meaning: 'the vars and inputs no guard, invariant, timer or expression that may fail reads (coi.cjs) were left out for a first proof; its invariant was given to the proof of the whole model (the answer and the certificate are those of the whole model)' };
      } else {

        const cand = (!ablation || ablation.accel !== false) && !Em.accel.loops.length && !composed.length && require('./accel.cjs').loops(M).loops.length > 0;
        const firstEnd = cand ? Math.min(mainEnd, t0 + Math.max(1500, Math.min(2500, Math.floor(timeoutMs * 0.25)))) : mainEnd;
        const allCands = [...composed, ...extraCands];
        r = proveSlot(Em, M, { deadline: firstEnd, stall, ...abOpts, ...(allCands.length ? { candidates: allCands } : {}) }, out, plan === 'slot' ? firstEnd : t0 + timeoutMs, plan === 'slot' && !cand);
        if (cand && r && r.result === 'UNKNOWN' && !r.stallHit && Date.now() < mainEnd - 1000) {
          const Ea = encoder(M, { math: true, accel: true }), t1 = Date.now();
          if (Ea.accel && Ea.accel.loops.length) {
            const ra = ic3prove(Ea, M, { deadline: Math.min(mainEnd, t1 + Math.max(4000, Math.floor((mainEnd - t1) / 4))) });
            out.accelRetry = { result: ra ? ra.result : 'UNKNOWN', loops: Ea.accel.loops.length, firstMs: t1 - t0, ms: Date.now() - t1, meaning: 'IC3ia stopped UNKNOWN in the first ' + (t1 - t0) + ' ms; IC3ia on the model with the accelerated loops (accel only adds operations: the reachable configurations only grow)' };
            if (ra && (ra.result === 'PROVED' || ra.result === 'FAILS')) { r = ra; Em = Ea; }
          }
          if (r.result === 'UNKNOWN' && Date.now() < mainEnd - 1000) { const rb = proveSlot(Em, M, { deadline: mainEnd }, out, t0 + timeoutMs); if (rb) r = rb; if (out.accelRetry) out.accelRetry.again = r.result; }
        }
      }
    }
    if (r && r.stallHit) { const h = r.stallHit; step('TRACE', { found: true }); out.replay = h.replay.steps; out.code = h.replay.code; out.message = h.replay.message;
      out.concrete = { ...out.stallProbe, operations: h.operations, meaning: 'IC3ia stopped after ' + r.queries + ' questions for a short breadth-first search on V53 (the events with the values of the guards, the inputs, the deadlines of the timers); its failing list of operations was replayed on a fresh V53 session' };
      step('REPLAYED', { failed: true }); r = null; }
    if (r) {
    out.budget = { mainMs: Date.now() - t0, reserveMs, ...(reserveMs ? { meaning: 'the main proof ends by --timeout less reserveMs, kept for the proof of the overflow ()' } : {}) };
    out.queries = r.queries; out.predicates = r.preds; if (r.retryLemmas) out.retryLemmas = r.retryLemmas; if (r.modelLemmas) out.modelLemmas = r.modelLemmas; if (r.guidance) out.guidance = r.guidance; /* */ if (r.ice) out.ice = r.ice; /* */ if (Em.accel && (Em.accel.loops.length || Em.accel.skipped.length) && (require('./ic3ia.cjs').searchNow() || {}).cti && require('./ic3ia.cjs').searchNow().cti.accel) out.accel = { loops: Em.accel.loops.map((l) => ({ transition: l.transition, event: l.event, leaf: l.leaf, delta: l.delta, ...(Object.keys(l.sets).length ? { sets: Object.keys(l.sets) } : {}) })), skipped: Em.accel.skipped }; /* */ if (r.lemmasDropped) out.lemmasDropped = r.lemmasDropped; out.lemmas = (r.lemmas || []).map((c) => (typeof c === 'string' ? c : '(' + c.name + ' - ' + c.x0 + ') mod ' + c.g + ' = 0'));
    if (r.result === 'PROVED' || r.result === 'CERT_FAILED') {
      step('INVARIANT'); step('CERTIFIED', { init: !!(r.cert && r.cert.init), step: !!(r.cert && r.cert.step), safe: !!(r.cert && r.cert.safe) });
      if (m.isIn('Running.Bounding')) {

        if (onPhase1) { try { onPhase1({ proofMs: Date.now() - t0 }); } catch (e) { /* the caller's */ } }
        out.certificate = { init: r.cert.init, step: r.cert.step, safe: r.cert.safe, invariant: r.invariant, invariantParts: r.invariantParts, independent: r.cert.independent, ...(r.cert.notIndependent ? { notIndependent: r.cert.notIndependent } : {}) }; out.proofMs = Date.now() - t0;

        if (skipOverflow) { out.overflow = { result: 'SKIPPED', meaning: 'not asked: the proof of a property needs only the model free of failures (proveProperty)' }; step('BOUNDED', { all: false }); }
        else {
        // (b): the integers within the safe integers: the same IC3ia with "an integer outside" as the bad configurations
        const ints = [...Em.vars, ...Em.inputs].filter((v) => v.type === 'int' || v.type === 'duration').map((v) => v.name);

        const Eb = encoder(M, { math: true, safeIn: true, bigStep: false });
        // candidates of Houdini for these questions (kept only when true at every start and kept by every step): the parts of the
        // invariant just proved, x >= 0, and x + y <= 2^53-1 for two integers kept (BatchRun: done + left is the count of START, an
        // argument V53 takes within the safe integers)
        const sa = Eb.conf('a'), iv = Eb.vars.filter((v) => v.type === 'int' || v.type === 'duration').map((v) => v.name).slice(0, 12);
        const bCands = [...(r.invariantParts || []), ...iv.map((x) => '(>= ' + sa[x] + ' 0)'), ...iv.flatMap((x, i) => iv.slice(i + 1).map((y) => '(<= (+ ' + sa[x] + ' ' + sa[y] + ') ' + SAFE + ')'))];
        Object.defineProperty(out, 'boundCands', { value: bCands.slice(), enumerable: false });
        // (the prove report §8-2: QuadraticInv with --search ice-eq spent 13 s in the overflow check): the sampling of ICE asked
        // by --search is for the property, not for these questions; given candidates already skip it, this states it for each
        const NO_ICE = { iceEq: false, iceTree: false, freqhorn: false };
        const bounded = (names, ms) => names.length === 0 || ic3prove(Eb, M, { candidates: bCands, cti: NO_ICE, deadline: Math.min(t0 + timeoutMs, Date.now() + ms), bad: (s) => or(names.map((n) => '(or (> ' + s[n] + ' ' + SAFE + ') (< ' + s[n] + ' (- ' + SAFE + ')))')) }).result === 'PROVED';

        const preIn = new Set();
        const safeBig = BigInt(SAFE);
        for (const inp of Em.inputs) if (inp.type === 'int' || inp.type === 'duration') preIn.add(inp.name);
        const lbMap = new Map(), ubMap = new Map();
        const parseNum = (t) => { const m = /^(-?\d+)$/.exec(t); if (m) return BigInt(m[1]); const n = /^\(- (\d+)\)$/.exec(t); return n ? -BigInt(n[1]) : null; };
        // (C-160): under big-step only the parts that hold at every boundary (no variable of W)
        const bParts = partsAtEveryBoundary(M, r.invariantParts, Em.bigStep);
        for (const p of bParts) {
          if (typeof p !== 'string') continue;
          const m = /^\((>=|<=|=|>|<) \|([^|#]+)#a\| (.+)\)$/.exec(p.trim());
          if (!m) continue;
          const [, op, vname, rhs] = m, k = parseNum(rhs.trim());
          if (k === null) continue;
          if ((op === '>=' || op === '>') && k >= -safeBig) lbMap.set(vname, k);
          if ((op === '<=' || op === '<') && k <= safeBig) ubMap.set(vname, k);
          if (op === '=' && k >= -safeBig && k <= safeBig) { lbMap.set(vname, k); ubMap.set(vname, k); }
        }

        const rangeParts = [];
        { const invText = Em.bigStep ? (bParts.length ? (bParts.length === 1 ? bParts[0] : '(and ' + bParts.join(' ') + ')') : null) : r.invariant || null;
          const want = ints.filter((n) => !(lbMap.has(n) && ubMap.has(n)));
          if (invText && want.length && envSet('SML_INV_RANGES') !== '0') {
            const rg = invRanges(Eb, M, want, SAFE, invText, { deadline: Math.min(t0 + timeoutMs, Date.now() + cap(1000 + 50 * want.length)) }), num = (k) => (k < 0n ? '(- ' + (-k) + ')' : String(k));
            for (const [n, [lo, hi]] of Object.entries(rg)) {
              if (lo !== null && (!lbMap.has(n) || lo > lbMap.get(n))) { lbMap.set(n, lo); rangeParts.push('(>= ' + sa[n] + ' ' + num(lo) + ')'); }
              if (hi !== null && (!ubMap.has(n) || hi < ubMap.get(n))) { ubMap.set(n, hi); rangeParts.push('(<= ' + sa[n] + ' ' + num(hi) + ')'); }
            } } }
        Object.defineProperty(out, 'rangeParts', { value: rangeParts, enumerable: false });
        for (const n of ints) if (lbMap.has(n) && ubMap.has(n)) preIn.add(n);
        // (PRV-04b): an integer whose start and every assignment are within the safe integers by intervals (below) is inside
        {
          const constVals = new Map();
          for (const v of M.values) if (v.storage === 'const' && v.type === 'int' && v.initial && v.initial.value != null) constVals.set(v.name, BigInt(v.initial.value));
          const extractGuardBounds = (g) => guardBoundsOf(g, constVals);
          const evalIntv = (e, envB) => {
            if (!e) return null;
            if (e.kind === 'Literal' && e.literalType === 'int') { const k = BigInt(e.value); return [k, k]; }
            if (e.kind === 'NameExpression' && e.parts.length === 1) {
              const nm = e.parts[0];
              if (constVals.has(nm)) { const k = constVals.get(nm); return [k, k]; }
              const b = envB.get(nm);
              return b && b[0] !== null && b[1] !== null ? b : null;
            }
            if (e.kind === 'UnaryExpression' && e.operator === '-') {
              const x = evalIntv(e.operand, envB); return x ? [-x[1], -x[0]] : null;
            }
            if (e.kind === 'CallExpression' && e.callee === 'abs' && e.args.length === 1) {
              const x = evalIntv(e.args[0], envB); if (!x) return null;
              const lo = x[0] <= 0n && x[1] >= 0n ? 0n : (x[0] > 0n ? x[0] : -x[1]);
              const hi = (-x[0] > x[1] ? -x[0] : x[1]);
              return [lo < 0n ? 0n : lo, hi];
            }
            if (e.kind === 'BinaryExpression') {
              const l = evalIntv(e.left, envB), ri = evalIntv(e.right, envB);
              if (!l || !ri) return null;
              if (e.operator === '+') return [l[0] + ri[0], l[1] + ri[1]];
              if (e.operator === '-') return [l[0] - ri[1], l[1] - ri[0]];
              if (e.operator === '*') {
                const ps4 = [l[0]*ri[0], l[0]*ri[1], l[1]*ri[0], l[1]*ri[1]];
                let lo = ps4[0], hi = ps4[0];
                for (const v of ps4) { if (v < lo) lo = v; if (v > hi) hi = v; }
                return [lo, hi];
              }
            }
            return null;
          };
          const baseVarB = new Map();
          for (const n of ints) if (lbMap.has(n) && ubMap.has(n)) baseVarB.set(n, [lbMap.get(n), ubMap.get(n)]);

          const wr = (blk) => (blk ? (blk.kind === 'Block' ? blk.statements : [blk]).filter((q) => q.kind === 'AssignmentStatement').map((q) => q.target) : []);
          const wExit = new Set(M.states.flatMap((q) => wr(q.exit))), wLate = new Set([...wExit, ...M.transitions.flatMap((q) => wr(q.action)), ...M.states.flatMap((q) => wr(q.entry))]);
          const assigns = new Map();
          const collectBlock = (blk, gb, written) => {
            if (!blk) return;
            const cur = new Map();
            for (const [k, b] of baseVarB) if (!written.has(k)) cur.set(k, b);
            for (const [k, b] of gb) {
              if (written.has(k)) continue;
              const c = cur.get(k) || [null, null];
              cur.set(k, [b[0] !== null && (c[0] === null || b[0] > c[0]) ? b[0] : c[0], b[1] !== null && (c[1] === null || b[1] < c[1]) ? b[1] : c[1]]);
            }
            for (const st of (blk.kind === 'Block' ? blk.statements : [blk])) {
              if (st.kind === 'AssignmentStatement') {
                const iv = evalIntv(st.expression, cur);
                if (!assigns.has(st.target)) assigns.set(st.target, []);
                assigns.get(st.target).push(iv);
                if (iv) cur.set(st.target, iv); else cur.delete(st.target);
              }
            }
          };
          for (const st of M.states) { collectBlock(st.entry, new Map(), wLate); collectBlock(st.exit, new Map(), wExit); }
          for (const tr of M.transitions) collectBlock(tr.action, extractGuardBounds(tr.guard), wExit);
          for (const v of Em.vars) {
            if (v.type !== 'int' || preIn.has(v.name)) continue;
            const initV = v.initial && v.initial.value != null ? BigInt(v.initial.value) : null;
            if (initV === null || initV < -safeBig || initV > safeBig) continue;
            const list = assigns.get(v.name) || [];
            const allSafe = list.every((iv2) => iv2 && iv2[0] >= -safeBig && iv2[1] <= safeBig);
            if (allSafe) preIn.add(v.name);
          }
        }
        const qbInts = ints.filter((n) => !preIn.has(n));
        const qb = qbInts.length ? quickBounds(Eb, M, qbInts, SAFE, { invariant: Em.bigStep ? (bParts.length ? (bParts.length === 1 ? bParts[0] : '(and ' + bParts.join(' ') + ')') : null) : r.invariant || null, /* (C-160 quick_big) */ deadline: Math.min(t0 + timeoutMs, Date.now() + cap(2000 + 100 * qbInts.length)) }) : {};
        for (const n of preIn) qb[n] = 'in';
        const quickOut = ints.filter((n) => qb[n] === 'out'); let open = ints.filter((n) => !qb[n]);
        out.overflowQuick = { inside: ints.filter((n) => qb[n] === 'in'), outside: quickOut };
        // (the report, 3.2 and 3.3): the growth of each integer not answered (a few short questions), then the lasso with the
        // integers that may grow (an integer no transition makes greater than the start, the start within SAFE, cannot pass SAFE upwards,
        // and the lasso only grows integers upwards), then IC3ia for those still open: all at once when none was shown outside, else one
        // by one. Before, IC3ia for all came first and spent its 8 s on a model whose integers grow (Linear2x)
        const rest = [...quickOut, ...open], g = rest.length ? growth(Em, M, rest, Math.min(t0 + timeoutMs, Date.now() + cap(30000))) : {}, L = BigInt(M.limits.microsteps);
        const mayGrow = (n) => !(g[n] && g[n].kMax === 0n && g[n].start <= BigInt(SAFE));

        // Compute the variable eligibility once for both bound and cycle queries.
        const variableNames = new Set(Em.vars.map(v => v.name));
        const eligible = new Set(rest.filter(n => variableNames.has(n) && mayGrow(n)));
        const tGrow = open.filter(n => eligible.has(n));
        const tb = tGrow.length && Em.timers.length ? timeBounds(Eb, M, tGrow, SAFE, { given: Em.bigStep ? (bParts.length ? bParts : null) : r.invariantParts || null, /* (C-167): Eb is small-step; under big-step only the parts at every boundary */ deadline: Math.min(t0 + timeoutMs, Date.now() + cap(10000)) }) : {};
        const byTime = tGrow.filter((n) => tb[n] === 'in');
        if (byTime.length) { out.overflowQuick.byTime = byTime; Object.defineProperty(out, 'timeLemmas', { value: tb.lemmas || [], enumerable: false }); open = open.filter((n) => !byTime.includes(n)); for (const n of byTime) rest.splice(rest.indexOf(n), 1); }
        // the same time for each question as before (the answer must not depend on the load of the machine); only the order changes
        const lassoOf = (names, ms = cap(30000)) => (names.length ? require('./overflow-lasso.cjs').atMost(engineFactory, M, Em, { encoder, unroll, unrollPrefix, incUnroll }, names, { deadline: Math.min(t0 + timeoutMs, Date.now() + ms) }) : { why: 'no integer to grow' });

        const fast = !quickOut.length && open.length > 0 && !(typeof process !== 'undefined' && process.env && process.env.SML_OVERFLOW_FAST === '0')   && bounded(open, cap(300));
        if (fast) out.overflowQuick.fast = true;

        // Only bypass futile integer-bound queries after the main proof.
        // Never turn an extrapolation into a replayed FAILS or overflow NONE.
        const quadratic = !fast && !Em.bigStep && !Em.hasReal && !quickOut.length &&
          open.length === 2 && Date.now() < t0 + timeoutMs && envSet('SML_QUADRATIC_GROWTH') !== '0'
          ? require('./quadratic-growth.cjs').quadraticGrowth(M, engineFactory, open) : null;
        const growing = quadratic ? [] : rest.filter(n => eligible.has(n));
        const clOn = !fast && growing.length && !(typeof process !== 'undefined' && process.env && process.env.SML_CONCRETE_LASSO === '0');
        const lassoA = fast ? { why: 'not needed: the integers were shown bounded first' } : lassoOf(growing, clOn ? cap(1000) : undefined);
        const shownA = lassoA.operations ? Object.keys(lassoA.steps || {}) : [];
        let cl = null;
        if (clOn && growing.some((n) => !shownA.includes(n))) {
          try { cl = require('./concrete-lasso.cjs').atMost(engineFactory, M, growing.filter((n) => !shownA.includes(n)), { deadline: Math.min(t0 + timeoutMs, Date.now() + cap(800)) }); } catch (e) { cl = null; }
          if (cl) out.overflowQuick.concreteLasso = { integers: [...cl.byName.keys()], states: cl.states, ms: cl.ms };
        }
        const byConcrete = cl ? [...cl.byName.keys()] : [];
        const left = growing.filter((n) => !shownA.includes(n) && !byConcrete.includes(n));
        const retry = clOn && !lassoA.operations && left.length > 0 && /time/.test(lassoA.why || '');
        // A replayed growing loop already rules out NONE. For one remaining
        // open variable the per-variable pass below asks the same question.
        // Keep that shorter pass and the independent IC3 bound check.
        const singleRetry = retry && left.length === 1 && open.includes(left[0]) &&
          byConcrete.some(n => ints.includes(n) && cl.byName.get(n)?.operations) &&
          timeoutMs <= 120000 && !ablation && !require('./ic3ia.cjs').searchNow() &&
          envSet('SML_LASSO_BUDGET') !== '0';
        if (singleRetry) out.overflowQuick.concreteLasso.deferredToIndividual = left[0];
        const lassoB = retry && !singleRetry ? lassoOf(left) : null;
        const lasso0 = lassoA.operations ? lassoA : lassoB && lassoB.operations ? lassoB : lassoA;
        const lasso = lasso0.operations || !byConcrete.length ? lasso0 : cl.byName.get(byConcrete[0]);
        const pumped = quadratic ? open.slice() : [...new Set([...byConcrete, ...shownA, ...(lassoB && lassoB.operations ? Object.keys(lassoB.steps || {}) : [])])].filter((n) => ints.includes(n));

        const tryAll = !quickOut.length && !pumped.length, allShown = fast || (tryAll && bounded(open, cap(8000)));
        if (allShown) out.overflow = { result: 'NONE' };
        else {

          const lasso1 = lasso.operations ? null : rest.filter(n => eligible.has(n));
          if (!(tryAll && open.length === 1)) for (const n of open) {
            if (pumped.includes(n) || !Em.vars.some((v) => v.name === n) || !mayGrow(n) || (lasso1 && lasso1.length === 1 && lasso1[0] === n)) continue;
            const l2 = lassoOf([n], cap(3000)); if (l2.operations) for (const x of Object.keys(l2.steps || {})) if (ints.includes(x) && !pumped.includes(x)) pumped.push(x); }
          const notShown = tryAll && open.length === 1 ? open.slice() : open.filter((n) => !pumped.includes(n) && !bounded([n], cap(8000)));
          const unb = ints.filter((n) => quickOut.includes(n) || pumped.includes(n) || notShown.includes(n));
          if (!unb.length) out.overflow = { result: 'NONE' };
          else {
            out.overflow = { result: 'NOT_EXCLUDED', unbounded: unb };
            // an integer that no lasso pumped and whose bound was not shown in the time of the part: more time may show it
            const inTime = notShown.filter((n) => !pumped.includes(n) && !quickOut.includes(n));
            if (inTime.length) out.overflow.notShownInTime = { integers: inTime, ms: cap(8000), meaning: 'no repetition that makes them grow was found, and their bound was not shown within ' + cap(8000) + ' ms each: a --timeout longer than 120 s gives this part more time by the same ratio (prove --timeout ' + Math.min(3600, Math.max(240, 2 * Math.ceil(timeoutMs / 1000))) + ')' };
            // theme 9 of math/: at least how many operations before an integer goes past SAFE (shown by the SMT)
            const least = {};
            for (const n of unb) { const x = g[n]; if (!x) continue; if (x.kMax === 0n) { least[n] = 'never above +(2^53-1): no transition makes it greater than ' + x.start + ' (shown by the SMT); below -(2^53-1) not shown (the growth is measured upwards only)'; continue; }
              const need = BigInt(SAFE) - x.start; least[n] = need <= 0n ? '0' : String((need + L * x.kMax - 1n) / (L * x.kMax)); }
            if (Object.keys(least).length) out.overflow.atLeastOperations = least;
            // theme 10 of math/ (): at most how many operations reach it, by a repeatable loop that the engine confirms (found above)
            if (quadratic) out.overflow.quadraticGrowth = quadratic;
            else if (lasso.operations) out.overflow.atMostOperations = lasso; else out.overflow.atMostNotShown = lasso.why;
          }
        }
        step('BOUNDED', { all: out.overflow.result === 'NONE' });
        }
      }
    } else if (r.result === 'FAILS') {
      let cx = witnessOf(r), rp0 = cx ? replay(engineFactory, M, r.slotE || Em, cx) : null;
      if (!rp0 || !rp0.failed) { cx = counterexample(engineFactory, Em, depth, { timeoutMs, solver: 'own' }); rp0 = null; }
      step('TRACE', { found: !!cx });
      if (cx && cx.from === 'ic3ia') out.counterexample = { from: 'ic3ia', microSteps: cx.depth + 1, meaning: 'the real path IC3ia found, replayed on V53 (not unrolled again)' };
      if (cx) { const rp = rp0 || replay(engineFactory, M, (cx.from === 'ic3ia' && r.slotE) || Em, cx); out.replay = rp.steps; if (rp.failed) { out.code = rp.code; out.message = rp.message; } step('REPLAYED', { failed: !!rp.failed }); }
    } else { step('BUDGET'); out.why = r.why; if (r.stuck) out.stuck = r.stuck;
      // (adapters/prove-search.cjs): what may help, from what stuck saw (the ways of the search not used, Z3, --graph, more time)
      if (out.stuck) { try { const cur = require('./ic3ia.cjs').searchNow(); out.stuck.try = require('./prove-search.cjs').guide(out.stuck, { M, used: (cur && cur.names) || [], timeoutMs, z3: z3version(), leaves: M.states.filter((s) => s.leaf).length }); const sr = require('./prove-search.cjs').selfRestart(out.stuck, M); if (sr) { out.stuck.selfRestart = sr; out.stuck.next = (out.stuck.next || []).filter((x) => !/micro#/.test(x)).concat(['a clause over micro was learned value after value: ' + (sr.transitions.length ? 'the timers that start themselves again on their timeout (' + sr.transitions.map((t) => t.transition + (t.counter ? ' counting ' + t.counter : '')).join(', ') + ')' : 'timeouts within one advance') + ' are checked against the 1000 micro-steps one value at a time (stuck.selfRestart)']); } } catch (e) { out.stuck.try = []; } } }
    }
  } catch (e) { if (e.code === 'STATE_MODEL_MISMATCH') throw e; if (m.isIn('Running')) step('ERROR'); throw e; }
  const answer = { Proved: 'PROVED', Fails: 'FAILS', NotConfirmed: 'NOT_CONFIRMED', BeyondDepth: 'FAILS_BEYOND_DEPTH', NotCertified: 'NOT_CERTIFIED', Unknown: 'UNKNOWN' }[m.state];
  if (!answer) throw Object.assign(new Error('STATE_MODEL_MISMATCH: ProveRun ended in ' + m.state), { code: 'STATE_MODEL_MISMATCH' });
  out.result = answer; if (answer === 'NOT_CERTIFIED') out.why = 'the invariant the solver found did not pass the three checks (an error of the solver): nothing is proved';
  if (out.budget && out.overflow) out.budget.afterMs = Date.now() - t0 - out.budget.mainMs; // the overflow and the parts after the main proof
  out.reals = Em.hasReal; out.evaluations = ev; out.ms = Date.now() - t0; return out;
}



// (C-160, math/SML_C_BigStep_Shortcuts.lean preIn_big, prv04b_big, quick_big, static_big): with --search big-step the invariant I
// holds where the machine stops; inside a chain (before an automatic transition of a leaf entered by the step) only the variables a ring
// before may have written differ from the stop the chain began at (C-158's box loosen W b: W any safe integer, the rest as at the start,

function prove(M, engineFactory, opts = {}) {
  const tStart = Date.now();
  const normOpts = {
    solver: 'own',
    ...opts,
    onPhase1: opts.onPhase1Proved || opts.onPhase1 || null,
    stallProbe: opts.disableStallProbe !== undefined ? !opts.disableStallProbe : (opts.stallProbe !== undefined ? opts.stallProbe : true),
  };
  let out = proveCore(M, engineFactory, normOpts);
  // Closed-loop onStuck hook (synchronous callback returning extra invariant candidates)
  if (out.result === 'UNKNOWN' && typeof opts.onStuck === 'function' && out.stuck) {
    const extra = opts.onStuck(out.stuck);
    if (Array.isArray(extra) && extra.length) {
      const merged = [...(opts.candidates || []), ...extra];
      out = proveCore(M, engineFactory, { ...normOpts, candidates: merged });
    }
  }
  // Phase 3: Automatic escalation to external Z3 CLI only when pure-JS `own` returns UNKNOWN
  if (out.result === 'UNKNOWN' && opts.escalateZ3 && normOpts.solver === 'own') {
    let ver = null;
    try { ver = z3version(opts.z3); } catch { ver = null; }
    if (!ver) {
      out.escalation = { tried: false, reason: 'Z3_NOT_FOUND' };
    } else {
      const esc = proveCore(M, engineFactory, { ...normOpts, solver: 'z3' });
      esc.escalation = { tried: true, solver: 'z3', z3Version: ver, from: 'UNKNOWN' };
      out = esc;
    }
  }
  if (!out.invariantParts && out.certificate && Array.isArray(out.certificate.invariantParts)) {
    out.invariantParts = out.certificate.invariantParts;
  }
  if (!out.invariant && out.certificate && out.certificate.invariant) {
    out.invariant = out.certificate.invariant;
  }

  return finishProve(M, engineFactory, opts, out, tStart);
}

// after the main proof, for prove and proveAsync alike (before: proveAsync had none of it, and a model whose expression leaves the safe
// integers of V53 was PROVED, overflow NONE there while prove said FAILS): the second proof of the overflow (expressions), the bounded
// search in binary64 of a model with reals, and PROVED_EXACT_REALS
function finishProve(M, engineFactory, opts, out, tStart) {
  if (out.result==='PROVED' && out.overflow?.result==='NOT_EXCLUDED' &&
      engineFactory.compilation?.ir && !out.reals && !opts.skipOverflow && opts.integerWitness!==false) {
    // Generated automatic chains can require a longer concrete replay.
    const budget=M.transitions.some(t=>t.triggerKind==='auto') ? 1400 : 250;
    const deadline=Math.min(tStart+(opts.timeoutMs??120000),Date.now()+budget);
    if (Date.now()<deadline) {
      const witness=require('./integer-witness.cjs').integerWitness(M,engineFactory,deadline);
      if (witness) Object.assign(out.overflow,{result:'FOUND',witness});
      out.ms=Date.now()-tStart;
    }
  }
  if (out.overflow?.notShownInTime) {
    out.overflow.pendingWrites = require('./integer-sites.cjs').integerSites(M, out.overflow);
  }
  // A missing measurement is distinct from zero queries or refinements.
  if (!out.telemetry) {
    const stats = out.ic3ia;
    out.telemetry = {
      queries: out.queries ?? stats?.queries ?? null,
      frames: out.frames ?? stats?.frames ?? null,
      preds: out.predicates ?? stats?.preds ?? null,
      refines: out.refines ?? stats?.refines ?? null,
      itpUsed: out.interpolation?.used ?? stats?.itpUsed ?? null,
    };
  }
  if (out.result==='PROVED' && ['NONE','NOT_EXCLUDED'].includes(out.overflow?.result) &&
      engineFactory.compilation?.ir && !out.reals && !opts.skipOverflow) {
    const deadline=tStart+(opts.timeoutMs??120000);
    if (Date.now()<deadline) {
      const lemma=require('./integer-lattice.cjs').integerLattice(M,deadline) ||
        require('./integer-box.cjs').integerBox(M,deadline) ||
        require('./integer-inputs.cjs').integerInputs(M,deadline);
      if (lemma) out.overflow={result:'NONE',lemma,
        expressions:lemma.kind==='INTEGER_INPUTS'
          ? 'Inductive integer bounds checked for every safe input and event argument.'
          : lemma.kind==='INTEGER_BOX'
          ? 'All integer operations checked by induction over independent intervals.'
          : 'All integer operations checked by induction over a common integer parameter.'};
    }
  }
  if (out.result === 'PROVED' && out.overflow && out.overflow.result === 'NONE' && !out.overflow.lemma) {
    const { timeoutMs = 120000, depth = 30, z3, solver = 'own' } = opts, t0 = Date.now(), ms = Math.max(0, Math.min(timeoutMs, capOf(timeoutMs)(30000), tStart + timeoutMs - t0));
    // (① (a)(b)): the inputs, the arguments and the time as V53 takes them (safeIn), as for the values kept
    let Ex = null; try { Ex = encoder(M, { math: false, safeIn: true }); } catch (e) { if (!(e instanceof Unsupported)) throw e; }
    let res = 'UNKNOWN';
    // (C-154): not with big-step (the invariant is not one of every micro-step start)
    if (Ex && staticExprsInSafe(M, partsAtEveryBoundary(M, [...((out.certificate && out.certificate.invariantParts) || []), ...(out.rangeParts || [])], Ex.bigStep), SAFE)) { /* (C-160 static_big) */
      res = 'PROVED';
    } else if (Ex && ms > 0 && envSet('SML_OVF_ONESTEP') !== '0' && out.certificate && (Ex.bigStep ? partsAtEveryBoundary(M, out.certificate.invariantParts || [], true).length : out.certificate.invariant) && (() => {
      // (P3, Q_prove全体の時間_調査.md 4): every node within +-SAFE by one step from the invariant just proved (ic3ia.cjs oneStepSafe):
      // one question per operation, no IC3ia. Under big-step only the parts at every boundary. Half the time at most; IC3ia below otherwise
      const bp = Ex.bigStep ? partsAtEveryBoundary(M, out.certificate.invariantParts || [], true) : null, inv = bp ? (bp.length === 1 ? bp[0] : '(and ' + bp.join(' ') + ')') : out.certificate.invariant;
      const o1 = require('./ic3ia.cjs').oneStepSafe(Ex, M, inv, { deadline: t0 + Math.ceil(ms / 2) }); Object.defineProperty(out, 'oneStep', { value: o1, enumerable: false }); return o1.ok; })()) {
      res = 'PROVED';
    } else if (Ex && t0 + ms > Date.now()) {
      // (the overflow report, 3.4): the parts of the invariant of the first proof are candidates of Houdini here (kept only when
      // this encoding shows them at every start and by every step); the answer is still IC3ia's, with its certificate
      if (solver === 'own') { const { ic3prove } = require('./ic3ia.cjs'); try { res = ic3prove(Ex, M, { deadline: t0 + ms, candidates: [...new Set([...((out.certificate && out.certificate.invariantParts) || []), ...(out.timeLemmas || []), ...(out.boundCands || [])])] }).result; } catch (e) { res = 'UNKNOWN'; } }
      else { const r = z3run(horn(Ex), { timeoutMs: Math.max(1, t0 + ms - Date.now()), ...(z3 ? { z3 } : {}) }); res = /^sat/.test(r.out) ? 'PROVED' : /^unsat/.test(r.out) ? 'FAILS' : 'UNKNOWN'; }
    }
    if (res === 'PROVED') out.overflow = { result: 'NONE', expressions: 'checked: every arithmetic node of the model stays within +-(2^53-1), for every value of the arguments and inputs V53 takes (an int or a duration within +-(2^53-1)) and every time up to 2^53-1 us (the end of the clock is not counted: clock)' };
    else {
      let rp = null;
      if (res === 'FAILS') { const cx = counterexample(engineFactory, Ex, depth, { timeoutMs: ms, solver, ...(z3 ? { z3 } : {}) }); if (cx) rp = replay(engineFactory, M, Ex, cx); }
      // an operation of the model fails in V53: the answer is FAILS (the operations replayed), whatever the integers of mathematics say
      if (rp && rp.failed) Object.assign(out, { result: 'FAILS', replay: rp.steps, code: rp.code, message: rp.message, overflow: { result: 'FOUND', expressions: 'an expression leaves the safe integers of V53 on the operations of replay (a runtime error of V53); with the integers of mathematics no operation fails' } });
      else out.overflow = { result: 'NOT_EXCLUDED', unbounded: [], expressions: Ex ? (res === 'FAILS' ? 'the solver says an expression may leave the safe integers; no path that V53 repeats was found' : (ms > 0 ? 'not shown within ' + ms + ' ms that every arithmetic node stays within +-(2^53-1)' : 'not asked: the --timeout was used by the proof before (a longer --timeout gives this part time)')) : 'the model cannot be encoded with the safe integers' };
    }
  }
  const realCandidates = out.certificate?.invariantParts || [];
  if (out.certificate) delete out.certificate.invariantParts; // only for the second proof above (the text is in invariant)
  // (math C-38): a model with reals that is not shown to fail: a bounded search in binary64 (Z3), replayed on V53 (FAILS only then)
  const hasReal = require('./uses-reals.cjs');
  if (out.result !== 'FAILS' && out.result !== 'NOT_SUPPORTED' && opts.binary64 !== false && hasReal(M)) {
    const { timeoutMs = 120000, z3 } = opts, b = binary64Search(engineFactory, M, { K: opts.binary64Steps || 40, timeoutMs: Math.min(20000, Math.max(2000, Math.ceil(timeoutMs / 6))), z3 });
    if (b && b.found) Object.assign(out, { result: 'FAILS', replay: b.replay, code: b.code, message: b.message, binary64: { found: true, microSteps: b.depth + 1, meaning: 'a failure of the model with its reals in binary64 (IEEE 754, as V53 computes them), found by a bounded search with Z3 and replayed on V53; with the reals taken exactly it does not fail there' } });
    else if (b) out.binary64 = { found: false, ...(b.notRun ? { notRun: b.notRun } : { microSteps: b.steps }), ...(b.why ? { why: b.why } : {}), meaning: b.notRun ? 'the bounded search in binary64 was not run: ' + b.notRun : 'no failure in binary64 within ' + b.steps + ' micro-steps (a bounded search with Z3, not a proof)' };
    else out.binary64 = { found: false, notRun: 'Z3 is not installed (the search in binary64 needs it)' };
  }
  if (out.result === 'PROVED' && out.reals && out.overflow?.result === 'NONE' &&
      opts.realInterval !== false && opts.binary64 !== false && hasReal(M)) {
    const end = Math.min(tStart + (opts.timeoutMs ?? 120000), Date.now() + 8000);
    const box = opts.binary64Box === true && engineFactory.compilation?.ir
      ? require('./binary64-box.cjs').certifyBox(M, end) : null;
    out.realInterval = box || require('./real-interval.cjs').certifyB64(M, realCandidates, end);
    out.ms = Date.now() - tStart;
    if (out.realInterval.status === 'CERTIFIED_BINARY64') return out;
  }
  if (out.result === 'PROVED' && out.reals) Object.assign(out, { result: 'PROVED_EXACT_REALS', why: 'proved with the reals of the model taken exactly; V53 computes them in binary64 (IEEE 754, sin/cos/tan/pow as the platform gives them), where a comparison may go the other way: not a proof of the model in V53 (math OP-93)' });
  return out;
}

// the functions of the model only the own SMT takes (sqrt, sin, cos, tan, pow but with a constant exponent 0..4 or -4..-1)
function ownOnlyOf(M, Em) {
  const out = new Set(), seen = new Set();
  const small = (e) => { const c = Em.constOf(e); return c && c.d === 1n && c.n >= -4n && c.n <= 4n; };
  const walk = (x) => { if (!x || typeof x !== 'object' || seen.has(x)) return; seen.add(x);
    if (x.kind === 'CallExpression' && (['sqrt', 'sin', 'cos', 'tan'].includes(x.callee) || (x.callee === 'pow' && !(x.args && small(x.args[1]))))) out.add(x.callee);
    for (const v of Object.values(x)) walk(v); };
  walk(M); return [...out].sort();
}
function proveCore(M, engineFactory, { timeoutMs = 120000, depth = 30, z3, solver = 'own', skipOverflow = false, stallProbe = true, onPhase1 = null, concreteLassoMs = 400, candidates = null, ablation = null } = {}) {
  const opt = { timeoutMs, ...(z3 ? { z3 } : {}) };
  let Em; try { Em = encoder(M, { math: true }); } catch (e) { if (e instanceof Unsupported) return { result: 'NOT_SUPPORTED', why: e.detail, model: M.name }; throw e; }
  const ev = evaluationBound(M);
  if (!(ev.bound <= ev.limit)) return { result: 'NOT_SUPPORTED', model: M.name, evaluations: ev, why: 'the limit of the evaluations of one operation (RESOURCE_EVALUATIONS, ' + ev.limit + ') cannot be ruled out: the bound of the nodes one operation may evaluate is ' + ev.bound };
  if (solver === 'own') return proveOwn(M, engineFactory, Em, ev, { timeoutMs, depth, skipOverflow, stallProbe, onPhase1, concreteLassoMs, candidates, ablation });
  // Z3 has no sqrt, sin, cos, tan or pow: such a model is proved by the own SMT only
  { const oo = ownOnlyOf(M, Em); if (oo.length) return { result: 'NOT_SUPPORTED', model: M.name, why: 'the function ' + oo.join(', ') + ' with Z3 (Z3 has no such function); the own solver takes it: prove --solver own' }; }
  // (SOLVER-03): the short search for an automatic loop first, as with the own solver
  { const t1 = Date.now(), lp = autoLoop(engineFactory, M, Em, { deadline: t1 + Math.min(5000, Math.ceil(timeoutMs / 10)), solver: 'z3', z3 });
    if (lp) return { model: M.name, solver: z3version(z3), result: 'FAILS', replay: lp.steps, code: lp.code, message: lp.message, loop: loopOf(lp), reals: Em.hasReal, evaluations: ev, ms: Date.now() - t1 }; }
  const t0 = Date.now(), r = z3run(horn(Em), opt), out = { model: M.name, solver: z3version(z3), ms: 0 };
  if (/^sat/.test(r.out)) {
    out.result = 'PROVED';
    // (b): the safe integers of V53 apart: is every integer kept within +-(2^53-1)? A bound the solver finds says NONE; a counter that
    // grows has no bound it can show (its counterexample would be about 9e15 operations long): named, as not excluded
    const ints = [...Em.vars, ...Em.inputs].filter((v) => v.type === 'int' || v.type === 'duration').map((v) => v.name), beyond = (s, n) => '(or (> ' + s[n] + ' ' + SAFE + ') (< ' + s[n] + ' (- ' + SAFE + ')))';
    const bopt = { ...opt, timeoutMs: Math.min(opt.timeoutMs, capOf(opt.timeoutMs)(8000)) }, bounded = (names) => names.length === 0 || /^sat/.test(z3run(horn(Em, (s) => or(names.map((n) => beyond(s, n)))), bopt).out);
    if (bounded(ints)) out.overflow = { result: 'NONE' };
    else out.overflow = { result: 'NOT_EXCLUDED', unbounded: ints.length === 1 ? ints.slice() : ints.filter((n) => !bounded([n])) };
  } else if (/^unsat/.test(r.out)) {
    const cx = counterexample(engineFactory, Em, depth, opt);
    if (!cx) out.result = 'FAILS_BEYOND_DEPTH'; else { const rp = replay(engineFactory, M, Em, cx); out.replay = rp.steps; out.result = rp.failed ? 'FAILS' : 'NOT_CONFIRMED'; if (rp.failed) { out.code = rp.code; out.message = rp.message; } }
  } else { out.result = 'UNKNOWN'; out.why = (r.out + ' ' + r.err).trim().slice(0, 300);
    // Z3 tells nothing of where its search was: its time and its answer only (the breakdown is of the own solver, --solver own)
    out.stuck = { solver: 'z3', ms: Date.now() - t0, answer: (r.out.trim().split('\n')[0] || 'no answer (the time limit)').slice(0, 120), meaning: 'Z3 gives no breakdown of its search: its time and its answer only; --solver own gives where the search was', try: [{ change: { solver: 'own' }, why: 'the own solver (IC3ia) searches another way, and when it stops says where (stuck) and what may help' }] }; }
  out.reals = Em.hasReal; out.evaluations = ev; out.ms = Date.now() - t0; return out; }


const PROPERTY_KINDS_PROVED = ['invariant', 'event_response', 'forbidden_transition', 'preserve_until'];
const RESPONSE_CODES = ['OK', 'EVENT_UNHANDLED', 'EVENT_GUARD_REJECTED']; // every code of the F11.7 form

const underState = (leaf, st) => leaf === st || leaf.startsWith(st + '.');
// the value of an expression on a snapshot of V53 (the subset the encoder takes): to confirm a violation the engine shows
function evalAst(n, M, values) {
  const k = n.kind, ev = (x) => evalAst(x, M, values);
  if (k === 'Literal') { if (n.literalType === 'bool') return n.value === true || n.value === 'true'; if (n.literalType === 'string') return n.value;
    // a duration in microseconds, as V53 (before: Number('10ms') was NaN, and d != 10ms never held on the replay)
    if (n.literalType === 'duration') { if (typeof n.value === 'number' || /^\d+$/.test(String(n.value))) return Number(n.value); const m = /^(\d+)(us|ms|s|min)$/.exec(String(n.value)); return m ? Number(m[1]) * { us: 1, ms: 1000, s: 1000000, min: 60000000 }[m[2]] : NaN; }
    return Number(n.value); }
  if (k === 'NameExpression') { const x = n.parts[0]; if (Object.hasOwn(values, x)) return values[x]; const c = M.values.find((v) => v.name === x && v.storage === 'const'); return c ? c.initial.value : undefined; }
  if (k === 'QualifiedNameExpression') return n.parts[1];
  if (k === 'UnaryExpression') return n.operator === 'NOT' ? !ev(n.operand) : n.operator === '+' ? ev(n.operand) : -ev(n.operand);
  // the functions of V53 with their number of arguments (before: every call read two arguments as min or max, and abs(y) threw a
  // TypeError on the missing second one)
  if (k === 'CallExpression') { const A = (n.args || []).map(ev), x = A[0];
    switch (n.callee) {
      case 'min': return Math.min(...A); case 'max': return Math.max(...A); case 'abs': return Math.abs(x); case 'to_real': return x;
      case 'floor': return Math.floor(x); case 'ceil': return Math.ceil(x);
      case 'round': { const t = Math.trunc(x); return Math.abs(x - t) >= 0.5 ? t + Math.sign(x) : t; }
      case 'sqrt': return Math.sqrt(x); case 'pow': return Math.pow(x, A[1]); case 'sin': return Math.sin(x); case 'cos': return Math.cos(x); case 'tan': return Math.tan(x);
      default: return undefined; } }
  const a = ev(n.left), op = n.operator;
  if (op === 'AND') return a && ev(n.right); if (op === 'OR') return a || ev(n.right); if (op === 'XOR') return a !== ev(n.right);
  const b = ev(n.right); return { '+': a + b, '-': a - b, '*': a * b, '/': a / b, '%': a % b, '<': a < b, '<=': a <= b, '>': a > b, '>=': a >= b, '==': a === b, '!=': a !== b }[op]; }
function proveProperty(M, engineFactory, prop, { timeoutMs = 120000, depth = 30, base = null } = {}) {
  const t0 = Date.now(), out = { property: prop.id, kind: (prop.property || prop).kind, solver: 'own (IC3ia, adapters/smt)' }, p = prop.property || prop;
  const no = (why) => Object.assign(out, { result: 'NOT_SUPPORTED', why, ms: Date.now() - t0 });
  if (!PROPERTY_KINDS_PROVED.includes(p.kind)) return no('the kind ' + p.kind + ' (prove takes ' + PROPERTY_KINDS_PROVED.join(', ') + ')');
  const rq = p.require || {};
  // the fields each form needs (as validateProperty of the F11.7 kernel asks): a missing one is never read as true
  const need = { invariant: ['expression'], event_response: ['event', 'require'], forbidden_transition: ['to'], preserve_until: ['trigger', 'hold', 'release'] }[p.kind].filter((k) => p[k] === undefined || p[k] === null || (k !== 'require' && typeof p[k] !== 'string'));
  if (need.length) return no('the property has no ' + need.join(', ') + ' (a field the form needs)');
  if (p.kind === 'event_response' && !RESPONSE_CODES.includes(rq.code)) return no('require.code ' + rq.code + ' (prove takes ' + RESPONSE_CODES.join(', ') + ')');

  if (p.kind === 'forbidden_transition' && !p.event && M.timers.length) return no('forbidden_transition without an event in a model with timers (the F11.7 kernel reads the time one timer at a time; prove advances the time freely)');
  // (the report §2): without a base, the proof of the model is asked without the overflow part and with at most half the time
  // (at least 1 s), so the property keeps time of its own
  const b = base || prove(M, engineFactory, { solver: 'own', timeoutMs: Math.max(1000, Math.floor(timeoutMs / 2)), depth, skipOverflow: true });
  if (b.result !== 'PROVED' && b.result !== 'PROVED_EXACT_REALS') return Object.assign(out, { result: 'UNKNOWN', why: 'the model itself is not proved free of failures (prove: ' + b.result + '): a run may stop before the property is read', ms: Date.now() - t0 });
  // the expressions of the property, each with its inState placeholders (and, for require.expression, the values before the event)
  const X = {};
  try {
    const one = (text, ba) => (text === undefined ? null : (engineFactory.compilePropertyExpr ? engineFactory.compilePropertyExpr : (() => { throw new Unsupported('engineFactory.compilePropertyExpr is required for proveProperty'); }))(text, ba));
    if (p.kind === 'invariant') X.inv = one(p.expression);
    if (p.kind === 'event_response' || p.kind === 'forbidden_transition') X.when = one(p.when);
    if (p.kind === 'event_response') X.req = one(rq.expression, true);
    if (p.kind === 'preserve_until') { X.trigger = one(p.trigger); X.hold = one(p.hold); }
  } catch (e) { if (e instanceof Unsupported) return no(e.detail); throw e; }
  const ev = p.kind === 'preserve_until' ? p.release : p.event;
  if (ev !== undefined && !M.events.some((e) => e.name === ev)) return no('the event ' + ev + ' is not in the model');
  if (p.kind === 'event_response' && p.arguments) { const e = M.events.find((x) => x.name === p.event); for (const k of Object.keys(p.arguments)) if (!e.parameters.some((q) => q.name === k)) return no('the argument ' + p.event + '.' + k + ' is not in the model'); }
  if (p.kind === 'forbidden_transition' && !M.states.some((x) => x.name === p.to)) return no('the state ' + p.to + ' is not in the model');
  // the values of a V53 snapshot for an expression (the placeholders read on the state; before.X for require.expression)
  const vals = (x, sn, before) => ({ ...(sn.inputs || {}), ...(sn.variables || sn.values), ...Object.fromEntries((x ? x.ins : []).map(([n, st]) => [n, underState((sn.leafState || sn.state), st)])), ...Object.fromEntries(((x && x.before) || []).map((v) => ['SMLB_' + v, before && before.values[v]])) });
  const holds = (x, sn, before) => !x || evalAst(x.ast, M, vals(x, sn, before)) === true;
  const whenLit = X.when && X.when.ast.kind === 'Literal' ? (X.when.ast.value === true || X.when.ast.value === 'true') : null;
  let monitor = null;
  if (p.kind === 'event_response') monitor = { kind: 'response', event: p.event, when: X.when, args: p.arguments, before: X.req ? X.req.before : [], code: rq.code };
  if (p.kind === 'forbidden_transition') monitor = { kind: 'forbid', event: p.event, when: X.when, startCounts: !p.event && whenLit !== false };
  if (p.kind === 'preserve_until') monitor = { kind: 'preserve', release: p.release, trigger: X.trigger };
  let Em; try { Em = encoder(M, { math: true, monitor }); } catch (e) { if (e instanceof Unsupported) return no(e.detail); throw e; }
  const idle = (c) => eq(c.phase, IDLE);
  let badState, hit = null;
  try {
    if (p.kind === 'invariant') badState = (c) => and([idle(c), not(Em.onConf(X.inv, c))]);
    if (p.kind === 'event_response' && rq.code === 'OK') badState = (c) => or([c['rej~'], ...(rq.state ? [and([idle(c), c['mon~'], not(Em.inLeaf(c, rq.state))])] : []), ...(X.req ? [and([idle(c), c['mon~'], not(Em.onConf(X.req, c))])] : [])]);
    // a rejection required: broken when the event is accepted (mon~ at the commit), rejected with the other code, or rejected with
    // this code where require.state or require.expression is false on the configuration (the committed one, unchanged by the rejection)
    if (p.kind === 'event_response' && rq.code !== 'OK') { const un = rq.code === 'EVENT_UNHANDLED';
      badState = (c) => or([and([idle(c), c['mon~']]), and([c['rej~'], un ? not(c['rk~']) : c['rk~']]), ...(rq.state ? [and([c['rej~'], not(Em.inLeaf(c, rq.state))])] : []), ...(X.req ? [and([c['rej~'], not(Em.onConf(X.req, c))])] : [])]); }
    if (p.kind === 'forbidden_transition') badState = (c) => and([idle(c), c['mon~'], Em.inLeaf(c, p.to)]);
    if (p.kind === 'preserve_until') badState = (c) => and([idle(c), c['act~'], not(Em.onConf(X.hold, c))]);
    if (p.kind !== 'invariant') hit = p.kind === 'preserve_until' ? (c) => and([idle(c), c['act~']]) : p.kind === 'event_response' && rq.code !== 'OK' ? (c) => or([and([idle(c), c['mon~']]), c['rej~']]) : (c) => and([idle(c), c['mon~']]);
    badState(Em.conf('chk')); if (hit) hit(Em.conf('chk'));
  } catch (e) { if (e instanceof Unsupported) return no(e.detail); throw e; }
  // V53 reads the property on the operations of a path, as the F11.7 kernel reads its edges: the step where it breaks, and the hits
  const R = (steps) => {
    const S = engineFactory.createSession(); let before = null, act = false, broken = null, hits = 0;
    for (const st of steps) {
      const x = st.op === 'start' ? S.start(st.inputs) : st.op === 'dispatch' ? S.dispatch(st.event, st.args, st.inputs) : st.op === 'setInputs' ? S.setInputs(st.inputs) : S.advance(st.d); const sn = S.snapshot(), b0 = before;
      if (p.kind === 'invariant' && x.ok && !holds(X.inv, sn) && !broken) broken = { step: st, state: (sn.leafState || sn.state) };
      if (p.kind === 'event_response' && st.op === 'dispatch' && st.event === p.event && b0 && holds(X.when, b0) && Object.entries(p.arguments || {}).every(([k, v]) => st.args && st.args[k] === v)) {
        hits++; const okHere = x.code === (rq.code || 'OK') && (!rq.state || underState((sn.leafState || sn.state), rq.state)) && holds(X.req, sn, b0); if (!okHere && !broken) broken = { step: st, code: x.code, state: (sn.leafState || sn.state) }; }
      if (p.kind === 'forbidden_transition') {
        if (st.op === 'start') { if (!p.event && x.ok && underState((sn.leafState || sn.state), p.to) && whenLit !== false && !broken) broken = { step: st, state: (sn.leafState || sn.state), start: true }; }
        else if (b0 && x.code === 'OK' && (p.event ? st.op === 'dispatch' && st.event === p.event : st.op !== 'advance') && holds(X.when, b0)) { hits++; if (underState((sn.leafState || sn.state), p.to) && !broken) broken = { step: st, state: (sn.leafState || sn.state) }; } }
      if (p.kind === 'preserve_until' && (x.ok || x.rejected)) {
        const rel = st.op === 'dispatch' && st.event === p.release && x.code === 'OK'; act = (act && !rel) || holds(X.trigger, sn);
        if (act) { hits++; if (!holds(X.hold, sn) && !broken) broken = { step: st, state: (sn.leafState || sn.state) }; } }
      before = sn; }
    return { broken, hits }; };
  const { ic3prove } = require('./ic3ia.cjs');
  let r; try { r = ic3prove(Em, M, { deadline: t0 + timeoutMs, bad: badState }); } catch (e) { if (e && e.why !== undefined) return Object.assign(out, { result: 'UNKNOWN', why: e.why, ms: Date.now() - t0 }); throw e; }
  if (r.result === 'PROVED') {
    const c = r.cert || {}; const ok = c.init && c.step && c.safe;
    Object.assign(out, ok ? { result: 'PROVED', certificate: { init: c.init, step: c.step, safe: c.safe, independent: c.independent } } : { result: 'NOT_CERTIFIED', why: 'the invariant the solver found did not pass the three checks: nothing is proved' });

    if (out.result === 'PROVED' && hit) {
      const left = () => Math.max(1000, t0 + timeoutMs - Date.now());
      const witness = (q) => { const cx = counterexample(engineFactory, Em, depth, { timeoutMs: left(), solver: 'own' }, q); if (!cx) return null; const rp = replay(engineFactory, M, Em, cx); return rp.failed ? null : rp.steps; };
      const absent = (q) => { try { return ic3prove(Em, M, { deadline: Date.now() + left(), bad: q }).result === 'PROVED'; } catch (e) { return false; } };
      if (p.kind === 'forbidden_transition' && X.when) { const wq = (cc) => and([idle(cc), Em.onConf(X.when, cc)]);
        if (!witness(wq) && absent(wq)) { Object.assign(out, { result: 'VACUOUS', vacuous: true, why: 'the situation of when is reached in no run (proved): WHEN_UNREACHABLE' }); out.reals = Em.hasReal; out.ms = Date.now() - t0; return out; } }
      const w = witness(hit), seen = !!w && R(w).hits > 0;
      if (seen) out.witness = w;
      else if (absent(hit)) { out.vacuous = true; if (p.vacuity !== 'allow') Object.assign(out, { result: 'VACUOUS', why: p.kind === 'preserve_until' ? 'the trigger is met in no run (proved): the property says nothing' : 'the antecedent (the operation under its condition) is met in no run (proved): the property says nothing' }); }
      else out.vacuity = 'not decided: no run meeting the antecedent was found within ' + depth + ' micro-steps, and its absence was not proved';
    }
  } else if (r.result === 'FAILS') {
    // the path of IC3ia first, when V53 shows the property broken on it; else the unrolling as before
    let cx = witnessOf(r); if (cx && !R(replay(engineFactory, M, Em, cx).steps).broken) cx = null;
    if (!cx) cx = counterexample(engineFactory, Em, depth, { timeoutMs, solver: 'own' }, badState);
    if (!cx) Object.assign(out, { result: 'FAILS_BEYOND_DEPTH', why: 'the solver says the property can be broken, but no path of at most ' + depth + ' micro-steps was found' });
    else {
      const rp = replay(engineFactory, M, Em, cx), { broken } = R(rp.steps);
      out.replay = rp.steps;
      if (broken && broken.start && X.when && whenLit === null) Object.assign(out, { result: 'UNKNOWN', why: 'P4_START_ENTRY_WHEN_UNDEFINED: the start ends inside ' + p.to + ', and when cannot be read before the start (as the F11.7 kernel says)' });
      else if (broken) Object.assign(out, { result: 'FAILS', violation: broken }); else Object.assign(out, { result: 'NOT_CONFIRMED', why: 'the path the solver found does not break the property in V53' });
    }
  } else Object.assign(out, { result: 'UNKNOWN', why: r.why || r.result });
  out.reals = Em.hasReal; out.ms = Date.now() - t0;
  if (out.result === 'PROVED' && out.reals) Object.assign(out, { result: 'PROVED_EXACT_REALS', why: 'the property holds with the reals taken exactly; V53 computes them in binary64: not a proof in V53 (math OP-93)' });
  return out; }


const EXPRESSIONS = Object.freeze({
  taken: { operators: ['+', '-', '-x (unary)', '==', '!=', '<', '<=', '>', '>=', 'AND', 'OR', 'XOR', 'NOT', '+x (unary)', '* (a product; of two variables by the lemmas of the own SMT)', '/ of reals (by a variable too; by 0 EVAL_DIV_ZERO)', '% of ints (by a variable too; by 0 EVAL_DIV_ZERO)'], functions: ['min(a, b)', 'max(a, b)', 'abs(x)', 'to_real(x)', 'floor(x)', 'ceil(x)', 'round(x)', 'pow(x, y) (y in 0..4 or -4..-1 or 1/2, 3/2 written out; otherwise by the axiom x > 0 -> pow > 0 and enclosures at points)', 'sqrt(x) (y >= 0, y * y = x)', 'sin(x)', 'cos(x)', 'tan(x) (by axioms true of the functions and enclosures at points; not in binary64)'] },
  notTaken: { operators: [], functions: [] },
  meaning: 'a model that uses one of notTaken in a guard, an action, an invariant or a lifecycle block gets NOT_SUPPORTED (why names it); check, test, reach and explore still take it',
});

function quickConcrete(M, engineFactory, { budgetMs = 2000, byLeaf = false } = {}) {
  const t0 = Date.now(), CS = require('./concrete-search.cjs'), sr = CS.search(engineFactory, M, { deadline: t0 + budgetMs, byLeaf });
  const concrete = { states: sr.states, depth: sr.depth, ms: sr.ms, ...(sr.complete ? { complete: true } : {}), ...(sr.valuesCut ? { valuesCut: true } : {}) };
  const unknown = (why) => ({ result: 'UNKNOWN', model: M.name, method: 'concrete', why, concrete, ms: Date.now() - t0 });
  if (!sr.found) return unknown('no failing list of operations within ' + budgetMs + ' ms');
  const reals = require('./uses-reals.cjs')(M);
  const rp = CS.replayPath(engineFactory, sr.path);
  if (!rp.failed || rp.code !== sr.code || rp.steps.length !== sr.path.length + 1 || rp.steps.slice(1,-1).some(s => !s.ok)) return unknown('the list of operations did not fail on a fresh V53 session');
  if (rp.code === 'EVAL_NON_FINITE') return unknown('V53 failed with ' + rp.code + ' (not taken: the proof is of the reals of mathematics)');
  // an integer past the safe integers of V53: the answer prove gives too (FAILS, overflow FOUND: the breadth-first search of , the
  // second proof of the overflow); the portfolio's concrete engine before gave it (A/B: ExitOv, ExitOv2)
  const ov = rp.code === 'EVAL_OVERFLOW' ? { overflow: { result: 'FOUND', expressions: 'an expression leaves the safe integers of V53 on the operations of replay (a runtime error of V53, found by the breadth-first search)' } } : {};
  return { result: 'FAILS', model: M.name, method: 'concrete', ...ov, ...(reals ? { reals, binary64:{ found:true, by:'concrete', operations:sr.path.length } } : {}), replay: rp.steps, code: rp.code, message: rp.message, concrete: { ...concrete, operations: sr.path.length, meaning: 'a failing list of operations found by a breadth-first search on V53 beside the proof (a portfolio), replayed on a fresh V53 session' }, ms: Date.now() - t0 };
}


async function proveAsync(M, engineFactory, opts = {}) {
  const tStart = Date.now();
  const maxRounds = Math.max(1, Math.min(10, Number(opts.maxOnStuckRounds) || 3));
  const normOpts = {
    solver: 'own',
    ...opts,
    onPhase1: opts.onPhase1Proved || opts.onPhase1 || null,
    stallProbe: opts.disableStallProbe !== undefined ? !opts.disableStallProbe : (opts.stallProbe !== undefined ? opts.stallProbe : true),
  };
  let candidates = Array.isArray(opts.candidates) ? [...opts.candidates] : [];
  let out = proveCore(M, engineFactory, { ...normOpts, candidates });
  let rounds = 0;
  while (out.result === 'UNKNOWN' && typeof opts.onStuck === 'function' && out.stuck && rounds < maxRounds) {
    rounds++;
    const extra = await opts.onStuck(out.stuck, { round: rounds, candidates });
    if (!Array.isArray(extra) || !extra.length) break;
    const seen = new Set(candidates);
    let added = 0;
    for (const c of extra) {
      if (typeof c === 'string' && c.trim() && !seen.has(c)) {
        seen.add(c);
        candidates.push(c);
        added++;
      }
    }
    if (!added) break;
    out = proveCore(M, engineFactory, { ...normOpts, candidates });
  }
  if (rounds > 0) out.onStuckRounds = rounds;
  if (out.result === 'UNKNOWN' && opts.escalateZ3 && normOpts.solver === 'own') {
    let ver = null;
    try { ver = z3version(opts.z3); } catch { ver = null; }
    if (!ver) {
      out.escalation = { tried: false, reason: 'Z3_NOT_FOUND' };
    } else {
      const esc = proveCore(M, engineFactory, { ...normOpts, candidates, solver: 'z3' });
      esc.escalation = { tried: true, solver: 'z3', z3Version: ver, from: 'UNKNOWN' };
      out = esc;
    }
  }
  if (!out.invariantParts && out.certificate && Array.isArray(out.certificate.invariantParts)) {
    out.invariantParts = out.certificate.invariantParts;
  }
  if (!out.invariant && out.certificate && out.certificate.invariant) {
    out.invariant = out.certificate.invariant;
  }

  finishProve(M, engineFactory, opts, out, tStart);
  if (out.proofMs === undefined) out.proofMs = Date.now() - tStart;
  return out;
}

module.exports = {
  prove, proveAsync, proveCore, proveOwn, proveSlot, proveProperty, quickConcrete,
  ownOnlyOf, capOf, evalAst, PROPERTY_KINDS_PROVED, RESPONSE_CODES, EXPRESSIONS,
};

'use strict';

function make({ Checker, parse, show, byLeaf, ranges, and, or }) {
  const walk = (n, f) => { if (!n || typeof n !== 'object') return; if (Array.isArray(n)) { n.forEach((x) => walk(x, f)); return; } f(n); for (const v of Object.values(n)) walk(v, f); };
  const topOf = (M) => { const par = new Map(M.states.map((s) => [s.name, s.parent])); return (n) => { if (n == null) return null; let x = n; while (par.get(x) != null) x = par.get(x); return x; }; };
  const inside = (n, p) => n === p || String(n).startsWith(p + '.');
  // the parts and the writers of every variable (a part, or '' for the root)
  function parts(M) {
    const top = topOf(M), comp = M.states.filter((s) => s.parent == null && !s.leaf).map((s) => s.name), writers = new Map();
    const note = (blk, who) => walk(blk, (n) => { if (n.kind === 'AssignmentStatement') { if (!writers.has(n.target)) writers.set(n.target, new Set()); writers.get(n.target).add(who); } });
    for (const s of M.states) { const t = top(s.name), who = comp.includes(t) ? t : ''; note(s.entry, who); note(s.exit, who); }
    for (const t of M.transitions) { const src = t.sourceKind === 'state' ? top(t.source) : null; note(t.action, src && comp.includes(src) ? src : ''); }
    return { comp, writers, top };
  }
  // (C-170 C2, math/SML_C_Compose_Slice.lean shared_wrong): an assignment left out of a kept block is noted in dropped: in the
  // whole model a later block of the same step reads the value written, in the slice the input has one value in the step
  const strip = (blk, keepVar, keepTimer, dropped) => { if (!blk) return blk; const sts = (blk.kind === 'Block' ? blk.statements : [blk]).filter((s) =>
    s.kind === 'AssignmentStatement' ? (keepVar(s.target) || (dropped && dropped.add(s.target) && false)) : s.kind === 'TimerStartStatement' || s.kind === 'TimerCancelStatement' ? keepTimer((s.timer || []).join('.')) : true);
    return sts.length ? { kind: 'Block', statements: sts } : null; };
  // every other part is one leaf OUT; the variables written outside p are inputs, those the slice no longer reads are left out
  const OUT = 'SLICE_OUT';
  function slice(M, p, info) {
    const { comp, writers, top } = info;
    const own = (v) => { const w = writers.get(v); return !w || (w.size === 1 && w.has(p)); };
    let values = M.values.map((v) => (v.storage === 'var' && !own(v.name) ? { ...v, storage: 'input' } : v));
    const isVar = new Set(values.filter((v) => v.storage === 'var').map((v) => v.name));
    const keepTimer = (t) => inside(t, p) || !comp.includes(top(t.slice(0, t.lastIndexOf('.'))));
    const timers = (M.timers || []).filter((t) => keepTimer(t.name));
    const other = (n) => { const t = top(n); return comp.includes(t) && t !== p; };
    const dropped = new Set();
    const states = [{ name: OUT, parent: null, leaf: true, initialChild: null, entry: null, exit: null, invariant: null }];
    for (const s of M.states) { if (other(s.name)) continue; states.push({ ...s, entry: strip(s.entry, (v) => isVar.has(v), keepTimer, dropped), exit: strip(s.exit, (v) => isVar.has(v), keepTimer, dropped) }); }
    const fold = (n) => (other(n) ? OUT : n);
    const events = [...M.events], transitions = [], seen = new Set(); let k = 0;
    for (const t of M.transitions) {
      const src = t.sourceKind === 'state' ? top(t.source) : null;
      if (src && other(t.source)) { const tg = t.target == null ? null : fold(t.target); if (tg == null || tg === OUT || seen.has(tg)) continue; seen.add(tg);
        const ev = 'SLICE_' + (k++); events.push({ name: ev, parameters: [] });
        transitions.push({ ...t, id: 'SLICE_T' + k, source: OUT, target: tg, trigger: ev, triggerKind: 'event', guard: null, action: null }); continue; }
      if (t.triggerKind === 'timeout' && !keepTimer(String(t.trigger).replace(/^timeout\(|\)$/g, ''))) continue;
      transitions.push({ ...t, target: t.target == null ? t.target : fold(t.target), action: strip(t.action, (v) => isVar.has(v), keepTimer, dropped) }); }
    const initial = other(M.initial) ? OUT : M.initial;
    // the values the slice reads or writes (the constants stay)
    const used = new Set(); walk([states, transitions], (n) => { if (n.kind === 'NameExpression' && n.parts) used.add(n.parts[0]); if (n.kind === 'AssignmentStatement') used.add(n.target); });
    values = values.filter((v) => v.storage === 'const' || used.has(v.name));
    const Ms = { ...M, name: M.name + '_' + p, initial, values, timers, states, events, transitions }; Object.defineProperty(Ms, 'dropped', { value: dropped }); return Ms;
  }
  // the lemmas of the slice on the whole model: for each leaf of the slice the rest of the lemma there, on the leaves of the whole it stands for
  function move(Es, lemmas, Eb, dropped) {
    const big = Eb.leaves, out = new Set(), sa = Es.conf('a');
    // (C-170, math/SML_C_Compose_Slice.lean): C1, a lemma that reads the target, or the phase but as phase IDLE, does not move
    // (the whole model enters p after a chain of automatic transitions or a timeout of another part, in the phase AUTO_ADV; the slice from
    // OUT in AUTO); at phase IDLE (the committed configurations, where the invariants of the states are checked) the two agree. The
    // micro-steps are kept (C1 drops them too, but Het6 needs the bounds of micro by leaf that Houdini keeps; the plain constant bound is
    // left out below). C2, no lemma of a slice that left out an assignment. SML_SLICE_C1C2=0: as before
    const c12 = (typeof process !== 'undefined' && process.env ? process.env.SML_SLICE_C1C2 : undefined) !== '0';
    // the general lemmas of the encoder (ic3ia.cjs languageCandidates, as it writes them; IDLE 0, AUTO 1, ADV 2, AUTO_ADV 3 of
    // prove-smt.cjs) hold in every model, so they move
    const idle = '(= ' + sa.phase + ' 0)';
    const ph = (k) => '(= ' + sa.phase + ' ' + k + ')', general = (c) => [
      '(=> ' + ph(0) + ' (= ' + sa.micro + ' 0))', '(=> (or ' + ph(0) + ' ' + ph(1) + ') (= ' + sa.target + ' ' + sa.time + '))', '(=> (or ' + ph(2) + ' ' + ph(3) + ') (<= ' + sa.time + ' ' + sa.target + '))'].includes(c);
    const skip = c12 ? [sa.phase, sa.target].filter(Boolean) : [];
    if (c12 && dropped && dropped.size) return []; // C2: a value written and read in one step (x from v in CxShared) is not seen by the slice
    // an upper bound of the micro-steps of one operation does not move: the slice has fewer of them (the other parts are one leaf)
    const micro = Es.conf('a').micro;
    const upper = micro ? new RegExp('\\((<=|<) ' + micro.replace(/[|#]/g, (m) => '\\' + m) + ' -?\\d+\\)|\\((>=|>) -?\\d+ ' + micro.replace(/[|#]/g, (m) => '\\' + m) + '\\)') : null;
    for (const c of lemmas) { if (upper && upper.test(c)) continue; if (!general(c) && skip.some((x) => c.split(idle).join('').includes(x))) continue; let by; try { by = byLeaf(Es, c); } catch (e) { continue; }
      const groups = new Map();
      for (const [l, rest] of by) { const n = Es.leaves[l], B = big.map((b, i) => [b, i]).filter(([b]) => (n === OUT ? !Es.leaves.includes(b) : b === n || inside(b, n))).map(([, i]) => i);
        if (!B.length) continue; const key = show(['or', ...rest]); if (!groups.has(key)) groups.set(key, []); groups.get(key).push(...B); }
      for (const [key, B] of groups) { const S = new Set(B), notS = ranges(Eb, new Set(big.map((_, i) => i).filter((i) => !S.has(i))));
        out.add(notS.length ? show(['or', ...notS, ...(key === '(or)' ? [] : [key])]) : key); } }
    return [...out];
  }
  function run(M, Em, { encoder, ic3prove, deadline, autoSlice = false }) {
    const t0 = Date.now(), info = { meaning: 'the parts of a model with no repetition, each proved alone with the others as one leaf and the variables they write as inputs; the lemmas moved to the whole model by the names of the leaves and checked there (compose-slice.cjs)' };
    const P = parts(M); if (P.comp.length < 2) return { info: { ...info, sliced: false, why: 'fewer than two composite parts at the root' } };
    // Automatic slicing has a shorter total budget. Let expensive parts use
    // spare time from cheap parts, reserving half for whole-model checks.
    const half = (deadline - t0) / 2;
    const partEnd = autoSlice ? t0 + half : deadline;
    const per = Math.max(autoSlice ? 2000 : 500, half / P.comp.length), cands = new Set(); info.parts = [];
    for (const p of P.comp) { if (Date.now() > partEnd) break; const t1 = Date.now(); let rs;
      try { const Ms = slice(M, p, P), Es = encoder(Ms, { math: true }); rs = ic3prove(Es, Ms, { deadline: Math.min(partEnd, t1 + per) });
        const moved = rs.result === 'PROVED' ? move(Es, rs.invariantParts || [], Em, Ms.dropped) : []; moved.forEach((c) => cands.add(c));
        info.parts.push({ part: p, result: rs.result, ms: Date.now() - t1, lemmas: (rs.invariantParts || []).length, moved: moved.length }); }
      catch (e) { info.parts.push({ part: p, result: 'NOT_SUPPORTED', why: String(e && (e.detail || e.message)).slice(0, 160) }); } }
    info.candidates = cands.size; if (!cands.size) return { info };
    let C, h; const t2 = Date.now();
    // the frame and the cone of compose-frame.cjs () with no class: no question is reused by shape, the rest is the same
    const F0 = { top: P.top, classOf: new Map(), members: () => [], owned: () => null, ownedIn: () => null, classes: [], kept: [], role: () => null };
    const frame = (typeof process !== 'undefined' && process.env ? process.env.SML_COMPOSE_FRAME : undefined) !== '0'; info.frame = frame;
    try { C = frame ? new (require('./compose-frame.cjs').make({ Checker, parse, show, byLeaf }).FrameChecker2)(Em, { deadline, F: F0 }) : new Checker(Em, { deadline }); h = C.houdini([...cands]); } catch (e) { if (!/compose: time|Budget|time/.test(String(e && e.message))) throw e; info.houdini = 'TIME'; return { info }; }
    info.kept = h.kept.length; info.houdini = { ms: Date.now() - t2, ...h.stats };
    const t3 = Date.now(); let c;
    try { c = C.certificate(h.kept, h.S); } catch (e) { if (!/compose: time|Budget|time/.test(String(e && e.message))) throw e; info.certificate = 'TIME'; return { kept: h.kept, info }; }
    info.certificate = { ok: c.ok, ms: Date.now() - t3 }; info.ms = Date.now() - t0;
    if (!c.ok) return { kept: h.kept, info };
    return { result: 'PROVED', invariant: and(h.kept), invariantParts: h.kept, cert: c.cert, queries: C.queries, preds: 0, lemmas: [], kept: h.kept, info };
  }
  return { parts, slice, move, run };
}
module.exports = { make };

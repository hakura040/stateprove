'use strict';


const comparison = 'Performance depends on the input. Compare verdicts and elapsed time with the default strategy.';
const OPTIONS = [
  { name: 'widen', set: { cti: { widen: true } },
    what: 'the lemma engine widens the bound of a one-variable clause it learned (exponentially, then by halves) as long as it stays inductive',
    when: 'the search learns the same clause for value after value (stuck.repeated): a counter compared with a constant, a range kept by the model',
    measured: comparison },
  { name: 'widen2', set: { cti: { widen2: true } },
    what: 'as widen, for a bound on two integer variables (a x + b y <= c: a difference, a sum, micro and a counter)',
    when: 'the search learns the same clause over two variables for value after value (stuck.repeated with two variables)',
    measured: comparison },
  { name: 'chc', set: { cti: { chc: true } },
    what: 'a question about a cube that fixes the leaf state is asked with the rules into that leaf only (the Horn clauses of each leaf)',
    when: 'a model with many leaf states where the search goes back through many transitions (stuck.transitions, stuck.leaves)',
    measured: comparison },
  { name: 'keep-leaf', set: { cti: { chc: true, keepLeaf: true } },
    what: 'chc, and the leaf literal is never dropped by the generalization (frames by leaf)',
    when: 'as chc, when the clauses learned mix the leaves (stuck.leafNumbers)',
    measured: comparison },
  { name: 'itp-weak', set: { cti: { itp: 'weak' } },
    what: 'after a blocked cube, the interpolant of one step (two parts) gives new atoms, only when the cube was not generalized',
    when: 'the search refines again and again on the same transition (pred engine)',
    measured: comparison },
  { name: 'itp-all', set: { cti: { itp: 'all' } },
    what: 'the interpolant of one step after every blocked cube',
    when: 'as itp-weak, when atoms of the model are missing (the clauses name only the leaf and constants)',
    measured: comparison },
  { name: 'order', set: { cti: { order: true } },
    what: 'the generalization tries the least frequent literals first',
    when: 'the clauses keep literals the frames rarely use',
    measured: comparison },
  { name: 'engine-pred', set: { engine: 'pred' },
    what: 'IC3ia with its set of predicates (refined from the counterexamples) instead of the lemma engine (the default since )',
    when: 'the lemma engine runs out of time on a model whose invariant is a few comparisons of the model (the predicates come from the model)',
    measured: comparison },
  { name: 'lemmas-state', set: { lemmas: ['C2'] },
    what: 'more candidates of lemmas read from the model (C2): within a state, the range of an integer (and the value of an enum or a bool) from the constants given on the way in and the constants its own transitions compare it with; Houdini keeps those that hold',
    when: 'the search learns a clause over the leaf state and an integer for value after value (stuck.repeated): the integer is kept in another range in each state',
    measured: comparison },
  { name: 'octagon', set: { lemmas: ['O3'] },
    what: 'the Octagon seeds (octagon.cjs): a forward analysis of the model in the octagon domain (x <= c, x - y <= c, x + y <= c, one octagon for each leaf, widening and narrowing) gives its bounds to Houdini as candidates: O1 (of every leaf) and O2 (of two integers at one leaf, when no operation is under way) by default, with octagon also O3 (of one integer at one leaf); Houdini keeps those that hold',
    when: 'the search learns clauses of bounds of one or two integers for value after value (stuck.repeated)',
    measured: comparison },
  { name: 'lemmas-auto', set: { lemmas: ['A2', 'A3'] },
    what: 'more candidates of lemmas read from the model (A2, A3): a leaf no timer may fire in is never in the phase of an advance with automatic transitions (A2); a leaf without an automatic transition has at most one micro-step in the automatic phase (A3)',
    when: 'the search learns a clause over the leaf state and the phase (or micro) for value after value (stuck.repeated)',
    measured: comparison },
  { name: 'farkas', set: { cti: { farkas: true } },
    what: 'when the lemma engine learns a cube of the shape of two or more before it, the atoms of the interpolant of the blocked step (Farkas sums projected by Fourier-Motzkin, any number of variables) are tried as the cube; one is taken when it is inductive',
    when: 'the search learns a clause over two or more variables of the model for value after value (stuck.repeated)',
    measured: comparison },
  { name: 'combine', set: { cti: { combine: true } },
    what: 'when the lemma engine learns a cube of the shape of two or more before it, two bounds of one variable each in it (x >= a, y >= b) are tried as one atom of their sum (x + y >= a + b; a difference when the directions differ); taken when inductive (no fresh SMT: lighter than farkas)',
    when: 'as farkas: a clause over two or more variables learned value after value',
    measured: comparison },
  { name: 'template', set: { cti: { template: true } },
    what: 'when the lemma engine learns a cube of the shape of two or more before it, the templates +-x +-y >= c over two of its variables, c from a point of the cube made weaker until the atom holds in all of it; taken when inductive (no fresh SMT)',
    when: 'as farkas: a clause over two or more variables learned value after value',
    measured: comparison },
  { name: 'guidance', set: { cti: { guidance: true } },
    what: 'global guidance (Krishnan, Vizel, Ganesh and Gurfinkel, CAV 2020): the cubes of the same shape learned at that level or below are a cluster; the cube without the atoms whose constants differ (conjecture), or the convex hull of the cluster (bounds, the affine relations of the points and the edges of their hull: several variables; subsume) is taken when it is inductive',
    when: 'as farkas: a clause over two or more variables learned value after value',
    measured: comparison },
  { name: 'accel', set: { cti: { accel: true } },
    what: 'loop acceleration: a transition on an event that stays in its leaf, moves numbers by constants (x = x + c) under a guard of linear comparisons, and is the only one of its event there, is also a step of k rounds at once (k >= 1; the guard at the first and the last round, the invariants after the first and the last); a run that uses it is replayed on V53 with the event k times; answer search.accel names the loops taken and those skipped with why',
    when: 'a failure is many rounds of a loop away (a counter to a large bound), or the search learns a clause over a counter for value after value',
    measured: comparison },
  { name: 'big-step', set: { cti: { bigStep: true } },
    what: '(the prototype report 2.1): the automatic transitions are taken in the step that leads to them: a leaf without automatic transitions commits in that step (its invariants checked there), a leaf whose automatic transitions all lead to such leaves fires one (or none) in that step; when every leaf is so, there is no step of automatic transitions of its own (fewer steps for the search to block). Not with --properties; with --lean the invariant for Lean is proved again without it',
    when: 'the search blocks many configurations in the phases of the automatic transitions (stuck.badStates in phase 1 or 3, clauses over phase and micro)',
    measured: comparison },
  { name: 'coi', set: { cti: { coi: true } },
    what: '(the COI report): the cone of influence: IC3ia first on the model without the vars and inputs no guard, invariant, time of a timer or expression that may fail (/, %, a call) reads, nor anything an assignment to one kept reads (coi.cjs); its invariant is given to IC3ia on the whole model as candidates: the answer and the certificate are always those of the whole model (answer coi: dropped, kept, reduced). Not with --properties nor with big-step',
    when: 'the model has many vars or inputs that only record (a log, a count, a mode nothing reads) and the proof spends its time on them',
    measured: comparison },
  { name: 'concrete', set: { cti: { concrete: true } },
    what: '(the evaluation report): after the short unrolling and before IC3ia, a breadth-first search on V53 itself for 1/40 of the time (1 to 3 s): each event with the values of the guards and invariants (k-1, k, k+1, 0; bool and enum all), each input set to another value, the time to the first deadline and a long advance ((limits.microsteps + 2) times the longest remaining one: a timer that starts itself again); the list of operations that fails is replayed on a fresh V53 session and is the answer (answer concrete: states, depth, ms)',
    when: 'UNKNOWN on a model that may have a failure many operations deep (a counter of retries past its bound after the earlier stages) or a timer that keeps starting itself again',
    measured: comparison },
  { name: 'compose', set: { cti: { compose: true } },
    what: 'a model whose top states make four or more parts of one shape (the same states, timers and transitions with the digits of the names taken away) is folded to three of each shape; IC3ia proves that small model, its lemmas are moved to every part of the large one, kept by a Houdini cut by the leaf a step ends in, and the certificate of the large model is checked cut by leaf (compose.cjs). Anything short of that certificate leaves the proof to IC3ia with the lemmas kept (answer compose: classes, small, candidates, kept, houdini, certificate)',
    when: 'a model with many stations, stages or channels of one shape, whose proof is UNKNOWN or slow',
    measured: comparison },
  { name: 'slot', set: { cti: { slot: true } },
    what: 'timers whose owners are apart never run together, so they share one place (run~ and dl~ of a slot, coloured as C-172: outside first, the fewest places); IC3ia searches on that encoding, its proof is moved back to the timers (a slot runs when one of its timers does, its deadline is their sum) and checked there by leaf (each unsat checked again from the record); equal deadlines in the order of the timer names (C-172 slot_tie_wrong). Not with --graph, --lean or compose: they read the encoding of the timers',
    when: 'many timers in states apart from each other (stages, stations) and the proof is slow or UNKNOWN',
    measured: comparison },
  { name: 'ice-eq', set: { cti: { iceEq: true } },
    what: 'before the search, configurations the machine reaches are sampled (paths from a start, each step a successor the SMT gives); for each place (leaf, phase) the equalities of degree 2 at most over the numbers that vary there (the null space of the table of the monomials 1, x, x y, x^2: guess and check, Sharma et al. 2013) are lemmas when inductive (an answer unknown of the SMT drops one)',
    when: 'the search learns a clause over two or more variables for value after value and no linear bound holds: a variable grows by another (y = y + x), the invariant is a polynomial',
    measured: comparison },
  { name: 'ice-tree', set: { cti: { iceTree: true } },
    what: 'before the search, a decision tree over atoms (the predicates of the search and bounds cut between the data) that keeps the reached configurations in and the bad ones out (HoIce: ICE learning, Champion, Kobayashi and Sato 2018); the SMT answers each tree with a new start, bad configuration or step that breaks it, until the tree is inductive (a lemma) or 20 rounds or a quarter of the time pass',
    when: 'the invariant needs a disjunction (one bound in one case, another in the other) that the clauses learned one value at a time do not reach',
    measured: comparison },
  { name: 'freqhorn', set: { cti: { freqhorn: true } },
    what: 'before the search, formulas drawn from the atoms of the model weighted by how often their variables occur (FreqHorn: Fedyukovich, Kaufman and Bodik 2017): per leaf, an atom or an implication of two atoms true at every reached configuration of the leaf; kept by Houdini when inductive',
    when: 'the invariant is an implication between conditions the model writes (when one holds in a state, so does the other)',
    measured: comparison },
];
const BY = new Map(OPTIONS.map((o) => [o.name, o]));

// --search NAMES: a list separated by commas; unknown names are an error that names the known ones
function parse(text) {
  if (text == null) return null;
  const names = String(text).split(',').map((x) => x.trim()).filter(Boolean), bad = names.filter((n) => !BY.has(n));
  if (!names.length || bad.length) throw Object.assign(new Error('--search takes ' + OPTIONS.map((o) => o.name).join(', ') + ' (separated by commas)' + (bad.length ? '; not known: ' + bad.join(', ') : '')), { code: 'BAD_INPUT', known: OPTIONS.map((o) => o.name) });
  return [...new Set(names)];
}
// the options of ic3prove for the names (engine, cti)
function optsOf(names) {
  const o = { cti: {}, names: [...(names || [])] }; for (const n of names || []) { const s = BY.get(n).set; if (s.engine) o.engine = s.engine; Object.assign(o.cti, s.cti || {}); if (s.lemmas) o.lemmas = [...new Set([...(o.lemmas || []), ...s.lemmas])]; }
  return o;
}
// the variables inside the comparisons (<=, <, >=, >, =) of a clause text (a flag such as run~T alone is not compared)
function compared(text) {
  const out = []; let i = 0; const t = String(text);
  const read = () => { while (t[i] === ' ') i++; if (t[i] === '(') { i++; const items = []; while (i < t.length && t[i] !== ')') { items.push(read()); while (t[i] === ' ') i++; } i++; return items; }
    if (t[i] === '|') { const j = t.indexOf('|', i + 1); const v = t.slice(i, j + 1); i = j + 1; return v; } let j = i; while (j < t.length && !' ()'.includes(t[j])) j++; const a = t.slice(i, j); i = j; return a; };
  const vars = (x) => Array.isArray(x) ? x.flatMap(vars) : /^\|/.test(x) ? [x] : [];
  const walk = (x) => { if (!Array.isArray(x)) return; if (['<=', '<', '>=', '>', '='].includes(x[0])) out.push(...vars(x)); else x.forEach(walk); };
  try { walk(read()); } catch (e) { return []; }
  return [...new Set(out)];
}
// what to try after UNKNOWN, from stuck (ic3stuck.cjs report) and the model: [{ change, why, measured }]; change is one of
// { search: NAME } (added to those used), { solver: 'z3' }, { graph: true }, { timeout: SECONDS }
function guide(stuck, { M, used = [], timeoutMs, z3 = null, leaves = 0 } = {}) {
  const out = [], on = new Set(used), add = (change, why, name) => out.push({ change, why, ...(name ? { measured: BY.get(name).measured } : {}) });
  if (!stuck) return out;
  const why = stuck.stop && stuck.stop.why, smt = stuck.stop && stuck.stop.smt;
  if ((why === 'time' || smt === 'time') && timeoutMs) add({ timeout: Math.min(3600, Math.max(2 * Math.ceil(timeoutMs / 1000), 120)) }, 'the search was stopped by the time limit, not by a failure: more time may be enough');
  // no failure and no proof within the time: the breadth-first search on V53
  if ((why === 'time' || smt === 'time') && !on.has('concrete') && BY.has('concrete')) add({ search: 'concrete' }, 'neither a failure nor a proof was found within the time: concrete searches V53 itself breadth-first for a failing list of operations (the events with the values of the guards, the inputs, the deadlines of the timers and a long advance)', 'concrete');
  // parts of one shape (the fold of compose.cjs finds a class): compose
  if ((why === 'time' || smt === 'time') && !on.has('compose') && BY.has('compose') && M && (() => { try { return !!require('./compose.cjs').fold(M); } catch { return false; } })()) add({ search: 'compose' }, 'the model has four or more parts of one shape: compose proves a model with three of each and moves its lemmas to every part (the certificate is that of the whole model)', 'compose');
  if (smt && smt !== 'time') add({ solver: 'z3' }, z3 ? 'the own SMT gave no answer to one question (' + smt + '); Z3 (' + z3 + ') decides the same formulas another way' : 'the own SMT gave no answer to one question (' + smt + '); Z3 may (not installed here: put z3 on the PATH or name it with SML_Z3, then --solver z3)');
  // widen bounds a variable of the model: a clause over the number of the leaf state only is not one it can widen
  // (A): a clause over micro (the count of micro-steps of one operation) and the clock's phase is the bound of 1000 micro-steps of
  // V53, learned per value of a counter of a timer that starts itself again (selfRestart): widen cannot learn it (measured: slower)
  const overValue = (stuck.repeated || []).find((r) => { const c = compared(r.clause); return !c.some((v) => /^\|micro#/.test(v)) && c.some((v) => !/^\|(leaf|phase)#/.test(v)); });
  if (overValue && !on.has('widen')) add({ search: 'widen' }, 'the clause ' + overValue.clause + ' was learned for ' + overValue.values + ' values one at a time: widen may learn the whole range at once', 'widen');
  if (leaves >= 4 && !on.has('chc') && !on.has('keep-leaf') && (stuck.transitions || []).length >= 2) add({ search: 'chc' }, 'the model has ' + leaves + ' leaf states and the search went back through ' + stuck.transitions.length + ' kinds of step: chc asks each question with the rules of one leaf', 'chc');
  // a clause over the leaf and an integer learned value after value: the range of the integer within each state (C2)
  const overLeaf = (stuck.repeated || []).find((r) => { const c = compared(r.clause); return c.some((v) => /^\|leaf#/.test(v)) && c.some((v) => !/^\|(leaf|phase|micro)#/.test(v)); });
  if (overLeaf && !on.has('lemmas-state')) add({ search: 'lemmas-state' }, 'the clause ' + overLeaf.clause + ' over the leaf state and an integer was learned for ' + overLeaf.values + ' values one at a time: lemmas-state gives the range of the integer within each state as a candidate', 'lemmas-state');
  // a clause over the leaf and the phase learned value after value: the phases a leaf can be in (A2, A3)
  const overPhase = (stuck.repeated || []).find((r) => { const c = compared(r.clause); return c.some((v) => /^\|leaf#/.test(v)) && c.some((v) => /^\|phase#/.test(v)); });
  if (overPhase && !on.has('lemmas-auto')) add({ search: 'lemmas-auto' }, 'the clause ' + overPhase.clause + ' over the leaf state and the phase was learned for ' + overPhase.values + ' values one at a time: lemmas-auto gives the phases and micro-steps each leaf can have as candidates', 'lemmas-auto');
  // the same clause: big-step takes the automatic transitions in the step that leads to them (fewer configurations in their phases)
  if (overPhase && !on.has('big-step') && BY.has('big-step')) add({ search: 'big-step' }, 'the clause ' + overPhase.clause + ' over the leaf state and the phase was learned for ' + overPhase.values + ' values one at a time: big-step takes the automatic transitions in the step that leads to them, so fewer configurations are in their phases', 'big-step');
  // a clause over two or more variables of the model learned value after value: the hull of the cluster or the interpolant
  // a clause over a number a loop of the model moves by a constant, learned value after value: the loop taken k rounds at once
  const loops = M && BY.has('accel') && !on.has('accel') ? require('./accel.cjs').loops(M).loops : [], moved = new Set(loops.flatMap((l) => Object.keys(l.delta)));
  const overLoop = loops.length && (stuck.repeated || []).find((r) => compared(r.clause).some((v) => moved.has(v.replace(/^\|/, '').replace(/#[^|]*\|$/, ''))));
  if (overLoop) add({ search: 'accel' }, 'the clause ' + overLoop.clause + ' over a number the loop ' + loops.map((l) => l.transition).join(', ') + ' moves by a constant was learned for ' + overLoop.values + ' values one at a time: accel takes the loop k rounds in one step', 'accel');
  const overTwo = (stuck.repeated || []).find((r) => compared(r.clause).filter((v) => !/^\|(leaf|phase|micro)#/.test(v)).length >= 2);
  if (overTwo && !on.has('guidance') && BY.has('guidance')) add({ search: 'guidance' }, 'the clause ' + overTwo.clause + ' over two or more variables was learned for ' + overTwo.values + ' values one at a time: guidance tries the hull of those clauses (one clause over several variables)', 'guidance');
  // the same clause over two or more variables: an equality of degree 2 (y grows by x) no linear clause writes
  if (overTwo && !on.has('ice-eq') && BY.has('ice-eq')) add({ search: 'ice-eq' }, 'the clause ' + overTwo.clause + ' over two or more variables was learned for ' + overTwo.values + ' values one at a time: ice-eq learns equalities of degree 2 (such as x * x + 3 x = 6 y) from configurations the machine reaches', 'ice-eq');
  if (overTwo && !on.has('farkas') && BY.has('farkas')) add({ search: 'farkas' }, 'the clause ' + overTwo.clause + ' was learned for ' + overTwo.values + ' values one at a time: farkas tries the atoms of the interpolant of the step that blocked it', 'farkas');
  if (!on.has('engine-pred') && (why === 'time' || smt === 'time')) add({ search: 'engine-pred' }, 'the lemma engine (the default) ran out of time: IC3ia with predicates searches another way', 'engine-pred');
  if (M) { const loose = [...M.values.filter((v) => v.storage === 'input'), ...M.events.flatMap((e) => e.parameters)].filter((v) => v.type === 'int' || v.type === 'duration' || v.type === 'real');
    if (!loose.length) add({ graph: true }, 'every input and argument of the model has a finite set of values (bool, enums): --graph searches every configuration and checks the graph as a certificate'); }
  return out;
}

function selfRestart(stuck, M) {
  if (!stuck || !M) return null;
  const overMicro = (stuck.repeated || []).filter((r) => compared(r.clause).some((v) => /^\|micro#/.test(v)));
  if (!overMicro.length) return null;
  const within = (src, tgt) => src === tgt || String(src).startsWith(tgt + '.');
  // the guard and the action are the trees of the parser in the model of prove (text in the model of DPP.model): both are read
  const nm = (e) => (e && e.kind === 'NameExpression' && e.parts.length === 1 ? e.parts[0] : null);
  const parts = (g) => (!g ? [] : g.kind === 'BinaryExpression' && /^(AND|and|&&)$/.test(g.operator) ? [...parts(g.left), ...parts(g.right)] : [g]);
  const counterOf = (t) => {
    if (typeof t.guard === 'string' || typeof t.action === 'string') { const g = /\b([A-Za-z_][\w.]*)\s*(<=?)\s*([A-Za-z_][\w.]*|\d+)/.exec(t.guard || ''), inc = g && new RegExp('\\b' + g[1].replace(/\./g, '\\.') + '\\s*=\\s*' + g[1].replace(/\./g, '\\.') + '\\s*\\+\\s*1\\b').test(t.action || ''); return inc ? { counter: g[1], bound: g[3] } : {}; }
    const sts = !t.action ? [] : t.action.kind === 'Block' ? t.action.statements || [] : [t.action];
    for (const p of parts(t.guard)) { if (p.kind !== 'BinaryExpression' || !['<', '<='].includes(p.operator)) continue; const c = nm(p.left); if (!c) continue;
      const k = p.right && (nm(p.right) || (p.right.kind === 'Literal' ? String(p.right.value) : null)); if (!k) continue;
      if (sts.some((st) => st.kind === 'AssignmentStatement' && st.target === c && st.expression && st.expression.kind === 'BinaryExpression' && st.expression.operator === '+' && nm(st.expression.left) === c && st.expression.right && st.expression.right.kind === 'Literal' && String(st.expression.right.value) === '1')) return { counter: c, bound: k }; }
    return {}; };
  const loops = (M.transitions || []).filter((t) => t.triggerKind === 'timeout' && t.kind !== 'internal' && within(t.source, t.target)).map((t) => ({ transition: t.id, timer: String(t.trigger).replace(/^timeout\((.*)\)$/, '$1'), ...(t.line != null ? { line: t.line } : {}), ...counterOf(t) }));
  const counted = new Set(overMicro.flatMap((r) => compared(r.clause)).filter((v) => !/^\|(leaf|micro|phase)#/.test(v)).map((v) => v.replace(/^\||#a\|$/g, '')));
  return { clauses: overMicro.map((r) => ({ clause: r.clause, values: r.values })), transitions: loops.filter((l) => !counted.size || !l.counter || counted.has(l.counter)).concat(loops.filter((l) => counted.size && l.counter && !counted.has(l.counter))),
    meaning: 'micro counts the micro-steps of one operation (V53 stops at 1000); a clause over micro learned value after value is the search showing, for each value of a counter, that the timeouts of one advance do not reach 1000 micro-steps. A transition on a timeout that enters its state again starts the timer again, so one advance can fire it again and again: each of them adds clauses per value of its counter',
    help: ['more time (--timeout): it is one clause per value, so the time grows with the bound of the counter', '--search widen does not help here (it widens clauses of one variable; measured slower)'] };
}
// the command line of a change, from the one that ran (argv of prove after the model)
function argvOf(model, change, { used = [], timeoutSecs, solver } = {}) {
  const a = ['prove', model];
  // a time given that is too short to try another way is left out (the default, 120 s); a time of 30 s or more is kept to compare
  const t = change.timeout || (timeoutSecs >= 30 ? timeoutSecs : null); if (t) a.push('--timeout', String(t));
  const s = change.solver || solver; if (s && (s !== 'own' || change.solver === 'own')) a.push('--solver', s);
  const names = change.search ? [...new Set([...used, change.search])] : used; if (names.length) a.push('--search', names.join(','));
  if (change.graph) a.push('--graph');
  return a;
}
module.exports = { OPTIONS, parse, optsOf, guide, argvOf, compared, selfRestart };

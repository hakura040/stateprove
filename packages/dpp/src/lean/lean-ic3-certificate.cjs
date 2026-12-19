'use strict';

const LG = require('./lean-gen.cjs');
const { DPP } = require('./dpp-compat.cjs');
const P = require('./dpp-compat.cjs').PROVE_COMPAT;
const { sexprs } = require('@stateprove/smt');
// A Lean name between « and » must not contain « or », a line break or another control character: such a name ends the
// quoted identifier and puts its rest into the Lean file as commands (#eval runs code when Lean checks the file)
const id = (n) => {
  const s = String(n);
  if (!s || /[«»\u0000-\u001f\u007f\u2028\u2029]/.test(s)) throw Object.assign(new Error('Invalid Lean name ' + JSON.stringify(s) + ': it must be non-empty, without «, », line breaks or control characters'), { code: 'LEAN_NAME_INVALID' });
  return '«' + s + '»';
};
const MAXI = '9007199254740991';

// ---- the invariant (SMT-LIB over the keys of the encoder) as a Lean proposition on S ----
function translate(text, M, leaves, ctx) {
  const vals = new Map(M.values.map((v) => [v.name, v]));
  const ctor = (leaf) => 'St.' + id(leaf.replace(/\./g, '_'));
  const enumNames = new Set((M.enums || []).map((e) => e.name));
  function T(e) {
    if (typeof e === 'string') {
      if (/^-?\d+$/.test(e)) return ['(' + e + ' : Int)', 'Int'];
      if (e === 'true' || e === 'false') return [e === 'true' ? 'True' : 'False', 'Prop'];
      const m = /^\|(.*)#a\|$/.exec(e); if (!m) throw new Error('atom ' + e);
      const k = m[1];
      if (k === 'leaf') return ['(leafNum s)', 'Int'];
      if (k === 'phase' || k === 'micro' || k === 'target') return [ctx[k], 'Int'];
      if (k === 'time') return [ctx.time || ('s.' + id('time')), 'Int'];
      if (/^(mon|rej|pre|rk|act|rl)~/.test(k)) throw new Error('monitor key ' + k);
      if (k.startsWith('run~')) return ['(s.' + id('t ' + k.slice(4) + ' on') + ' = true)', 'Prop'];
      if (k.startsWith('dl~')) return ['s.' + id('t ' + k.slice(3) + ' at'), 'Int'];
      const v = vals.get(k); if (!v) throw new Error('key ' + k);
      if (v.type === 'bool') return ['(s.' + id(k) + ' = true)', 'Prop'];
      if (v.type === 'int' || v.type === 'duration') return ['s.' + id(k), 'Int'];
      if (enumNames.has(v.type)) return ['(enumNum_' + v.type + ' s.' + id(k) + ')', 'Int'];
      throw new Error('type ' + v.type + ' of ' + k);
    }
    const [h, ...a] = e, args = a.map(T);
    const P_ = (xs) => xs.map((x) => { if (x[1] !== 'Prop') throw new Error('not prop ' + x[0]); return x[0]; });
    switch (h) {
      case 'and': return [a.length ? '(' + P_(args).join(' ∧ ') + ')' : 'True', 'Prop'];
      case 'or': return [a.length ? '(' + P_(args).join(' ∨ ') + ')' : 'False', 'Prop'];
      case 'not': return ['(¬' + P_(args)[0] + ')', 'Prop'];
      case '=>': return ['(' + P_(args)[0] + ' → ' + P_(args)[1] + ')', 'Prop'];
      case '=':
        if (args[0][1] === 'Prop') return ['(' + args[0][0] + ' ↔ ' + args[1][0] + ')', 'Prop'];
        if (args[0][0] === '(leafNum s)' && /^\d+$/.test(a[1])) return ['(s.st = ' + ctor(leaves[Number(a[1])]) + ')', 'Prop'];
        return ['(' + args[0][0] + ' = ' + args[1][0] + ')', 'Prop'];
      case 'distinct': return ['(' + args[0][0] + ' ≠ ' + args[1][0] + ')', 'Prop'];
      case '<=': return ['(' + args[0][0] + ' ≤ ' + args[1][0] + ')', 'Prop'];
      case '<': return ['(' + args[0][0] + ' < ' + args[1][0] + ')', 'Prop'];
      case '>=': return ['(' + args[0][0] + ' ≥ ' + args[1][0] + ')', 'Prop'];
      case '>': return ['(' + args[0][0] + ' > ' + args[1][0] + ')', 'Prop'];
      case '+': return ['(' + args.map((x) => x[0]).join(' + ') + ')', 'Int'];
      case '-': return [args.length === 1 ? '(-' + args[0][0] + ')' : '(' + args[0][0] + ' - ' + args[1][0] + ')', 'Int'];
      case '*': return ['(' + args[0][0] + ' * ' + args[1][0] + ')', 'Int'];
      case 'mod': return ['(' + args[0][0] + ' % ' + args[1][0] + ')', 'Int'];
      case 'div': return ['(' + args[0][0] + ' / ' + args[1][0] + ')', 'Int'];
      case 'ite': return ['(if ' + args[0][0] + ' then ' + args[1][0] + ' else ' + args[2][0] + ')', args[1][1]];
    }
    throw new Error('head ' + h);
  }
  const conj = [], flat = (e) => { if (Array.isArray(e) && e[0] === 'and') e.slice(1).forEach(flat); else conj.push(e); };
  flat(sexprs(text)[0]);
  return conj.map((c) => T(c)[0]).filter((c) => c !== 'True');
}

// ---- the parts of the generated Lean the proof needs ----
function shape(lean, M) {
  const evBlock = lean.slice(lean.indexOf('inductive Ev where'), lean.indexOf('deriving Repr', lean.indexOf('inductive Ev where')));
  const events = [];
  for (const line of evBlock.split('\n')) {
    const m = /^\s*\| «(.*?)»(.*)$/.exec(line); if (!m) continue;
    const binders = [...m[2].matchAll(/\((«.*?»|\w+) : (.*?)\)/g)].map((b) => ({ name: b[1].replace(/[«»]/g, ''), type: b[2] }));
    events.push({ name: m[1], binders });
  }
  const dueLine = (/let c : List \(Nat × Bool × Int\) := \[(.*)\]/.exec(lean) || [, ''])[1];
  const timers = [...dueLine.matchAll(/s\.«t ([^»]*) on»/g)].map((x) => x[1]);
  const rT = [...lean.matchAll(/^def (rT\d+) /gm)].map((x) => x[1]);
  const rA = [...lean.matchAll(/^def (rA\w*) /gm)].map((x) => x[1]);
  const autoTrivial = /def autoLoop : Nat → List S → S → Nat → Option \(S × Nat\)\n  \| _, _, s, k => some \(s, k\)\n/.test(lean);
  const initSig = (/def initWith (.*?) : Option S/.exec(lean) || [, ''])[1];
  const inits = [...initSig.matchAll(/\((«.*?»|\w+) : (.*?)\)/g)].map((b) => ({ name: b[1].replace(/[«»]/g, ''), type: b[2] }));
  const enums = (M.enums || []).map((e) => e.name);
  return { events, timers, rT, rA, autoTrivial, inits, enums, hasAdvance: events.some((e) => e.name === 'advance'), timed: /^  «time» : Int$/m.test(lean), rABody: (() => { const a = lean.indexOf('def rA (s : S)'); return a < 0 ? '' : lean.slice(a, lean.indexOf('\ndef ', a + 5)); })(), leafCtors: [...lean.slice(lean.indexOf('inductive St where'), lean.indexOf('deriving', lean.indexOf('inductive St where'))).matchAll(/\| «(.*?)»/g)].map((m) => m[1]), bools: [...lean.slice(lean.indexOf('structure S where'), lean.indexOf('deriving', lean.indexOf('structure S where'))).matchAll(/^  «(.*)» : Bool$/gm)].map((x) => x[1]), leaves: (lean.slice(lean.indexOf('inductive St where'), lean.indexOf('deriving', lean.indexOf('inductive St where'))).match(/\| /g) || []).length };
}

// the admission of one binder of an event (an argument or a patch of an input)
function binderInfo(b, i, M, evName) {
  const v = (n) => M.values.find((x) => x.name === n);
  if (b.name.startsWith('in ')) {
    const x = v(b.name.slice(3)), ty = x ? x.type : 'bool';
    return { var: 'p' + i, opt: true, adm: ty === 'duration' ? 'PatchD p' + i : ty === 'int' ? 'PatchI p' + i : null, isEnum: false };
  }
  if (b.name.startsWith('arg ')) {
    const ev = M.events.find((e) => e.name === evName), q = ev && (ev.parameters || []).find((p) => p.name === b.name.slice(4));
    const ty = q ? q.type : b.type;
    const adm = ty === 'duration' ? '(0 ≤ a' + i + ' ∧ a' + i + ' ≤ MAXI)' : ty === 'int' ? '(-MAXI ≤ a' + i + ' ∧ a' + i + ' ≤ MAXI)' : null;
    return { var: 'a' + i, opt: false, adm, isEnum: !['int', 'duration', 'bool', 'real'].includes(ty) };
  }
  return { var: 'x' + i, opt: false, adm: null, isEnum: false };
}

// the rank of a leaf along the automatic transitions (rA): the longest chain from it; a cycle is not supported
function autoRanks(sh) {
  const body = sh.rABody, edges = {};
  const blocks = body.split(/^  \| St\.«(.*?)» =>$/m);
  for (let i = 1; i < blocks.length; i += 2) edges[blocks[i]] = [...new Set([...blocks[i + 1].matchAll(/st := St\.«(.*?)»/g)].map((m) => m[1]))];
  const rank = {}, busy = new Set();
  const r = (c) => { if (c in rank) return rank[c]; if (busy.has(c)) throw new Error('automatic transitions in a cycle at ' + c); busy.add(c); let v = 0; for (const d of edges[c] || []) { if (d === c) throw new Error('an automatic transition from ' + c + ' to itself'); v = Math.max(v, r(d) + 1); } busy.delete(c); return (rank[c] = v); };
  for (const c of sh.leafCtors) r(c);
  return rank;
}

function proofText(sh, M) {
  const L = [];
  const evs = sh.events.filter((e) => e.name !== 'setInputs' && e.name !== 'advance');
  const tms = sh.timers;
  const on = (j) => 's.' + id('t ' + tms[j] + ' on'), at = (j) => 's.' + id('t ' + tms[j] + ' at');
  const rDefs = [...sh.rT, ...sh.rA].join(', ');
  L.push(`def PatchD : Option Int → Prop
  | none => True
  | some x => 0 ≤ x ∧ x ≤ MAXI
def PatchI : Option Int → Prop
  | none => True
  | some x => -MAXI ≤ x ∧ x ≤ MAXI
`);
  // Admitted
  const adm = ['def Admitted (s : S) : Ev → Prop'];
  const binds = {};
  for (const e of sh.events) {
    if (e.name === 'advance') { adm.push('  | .' + id('advance') + ' d => 0 ≤ d ∧ s.' + id('time') + ' + d ≤ MAXI'); continue; }
    const bi = e.binders.map((b, i) => binderInfo(b, i, M, e.name)); binds[e.name] = bi;
    const cs = bi.map((x) => x.adm).filter(Boolean);
    adm.push('  | .' + id(e.name) + ' ' + bi.map((x) => x.var).join(' ') + ' => ' + (cs.length ? cs.join(' ∧ ') : 'True'));
  }
  L.push(adm.join('\n') + '\n');
  const ib = sh.inits.map((b, i) => binderInfo(b, i, M, null));
  const initArgs = ib.map((x) => x.var).join(' ');
  const initBind = sh.inits.map((b, i) => '(' + ib[i].var + ' : ' + b.type + ')').join(' ');
  const initAdm = ib.map((x) => x.adm).filter(Boolean);
  L.push(`def InitAdmitted ${initBind} : Prop := ${initAdm.length ? initAdm.join(' ∧ ') : 'True'}

inductive ReachableAdmitted : S → Prop where
  | init {s : S} ${sh.inits.map((b, i) => '{' + ib[i].var + ' : ' + b.type + '}').join(' ')} : InitAdmitted ${initArgs} → initWith ${initArgs} = some s → ReachableAdmitted s
  | step {s s' : S} {e : Ev} : ReachableAdmitted s → Admitted s e → step s e = some s' → ReachableAdmitted s'

${sh.enums.map((e) => 'theorem beq_enum_' + e + ' (a b : ' + id(e) + ') : (a == b) = decide (a = b) := by\n  cases a <;> cases b <;> rfl\n').join('\n')}
theorem ite_none_eq_some {α : Type} {c : Prop} [Decidable c] {a b : α} : ((if c then none else some a) = some b) ↔ (¬c ∧ b = a) := by
  split <;> simp_all [eq_comm]

set_option hygiene false in
macro "evalh" : tactic => \`(tactic| (
  all_goals (repeat' (first
    | (simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.map_some', Option.map_none', Option.some.injEq, reduceCtorEq, smlSomeBind, smlNoneBind, ite_true, ite_false, if_true, if_false, Bool.false_eq_true, reduceIte${sh.enums.map((e) => ', beq_enum_' + e).join('')}, decide_true, decide_false, reduceCtorEq, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_true, Bool.not_false] at h)
    | (obtain ⟨rfl⟩ := h)
    | (split at h)))))

set_option hygiene false in
macro "evaln" : tactic => \`(tactic| (
  all_goals (repeat' (first
    | (simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.map_some', Option.map_none', Option.some.injEq, reduceCtorEq, smlSomeBind, smlNoneBind, ite_true, ite_false, if_true, if_false, Bool.false_eq_true, reduceIte${sh.enums.map((e) => ', beq_enum_' + e).join('')}, decide_true, decide_false, reduceCtorEq, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_true, Bool.not_false] at hn)
    | (obtain ⟨rfl⟩ := hn)
    | (split at hn)))))

set_option maxRecDepth 20000

set_option hygiene false in
macro "closea" : tactic => \`(tactic| (
  all_goals (try simp only [ite_none_eq_some, Option.some.injEq, Prod.mk.injEq] at *)
  all_goals (try obtain ⟨_, rfl, rfl⟩ := ‹¬_ ∧ _ = _ ∧ _ = _›)
  all_goals first
    | (simp_all [Inv, InvA, InvM, leafNum, MAXI, PatchD, PatchI, Admitted, InitAdmitted, ite_none_eq_some, Prod.mk.injEq, bne_iff_ne, beq_iff_eq, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] <;> first | omega | (${sh.bools.length ? sh.bools.map((b, i) => '(cases hb' + i + ' : s.' + id(b) + ')').join(' <;> ') + ' <;> ' : ''}simp_all <;> omega))
    | (simp_all [Inv, InvA, InvM, leafNum, MAXI, PatchD, PatchI, Admitted, InitAdmitted, ite_none_eq_some, Prod.mk.injEq, bne_iff_ne, beq_iff_eq, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not] <;> first | omega | (${sh.bools.length ? sh.bools.map((b, i) => '(cases hb' + i + ' : s.' + id(b) + ')').join(' <;> ') + ' <;> ' : ''}simp_all <;> omega))
    | ((try clear hi); ${sh.bools.length ? sh.bools.map((b, i) => '(cases hb' + i + ' : s.' + id(b) + ')').join(' <;> ') + ' <;> ' : ''}simp_all <;> omega)
    | ((try simp only [Inv, InvA, InvM, leafNum, hst] at hi); (try simp only [Inv, InvA, InvM, leafNum] at hi); (try simp only [Bool.not_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, decide_eq_false_iff_not] at *); ${sh.bools.length ? sh.bools.map((b, i) => '(cases hb' + i + ' : s.' + id(b) + ')').join(' <;> ') + ' <;> ' : ''}simp_all <;> omega)
    | ((try (simp only [Inv] at hi; obtain ${sh.invPat} := hi)); (try (simp only [InvA] at hi; obtain ${sh.invAPat} := hi)); (try (simp only [InvM] at hi; obtain ${sh.invMPat} := hi))
       first
        | (simp_all [Inv, InvA, InvM, leafNum, MAXI, PatchD, PatchI, Admitted, InitAdmitted, ite_none_eq_some, Prod.mk.injEq, bne_iff_ne, beq_iff_eq, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] <;> omega)
        | (simp only [Inv, InvA, InvM, leafNum, MAXI, PatchD, PatchI, Admitted, InitAdmitted, bne_iff_ne, beq_iff_eq, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at * <;> omega)
        | (simp_all [Inv, InvA, InvM, leafNum, MAXI, PatchD, PatchI, Admitted, InitAdmitted, ite_none_eq_some, Prod.mk.injEq, bne_iff_ne, beq_iff_eq, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] <;> ${sh.bools.length ? sh.bools.map((b, i) => '(cases hb' + i + ' : s.' + id(b) + ')').join(' <;> ') + ' <;> ' : ''}simp_all <;> omega)
        | (simp only [hst, reduceCtorEq, ne_eq, not_false_eq_true, not_true_eq_false, false_or, or_false, true_or, or_true, true_and, and_true, false_and, and_false, true_implies, false_implies, implies_true, Option.some.injEq, Prod.mk.injEq, Inv, InvA, InvM, leafNum, MAXI, PatchD, PatchI, Admitted, InitAdmitted, bne_iff_ne, beq_iff_eq, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at * <;> omega))))
`);
  // due
  if (tms.length) {
    const none = tms.map((_, j) => '(' + on(j) + ' = true → tg < ' + at(j) + ')').join(' ∧ ');
    const some = tms.map((_, j) => {
      const c = ['i = ' + j, 'dl = ' + at(j), on(j) + ' = true', at(j) + ' ≤ tg'];
      tms.forEach((_, u) => { if (u !== j) c.push('(' + on(u) + ' = true → ' + at(u) + ' ≤ tg → ' + at(j) + (u < j ? ' < ' : ' ≤ ') + at(u) + ')'); });
      return '(' + c.join(' ∧ ') + ')';
    }).join(' ∨\n    ');
    const pairs = []; tms.forEach((_, j) => tms.forEach((_, u) => { if (u < j) pairs.push('(by_cases c' + u + '_' + j + ' : ' + at(j) + ' < ' + at(u) + ')'); }));
    const splits = [...tms.map((_, j) => '(cases h' + j + ' : ' + on(j) + ')'), ...tms.map((_, j) => '(by_cases l' + j + ' : ' + at(j) + ' ≤ tg)'), ...pairs].join(' <;> ');
    L.push(`set_option maxHeartbeats 8000000 in
theorem due_none (s : S) (tg : Int) (h : due s tg = none) : ${none} := by
  simp only [due, List.foldl] at h
  ${splits} <;> simp_all <;> omega

set_option maxHeartbeats 8000000 in
theorem due_some (s : S) (tg : Int) (i : Nat) (dl : Int) (h : due s tg = some (i, dl)) :
    ${some} := by
  simp only [due, List.foldl] at h
  ${splits} <;> simp_all <;> omega
`);
    tms.forEach((_, j) => {
      const c = [on(j) + ' = true', at(j) + ' ≤ tg'];
      tms.forEach((_, u) => { if (u !== j) c.push('(' + on(u) + ' = true → ' + at(u) + ' ≤ tg → ' + at(j) + (u < j ? ' < ' : ' ≤ ') + at(u) + ')'); });
      const pats = tms.map((_, u) => (u === j ? '⟨-, -, hh⟩' : '⟨hu' + u + ', -⟩')).join(' | ');
      L.push(`theorem due_at_${j} (s : S) (tg x : Int) (h : due s tg = some (${j}, x)) : ${c.join(' ∧ ')} := by
  rcases due_some s tg ${j} x h with ${pats}
  all_goals first | exact hh | (exfalso; omega)
`);
    });
  }
  const autoUnfold = sh.autoTrivial ? 'autoLoop, ' : '';
  // a nontrivial autoLoop is unrolled a bounded number of times (D): the automatic chains of the model must be shorter
  const D = 0;
  const autoU = D ? ` <;> (iterate ${D} (all_goals (try (rw [autoLoop] at h; (try simp only [${sh.rA.join(', ')}] at h))); evalh))` : '';
  const stCases = (defs, extra = '') => `(cases hst : s.st <;> (try simp only [${defs}${extra}hst] at h))`;
  const S1 = (j) => '{ s with ' + id('time') + ' := ' + at(j) + ', ' + id('t ' + tms[j] + ' on') + ' := false, ' + id('t ' + tms[j] + ' at') + ' := 0 }';
  const A = !sh.autoTrivial;
  const tgOf = (x) => (sh.timed ? x + '.' + id('time') : '(0 : Int)');
  if (A) {
    const rank = autoRanks(sh);
    L.push(`@[simp] def autoRank : St → Nat
${Object.entries(rank).map(([c, r]) => '  | St.' + id(c) + ' => ' + r).join('\n')}

theorem rank_lt (t : St) : autoRank t < 1001 := by cases t <;> decide

theorem beq_st (x y : S) (h : (x == y) = true) : x.st = y.st := by
  cases x with | mk a1 => cases y with | mk b1 =>
  cases a1 <;> cases b1 <;> first | rfl | (simp only [BEq.beq] at h; contradiction) | (revert h; simp [BEq.beq]) | (revert h; exact fun h => absurd h (by intro h; cases h))

theorem elem_lt (x : S) : ∀ (l : List S), (∀ y ∈ l, autoRank x.st < autoRank y.st) → l.elem x = false := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons y l ih =>
    intro hl
    have hy := hl y List.mem_cons_self
    simp only [List.elem]
    cases hb : (x == y) with
    | true => have := beq_st x y hb; rw [this] at hy; omega
    | false => exact ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))

set_option maxHeartbeats 8000000 in
theorem auto_step (ph tg : Int) (hph : ph = 1 ∨ ph = 3) (s : S) (k : Nat) (s' : S) (k' : Nat) (hi : InvM s ph tg k)
    (h : ${sh.rA[0]} s k = some (some (s', k'))) : InvM s' ph tg k' ∧ k' = k + 1 ∧ autoRank s'.st < autoRank s.st := by
  rcases hph with rfl | rfl <;> ${stCases(sh.rA[0] + ', ')} <;> evalh <;> closea

set_option maxHeartbeats 8000000 in
theorem auto_ok (ph tg : Int) (hph : ph = 1 ∨ ph = 3) (s : S) (k : Nat) (hi : InvM s ph tg k) (h : ${sh.rA[0]} s k = none) : False := by
  rcases hph with rfl | rfl <;> ${stCases(sh.rA[0] + ', ')} <;> evalh <;> closea

theorem auto_loop (ph tg : Int) (hph : ph = 1 ∨ ph = 3) : ∀ (f : Nat) (seen : List S) (s : S) (k : Nat) (s2 : S) (k2 : Nat),
    InvM s ph tg k → (∀ x ∈ seen, autoRank s.st < autoRank x.st) → autoLoop f seen s k = some (s2, k2) →
    InvM s2 ph tg k2 ∧ ${sh.rA[0]} s2 k2 = some none ∧ k ≤ k2 := by
  intro f
  induction f with
  | zero => intro seen s k s2 k2 _ _ h; simp [autoLoop] at h
  | succ f ih =>
    intro seen s k s2 k2 hi hs h
    rw [autoLoop] at h
    cases hr : ${sh.rA[0]} s k with
    | none => simp [hr] at h
    | some o =>
      cases o with
      | none => simp only [hr, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hi, hr, Nat.le_refl _⟩
      | some p =>
        obtain ⟨s', k'⟩ := p
        obtain ⟨hi', hk', hrk⟩ := auto_step ph tg hph s k s' k' hi hr
        simp only [hr] at h
        split at h
        · simp at h
        · obtain ⟨h1, h2, h3⟩ := ih (s :: seen) s' k' s2 k2 hi' (by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hrk
            · exact Nat.lt_trans hrk (hs x hx)) h
          exact ⟨h1, h2, by omega⟩

theorem auto_noerr (ph tg : Int) (hph : ph = 1 ∨ ph = 3) : ∀ (f : Nat) (seen : List S) (s : S) (k : Nat),
    InvM s ph tg k → (∀ x ∈ seen, autoRank s.st < autoRank x.st) → autoRank s.st < f → autoLoop f seen s k = none → False := by
  intro f
  induction f with
  | zero => intro _ s _ _ _ hf _; omega
  | succ f ih =>
    intro seen s k hi hs hf h
    rw [autoLoop] at h
    cases hr : ${sh.rA[0]} s k with
    | none => exact auto_ok ph tg hph s k hi hr
    | some o =>
      cases o with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨s', k'⟩ := p
        obtain ⟨hi', hk', hrk⟩ := auto_step ph tg hph s k s' k' hi hr
        have hall : ∀ x ∈ s :: seen, autoRank s'.st < autoRank x.st := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hrk
          · exact Nat.lt_trans hrk (hs x hx)
        simp only [hr, elem_lt s' (s :: seen) hall] at h
        exact ih (s :: seen) s' k' hi' hall (by omega) h

set_option maxHeartbeats 8000000 in
theorem commit (s : S) (tg : Int) (k : Nat) (s' : S) (hi : InvM s 1 tg k) (hn : ${sh.rA[0]} s k = some none) (h : invOk s = some s') : Inv s' := by
  ${stCases('invOk, ')} <;> (try simp only [${sh.rA[0]}, hst] at hn) <;> evaln <;> evalh <;> closea

set_option maxHeartbeats 8000000 in
theorem commit_ok (s : S) (tg : Int) (k : Nat) (hi : InvM s 1 tg k) (hn : ${sh.rA[0]} s k = some none) (h : invOk s = none) : False := by
  ${stCases('invOk, ')} <;> (try simp only [${sh.rA[0]}, hst] at hn) <;> evaln <;> evalh <;> closea

set_option maxHeartbeats 8000000 in
theorem phase32 (s : S) (tg : Int) (k : Nat) (hi : InvM s 3 tg k) (hn : ${sh.rA[0]} s k = some none) : InvA s tg k := by
  (cases hst : s.st <;> (try simp only [${sh.rA[0]}, hst] at hn)) <;> evaln <;> closea

theorem post_ok (X : S) (k : Nat) (s' : S) (hi : InvM X 1 ${tgOf('X')} k)
    (h : (autoLoop 1001 [] X k).bind (fun p => invOk p.1) = some s') : Inv s' := by
  cases ha : autoLoop 1001 [] X k with
  | none => simp [ha] at h
  | some p =>
    obtain ⟨s2, k2⟩ := p
    simp only [ha, Option.bind_some] at h
    obtain ⟨h1, h2, _⟩ := auto_loop 1 _ (Or.inl rfl) 1001 [] X k s2 k2 hi (by simp) ha
    exact commit s2 _ k2 s' h1 h2 h

theorem post_noerr (X : S) (k : Nat) (hi : InvM X 1 ${tgOf('X')} k)
    (h : (autoLoop 1001 [] X k).bind (fun p => invOk p.1) = none) : False := by
  cases ha : autoLoop 1001 [] X k with
  | none => exact auto_noerr 1 _ (Or.inl rfl) 1001 [] X k hi (by simp) (rank_lt _) ha
  | some p =>
    obtain ⟨s2, k2⟩ := p
    simp only [ha, Option.bind_some] at h
    obtain ⟨h1, h2, _⟩ := auto_loop 1 _ (Or.inl rfl) 1001 [] X k s2 k2 hi (by simp) ha
    exact commit_ok s2 _ k2 h1 h2 h

theorem post_noerrR (X : S) (k : Nat) (hi : InvM X 1 ${tgOf('X')} k)
    (h : (autoLoop 1001 [] X k).bind (fun p => (invOk p.1).map some) = none) : False := by
  cases ha : autoLoop 1001 [] X k with
  | none => exact auto_noerr 1 _ (Or.inl rfl) 1001 [] X k hi (by simp) (rank_lt _) ha
  | some p =>
    obtain ⟨s2, k2⟩ := p
    simp only [ha, smlSomeBind, Option.bind_some, Option.map_eq_none'] at h
    obtain ⟨h1, h2, _⟩ := auto_loop 1 _ (Or.inl rfl) 1001 [] X k s2 k2 hi (by simp) ha
    exact commit_ok s2 _ k2 h1 h2 h

theorem post_exists (X : S) (k : Nat) (hi : InvM X 1 ${tgOf('X')} k) :
    ∃ s', (autoLoop 1001 [] X k).bind (fun p => invOk p.1) = some s' ∧ Inv s' := by
  cases hb : (autoLoop 1001 [] X k).bind (fun p => invOk p.1) with
  | none => exact (post_noerr X k hi hb).elim
  | some s' => exact ⟨s', rfl, post_ok X k s' hi hb⟩
${sh.hasAdvance ? `
theorem adv_post (s2 : S) (tg : Int) (k2 : Nat) (s3 : S) (k3 : Nat) (hi : InvM s2 3 tg k2) (h : autoLoop 1001 [] s2 k2 = some (s3, k3)) :
    InvA s3 tg k3 ∧ k2 ≤ k3 := by
  obtain ⟨h1, h2, h3⟩ := auto_loop 3 tg (Or.inr rfl) 1001 [] s2 k2 s3 k3 hi (by simp) h
  exact ⟨phase32 s3 tg k3 h1 h2, h3⟩

theorem adv_post_noerr (s2 : S) (tg : Int) (k2 : Nat) (hi : InvM s2 3 tg k2) (h : autoLoop 1001 [] s2 k2 = none) : False :=
  auto_noerr 3 tg (Or.inr rfl) 1001 [] s2 k2 hi (by simp) (rank_lt _) h
` : ''}`);
  }
  // one timeout: from InvA, the earliest due timer j fires (rT_j); the result is in InvA with one more microstep
  tms.forEach((_, j) => L.push(`set_option maxHeartbeats 8000000 in
theorem fire_${j} (s : S) (tg : Int) (k : Nat) (s1 s2 : S) (k2 : Nat) (hi : InvA s tg k) (hd : due s tg = some (${j}, ${at(j)})) (hs1 : s1 = ${S1(j)})
    (h : ${sh.rT[j]} s1 k = some (some (s2, k2))) : ${A ? 'InvM s2 3 tg k2' : 'InvA s2 tg k2'} ∧ k2 = k + 1 := by
  obtain ⟨${['hon', 'hle', ...tms.filter((_, u) => u !== j).map((_, u) => 'ho' + u)].join(', ')}⟩ := due_at_${j} s tg _ hd
  subst hs1
  ${stCases(sh.rT[j] + ', ')} <;> evalh
  closea

set_option maxHeartbeats 8000000 in
theorem fire_${j}_err (s : S) (tg : Int) (k : Nat) (s1 : S) (hi : InvA s tg k) (hd : due s tg = some (${j}, ${at(j)})) (hs1 : s1 = ${S1(j)})
    (h : ${sh.rT[j]} s1 k = none ∨ ${sh.rT[j]} s1 k = some none) : False := by
  obtain ⟨${['hon', 'hle', ...tms.filter((_, u) => u !== j).map((_, u) => 'ho' + u)].join(', ')}⟩ := due_at_${j} s tg _ hd
  subst hs1
  rcases h with h | h <;> ${stCases(sh.rT[j] + ', ')} <;> evalh
  closea
`));
  const fireCases = tms.map((_, j) => '⟨rfl, rfl, -⟩').join(' | ');
  const fireUse = (goalErr) => A ? tms.map((_, j) => goalErr
    ? `        | (exact fire_${j}_err s tg k _ hi hd rfl (Or.inl ‹${sh.rT[j]} _ _ = none›))
        | (exact fire_${j}_err s tg k _ hi hd rfl (Or.inr ‹${sh.rT[j]} _ _ = some none›))
        | (split at h
           · exact adv_post_noerr _ tg _ (fire_${j} s tg k _ _ _ hi hd rfl ‹${sh.rT[j]} _ _ = some (some _)›).1 ‹_›
           · obtain ⟨hf1, hf2⟩ := fire_${j} s tg k _ _ _ hi hd rfl ‹${sh.rT[j]} _ _ = some (some _)›
             obtain ⟨hp1, hp2⟩ := adv_post _ tg _ _ _ hf1 ‹autoLoop _ _ _ _ = some _›
             exact ih _ tg _ hp1 (by omega) h)`
    : `        | (split at h
           · simp at h
           · exact ih _ tg _ s' (adv_post _ tg _ _ _ (fire_${j} s tg k _ _ _ hi hd rfl ‹${sh.rT[j]} _ _ = some (some _)›).1 ‹autoLoop _ _ _ _ = some _›).1 h)`).join('\n') : tms.map((_, j) => goalErr
    ? `        | (exact fire_${j}_err s tg k _ hi hd rfl (Or.inl ‹${sh.rT[j]} _ _ = none›))
        | (exact fire_${j}_err s tg k _ hi hd rfl (Or.inr ‹${sh.rT[j]} _ _ = some none›))
        | (exact ih _ tg _ (fire_${j} s tg k _ _ _ hi hd rfl ‹${sh.rT[j]} _ _ = some (some _)›).1 (by have := (fire_${j} s tg k _ _ _ hi hd rfl ‹${sh.rT[j]} _ _ = some (some _)›).2; omega) h)`
    : `        | (exact ih _ tg _ s' (fire_${j} s tg k _ _ _ hi hd rfl ‹${sh.rT[j]} _ _ = some (some _)›).1 h)`).join('\n');
  const advBody = (goalErr) => tms.length ? `    rw [advanceLoop] at h
    cases hd : due s tg with
    | none =>
      ${tms.length === 1 ? 'have hn0' : 'obtain ⟨' + tms.map((_, j) => 'hn' + j).join(', ') + '⟩'} := due_none s tg hd
      simp only [hd] at h
${A ? `      clear ih
      ${goalErr ? 'refine post_noerr _ _ ?_ h' : "refine post_ok _ _ s' ?_ h"}
      closea` : `      ${stCases('invOk, ', autoUnfold)} <;> evalh
      all_goals (clear ih; closea)`}
    | some p =>
      obtain ⟨i, dl⟩ := p
      have hs := due_some s tg i dl hd
      rcases hs with ${fireCases}
      all_goals (simp only [hd] at h; split at h)
      all_goals (try (simp at h; done))
      all_goals (try simp only at h)
      all_goals first
${fireUse(goalErr)}` : `    rw [advanceLoop] at h
    simp only [due, List.foldl] at h
    ${stCases('invOk, ', autoUnfold)} <;> evalh${autoU}
    all_goals (clear ih; closea)`;
  // the first step of advance: Inv at phase 0 with target time + d gives InvA at micro 0 (leaf and Bool split, then omega)
  const bsplit = sh.bools.map((b, i) => '(cases hb' + i + ' : s.' + id(b) + ' <;> (try simp only [hb' + i + '] at hi ⊢))').join(' <;> ');
  // a Boolean the leaf fixes (relayClosed <-> False) leaves True <-> False in hi when the case is impossible: the iff lemmas close it
  if (sh.hasAdvance) L.push(`set_option maxHeartbeats 8000000 in
theorem adv_start (s : S) (d : Int) (hi : Inv s) (h0 : 0 ≤ d) (h1 : s.time + d ≤ MAXI) : InvA s (s.time + d) 0 := by
  simp only [Inv] at hi
  simp only [InvA]
  simp only [MAXI] at h1 hi ⊢
  cases hst : s.st <;> ${bsplit ? bsplit + ' <;> ' : ''}simp only [hst, leafNum, reduceCtorEq, Bool.true_eq_false, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, true_or, false_or, or_true, or_false, true_and, and_true, false_and, and_false, true_implies, false_implies, implies_true, ne_eq, iff_true, iff_false, true_iff, false_iff, iff_self] at hi ⊢ <;> omega
`);
  if (sh.hasAdvance) L.push(`set_option maxHeartbeats 8000000 in
theorem adv_loop : ∀ (n : Nat) (s : S) (tg : Int) (k : Nat) (s' : S), InvA s tg k → advanceLoop n s tg k = some s' → Inv s' := by
  intro n
  induction n with
  | zero => intro s tg k s' _ h; simp [advanceLoop] at h
  | succ n ih =>
    intro s tg k s' hi h
${advBody(false)}

set_option maxHeartbeats 8000000 in
theorem adv_noerr : ∀ (n : Nat) (s : S) (tg : Int) (k : Nat), InvA s tg k → 1001 ≤ k + n → advanceLoop n s tg k = none → False := by
  intro n
  induction n with
  | zero => intro s tg k hi hk _; simp only [InvA] at hi; omega
  | succ n ih =>
    intro s tg k hi hk h
${advBody(true)}
`);
  // the public operations
  const evCase = (e, i, stepName, defs, goal) => {
    const bi = binds[e.name];
    const pre = bi.map((x) => (x.opt ? 'rcases ' + x.var + ' with _ | ' + x.var : x.isEnum ? 'cases ' + x.var : null)).filter(Boolean);
    return `  | ${id(e.name)} ${bi.map((x) => x.var).join(' ')} =>
    simp only [Admitted] at hadm
    ${pre.length ? pre.join(' <;> ') + ' <;> ' : ''}(try simp only [PatchD, PatchI, true_and, and_true] at hadm) <;> simp only [${stepName}, ${defs}${A ? '' : 'invOk, '}${autoUnfold}chkI, chkD] at h <;> (try simp only [hadm, and_self, ite_true, if_true] at h) <;> ${stCases('')} <;> evalh
    ${A ? (stepName === 'step' ? "all_goals first | closea | (refine post_ok _ _ _ ?_ h; closea)" : "all_goals first | closea | (refine post_noerrR _ _ ?_ h; closea)") : 'closea'}`;
  };
  // one lemma per public operation (each with its own heartbeat budget), then step_ok and noerr_ok by cases
  const ops = [...evs.map((e, i) => ({ e, defs: 'rE' + i + ', ' })), ...(binds.setInputs ? [{ e: { name: 'setInputs' }, defs: '' }] : []), ...(sh.hasAdvance ? [{ e: { name: 'advance' }, adv: true }] : [])];
  const opInfo = (o) => {
    if (o.adv) return { vars: ['d'], binders: '(d : Int)' };
    const ev = sh.events.find((x) => x.name === o.e.name), bi = binds[o.e.name];
    return { vars: bi.map((x) => x.var), binders: ev.binders.map((b, i) => '(' + bi[i].var + ' : ' + b.type + ')').join(' ') };
  };
  const body = (o, stepName, advTail) => {
    if (o.adv) return `  simp only [Admitted] at hadm
  simp only [${stepName}, chkI, chkD] at h
  evalh
${advTail.replace(/^    /gm, '  ')}`;
    return evCase(o.e, 0, stepName, o.defs).split('\n').slice(1).map((l) => l.replace(/^    /, '  ')).join('\n');
  };
  const opLemmas = (stepName, kind, advTail) => ops.map((o, k) => {
    const { vars, binders } = opInfo(o), ev = '(.' + id(o.e.name) + (vars.length ? ' ' + vars.join(' ') : '') + ')';
    const concl = kind === 'step' ? `(h : step s ${ev} = some s2) : Inv s2` : `(h : stepR s ${ev} = none) : False`;
    return `set_option maxHeartbeats 40000000 in
theorem ${kind}_op_${k} (s${kind === 'step' ? ' s2' : ''} : S) ${binders} (hadm : Admitted s ${ev}) (hi : Inv s) ${concl} := by
${body(o, stepName, advTail)}
`;
  }).join('\n');
  const dispatch = (kind) => ops.map((o, k) => { const { vars } = opInfo(o); return `  | ${id(o.e.name)} ${vars.join(' ')} => exact ${kind}_op_${k} s${kind === 'step' ? ' s2' : ''} ${vars.join(' ')} hadm hi h`; }).join('\n');
  L.push(`${opLemmas('step', 'step', `    all_goals (refine adv_loop _ _ _ _ _ ?_ h; first | exact adv_start s d hi hadm.1 hadm.2 | closea)`)}
theorem step_ok (s s2 : S) (e : Ev) (hadm : Admitted s e) (hi : Inv s) (h : step s e = some s2) : Inv s2 := by
  cases e with
${dispatch('step')}

${opLemmas('stepR', 'noerr', `    all_goals (try simp only [Option.map_eq_none'] at h)
    all_goals first
      | (refine adv_noerr _ _ _ _ ?_ (by omega) h; first | exact adv_start s d hi hadm.1 hadm.2 | closea)
      | closea`)}
theorem noerr_ok (s : S) (e : Ev) (hadm : Admitted s e) (hi : Inv s) (h : stepR s e = none) : False := by
  cases e with
${dispatch('noerr')}

theorem init_ok ${initBind} (hadm : InitAdmitted ${initArgs}) : ∃ s, initWith ${initArgs} = some s ∧ Inv s := by
  ${ib.filter((x) => x.opt).map((x) => 'rcases ' + x.var + ' with _ | ' + x.var).join(' <;> ')}${ib.some((x) => x.opt) ? ' <;> ' : ''}${A ? "simp only [initWith, chkI, chkD, Option.pure_def, Option.bind_eq_bind, Option.bind_some, smlSomeBind] <;> (refine post_exists _ _ ?_) <;> simp_all [InvM, leafNum, MAXI, PatchD, PatchI, InitAdmitted] <;> omega" : `simp_all [initWith, invOk, ${autoUnfold}chkI, chkD, Inv, leafNum, MAXI, PatchD, PatchI, InitAdmitted] <;> omega`}

theorem inv_reach : ∀ s, ReachableAdmitted s → Inv s := by
  intro s r
  induction r with
  | @init s ${ib.map((x) => x.var).join(' ')} hadm h =>
    obtain ⟨_, h2, hi⟩ := init_ok ${ib.map(() => '_').join(' ')} hadm
    rw [h] at h2; cases h2; exact hi
  | step _ hadm h ih => exact step_ok _ _ _ hadm ih h

theorem no_error : ∀ s, ReachableAdmitted s → ∀ e, Admitted s e → stepR s e ≠ none :=
  fun s r e hadm h => noerr_ok s e hadm (inv_reach s r) h
`);
  return L.join('\n');
}

function build(src, inv, name) {
  const M = P.modelOf(DPP, src);

  for (const v of [...M.values, ...M.events.flatMap((e) => e.parameters)]) if (v.type === 'string') throw new Error('the type string');
  // no event, no input and no timer: the Lean of lean-gen has an inductive Ev without constructors and a def step with no case,
  // which Lean rejects (NOT_PROVED); refused here with the reason instead (the model does not move after its start)
  if (!M.events.length && !M.timers.length && !M.values.some((v) => v.storage === 'input')) throw new Error('a model with no event, input or timer (its Lean step has no case)');
  const E = P.encoder(M, { math: true });
  const g = LG.generate(src, { name });
  // a refusal of the generator (an invalid name, an unsupported construct) is its reason, not a TypeError on the missing text
  if (typeof g.lean !== 'string') throw Object.assign(new Error([].concat(g.unsupported || g.message || 'Lean generation failed').join('; ')), { code: g.code || 'LEAN_NOT_SUPPORTED' });
  let s = g.lean;
  const c0 = 'def chkI (x : Int) : Option Int := if -MAXI ≤ x ∧ x ≤ MAXI then some x else none';
  if (!s.includes(c0)) throw new Error('chkI');
  s = s.replace(c0, 'def chkI (x : Int) : Option Int := some x');
  const i0 = s.indexOf('theorem chkI_some'), i1 = s.indexOf('theorem chkD_some');
  s = s.slice(0, i0) + 'theorem chkI_some (x y : Int) : chkI x = some y ↔ x = y := by\n  unfold chkI; simp\n' + s.slice(i1);
  const k0 = s.indexOf('def step (s : S) : Ev → Option S'), k1 = s.indexOf('def initWith');
  const sr = s.slice(k0, k1).replace('def step (s : S) : Ev → Option S', 'def stepR (s : S) : Ev → Option (Option S)')
    .replace(/^    \| none => none$/gm, '    | none => some none')
    .replace(/^    \| some \(s1, _\) => invOk s1$/gm, '    | some (s1, _) => (invOk s1).map some')
    .replace(/^(    .*?)(invOk s2)$/gm, '$1($2).map some')
    .replace(/^    (advanceLoop .*?)$/gm, '    ($1).map some');
  s = s.slice(0, k1) + sr + '\n' + s.slice(k1);
  const timed = /^  «time» : Int$/m.test(s);
  const ctx0 = timed ? { phase: '(0 : Int)', micro: '(0 : Int)', target: 's.' + id('time') } : { phase: '(0 : Int)', micro: '(0 : Int)', target: '(0 : Int)', time: '(0 : Int)' };
  const ctxA = { phase: '(2 : Int)', micro: '(k : Int)', target: 'tg' };
  const ctxM = timed ? { phase: 'ph', micro: '(k : Int)', target: 'tg' } : { phase: 'ph', micro: '(k : Int)', target: '(0 : Int)', time: '(0 : Int)' };
  const conj = (ctx) => [...translate(E.domain(E.conf('a')), M, E.leaves, ctx), ...translate(inv, M, E.leaves, ctx)];
  const leafNum = 'def leafNum (s : S) : Int :=\n  match s.st with\n' + E.leaves.map((l, i) => '  | St.' + id(l.replace(/\./g, '_')) + ' => ' + i).join('\n') + '\n';
  const enumNum = (M.enums || []).length ? (M.enums || []).map((en) => '@[simp] def enumNum_' + en.name + ' : ' + id(en.name) + ' → Int\n' + en.members.map((m, i) => '  | .' + id(m) + ' => ' + i).join('\n') + '\n').join('') : '';
  const cert = leafNum + enumNum +
    '\ndef Inv (s : S) : Prop :=\n  ' + (timed ? '(0 ≤ s.' + id('time') + ' ∧ s.' + id('time') + ' ≤ MAXI) ∧\n  ' : '') + ['True', ...conj(ctx0)].join(' ∧\n  ') + '\n' +
    '\ndef InvM (s : S) (ph tg : Int) (k : Nat) : Prop :=\n  ' + (timed ? '(0 ≤ s.' + id('time') + ' ∧ tg ≤ MAXI) ∧\n  ' : 'True ∧\n  ') + conj(ctxM).join(' ∧\n  ') + '\n' +
    (timed ? '\ndef InvA (s : S) (tg : Int) (k : Nat) : Prop :=\n  (0 ≤ s.' + id('time') + ' ∧ tg ≤ MAXI) ∧\n  ' + conj(ctxA).join(' ∧\n  ') + '\n' : '\ndef InvA (_s : S) (_tg : Int) (_k : Nat) : Prop := True\n'); // with the arguments also without timers (phase32 of an automatic transition names InvA s tg k)
  const sh = shape(s, M);
  const pat = (n) => '⟨⟨_, _⟩' + ', _'.repeat(n) + '⟩';
  sh.invPat = timed ? pat(conj(ctx0).length) : '⟨_' + ', _'.repeat(conj(ctx0).length) + '⟩';
  sh.invAPat = timed ? pat(conj(ctxA).length) : '_';
  sh.invMPat = timed ? pat(conj(ctxM).length) : '⟨_' + ', _'.repeat(conj(ctxM).length) + '⟩';
  const proof = proofText(sh, M);
  const e = s.lastIndexOf('end ' + id(name));
  return { lean: s.slice(0, e) + cert + '\n' + proof + '\n' + s.slice(e), shape: sh, M, E };
}

function certifyFromInvariant(src, invariant, opts = {}) { return build(src, invariant, opts.name || 'M').lean; }

// the certificate: build, the axioms of the three theorems printed, checked by Lean (lean-certificate.cjs check)
function certify(src, invariant, opts = {}) {
  const t0 = Date.now(), name = opts.name || 'SML_IC3_Cert';
  let b; try { b = build(src, invariant, name); }
  catch (e) { return { result: 'NOT_SUPPORTED', why: String(e.message).slice(0, 300), ms: Date.now() - t0 }; }
  const e = b.lean.lastIndexOf('end ' + id(name)), text = b.lean.slice(0, e) + '#print axioms init_ok\n#print axioms inv_reach\n#print axioms no_error\n' + b.lean.slice(e);
  const c = require('./lean-certificate.cjs').check(text, { ...(opts.lean ? { lean: opts.lean } : {}), timeoutMs: opts.timeoutMs || 1200000 });
  if (c.result === 'UNCHECKED' && /ETIMEDOUT/.test(c.why || '')) c.result = 'UNKNOWN', c.why = 'Lean did not finish within ' + Math.round((opts.timeoutMs || 1200000) / 1000) + ' s (--lean-timeout)';
  return { ...c, ok: c.result === 'PROVED', ...(c.result === 'PROVED' && {lean:text}), method: 'invariant', leaves: b.E.leaves.length, timers: b.shape.timers.length, automatic: !b.shape.autoTrivial, integers: 'mathematics', clock: '0..2^53-1 us', semantics: 'lean-gen (the V53 step)', ms: Date.now() - t0 };
}
module.exports = { build, translate, certifyFromInvariant, certify };

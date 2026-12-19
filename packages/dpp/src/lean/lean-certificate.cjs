'use strict';

const fs = require('fs'), path = require('path'), os = require('os'), cp = require('child_process');
const LG = require('./lean-gen.cjs');
// A Lean name between « and » must not contain « or », a line break or another control character: such a name ends the
// quoted identifier and puts its rest into the Lean file as commands (#eval runs code when Lean checks the file)
const id = (n) => {
  const s = String(n);
  if (!s || /[«»\u0000-\u001f\u007f\u2028\u2029]/.test(s)) throw Object.assign(new Error('Invalid Lean name ' + JSON.stringify(s) + ': it must be non-empty, without «, », line breaks or control characters'), { code: 'LEAN_NAME_INVALID' });
  return '«' + s + '»';
};

const ALLOWED = ['propext', 'Classical.choice', 'Quot.sound'];
class Unsupported extends Error { constructor(why) { super(why); this.code = 'LEAN_CERT_NOT_SUPPORTED'; } }

function intLit(n) { if (!Number.isSafeInteger(n)) throw new Unsupported('an integer of the graph ' + n); return n < 0 ? '(' + n + ' : Int)' : '(' + n + ' : Int)'; }

function valueProp(M, P, k, w) {
  if (w === '-' || w === '*') return null;
  const f = 's.' + id(k), cut = P.cut ? P.cut.counters.find((c) => (c.kind === 'diff' ? c.y : c.name) === k) : null;
  if (typeof w === 'string' && w.startsWith('>=')) return f + ' ≥ ' + intLit(Number(w.slice(2)));
  // (OP-85, math SML_Order_Renaming.lean): a value of an order renaming group at or above B, kept by its rank (the order among the
  // group is added by invOf)
  const rg = (P.rename || []).find((g) => g.vars.includes(k)), rm = typeof w === 'string' && /^(-?\d+)\+(\d+)$/.exec(w);
  if (rg && rm && Number(rm[1]) === rg.B) return f + ' ≥ ' + intLit(rg.B);
  if (rg && typeof w === 'number') return f + ' = ' + intLit(w); // below B: exact (the renaming is taken before the cut, as absKey)
  if (rg) throw new Unsupported('a class of an order renaming ' + JSON.stringify(w));
  if (cut) {
    const t = cut.kind === 'diff' ? ((cut.sign || 1) === 1 ? '(s.' + id(cut.y) + ' - s.' + id(cut.x) + ')' : '(s.' + id(cut.x) + ' - s.' + id(cut.y) + ')') : f;
    if (w === 'ω#B') return t + ' = ' + intLit(cut.B);
    if (w === 'ω#B+1') return t + ' ≥ ' + intLit(cut.B + 1);
    if (typeof w === 'string' && w.startsWith('μ#')) { const lo = Number(w.slice(2)), g = (cut.gaps || []).find(([a]) => a === lo); if (!g) throw new Unsupported('a gap ' + w); return '(' + intLit(g[0]) + ' < ' + t + ' ∧ ' + t + ' < ' + intLit(g[1]) + ')'; }
    if (typeof w === 'number') return t + ' = ' + intLit(w);
    throw new Unsupported('a class ' + JSON.stringify(w));
  }
  const v = M.values.find((x) => x.name === k); if (!v) throw new Unsupported('a value not in the model: ' + k);
  if (v.type === 'bool') return f + ' = ' + (w ? 'true' : 'false');
  if (v.type === 'int' || v.type === 'duration') return f + ' = ' + intLit(w);
  if (v.type === 'real' || v.type === 'string') throw new Unsupported('a value of type ' + v.type + ' in the key');
  const m = typeof w === 'string' ? w : w && w.member; if (!m) throw new Unsupported('an enum value ' + JSON.stringify(w));
  return f + ' = ' + id(v.type) + '.' + id(m);
}

function invOf(M, P, G) {
  const ctor = (st) => 'St.' + id(st.replace(/\./g, '_'));
  const ds = G.nodes.map((n) => { const [state, kv, iv, tm] = JSON.parse(n.key); if ((tm || []).length) throw new Unsupported('running timers');
    const cs = ['s.st = ' + ctor(state)];
    P.keep.forEach((k, i) => { const x = valueProp(M, P, k, kv[i]); if (x) cs.push(x); });
    P.inputs.forEach((k, i) => { const x = valueProp(M, P, k, iv[i]); if (x) cs.push(x); });
    for (const g of P.rename || []) { const rk = g.vars.map((v) => [v, kv[P.keep.indexOf(v)]]).filter(([, w]) => typeof w === 'string' && /^-?\d+\+\d+$/.test(w)).map(([v, w]) => [v, Number(w.split('+')[1])]);
      for (let a = 0; a < rk.length; a++) for (let b = a + 1; b < rk.length; b++) { const [x, i] = rk[a], [y, j] = rk[b]; cs.push('s.' + id(x) + (i < j ? ' < ' : i > j ? ' > ' : ' = ') + 's.' + id(y)); } }
    return '(' + cs.join(' ∧ ') + ')'; });
  return { text: 'def Inv (s : S) : Prop :=\n  ' + ds.join(' ∨\n  ') + '\n', ds };
}

function inputDomainSpec(inputs, enums, P) {
  return inputs.map((v, j) => {
    if (v.type === 'bool') return { j, name: v.name, kind: 'bool', leanType: 'Bool' };
    if (enums.has(v.type)) return { j, name: v.name, kind: 'enum', leanType: id(v.type) };
    if (v.type === 'int' || v.type === 'duration') {
      const raw = P.inputDomains && P.inputDomains[v.name];
      if (!Array.isArray(raw) || !raw.length || !raw.every((x) => Number.isSafeInteger(x) && (v.type !== 'duration' || x >= 0))) {
        throw new Unsupported('an input of type ' + v.type + ' without a declared domain (' + v.name + ')');
      }
      const vals = [...new Set(raw)];
      const initVal = v.initial ? Number(v.initial.value) : NaN;
      return { j, name: v.name, type: v.type, kind: 'int', leanType: 'Int', vals, initInDom: vals.includes(initVal) };
    }
    throw new Unsupported('an input of type ' + v.type);
  });
}

function domainHelpers(specs) {
  const intSpecs = specs.filter((s) => s.kind === 'int');
  const hasInt = intSpecs.length > 0;
  const defs = intSpecs.map((sp) => {
    const disjs = sp.vals.map((v) => 'x = ' + intLit(v)).join(' ∨ ');
    return `def Dom_${sp.j} (x : Int) : Prop := ${disjs}\n` +
      `def PatchDom_${sp.j} : Option Int → Prop\n  | none => True\n  | some x => Dom_${sp.j} x\n` +
      `def InitDom_${sp.j} : Option Int → Prop\n  | none => ${sp.initInDom ? 'True' : 'False'}\n  | some x => Dom_${sp.j} x\n`;
  }).join('\n');
  const initPred = (vars) => intSpecs.length ? intSpecs.map((sp) => `InitDom_${sp.j} ${vars[sp.j]}`).join(' ∧ ') : 'True';
  const stepPred = (vars) => intSpecs.length ? intSpecs.map((sp) => `PatchDom_${sp.j} ${vars[sp.j]}`).join(' ∧ ') : 'True';
  const unpackAdm = (hName) => {
    if (!intSpecs.length) return '';
    if (intSpecs.length === 1) return '';
    return `rcases ${hName} with ⟨${intSpecs.map((sp) => 'hd' + sp.j).join(', ')}⟩`;
  };
  const hypOf = (sp, hName) => intSpecs.length === 1 ? hName : 'hd' + sp.j;
  const splitOne = (sp, varName, hName, isInit) => {
    if (sp.kind === 'bool' || sp.kind === 'enum') return `(rcases ${varName} with _ | ${varName} <;> (try cases ${varName}))`;
    const h = hypOf(sp, hName);
    const rfls = Array(sp.vals.length).fill('rfl').join(' | ');
    const domDef = isInit ? `InitDom_${sp.j}` : `PatchDom_${sp.j}`;
    return `(rcases ${varName} with _ | ${varName} <;> (dsimp only [${domDef}, Dom_${sp.j}] at ${h}; (try contradiction); (try (rcases ${h} with ${rfls}))))`;
  };
  const splitAll = (vars, hName, isInit) => {
    const parts = [];
    const u = unpackAdm(hName);
    if (u) parts.push('(' + u + ')');
    for (const sp of specs) parts.push(splitOne(sp, vars[sp.j], hName, isInit));
    return parts.join(' <;> ');
  };
  const assumptions = Object.fromEntries(intSpecs.map((sp) => [sp.name, sp.vals]));
  return { hasInt, intSpecs, defs, initPred, stepPred, splitAll, assumptions };
}

// the Lean file: the generated model, the integers of mathematics, stepR, Inv and the theorems
function build(api, src, r, { name = 'Cert' } = {}) {
  if (!r || !r.graph || !r.profile || r.status !== 'COMPLETE') throw new Unsupported('a COMPLETE result kept with keepGraph is needed');
  const P = r.profile, G = r.graph, mr = api.model(src); if (!mr || !mr.ok) throw new Unsupported('the model does not compile');
  const M = mr.model;
  if ((M.timers || []).length) throw new Unsupported('timers (the step with advance is not taken yet)');
  const inputsM = M.values.filter((v) => v.storage === 'input'), enumsM = new Set((M.enums || []).map((e) => e.name));
  const inSpecs = inputDomainSpec(inputsM, enumsM, P);
  const DH = domainHelpers(inSpecs);
  const g = LG.generate(src, { name, DPP: api }); if (!g.ok) throw new Unsupported('lean-gen: ' + (g.why || (g.unsupported || []).join(', ') || 'no'));
  let s = g.lean;
  const repl = (a, b) => { if (!s.includes(a)) throw new Unsupported('the generated Lean has another shape (' + a.slice(0, 40) + ')'); s = s.replace(a, b); };
  repl('def chkI (x : Int) : Option Int := if -MAXI ≤ x ∧ x ≤ MAXI then some x else none', 'def chkI (x : Int) : Option Int := some x -- the integers of mathematics');
  const i0 = s.indexOf('theorem chkI_some'), i1 = s.indexOf('theorem chkD_some'); if (i0 < 0 || i1 < 0) throw new Unsupported('chkI_some');
  s = s.slice(0, i0) + 'theorem chkI_some (x y : Int) : chkI x = some y ↔ x = y := by\n  unfold chkI; simp\n' + s.slice(i1);
  const k0 = s.indexOf('def step (s : S) : Ev → Option S'), k1 = s.indexOf('def initWith'); if (k0 < 0 || k1 < 0) throw new Unsupported('step');
  const st = s.slice(k0, k1), nEv = (st.match(/^  \| \./gm) || []).length;
  // setInputs (a model with inputs): the patch, then the invariants ()
  const nSet = inputsM.length ? 1 : 0;
  const sr = st.replace('def step (s : S) : Ev → Option S', 'def stepR (s : S) : Ev → Option (Option S)').split('    | none => none\n').join('    | none => some none\n').split('    | some (s1, _) => invOk s1\n').join('    | some (s1, _) => (invOk s1).map some\n').split('    let (s2, _) ← some (p, 0)\n    invOk s2\n').join('    let (s2, _) ← some (p, 0)\n    (invOk s2).map some\n');
  if ((sr.match(/\| none => some none/g) || []).length !== nEv - nSet || (sr.match(/\(invOk s1\)\.map some/g) || []).length !== nEv - nSet || (sr.match(/\(invOk s2\)\.map some/g) || []).length !== nSet) throw new Unsupported('the step of an event has another shape');
  s = s.slice(0, k1) + sr + '\n' + s.slice(k1);
  const rEs = [...new Set((s.match(/\brE\d+\b/g) || []))].join(', ');
  const N = G.nodes.length, alts = Array(N).fill('hi').join(' | ');
  const ins = inputsM.map((_, j) => 'i' + j);
  const splitInit = DH.splitAll(ins, 'hadm', true);
  const splitStep = DH.splitAll(ins, 'hadm', false);
  const byEvent = (tac, seq) => !ins.length ? '(cases e' + (seq ? '; ' : ' <;> ') + tac + ')'
    : '(cases e with ' + M.events.map((e) => '| ' + id(e.name) + (e.parameters || []).map(() => ' _').join('') + ' ' + ins.join(' ') + ' => ' + (DH.hasInt ? '(dsimp only [Admitted] at hadm); ' : '') + '(' + splitStep + ')' + (seq ? '; ' : ' <;> ') + tac).join(' ') + ' | ' + id('setInputs') + ' ' + ins.join(' ') + ' => ' + (DH.hasInt ? '(dsimp only [Admitted] at hadm); ' : '') + '(' + splitStep + ')' + (seq ? '; ' : ' <;> ') + tac + ')';
  const initBinders = inSpecs.map((sp) => '(' + ins[sp.j] + ' : Option ' + sp.leanType + ')').join(' ');
  const inv = invOf(M, P, G);
  const reachName = DH.hasInt ? 'ReachableAdmitted' : 'Reachable';
  const admDefs = DH.hasInt ? (
    DH.defs +
    `\ndef InitAdmitted ${initBinders} : Prop := ${DH.initPred(ins)}\n` +
    `\ndef Admitted : Ev → Prop\n` +
    M.events.map((e) => `  | .${id(e.name)}${(e.parameters || []).map(() => ' _').join('')} ${ins.join(' ')} => ${DH.stepPred(ins)}`).join('\n') +
    (M.events.length ? '\n' : '') +
    `  | .${id('setInputs')} ${ins.join(' ')} => ${DH.stepPred(ins)}\n\n` +
    `inductive ReachableAdmitted : S → Prop where\n` +
    `  | init {s : S} ${inSpecs.map((sp) => '{' + ins[sp.j] + ' : Option ' + sp.leanType + '}').join(' ')} : InitAdmitted ${ins.join(' ')} → initWith ${ins.join(' ')} = some s → ReachableAdmitted s\n` +
    `  | step {s s' : S} {e : Ev} : ReachableAdmitted s → Admitted e → step s e = some s' → ReachableAdmitted s'\n`
  ) : '';
  const per = inv.ds.map((d, i) => DH.hasInt
    ? `theorem step_${i} (s s2 : S) (e : Ev) (hadm : Admitted e) (hi : ${d.replace(/\bs\./g, 's.')}) (h : step s e = some s2) : Inv s2 := by
  unfold Inv
  all_goals ${byEvent('cert_cases; (all_goals (try (obtain ⟨_, h⟩ := h))); (all_goals (try subst h)); (all_goals pick_disj)', true)}

theorem noerr_${i} (s : S) (e : Ev) (hadm : Admitted e) (hi : ${d}) : stepR s e ≠ none := by
  intro h
  all_goals ${byEvent('(simp only [stepR, ' + rEs + ', invOk, autoLoop, chkI, chkD, MAXI, Option.bind_eq_bind, smlSomeBind] at h <;> (try (cases hst : s.st <;> simp only [hst] at h)) <;> (try dsimp only at h) <;> (repeat\' split at h) <;> simp_all <;> omega)')}
`
    : `theorem step_${i} (s s2 : S) (e : Ev) (hi : ${d.replace(/\bs\./g, 's.')}) (h : step s e = some s2) : Inv s2 := by
  unfold Inv
  all_goals ${byEvent('cert_cases')}
  all_goals (try (obtain ⟨_, h⟩ := h))
  all_goals (try subst h)
  all_goals pick_disj

theorem noerr_${i} (s : S) (e : Ev) (hi : ${d}) : stepR s e ≠ none := by
  intro h
  all_goals ${byEvent('(simp only [stepR, ' + rEs + ', invOk, autoLoop, chkI, Option.bind_eq_bind, smlSomeBind] at h <;> (try (cases hst : s.st <;> simp only [hst] at h)) <;> (try dsimp only at h) <;> (repeat\' split at h) <;> simp_all <;> omega)')}
`).join('\n');
  const cert = inv.text + '\n' + admDefs + `
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

-- the disjunct of the successor: tried one by one (each try a small omega)
macro "pick_disj" : tactic => \`(tactic| ((repeat (first | (apply Or.inl; ((try simp) <;> omega); done) | (apply Or.inl; simp; done) | apply Or.inr)); all_goals (first | ((try simp) <;> omega) | (simp; done))))

set_option hygiene false in
macro "cert_cases" : tactic => \`(tactic| (
  ${DH.hasInt ? 'all_goals ' : ''}(try simp only [step, invOk, autoLoop, ${rEs}] at h ⊢)
  all_goals (try (cases hst : s.st <;> simp only [hst] at h))
  all_goals (try (simp only [Option.bind_eq_bind, smlBindSome, Option.pure_def, Option.some.injEq, chkI_some, chkD_some${DH.hasInt ? ', MAXI' : ''}, Prod.mk.injEq, smlSomeBind] at h))
  all_goals (try dsimp only at h)
  all_goals (repeat' (first | (split at h) | (obtain ⟨_, h1, h⟩ := h) | (cases h)))
  all_goals (try (simp only [Option.bind_eq_bind, smlBindSome, Option.some.injEq, chkI_some, chkD_some${DH.hasInt ? ', MAXI' : ''}, Prod.mk.injEq, and_assoc, exists_and_left, exists_eq_left', exists_eq_left, exists_prop, smlSomeBind] at *))
  all_goals (repeat' (obtain ⟨_, h1⟩ := h1))
  all_goals (try subst_vars)
  all_goals (try simp_all)))

theorem init_ok : ${ins.length ? '∀ ' + initBinders + ', ' + (DH.hasInt ? 'InitAdmitted ' + ins.join(' ') + ' → ' : '') : ''}initWith ${ins.join(' ')} ≠ none := by
  ${ins.length ? 'intro ' + ins.join(' ') + (DH.hasInt ? ' hadm; dsimp only [InitAdmitted] at hadm; ' : '; ') + '(' + splitInit + ') <;> ' : ''}simp [initWith, invOk, chkI, chkD, MAXI]

${per}
theorem inv_reach : ∀ s', ${reachName} s' → Inv s' := by
  intro s' hr
  induction hr with
  | ${ins.length ? '@init s ' + ins.join(' ') + (DH.hasInt ? ' hadm h' : ' h') : 'init h'} => ${ins.length ? (DH.hasInt ? '(dsimp only [InitAdmitted] at hadm); ' : '') + '(' + splitInit + ') <;> ' : ''}(simp [initWith, invOk, chkI, chkD, MAXI] at h; (try subst h); unfold Inv; pick_disj)
  | @step s s2 e _ ${DH.hasInt ? 'hadm ' : ''}h ih =>
    unfold Inv at ih
    rcases ih with ${alts}
${inv.ds.map((_, i) => '    · exact step_' + i + ' s s2 e ' + (DH.hasInt ? 'hadm ' : '') + 'hi h').join('\n')}

theorem no_error : ∀ s, ${reachName} s → ∀ e, ${DH.hasInt ? 'Admitted e → ' : ''}stepR s e ≠ none := by
  intro s hr e ${DH.hasInt ? 'hadm ' : ''}h
  have hi := inv_reach s hr
  unfold Inv at hi
  rcases hi with ${alts}
${inv.ds.map((_, i) => '  · exact noerr_' + i + ' s e ' + (DH.hasInt ? 'hadm ' : '') + 'hi h').join('\n')}

#print axioms ${id(name)}.init_ok
#print axioms ${id(name)}.inv_reach
#print axioms ${id(name)}.no_error
`;
  const e = s.lastIndexOf('end ' + id(name)); if (e < 0) throw new Unsupported('the namespace');
  return { lean: s.slice(0, e) + cert + '\n' + s.slice(e), nodes: G.nodes.length, ...(DH.hasInt ? { inputDomains: DH.assumptions } : {}) };
}

function check(text, { lean = process.env.SML_LEAN || 'lean', timeoutMs = 600000, leanArgs = [] } = {}) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'sml-lean-cert-'));
  try {
    const f = path.join(dir, 'Cert.lean'); fs.writeFileSync(f, text);
    const outs = ['out', 'err'].map((n) => path.join(dir, n)), fds = outs.map((o) => fs.openSync(o, 'w')); let run;
    try { run = cp.spawnSync(lean, [...leanArgs, f], { stdio: ['ignore', ...fds], timeout: timeoutMs }); } finally { fds.forEach((d) => fs.closeSync(d)); }
    if (run.error) return { result: 'UNCHECKED', why: run.error.code === 'ENOENT' ? 'Lean is not installed' : 'Lean did not run (' + run.error.code + ')' };
    const out = outs.map((o) => fs.readFileSync(o, 'utf8')).join('\n'), errors = out.split('\n').filter((l) => /: error/.test(l)).slice(0, 8);
    if (errors.length || run.status !== 0) return { result: 'NOT_PROVED', errors };
    const ax = [...out.matchAll(/depends on axioms: \[([^\]]*)\]/g)].map((m) => m[1].split(',').map((x) => x.trim()).filter(Boolean)), none = (out.match(/does not depend on any axioms/g) || []).length;
    if (ax.length + none !== 3) return { result: 'NOT_PROVED', why: 'the axioms of the three theorems were not read' };
    const all = [...new Set(ax.flat())], bad = all.filter((a) => !ALLOWED.includes(a));
    if (bad.length) return { result: 'NOT_ACCEPTED', why: 'axioms not allowed: ' + bad.join(', '), axioms: all };
    return { result: 'PROVED', axioms: all };
  } finally { fs.rmSync(dir, { recursive: true, force: true }); }
}

function certify(api, src, r, opts = {}) {
  const t0 = Date.now();
  try { const b = build(api, src, r, opts), c = check(b.lean, opts); return { ...c, nodes: b.nodes, ...(b.inputDomains ? { inputDomains: b.inputDomains } : {}), integers: 'mathematics', semantics: 'lean-gen (the V53 step)', ms: Date.now() - t0 }; }
  catch (e) { if (e instanceof Unsupported) return { result: 'NOT_SUPPORTED', why: e.message, ms: Date.now() - t0 }; throw e; }
}


// Reuse the graph certificate's arithmetic formula, interpreting its
// restricted expression language as a proposition over the generated S.
function timedInvariant(ir, M, P, G, mode) {
  const Graph = require('@stateprove/core').graphCertificate;
  const { sexprs } = require('@stateprove/smt');
  if (!['diff', 'region'].includes(mode)) throw new Unsupported('unknown graph formula mode');
  const parents = new Set(ir.states.map(s => s.parent).filter(Boolean));
  const leaves = ir.states.filter(s => !parents.has(s.name)).map(s => s.name);
  const timers = ir.timers.map(t => t.name);
  const enums = Object.fromEntries((ir.enums || []).map(e => [e.name, e.members]));
  const encoding = { timers, leafIx: new Map(leaves.map((s, i) => [s, i])), enums };
  const terms = new Map();
  const bind = (source, lean) => {
    const symbol = 'field' + terms.size;
    terms.set(symbol, lean);
    return [source, symbol];
  };
  const fields = Object.fromEntries([
    ['phase', '0'], ['micro', '0'],
    bind('time', 's.' + id('time')), bind('leaf', 'leafNumber s.st'),
    ...ir.values.filter(v => v.storage !== 'const').map(v => {
      const field = 's.' + id(v.name);

      if (enums[v.type]) return bind(v.name, id('enum_' + v.type) + ' ' + field);
      return bind(v.name, v.type === 'bool' ? '(' + field + ' = true)' : field);
    }),
    ...timers.flatMap(t => [
      bind('run~' + t, '(s.' + id('t ' + t + ' on') + ' = true)'),
      bind('dl~' + t, 's.' + id('t ' + t + ' at')),
    ]),
  ]);
  fields.target = fields.time;
  const emit = expr => {
    if (typeof expr === 'string') {
      if (terms.has(expr)) return terms.get(expr);
      if (expr === 'true' || expr === 'false') return expr === 'true' ? 'True' : 'False';
      if (/^\d+$/.test(expr)) return '(' + expr + ' : Int)';
      throw new Unsupported('unrecognized invariant term ' + expr);
    }
    const [op, ...args] = expr;
    if (op === 'and' || op === 'or') return '(' + args.map(emit).join(op === 'and' ? ' ∧ ' : ' ∨ ') + ')';
    if (op === 'not' && args.length === 1) return '(¬ ' + emit(args[0]) + ')';
    if (op === '-' && args.length === 1) return '(-' + emit(args[0]) + ')';
    const infix = { '=': '=', '>=': '≥', '<=': '≤', '<': '<', '>': '>', '+': '+', '-': '-' };
    if (!Object.hasOwn(infix, op) || args.length !== 2) throw new Unsupported('invariant operator ' + op);
    return '(' + emit(args[0]) + ' ' + infix[op] + ' ' + emit(args[1]) + ')';
  };
  let expression;
  try { expression = Graph.invariantOf(encoding, M, P, G, mode)(fields); }
  catch (error) { throw new Unsupported('graph formula: ' + error.message); }
  const [formula] = sexprs(expression);
  const enumFns = (ir.enums || []).map(e =>
    'def ' + id('enum_' + e.name) + ' : ' + id(e.name) + ' → Int\n' +
    e.members.map((m, i) => '  | .' + id(m) + ' => ' + i).join('\n') + '\n' +
    '@[local simp] theorem ' + id('beq_' + e.name) + ' (a b : ' + id(e.name) + ') : (a == b) = decide (a = b) := by cases a <;> cases b <;> decide\n').join('');
  return enumFns + 'def leafNumber : St → Int\n' +
    leaves.map((s, i) => '  | .' + id(s.replace(/\./g, '_')) + ' => ' + i).join('\n') +
    '\ndef Inv (s : S) : Prop := ' + emit(formula) + '\n';
}


function strongSplit(lean, ir) {
  const kept = ir.values.filter(v => v.storage !== 'const');
  const fieldVar = new Map(kept.map((v, i) => [v.name, 'v' + i]));
  const intField = new Set(kept.filter(v => ['int', 'duration'].includes(v.type)).map(v => v.name));
  const blockOf = (fn) => {
    const at = lean.indexOf('def ' + fn + ' ');
    if (at < 0) return '';
    const next = lean.indexOf('\ndef ', at + 4);
    return next < 0 ? lean.slice(at) : lean.slice(at, next);
  };
  const scan = (fn) => {
    const block = blockOf(fn), guards = new Set(), counters = [];
    for (const m of block.matchAll(/\(s\.«([^»]+)» == \((\d+) : Int\)\)/g)) if (intField.has(m[1])) guards.add(fieldVar.get(m[1]) + ' = ' + m[2]);
    for (const m of block.matchAll(/decide \(s\.«([^»]+)» ([<>≤≥]) \((\d+) : Int\)\)/g)) if (intField.has(m[1])) guards.add(fieldVar.get(m[1]) + ' ' + m[2] + ' ' + m[3]);
    for (const m of block.matchAll(/let x0 ← \(some \w+\.«([^»]+)»\); let x1 ← \(some \((\d+) : Int\)\); chkI \(x0 ([+-]) x1\)/g)) {
      if (!intField.has(m[1])) continue;
      if (!counters.some(c => c.field === m[1] && c.op === m[3] && c.c === Number(m[2]))) counters.push({ field: m[1], op: m[3], c: Number(m[2]) });
      guards.add('0 < ' + fieldVar.get(m[1]) + ' ' + m[3] + ' ' + m[2]);
    }
    return { guards: [...guards], counters };
  };
  const hasAuto = /\ndef rA_select /.test(lean);
  const inv = scan('invOk'), auto = hasAuto ? scan('rA_select') : { guards: [], counters: [] };
  const headroom = [];
  const evInfo = ir.events.map((e, idx) => {
    const own = scan('rE' + idx + '_select');
    const counters = [...own.counters, ...auto.counters.filter(c => !own.counters.some(o => o.field === c.field && o.op === c.op && o.c === c.c))];
    for (const c of counters) headroom.push({ event: e.name, value: c.field, op: c.op, by: c.c });
    return { idx, name: e.name, guards: [...new Set([...own.guards, ...auto.guards, ...inv.guards])], counters };
  });
  const cond = (c) => { const x = 's.' + id(c.field) + ' ' + c.op + ' ' + c.c; return '(-MAXI ≤ ' + x + ' ∧ ' + x + ' ≤ MAXI)'; };
  // (1) Admitted: the counter headroom joins the line of the event
  for (const ev of evInfo) {
    if (!ev.counters.length) continue;
    const re = new RegExp('(\\n  \\| \\.' + id(ev.name).replace(/[.*+?^${}()|[\]\\]/g, '\\$&') + '(?: [^=\\n]*)? => )([^\\n]*)');
    const from = lean.indexOf('def Admitted (s : S) : Ev → Prop'), m = from < 0 ? null : re.exec(lean.slice(from));
    if (!m) throw new Unsupported('the Admitted line of ' + ev.name);
    m.index += from;
    const extra = ev.counters.map(cond).join(' ∧ ');
    lean = lean.slice(0, m.index) + m[1] + (m[2] === 'True' ? extra : extra + ' ∧ (' + m[2] + ')') + lean.slice(m.index + m[0].length);
  }
  const pickDisj = 'macro "pick_disj" : tactic => `(tactic| ((repeat (first | (apply Or.inl; ((try simp) <;> omega); done) | (apply Or.inl; simp; done) | apply Or.inr)); all_goals (first | ((try simp) <;> omega) | (simp; done))))\n';
  const admAt = lean.indexOf('def Admitted (s : S) : Ev → Prop');
  lean = lean.slice(0, admAt) + pickDisj + lean.slice(admAt);
  const firstSimp = /  all_goals try \(simp_all \[[^\]]+\]\)/;
  const splitInv = (h, adm, at = adm ? ' admitted' : '') => [
    '  all_goals have hinv := ' + h + '.2.2.2.2',
    '  all_goals simp only [Inv, ' + (adm ? 'Admitted, ' : '') + 'leafNumber, MAXI] at hinv ' + h + at,
    '  all_goals (try simp only [eq_self, true_and, and_true, false_and, and_false, or_false, false_or, reduceCtorEq] at hinv)',
    "  all_goals (repeat' (rcases hinv with hinv | hinv))",
    '  all_goals (try (simp only [and_assoc] at hinv; omega))'];
  const decideLines = (guards, name = 'hg') => guards.map(g => '  all_goals (try (by_cases ' + name + ' : ' + g + ' <;> (try omega)))');
  const patch = (head, h, extra, guards, counterCases) => {
    const at = lean.indexOf(head);
    if (at < 0) return;
    const next = lean.indexOf('\ntheorem ', at + 10);
    let block = lean.slice(at, next < 0 ? undefined : next);
    const s = firstSimp.exec(block);
    if (!s) return;
    block = block.slice(0, s.index) + [...splitInv(h, extra), ...decideLines(guards), ...decideLines(counterCases, 'hchk')].join('\n') + '\n' + block.slice(s.index);
    lean = lean.slice(0, at) + block + (next < 0 ? '' : lean.slice(next));
  };
  // (2) the event lemmas
  for (const ev of evInfo) {
    const counterCases = ev.counters.map(c => { const x = fieldVar.get(c.field) + ' ' + c.op + ' ' + c.c;
      return '-9007199254740991 ≤ ' + x + ' ∧ ' + x + ' ≤ 9007199254740991'; });
    patch('theorem step_ev_' + ev.idx + ' ', 'ih', false, ev.guards, counterCases);
    patch('theorem noerr_ev_' + ev.idx + ' ', 'inside', true, ev.guards, counterCases);
  }
  // (3) advance
  for (const [head, h] of [['theorem step_advance ', 'ih'], ['theorem noerr_advance ', 'inside']]) {
    const at = lean.indexOf(head);
    if (at < 0) continue;
    const next = lean.indexOf('\ntheorem ', at + 10);
    let block = lean.slice(at, next);
    const s = firstSimp.exec(block);
    if (!s) continue;
    const pre = head === 'theorem step_advance ' ? ['  all_goals (try (simp only [step, Option.bind_eq_bind, smlNoneBind, chkD, chkI, MAXI] at edge; simp_all))'] : [];
    block = block.slice(0, s.index) + [...pre, ...splitInv(h, true, ''), ...decideLines(inv.guards)].join('\n') + '\n' + block.slice(s.index);
    const rounds = head === 'theorem step_advance '
      ? /  all_goals \(try \(first \| (?:\(rw \[autoLoop\] at edge\) \| )?\(rw \[advanceLoop\] at edge\) \| \(split at edge\)\)\)\n  all_goals try \(simp_all \[[^\]]+\]\)\n/g
      : /  all_goals \(try \(first \| (?:\(rw \[autoLoop\] \) \| )?\(rw \[advanceLoop\] \) \| \(split \)\)\)\n  all_goals try \(simp_all \[[^\]]+\]\)\n/g;
    let n = 0;
    if (!hasAuto) block = block.replace(rounds, (m) => (++n <= 2 ? m : ''));
    if (head === 'theorem step_advance ' && ir.timers.length === 1 && !hasAuto) {
      const parents = new Set(ir.states.map(st => st.parent).filter(Boolean));
      const leaves = ir.states.filter(st => !parents.has(st.name)).map(st => st.name);
      const at0 = 's.' + id('t ' + ir.timers[0].name + ' at'), due = at0 + ' ≤ s.' + id('time') + ' + a0';
      const parts = [];
      leaves.forEach((leaf, li) => {
        for (const [tag, c] of [['fire', due], ['stay', '¬ (' + due + ')']]) {
          let sub = block.replace('theorem step_advance (s target : S) (a0 : Int) (ih : Inv s)',
            'theorem step_advance_' + li + '_' + tag + ' (s target : S) (a0 : Int) (hleaf : s.st = St.' + id(leaf.replace(/\./g, '_')) + ') (hdue : ' + c + ') (ih : Inv s)')
            .replace('; cases leaf', '; subst hleaf').replace(/  all_goals by_cases due0 : [^\n]+\n/, '');
          if (tag === 'stay') {
            const p = sub.indexOf('  all_goals try subst target');
            if (p > 0) sub = sub.slice(0, p).replaceAll('simp_all [Inv, ', 'simp_all [') + '  all_goals try subst target\n' +
              '  all_goals (simp only [Inv, leafNumber, MAXI, eq_self, true_and]; refine ⟨⟨by omega, by omega⟩, ?_⟩; pick_disj)\n';
          }
          parts.push(sub.replace(/\n+$/, '\n'));
        }
      });
      block = parts.join('\n') + '\n' + [
        'theorem step_advance (s target : S) (a0 : Int) (ih : Inv s) (edge : step s (.' + id('advance') + ' a0) = some target) : Inv target := by',
        '  by_cases hdue : ' + due,
        '  · cases hleaf : s.st with',
        ...leaves.map((leaf, li) => '    | ' + id(leaf.replace(/\./g, '_')) + ' => exact step_advance_' + li + '_fire s target a0 hleaf hdue ih edge'),
        '  · cases hleaf : s.st with',
        ...leaves.map((leaf, li) => '    | ' + id(leaf.replace(/\./g, '_')) + ' => exact step_advance_' + li + '_stay s target a0 hleaf hdue ih edge')].join('\n') + '\n';
    }
    lean = lean.slice(0, at) + block + lean.slice(next);
  }
  return { lean, headroom };
}


function strongPlainSplit(lean, ir) {
  const kept = ir.values.filter(v => v.storage !== 'const');
  const fieldVar = new Map(kept.map((v, i) => [v.name, 'v' + i]));
  const intField = new Set(kept.filter(v => ['int', 'duration'].includes(v.type)).map(v => v.name));
  const blockOf = (fn) => { const at = lean.indexOf('def ' + fn + ' '); if (at < 0) return ''; const next = lean.indexOf('\ndef ', at + 4); return next < 0 ? lean.slice(at) : lean.slice(at, next); };
  const countersIn = (text) => { const out = [];
    for (const m of text.matchAll(/let x0 ← \(some \w+\.«([^»]+)»\); let x1 ← \(some \((\d+) : Int\)\); chkI \(x0 ([+-]) x1\)/g)) {
      if (!intField.has(m[1])) continue;
      if (!out.some(c => c.field === m[1] && c.op === m[3] && c.c === Number(m[2]))) out.push({ field: m[1], op: m[3], c: Number(m[2]) }); }
    return out; };
  // the arms of a select: leaf -> counters (one arm per leaf: match s.st with | St.«L» => …)
  const arms = (fn) => { const block = blockOf(fn), out = new Map(), heads = [...block.matchAll(/\n  \| St\.«([^»]+)» =>/g)];
    heads.forEach((h, i) => out.set(h[1], countersIn(block.slice(h.index, i + 1 < heads.length ? heads[i + 1].index : undefined))));
    return { out, all: countersIn(block), heads: heads.length }; };
  if (/\ndef rA_select /.test(lean)) throw new Unsupported('the strong split with conditional headroom does not take auto transitions yet');
  const same = (a, b) => a.field === b.field && a.op === b.op && a.c === b.c;
  const cond = (c) => { const x = 's.' + id(c.field) + ' ' + c.op + ' ' + c.c; return '(-MAXI ≤ ' + x + ' ∧ ' + x + ' ≤ MAXI)'; };
  const caseOf = (c) => { const x = fieldVar.get(c.field) + ' ' + c.op + ' ' + c.c; return '-9007199254740991 ≤ ' + x + ' ∧ ' + x + ' ≤ 9007199254740991'; };
  const headroom = [], admittedLine = (name) => {
    const from = lean.indexOf('def Admitted (s : S) : Ev → Prop');
    const re = new RegExp('(\\n  \\| \\.' + id(name).replace(/[.*+?^${}()|[\]\\]/g, '\\$&') + '(?: [^=\\n]*)? => )([^\\n]*)');
    const m = from < 0 ? null : re.exec(lean.slice(from)); if (!m) throw new Unsupported('the Admitted line of ' + name); m.index += from; return m; };
  const join = (m, extra) => lean.slice(0, m.index) + m[1] + (m[2] === 'True' ? extra : '(' + m[2] + ') ∧ ' + extra) + lean.slice(m.index + m[0].length);
  const lemmaCases = new Map(); // lemma name -> by_cases lines
  // (1) events
  ir.events.forEach((e, idx) => {
    const A = arms('rE' + idx + '_select'); if (!A.all.length) return;
    if (!A.heads) throw new Unsupported('the select of ' + e.name + ' has another shape');
    const parts = A.all.map(c => { const at = [...A.out].filter(([, cs]) => cs.some(x => same(x, c))).map(([l]) => l);
      headroom.push({ event: e.name, value: c.field, op: c.op, by: c.c, states: at });
      return at.length === A.out.size ? cond(c) : '((' + at.map(l => 's.st = .' + id(l)).join(' ∨ ') + ') → ' + cond(c) + ')'; });
    lean = join(admittedLine(e.name), parts.join(' ∧ '));
    for (const n of ['step_ev_' + idx, 'noerr_ev_' + idx]) lemmaCases.set(n, A.all.map(caseOf));
  });
  // (2) the expiries
  const rows = [...(blockOf('dueTimerRows').matchAll(/\((\d+), s\.«t ([^»]+) on», s\.«t ([^»]+) at»\)/g))].map(m => ({ j: Number(m[1]), timer: m[2] }));
  const adv = [], advCases = [];
  for (const { j, timer } of rows) {
    const A = arms('rT' + j + '_select'); if (!A.all.length) continue;
    if (!A.heads) throw new Unsupported('the select of the timer ' + timer + ' has another shape');
    for (const [leaf, cs] of A.out) for (const c of cs) {
      adv.push('(s.st = .' + id(leaf) + ' → s.' + id('t ' + timer + ' at') + ' ≤ s.' + id('time') + ' + d → ' + cond(c) + ')');
      headroom.push({ event: 'advance', timer, value: c.field, op: c.op, by: c.c, states: [leaf] });
      if (!advCases.includes(caseOf(c))) advCases.push(caseOf(c)); }
  }
  if (adv.length) {
    lean = join(admittedLine('advance'), adv.join(' ∧ '));
    for (const n of ['step_advance', 'noerr_advance']) lemmaCases.set(n, advCases);
    const before = '+ delay ≤ MAXI) := admitted';
    if (!lean.includes(before)) throw new Unsupported('the admitted advance of the certificate has another shape');
    lean = lean.replace(before, '+ delay ≤ MAXI) := ⟨admitted.1.1, admitted.1.2⟩');
  }
  if (!headroom.length) throw new Unsupported('no counter changes: the split form is the same');
  // (3) the lemmas: after the cases of the leaf and the Booleans, each counter by cases
  for (const [name, cases] of lemmaCases) {
    const at = lean.indexOf('\ntheorem ' + name + ' '); if (at < 0) throw new Unsupported('the lemma ' + name);
    const next = lean.indexOf('\ntheorem ', at + 10), block = lean.slice(at, next < 0 ? undefined : next);
    const m = /\n  rcases s with [^\n]*; cases leaf\n(?:  all_goals cases v\d+\n)*/.exec(block); if (!m) throw new Unsupported('the lemma ' + name + ' has another shape');
    const pos = m.index + m[0].length;
    lean = lean.slice(0, at) + block.slice(0, pos) + cases.map(c => '  all_goals by_cases counterFits : ' + c + '\n').join('') + block.slice(pos) + (next < 0 ? '' : lean.slice(next));
  }
  return { lean, headroom };
}

function buildTimed(api, src, r, { name = 'Cert', mode = 'diff', split = false } = {}) {
  if (!/^[A-Za-z][A-Za-z_0-9]*$/.test(name)) throw new Unsupported('invalid Lean namespace');
  if (!r || !r.graph?.nodes?.length || !r.profile || r.status !== 'COMPLETE') {
    throw new Unsupported('a nonempty COMPLETE graph is needed');
  }
  const compiled = api.ir(src), view = api.model(src);
  if (!compiled.ok || !view.ok) throw new Unsupported('the model does not compile');
  const ir = compiled.ir;
  const inputs = ir.values.filter(v => v.storage === 'input');
  const enumT = new Set((ir.enums || []).map(e => e.name)), finiteT = (t) => t === 'bool' || enumT.has(t);

  if (!ir.timers.length || inputs.some(v => !finiteT(v.type) && !['int', 'duration'].includes(v.type)) ||
      ir.events.some(e => e.parameters.some(p => !finiteT(p.type) && !['int', 'duration'].includes(p.type))) ||
      ir.values.some(v => v.storage !== 'const' && !['bool', 'int', 'duration'].includes(v.type) && !enumT.has(v.type))) {
    throw new Unsupported('timed certificates currently require Boolean, enum or declared-domain integer/duration inputs, Boolean, enum, integer or declared-domain duration arguments, and supported stored values');
  }
  const inSpecs = inputDomainSpec(inputs, enumT, r.profile);
  const DH = domainHelpers(inSpecs);

  const argSpecs = ir.events.map((e, ei) => {
    const pe = (r.profile.events || []).find(x => x.name === e.name);
    return e.parameters.map((p, pi) => {
      if (p.type === 'bool') return { pi, name: p.name, kind: 'bool' };
      if (enumT.has(p.type)) return { pi, name: p.name, kind: 'enum' };
      const raw = pe && pe.domains && pe.domains[p.name];
      if (Array.isArray(raw) && raw.length > 0 && raw.every(x => Number.isSafeInteger(x) && (p.type !== 'duration' || x >= 0))) {
        return { pi, name: p.name, fullName: e.name + '.' + p.name, type: p.type, kind: 'intDom', vals: [...new Set(raw)], defName: 'ArgDom_' + ei + '_' + pi };
      }
      if (p.type === 'int') return { pi, name: p.name, fullName: e.name + '.' + p.name, type: 'int', kind: 'intOpen' };
      throw new Unsupported('a duration event argument without a domain (' + e.name + '.' + p.name + ')');
    });
  });
  const hasArgInt = argSpecs.some(ev => ev.some(a => a.kind === 'intDom' || a.kind === 'intOpen'));
  const NA = DH.hasInt || hasArgInt; // the events are admitted (Admitted, ReachableAdmitted) with the domains
  const argDomDefs = argSpecs.flat().filter(a => a.kind === 'intDom').map(a => `def ${a.defName} (x : Int) : Prop := ${a.vals.map(v => 'x = ' + intLit(v)).join(' ∨ ')}\n`).join('');
  const argDomainMap = Object.fromEntries(argSpecs.flat().filter(a => a.kind === 'intDom').map(a => [a.fullName, a.vals]));
  const hasAuto = ir.transitions.some(t => t.declaration.trigger.kind === 'AutoTrigger');
  const generated = LG.generate(src, { name, DPP: api, decidableStateEquality: hasAuto, checkedMicrosteps: true });
  if (!generated.ok) throw new Unsupported('the model could not be generated');
  const source = generated.lean;
  const begin = source.indexOf('def step (s : S)');
  const end = source.indexOf('def initWith', begin);
  if (begin < 0 || end < 0) throw new Unsupported('the generated step has another shape');
  const step = source.slice(begin, end);
  const hasInstant = ir.events.length > 0 || inputs.length > 0;
  const observed = step
    .replace('def step (s : S) : Ev → Option S', 'def timedStepRaw (s : S) : Ev → Option (Option S)')
    .replace(/^    \| none => none$/gm, '    | none => some none')
    .replace(/^    \| some \(s1, _\) => invOk s1$/gm, '    | some (s1, _) => (invOk s1).map some')
    .replace(/^(    .*?)(invOk s2)$/gm, '$1($2).map some')
    .replace(/^    (advanceLoop .*?)$/gm, '    ($1).map some');
  const publicOperations = ir.events.length + (inputs.length ? 1 : 0) + 1;
  if ((observed.match(/some none/g) || []).length !== ir.events.length ||
      (observed.match(/\.map some/g) || []).length !== publicOperations) {
    throw new Unsupported('the generated timed operation has another shape');
  }
  const observeClock = `
def checkInstantClock (s : S) : Option (Option S) → Option (Option S)
  | some (some next) => if next.${id('time')} = s.${id('time')} then some (some next) else none
  | other => other

def timedStepR (s : S) (e : Ev) : Option (Option S) :=
  match e with
  | .advance _ => timedStepRaw s e
${hasInstant ? '  | _ => checkInstantClock s (timedStepRaw s e)\n' : ''}
`;

  const inv = timedInvariant(ir, view.model, r.profile, r.graph, mode).replace('def Inv (s : S) : Prop := ',
    'def Inv (s : S) : Prop := (-MAXI ≤ s.' + id('time') + ' ∧ s.' + id('time') + ' ≤ MAXI) ∧ ');
  const leanTypeOf = (t) => t === 'bool' ? 'Bool' : id(t);
  const enumFnNames = (ir.enums || []).map(e => id('enum_' + e.name));
  const quantifiers = inSpecs.map((sp) => '(p' + sp.j + ' : Option ' + sp.leanType + ')').join(' ');
  const args = inSpecs.map((sp) => 'p' + sp.j).join(' ');
  const startupCases = !inSpecs.length ? ''
    : (DH.hasInt ? 'dsimp only [InitAdmitted] at hadm; (' + DH.splitAll(inSpecs.map((sp) => 'p' + sp.j), 'hadm', true) + ') <;> '
      : inputs.map((v, i) => v.type === 'bool' ? 'cases p' + i + ' <;> ' : '(rcases p' + i + ' with _ | p' + i + ' <;> (try cases p' + i + ')) <;> ').join(''));
  const defs = ['step', 'timedStepR', 'timedStepRaw', 'checkInstantClock', 'Option.join', 'chkI', 'chkD', 'MAXI', 'initWith',
    'invOk', 'due', 'dueTimerRows', 'dueScanStep', 'leafNumber', 'chargeMicrostep', 'noPastCheck', 'advanceFinish', 'advanceFire', ...enumFnNames, ...new Set(source.match(/\br(?:[ET]\d+|A)(?:_select)?\b/g) || [])].join(', ');
  const clockIndex = ir.values.filter(v => v.storage !== 'const').length;
  const stateFields = clockIndex + 1 + 2 * ir.timers.length;
  const values = ir.values.filter(v => v.storage === 'var').concat(inputs);
  const stateCases = indent => [
    'rcases s with ⟨leaf, ' +
      Array.from({ length: stateFields }, (_, i) => 'v' + i).join(', ') + '⟩; cases leaf',
    ...values.flatMap((v, i) => v.type === 'bool' || enumT.has(v.type) ? ['all_goals cases v' + i] : []),
    ...ir.timers.map((_, k) => 'all_goals cases v' + (clockIndex + 1 + 2 * k)), // the on flag of each timer
  ].join('\n' + indent);
  const simplify = "simp_all [Inv, Admitted, Option.bind_eq_bind, timedBindSome, and_assoc, exists_and_left, exists_eq_left, exists_eq_left', " + defs + ']';
  const eventCases = (event, indent, location = '', admHyp = null) => {
    const branches = [
      ...ir.events.map((e, ei) => [e.name, ei, [...argSpecs[ei].map(a => a.kind), ...inSpecs.map((sp) => sp.kind === 'int' ? 'IntOpt' : 'Option')]]),
      ...(inputs.length ? [['setInputs', null, inSpecs.map((sp) => sp.kind === 'int' ? 'IntOpt' : 'Option')]] : []),
      ['advance', -1, ['Int']],
    ];
    const lines = ['all_goals cases ' + event + ' with'];
    for (const [ctor, ei, arguments_] of branches) {
      const names = arguments_.map((_, i) => 'a' + i);
      lines.push('  | ' + id(ctor) + ' ' + names.join(' ') + ' =>');
      const paramCount = ei === null || ei === -1 ? 0 : argSpecs[ei].length;
      if (NA && admHyp && ctor !== 'advance') {
        lines.push('    all_goals dsimp only [Admitted] at ' + admHyp);
      }
      arguments_.forEach((type, i) => {
        if (type === 'bool' || type === 'enum') lines.push('    all_goals cases ' + names[i]);
        if (type === 'Option') lines.push('    all_goals rcases ' + names[i] + ' with _ | (_ | _)');
      });
      const openGuards = [];
      if (NA && admHyp && ctor !== 'advance') {
        const cs = conjunctsOf(ei, names.slice(0, paramCount), names.slice(paramCount));
        if (cs.length > 1) lines.push('    all_goals rcases ' + admHyp + ' with ⟨' + cs.map((_, ci) => 'ha' + ci).join(', ') + '⟩');
        cs.forEach((c, ci) => {
          const hn = cs.length === 1 ? admHyp : 'ha' + ci;
          if (c.kind === 'headroom') {
            for (const d of startDurs) {
              if (d > 0) lines.push(`    all_goals (try (have : (-9007199254740991 ≤ v${clockIndex} + ${d} ∧ v${clockIndex} + ${d} ≤ 9007199254740991) ∧ v${clockIndex} ≤ v${clockIndex} + ${d} := by simp [MAXI] at clockFit ${hn}; omega))`);
            }
          } else if (c.kind === 'argDom') {
            lines.push(`    all_goals (dsimp only [${c.spec.defName}] at ${hn}; rcases ${hn} with ${Array(c.spec.vals.length).fill('rfl').join(' | ')})`);
          } else if (c.kind === 'argOpen') {
            // the comparisons of the guards of the event over the argument and the stored values, decided by cases
            const selRe = new RegExp(`def rE${ei}_select[\\s\\S]*?(?=\\ndef rE${ei} )`), selBody = (source.match(selRe) || [''])[0], seen = new Set();
            for (const m of selBody.matchAll(/decide \(([^()]+(?:\([^()]*\)[^()]*)*)\)/g)) {
              let pred = m[1];
              argSpecs[ei].forEach((a, pi) => { pred = pred.split('«arg ' + a.name + '»').join(names[pi]); });
              values.forEach((v, vi) => { pred = pred.split('s.' + id(v.name)).join('v' + vi); });
              if (!pred.includes('s.') && !seen.has(pred)) { seen.add(pred); const hgn = `hg_${ci}_${seen.size}`; openGuards.push(hgn); lines.push(`    all_goals by_cases ${hgn} : ${pred}`); }
            }
          } else if (c.kind === 'inDom') {
            lines.push(`    all_goals (rcases ${c.varName} with _ | ${c.varName} <;> (dsimp only [PatchDom_${c.spec.j}, Dom_${c.spec.j}] at ${hn}; (try contradiction); (try (rcases ${hn} with ${Array(c.spec.vals.length).fill('rfl').join(' | ')}))))`);
          }
        });
      }
      if (ctor === 'advance') {
        const target = 'v' + clockIndex + ' + a0';
        lines.push('    all_goals by_cases delayRange : 0 ≤ a0 ∧ a0 ≤ 9007199254740991');
        lines.push('    all_goals by_cases timeRange : -9007199254740991 ≤ ' + target +
          ' ∧ ' + target + ' ≤ 9007199254740991');
        ir.timers.forEach((_, i) => {
          lines.push('    all_goals by_cases due' + i + ' : v' + (clockIndex + 2 * i + 2) + ' ≤ ' + target);
        });
      }
      lines.push('    all_goals try (' + simplify + ')');
      for (const hgn of openGuards) {
        lines.push(`    all_goals (try (simp only [Int.not_lt.mpr ${hgn}, if_false, ↓reduceIte] at *))`);
        lines.push(`    all_goals (try (simp only [Int.not_le.mpr ${hgn}, if_false, ↓reduceIte] at *))`);
      }
      if (openGuards.length) lines.push('    all_goals try (' + simplify + ')');
      for (let round = 0; round < (hasAuto ? 8 : (NA ? 7 : 5)); round++) {
        const autoRewrite = hasAuto ? '(rw [autoLoop] ' + location + ') | ' : '';
        lines.push('    all_goals (try (first | ' + autoRewrite +
          '(rw [advanceLoop] ' + location + ') | (split ' + location + ')))');
        lines.push('    all_goals try (' + simplify + ')');
      }
      if (location) {
        lines.push('    all_goals try subst target');
        lines.push('    all_goals try (' + simplify + ')');
      }
      lines.push(NA
        ? '    all_goals (first | omega | ((repeat (first | (apply Or.inl; (try simp); omega; done) | apply Or.inr)); (try simp); omega))'
        : '    all_goals omega');
    }
    return lines.join('\n' + indent);
  };
  const reachName = NA ? 'ReachableAdmitted' : 'Reachable';
  const inputVars = inSpecs.map((sp) => 'p' + sp.j);
  // Maximum timer duration started on an event (literal durations in IR + declared duration input domains):
  // starting a timer for d > 0 checks chkI (s.time + d), which requires s.time + d ≤ MAXI.
  let maxStartDur = 0;
  const startDurs = new Set();
  for (const sp of inSpecs) if (sp.kind === 'int' && sp.type === 'duration') for (const d of sp.vals) { startDurs.add(d); maxStartDur = Math.max(maxStartDur, d); }
  for (const a of argSpecs.flat()) if (a.kind === 'intDom' && a.type === 'duration') for (const d of a.vals) { startDurs.add(d); maxStartDur = Math.max(maxStartDur, d); }
  const durToUs = (e) => {
    if (!e || e.kind !== 'Literal' || e.literalType !== 'duration') return null;
    if (typeof e.value === 'number' && Number.isSafeInteger(e.value)) return e.value;
    const m = /^(\d+)(us|ms|s|min)$/.exec(String(e.value));
    return m ? Number(m[1]) * { us: 1, ms: 1e3, s: 1e6, min: 6e7 }[m[2]] : null;
  };
  const walkDur = (node) => {
    if (!node || typeof node !== 'object') return;
    if (Array.isArray(node)) { node.forEach(walkDur); return; }
    if (node.kind === 'TimerStartStatement') { const d = durToUs(node.duration); if (d !== null && d > 0) { startDurs.add(d); maxStartDur = Math.max(maxStartDur, d); } }
    for (const v of Object.values(node)) walkDur(v);
  };
  walkDur(ir);
  const startHeadroom = maxStartDur > 0 ? `s.${id('time')} + (${maxStartDur} : Int) ≤ MAXI` : '';
  // the conjuncts of the admission of an event (ei null: setInputs), in this order: its argument domains, the input domains, the headroom
  function conjunctsOf(ei, qVars, pVars) {
    const cs = [];
    if (ei !== null && ei !== undefined && ei >= 0) for (const a of argSpecs[ei]) {
      if (a.kind === 'intDom') cs.push({ kind: 'argDom', spec: a, prop: `${a.defName} ${qVars[a.pi]}` });
      else if (a.kind === 'intOpen') cs.push({ kind: 'argOpen', spec: a, prop: `(-MAXI ≤ ${qVars[a.pi]} ∧ ${qVars[a.pi]} ≤ MAXI)` });
    }
    for (const sp of DH.intSpecs) cs.push({ kind: 'inDom', spec: sp, varName: pVars[sp.j], prop: `PatchDom_${sp.j} ${pVars[sp.j]}` });
    if (startHeadroom) cs.push({ kind: 'headroom', prop: startHeadroom });
    return cs;
  }
  const eventAdmProp = (ei) => { const cs = conjunctsOf(ei, ei === null ? [] : argSpecs[ei].map((_, pi) => 'q' + pi), inputVars); return cs.length ? cs.map(c => c.prop).join(' ∧ ') : 'True'; };
  const admDefLines = NA ? (
    DH.defs + argDomDefs +
    (DH.hasInt ? `\ndef InitAdmitted ${quantifiers} : Prop := ${DH.initPred(inputVars)}\n` : '') +
    `\ndef Admitted (s : S) : Ev → Prop\n` +
    `  | .advance d => (0 ≤ d ∧ d ≤ MAXI) ∧ (-MAXI ≤ s.${id('time')} + d ∧ s.${id('time')} + d ≤ MAXI)\n` +
    ir.events.map((e, ei) => `  | .${id(e.name)}${e.parameters.map((_, pi) => ' q' + pi).join('')}${args ? ' ' + args : ''} => ${eventAdmProp(ei)}`).join('\n') +
    (ir.events.length ? '\n' : '') +
    (inputs.length ? `  | .${id('setInputs')} ${args} => ${eventAdmProp(null)}\n` : '') +
    `\ninductive ReachableAdmitted : S → Prop where\n` +
    `  | init {s : S}${inSpecs.length ? ' ' + inSpecs.map((sp) => '{p' + sp.j + ' : Option ' + sp.leanType + '}').join(' ') : ''} : ${DH.hasInt ? `InitAdmitted ${args} → ` : ''}initWith${args ? ' ' + args : ''} = some s → ReachableAdmitted s\n` +
    `  | step {s s' : S} {e : Ev} : ReachableAdmitted s → Admitted s e → step s e = some s' → ReachableAdmitted s'\n`
  ) : (
    `def Admitted (s : S) : Ev → Prop\n` +
    `  | .advance d => (0 ≤ d ∧ d ≤ MAXI) ∧ (-MAXI ≤ s.${id('time')} + d ∧ s.${id('time')} + d ≤ MAXI)\n` +
    (ir.events.length || inputs.length ? '  | _ => True\n' : '')
  );

  const startDurations = (fn) => {
    const at = source.indexOf('def ' + fn + ' ');
    if (at < 0) return [];
    const next = source.indexOf('\ndef ', at + 4), block = next < 0 ? source.slice(at) : source.slice(at, next);
    const found = new Set(), re = /let (v\d+) := \((\d+) : Int\)\s*\r?\n\s*let \1d ← chkI/g;
    for (let m; (m = re.exec(block));) if (Number(m[2]) > 0) found.add(Number(m[2]));
    return [...found].sort((a, b) => a - b);
  };
  const splitParts = () => {
    const commonDefs = ['step', 'timedStepR', 'timedStepRaw', 'checkInstantClock', 'Option.join', 'chkI', 'chkD', 'MAXI', 'initWith',
      'invOk', 'dueTimerRows', 'leafNumber', 'chargeMicrostep', 'noPastCheck', ...enumFnNames];
    const advExtraDefs = ['due', 'dueScanStep', 'advanceFinish', 'advanceFire', ...new Set(source.match(/\br(?:T\d+|A)(?:_select)?\b/g) || [])];
    const autoDurs = hasAuto ? startDurations('rA_select') : [];
    const inputParams = inputs.map((v, i) => ({ name: 'ip' + i, type: leanTypeOf(v.type), opt: true }));
    const branches = [
      ...ir.events.map((e, idx) => {
        const durs = [...new Set([...startDurations('rE' + idx + '_select'), ...autoDurs])].sort((a, b) => a - b);
        return { kind: 'event', idx, name: e.name, durs, tag: 'ev_' + idx,
          params: [...e.parameters.map((q, i) => ({ name: 'a' + i, type: leanTypeOf(q.type), opt: false })), ...inputParams] };
      }),
      ...(inputs.length ? [{ kind: 'setInputs', name: 'setInputs', durs: autoDurs, tag: 'setInputs', params: inputParams }] : []),
      { kind: 'advance', name: 'advance', durs: [], tag: 'advance', params: [{ name: 'a0', type: 'Int', opt: false }] },
    ];
    const admitted = ['def Admitted (s : S) : Ev → Prop'];
    for (const b of branches) {
      const pat = b.params.map(() => '_').join(' '), maxD = b.durs.length ? b.durs[b.durs.length - 1] : 0, t = 's.' + id('time');
      if (b.kind === 'advance') admitted.push('  | .' + id('advance') + ' d => (0 ≤ d ∧ d ≤ MAXI) ∧ (-MAXI ≤ ' + t + ' + d ∧ ' + t + ' + d ≤ MAXI)');
      else admitted.push('  | .' + id(b.name) + (pat ? ' ' + pat : '') + ' => ' + (maxD > 0 ? '-MAXI ≤ ' + t + ' + ' + maxD + ' ∧ ' + t + ' + ' + maxD + ' ≤ MAXI' : 'True'));
    }
    const simpBase = "Inv, Admitted, Option.bind_eq_bind, smlSomeBind, smlNoneBind, Pure.pure, Option.pure_def, beq_iff_eq, timedBindSome, and_assoc, exists_and_left, exists_eq_left, exists_eq_left'";
    const paramSplits = (params) => params.flatMap(q => q.opt ? ['  all_goals (rcases ' + q.name + ' with _ | ' + q.name + ' <;> (try cases ' + q.name + '))']
      : q.type !== 'Int' ? ['  all_goals cases ' + q.name] : []);
    const lemmas = branches.map(b => {
      const binders = b.params.map(q => '(' + q.name + ' : ' + (q.opt ? 'Option ' : '') + q.type + ')').join(' ');
      const ev = '(.' + id(b.name) + ' ' + b.params.map(q => q.name).join(' ') + ')';
      const local = b.kind === 'event' ? [...commonDefs, 'rE' + b.idx + '_select', 'rE' + b.idx, ...(hasAuto ? ['rA_select', 'rA'] : [])]
        : b.kind === 'setInputs' ? [...commonDefs, ...(hasAuto ? ['rA_select', 'rA'] : [])] : [...commonDefs, ...advExtraDefs];
      const simp = 'simp_all [' + simpBase + ', ' + local.join(', ') + ']', clock = 'v' + clockIndex;
      const cases = [
        ...paramSplits(b.params),
        ...b.durs.flatMap(d => ['  all_goals by_cases start_' + d + ' : -9007199254740991 ≤ ' + clock + ' + ' + d + ' ∧ ' + clock + ' + ' + d + ' ≤ 9007199254740991',
          '  all_goals have hle_' + d + ' : ' + clock + ' ≤ ' + clock + ' + ' + d + ' := by omega']),
        ...(b.kind === 'advance' ? ['  all_goals by_cases delayRange : 0 ≤ a0 ∧ a0 ≤ 9007199254740991',
          '  all_goals by_cases timeRange : -9007199254740991 ≤ ' + clock + ' + a0 ∧ ' + clock + ' + a0 ≤ 9007199254740991',
          ...ir.timers.map((_, i) => '  all_goals by_cases due' + i + ' : v' + (clockIndex + 2 * i + 2) + ' ≤ ' + clock + ' + a0')] : []),
        '  all_goals try (' + simp + ')'];
      const rounds = b.kind === 'advance' ? (hasAuto ? 8 : 5) : (hasAuto ? 5 : 1);
      const loop = (loc) => Array.from({ length: rounds }, () => ['  all_goals (try (first | ' + (hasAuto ? '(rw [autoLoop] ' + loc + ') | ' : '') +
        (b.kind === 'advance' ? '(rw [advanceLoop] ' + loc + ') | ' : '') + '(split ' + loc + ')))', '  all_goals try (' + simp + ')']).flat();
      const head = (h, keep = []) => ['  have timerSafety := (noPastTimers_fields s).mp (invariant_noPast s ' + h + ')',
        '  have clockFit : -MAXI ≤ s.' + id('time') + ' ∧ s.' + id('time') + ' ≤ MAXI := ' + h + '.1', ...keep, '  ' + stateCases('  ')];
      return ['theorem step_' + b.tag + ' (s target : S) ' + binders + ' (ih : Inv s) (edge : step s ' + ev + ' = some target) : Inv target := by',
        // the clock range also kept under KeepClock (not opened by simp_all): Lean 4.25 lost the lower bound of the time before the last omega
        ...head('ih', ['  have clockKeep : KeepClock s.' + id('time') + ' := by unfold KeepClock; exact ih.1']), ...cases, ...loop('at edge'), '  all_goals try subst target', '  all_goals try (' + simp + ')',
        '  all_goals (try (unfold KeepClock at clockKeep; simp only [MAXI] at clockKeep))', '  all_goals omega', '',
        'theorem noerr_' + b.tag + ' (s : S) ' + binders + ' (inside : Inv s) (admitted : Admitted s ' + ev + ') : timedStepR s ' + ev + ' ≠ none := by',
        ...head('inside'), ...cases, ...loop(''), '  all_goals omega'].join('\n');
    });
    const dispatch = (fmt) => branches.map(b => { const ns = b.params.map(q => q.name).join(' '); return fmt(b, ns ? ' ' + ns : ''); }).join('\n');
    return { admitted: admitted.join('\n') + '\n', lemmas: '@[irreducible] def KeepClock (x : Int) : Prop := -MAXI ≤ x ∧ x ≤ MAXI\n\n' + lemmas.join('\n\n') + '\n',
      stepBody: '    cases event with\n' + dispatch((b, ns) => '    | ' + id(b.name) + ns + ' => exact step_' + b.tag + ' s target' + ns + ' ih edge'),
      noerrBody: '  cases e with\n' + dispatch((b, ns) => '  | ' + id(b.name) + ns + ' => exact noerr_' + b.tag + ' s' + ns + ' inside admitted') };
  };

  if (split && DH.hasInt) throw new Unsupported('the split form does not yet cover declared-domain integer or duration inputs');
  if (split && hasArgInt) throw new Unsupported('the split form does not yet cover integer or duration event arguments');
  const sp = split ? splitParts() : null;
  const cert = `
${inv}
${hasAuto ? 'attribute [local irreducible] autoLoop advanceLoop' : ''}
@[local simp] theorem flattenTimedMap (o : Option S) : (o.map some).bind id = o := by
  cases o <;> rfl
set_option maxRecDepth 1500
set_option maxHeartbeats 1000000

${sp ? sp.admitted : admDefLines}
theorem init_ok ${quantifiers}${DH.hasInt ? ' (hadm : InitAdmitted ' + args + ')' : ''} : ∃ s, initWith ${args} = some s ∧ Inv s := by
  ${startupCases}simp [Inv, autoLoop, ${defs}]

theorem invariant_noPast (s : S) (inside : Inv s) : NoPastTimers s := by
  rw [noPastTimers_fields]
  ${stateCases('  ')}
  all_goals simp_all [Inv, leafNumber${enumFnNames.length ? ', ' + enumFnNames.join(', ') : ''}]
  all_goals (try (rcases inside with ⟨_, inside⟩))
  all_goals (repeat' (rcases inside with inside | inside))
  all_goals (try simp_all)
  all_goals omega
${sp ? '\n' + sp.lemmas : ''}
theorem inv_reach : ∀ s, ${reachName} s → Inv s := by
  intro s reached
  induction reached with
  | init ${DH.hasInt ? 'hadm ' : ''}initial =>
    obtain ⟨_, found, inside⟩ := init_ok ${inputs.map(() => '_').join(' ')}${DH.hasInt ? ' hadm' : ''}
    rw [initial] at found
    cases found
    exact inside
  | @step s target event _ ${NA ? 'admitted ' : ''}edge ih =>
${sp ? sp.stepBody : `    have timerSafety := (noPastTimers_fields s).mp (invariant_noPast s ih)
    have clockFit : -MAXI ≤ s.${id('time')} ∧ s.${id('time')} ≤ MAXI := ih.1
    ${stateCases('    ')}
    ${NA ? 'all_goals (simp [Inv, leafNumber] at ih; (try (rcases ih with ⟨_, ih⟩)); repeat\' (rcases ih with ih | ih))' : ''}
    ${eventCases('event', '    ', 'at edge', NA ? 'admitted' : null)}`}

theorem no_error : ∀ s, ${reachName} s → ∀ e, Admitted s e → timedStepR s e ≠ none := by
  intro s reached e admitted
  have inside := inv_reach s reached
${sp ? sp.noerrBody : `  have timerSafety := (noPastTimers_fields s).mp (invariant_noPast s inside)
  have clockFit : -MAXI ≤ s.${id('time')} ∧ s.${id('time')} ≤ MAXI := inside.1
  ${stateCases('  ')}
  ${NA ? 'all_goals (simp [Inv, leafNumber] at inside; (try (rcases inside with ⟨_, inside⟩)); repeat\' (rcases inside with inside | inside))' : ''}
  ${eventCases('e', '  ', '', NA ? 'admitted' : null)}`}

-- Reachability and the error check use the same operation result.
-- Inner none is a rejection. An accepted successor satisfies Inv.
theorem certifiedOperation (s : S) (e : Ev) (reached : ${reachName} s) (admitted : Admitted s e) :
    ∃ outcome, timedStepR s e = some outcome ∧ ∀ next, outcome = some next → Inv next := by
  have safe := no_error s reached e admitted
  cases observed : timedStepR s e with
  | none => exact False.elim (safe observed)
  | some outcome =>
    refine ⟨outcome, rfl, ?_⟩
    intro next accepted
    have edge : step s e = some next := by
      simp [step, observed, accepted, Option.join]
    exact inv_reach next (${reachName}.step reached ${NA ? 'admitted ' : ''}edge)

theorem certifiedAdvance (s : S) (delay : Int) (reached : ${reachName} s)
    (admitted : Admitted s (.advance delay)) :
    ∃ next times count,
      timedStepR s (.advance delay) = some (some next) ∧ Inv next ∧
      AdvanceExpiryTrace (s.${id('time')} + delay) s 0 times next count ∧ times.Pairwise (· ≤ ·) ∧
      (∀ stamp ∈ times, s.${id('time')} ≤ stamp ∧ stamp ≤ s.${id('time')} + delay) ∧
      next.${id('time')} = s.${id('time')} + delay := by
  have allowed : (0 ≤ delay ∧ delay ≤ MAXI) ∧
      (-MAXI ≤ s.${id('time')} + delay ∧ s.${id('time')} + delay ≤ MAXI) := admitted
  have unfolded : timedStepR s (.advance delay) =
      (advanceLoop ${ir.limits.microsteps + 1} s (s.${id('time')} + delay) 0).map some := by
    simp [timedStepR, timedStepRaw, chkD, chkI, allowed.1, allowed.2]
  obtain ⟨outcome, result, closed⟩ := certifiedOperation s (.advance delay) reached admitted
  cases ran : advanceLoop ${ir.limits.microsteps + 1} s (s.${id('time')} + delay) 0 with
  | none => simp [unfolded, ran] at result
  | some next =>
    have accepted : outcome = some next := by simpa [unfolded, ran] using result.symm
    have safe := invariant_noPast s (inv_reach s reached)
    obtain ⟨times, count, trace, ordered, range⟩ :=
      advanceLoop_checked_order _ s _ 0 next safe (by decide) ran
    exact ⟨next, times, count, by simp [unfolded, ran], closed next accepted, trace, ordered, range,
      advanceLoop_time _ s _ 0 next (by decide) ran⟩

-- A rejected operation keeps the previous committed state. Error and
-- rejection are distinct outcomes in the generated semantics.
def WaitWitness (s : S) (e : Ev) (outcome : Option S) : Prop :=
  ∀ delay, e = .advance delay → ∃ next times count, outcome = some next ∧
    AdvanceExpiryTrace (s.${id('time')} + delay) s 0 times next count ∧ times.Pairwise (· ≤ ·) ∧
    (∀ stamp ∈ times, s.${id('time')} ≤ stamp ∧ stamp ≤ s.${id('time')} + delay) ∧
    next.${id('time')} = s.${id('time')} + delay

def PublicDuration : Ev → Int
  | .advance delay => delay
${hasInstant ? '  | _ => 0\n' : ''}
theorem checkedInstant_time (s : S) (raw : Option (Option S)) (outcome : Option S)
    (h : checkInstantClock s raw = some outcome) : (outcome.getD s).${id('time')} = s.${id('time')} := by
  cases raw with
  | none => contradiction
  | some observed =>
    cases observed with
    | none =>
      cases h
      rfl
    | some next =>
      by_cases same : next.${id('time')} = s.${id('time')}
      · simp [checkInstantClock, same] at h
        rw [← h]
        exact same
      · simp [checkInstantClock, same] at h

theorem certifiedStep_time (s : S) (e : Ev) (outcome : Option S)
    (reached : ${reachName} s) (admitted : Admitted s e) (result : timedStepR s e = some outcome) :
    (outcome.getD s).${id('time')} = s.${id('time')} + PublicDuration e := by
  cases e
  case advance delay =>
    obtain ⟨next, _, _, accepted, _, _, _, _, clock⟩ := certifiedAdvance s delay reached admitted
    have same : outcome = some next := Option.some.inj (result.symm.trans accepted)
    simpa [same, PublicDuration] using clock
  all_goals
    simp only [timedStepR] at result
    simpa [PublicDuration] using checkedInstant_time s _ outcome result

inductive CertifiedPrefix : S → List Ev → S → Prop where
  | nil : CertifiedPrefix s [] s
  | cons : Admitted s e → timedStepR s e = some outcome → WaitWitness s e outcome →
      (outcome.getD s).${id('time')} = s.${id('time')} + PublicDuration e →
      Inv (outcome.getD s) → CertifiedPrefix (outcome.getD s) rest last →
      CertifiedPrefix s (e :: rest) last

-- Either every operation can be certified, or the first inadmissible
-- operation is identified after a fully certified prefix.
theorem certifiedPublicPrefix (s : S) (operations : List Ev) (reached : ${reachName} s) :
    (∃ last, CertifiedPrefix s operations last ∧ ${reachName} last ∧ Inv last) ∨
    (∃ prefixOps rejected nextOps before, operations = prefixOps ++ rejected :: nextOps ∧
      CertifiedPrefix s prefixOps before ∧ ${reachName} before ∧ Inv before ∧ ¬ Admitted before rejected) := by
  induction operations generalizing s with
  | nil => exact .inl ⟨s, .nil, reached, inv_reach s reached⟩
  | cons e rest ih =>
    classical
    by_cases admitted : Admitted s e
    · obtain ⟨outcome, result, _⟩ := certifiedOperation s e reached admitted
      have continued : ${reachName} (outcome.getD s) := by
        cases seen : outcome with
        | none => exact reached
        | some next =>
          apply ${reachName}.step reached ${NA ? 'admitted ' : ''}(e := e)
          simp [step, result, seen, Option.join]
      have witness : WaitWitness s e outcome := by
        intro delay eq
        subst e
        obtain ⟨next, times, count, accepted, _, trace, sorted, range, clock⟩ :=
          certifiedAdvance s delay reached admitted
        have same : outcome = some next := Option.some.inj (result.symm.trans accepted)
        exact ⟨next, times, count, same, trace, sorted, range, clock⟩
      have elapsed := certifiedStep_time s e outcome reached admitted result
      have inside := inv_reach _ continued
      rcases ih (outcome.getD s) continued with completed | stopped
      · obtain ⟨last, tail, finalReach, finalInv⟩ := completed
        exact .inl ⟨last, .cons admitted result witness elapsed inside tail, finalReach, finalInv⟩
      · obtain ⟨prefixOps, rejected, nextOps, before, splitAt, tail, found, finalInv, denied⟩ := stopped
        exact .inr ⟨e :: prefixOps, rejected, nextOps, before, congrArg (List.cons e) splitAt,
          .cons admitted result witness elapsed inside tail, found, finalInv, denied⟩
    · exact .inr ⟨[], e, rest, s, rfl, .nil, reached, inv_reach s reached, admitted⟩

theorem CertifiedPrefix.clock {s last : S} {ops : List Ev} (path : CertifiedPrefix s ops last) :
    last.${id('time')} = s.${id('time')} + (ops.map PublicDuration).sum := by
  induction path with
  | nil => simp
  | cons _ _ _ elapsed _ _ ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

theorem CertifiedPrefix.clock_monotone {s last : S} {ops : List Ev}
    (path : CertifiedPrefix s ops last) : s.${id('time')} ≤ last.${id('time')} := by
  induction path with
  | nil => omega
  | @cons s e outcome rest last allowed _ _ elapsed _ _ ih =>
    have nonnegative : 0 ≤ PublicDuration e := by
      cases e <;> simp_all [PublicDuration, Admitted]
    omega

#print axioms ${id(name)}.init_ok
#print axioms ${id(name)}.inv_reach
#print axioms ${id(name)}.certifiedPublicPrefix
`;
  const ns = source.lastIndexOf('end ' + id(name));
  const committed = 'def step (s : S) (e : Ev) : Option S := (timedStepR s e).join\n\n';
  const lean = source.slice(0, begin) + observed + observeClock + committed + source.slice(end, ns) + cert + '\n' + source.slice(ns);
  let strong = split === 'strong' ? strongSplit(lean, ir) : split === 'strongPlain' || split === 'nodeSplit' ? strongPlainSplit(lean, ir) : null;
  // (math A-6): the per-leaf form of the strongPlain certificate (adapters/lean-node-split.cjs)
  let perLeaf = null;
  if (split === 'nodeSplit') { perLeaf = require('@stateprove/core').leanNodeSplit.nodeSplit(strong.lean, strong.headroom); strong = { lean: perLeaf.lean, headroom: perLeaf.headroom }; }
  return { lean: strong ? strong.lean : lean, nodes: r.graph.nodes.length, split, ...(strong && strong.headroom.length ? { counterHeadroom: strong.headroom } : {}),
    ...(perLeaf ? { advanceHeadroom: perLeaf.advanceHeadroom, invariantNodes: perLeaf.invariantNodes } : {}),
    ...(DH.hasInt ? { inputDomains: DH.assumptions } : {}), ...(Object.keys(argDomainMap).length ? { argDomains: argDomainMap } : {}) };
}

// (C-22): the whole proof first; when Lean does not accept it (or the model has an enum input, which only the split form
// cases), the split form. The split form admits an event only with the headroom of its timer starts, which is said in semantics.
function certifyTimed(api, src, r, opts = {}) {
  const run = (split) => {
    const b = buildTimed(api, src, r, { ...opts, split });
    // (math A-6): the per-leaf form takes minutes on a large invariant (ClipboardHelper, 171 nodes: about 9 minutes); over 100
    // nodes Lean runs on one thread (its lemmas in parallel need more memory than a machine of 16 GB has)
    const large = split === 'nodeSplit' && b.invariantNodes > 100;
    return { ...check(b.lean, { ...opts, timeoutMs: opts.timeoutMs ?? (split === 'nodeSplit' ? 900000 : split === 'strong' || split === 'strongPlain' ? 150000 : 30000), leanArgs: large ? ['-j1'] : [] }), nodes: b.nodes,
      ...(split === 'nodeSplit' ? { invariantNodes: b.invariantNodes, advanceHeadroom: b.advanceHeadroom, ...(large ? { leanThreads: 1 } : {}) } : {}), ...(b.inputDomains ? { inputDomains: b.inputDomains } : {}), ...(b.argDomains ? { argDomains: b.argDomains } : {}),
      ...(b.counterHeadroom ? { counterHeadroom: b.counterHeadroom } : {}), mode: opts.mode ?? 'diff', split,
      integers: 'safe', semantics: split === 'nodeSplit' ? 'generated Lean timed step (the proofs per leaf of the state machine) with admitted advances and events admitted with the clock headroom of the timers they start and the headroom of the counters they change in the states where they change them' + (b.advanceHeadroom === 'dropped' ? '; an advance admitted with no counter headroom (the invariant bounds the counters its expiries change)' : ', an advance admitted with the headroom of the counters the expiries it reaches change (counterHeadroom)')
        : split === 'strongPlain' ? 'generated Lean timed step with admitted advances and events admitted with the clock headroom of the timers they start and the headroom of the counters they change in the states where they change them, an advance admitted with the headroom of the counters the expiries it reaches change (counterHeadroom)'
        : split === 'strong' ? 'generated Lean timed step with admitted advances and events admitted with the clock headroom of the timers they start and the headroom of the counters they change (counterHeadroom: an event at the edge of the safe integers is not covered)'
        : split ? 'generated Lean timed step with admitted advances and events admitted with the clock headroom of the timers they start'
        : 'generated Lean timed step with admitted advances' + (b.argDomains ? ' and events admitted only with arguments of their domains (argDomains)' : '') };
  };
  try {
    // (C-25): then the strong split form (the counter headroom said in the result: counterHeadroom)
    if (opts.split === true || opts.split === 'strong' || opts.split === 'strongPlain' || opts.split === 'nodeSplit') return run(opts.split);
    const first = run(false);
    if (first.result === 'PROVED' || opts.split === false) return first;
    const tried = [];

    for (const form of [true, 'strong', 'nodeSplit']) {
      try { const next = run(form); if (next.result === 'PROVED') return { ...next, splitTried: tried }; tried.push(next.result); }
      catch (error) { if (!(error instanceof Unsupported)) throw error; tried.push('NOT_SUPPORTED'); }
    }
    return { ...first, splitTried: tried };
  } catch (error) {
    if (error instanceof Unsupported) return { result: 'NOT_SUPPORTED', why: error.message };
    throw error;
  }
}

module.exports = { certify, build, check, Unsupported, buildTimed, certifyTimed };

if (require.main === module) {
  try {
    if (process.argv.length < 4 || process.argv.length > 5) {
      throw new Error('Usage: node lean-certificate.cjs MODEL.dpp GRAPH.json [diff|region]');
    }
    const { DPP } = require('./dpp-compat.cjs');
    const source = fs.readFileSync(process.argv[2], 'utf8');
    const graph = JSON.parse(fs.readFileSync(process.argv[3], 'utf8'));
    const result = certifyTimed(DPP, source, graph, { mode: process.argv[4] });
    process.stdout.write(JSON.stringify(result, null, 2) + '\n');
    if (result.result !== 'PROVED') process.exitCode = 1;
  } catch (error) {
    process.stderr.write(error.message + '\n');
    process.exitCode = 1;
  }
}

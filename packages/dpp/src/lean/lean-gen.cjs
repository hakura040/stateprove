'use strict';

const crypto = require('crypto'), fs = require('fs'), path = require('path'), cp = require('child_process');
const sha = (t) => crypto.createHash('sha256').update(String(t), 'utf8').digest('hex');
const ALLOWED_AXIOMS = Object.freeze(['propext', 'Classical.choice', 'Quot.sound']);
// A Lean name between « and » must not contain « or », a line break or another control character: such a name ends the
// quoted identifier and puts its rest into the Lean file as commands (#eval runs code when Lean checks the file)
const id = (n) => {
  const s = String(n);
  if (!s || /[«»\u0000-\u001f\u007f\u2028\u2029]/.test(s)) throw Object.assign(new Error('Invalid Lean name ' + JSON.stringify(s) + ': it must be non-empty, without «, », line breaks or control characters'), { code: 'LEAN_NAME_INVALID' });
  return '«' + s + '»';
};
const aid = (n) => id('arg ' + n); // an argument of an event: its own name, never one of the generated code (s, k, p, …)
const ctor = (st) => 'St.' + id(st.replace(/\./g, '_'));
const utf8 = (a, b) => Buffer.compare(Buffer.from(a, 'utf8'), Buffer.from(b, 'utf8'));
const MAXI = '9007199254740991';
const PRELUDE = [
  'def MAXI : Int := ' + MAXI,

  'theorem smlSomeBind {A B : Type} (a : A) (f : A → Option B) : (some a).bind f = f a := rfl',
  'theorem smlNoneBind {A B : Type} (f : A → Option B) : (none : Option A).bind f = none := rfl',
  'def chkI (x : Int) : Option Int := if -MAXI ≤ x ∧ x ≤ MAXI then some x else none',
  'def chkD (x : Int) : Option Int := if 0 ≤ x ∧ x ≤ MAXI then some x else none',
  'def chkR (x : Float) : Option Float := if x.isFinite then some (if x == 0 then 0 else x) else none',
  'def fToI (x : Float) : Option Int := if x.isFinite ∧ x.abs ≤ 9007199254740991.0 then chkI x.toInt64.toInt else none',
  'def roundV53 (x : Float) : Float := let t := (if x ≥ 0 then x.floor else x.ceil); if (x - t).abs ≥ 0.5 then (if x > 0 then t + 1 else if x < 0 then t - 1 else t) else t',
  'def isIntF (x : Float) : Bool := x.isFinite && x.floor == x',
  'theorem chkI_some (x y : Int) : chkI x = some y ↔ ((-MAXI ≤ x ∧ x ≤ MAXI) ∧ x = y) := by',
  '  unfold chkI; by_cases hx : -MAXI ≤ x ∧ x ≤ MAXI <;> simp [hx]',
  'theorem chkD_some (x y : Int) : chkD x = some y ↔ ((0 ≤ x ∧ x ≤ MAXI) ∧ x = y) := by',
  '  unfold chkD; by_cases hx : 0 ≤ x ∧ x ≤ MAXI <;> simp [hx]',
];
const realLit = (v) => { const n = Number(v); if (n === 0) return '0.0'; let s = String(n); if (!/[.e]/.test(s)) s += '.0'; else if (/e/.test(s) && !/\./.test(s.split('e')[0])) s = s.replace('e', '.0e'); return s; };
function generate(source, { name = 'Model', property = null, on = null, decidableStateEquality = false, checkedMicrosteps = false, DPP = require('./dpp-compat.cjs').DPP } = {}) {
  const r = DPP.ir(source); if (!r || !r.ok) return { ok: false, code: 'MODEL_INVALID', unsupported: ['the model does not compile (check MODEL.dpp says why)'] };
  const ir = r.ir, no = [], members = (st) => (st.declaration && st.declaration.members) || [];
  const enums = Object.create(null); for (const e of ir.enums || []) enums[e.name] = e.members;
  const BASIC = new Set(['int', 'bool', 'real', 'string', 'duration']), okType = (t) => BASIC.has(t) || Object.hasOwn(enums, t);
  const vars = ir.values.filter((v) => v.storage === 'var'), inputs = ir.values.filter((v) => v.storage === 'input'), consts = ir.values.filter((v) => v.storage === 'const');
  for (const v of ir.values) if (!okType(v.type)) no.push('the type ' + v.type + ' of ' + v.name);
  for (const e of ir.events) for (const p of e.parameters) if (!okType(p.type)) no.push('the type ' + p.type + ' of ' + e.name + '.' + p.name);
  const typeOf = Object.create(null); for (const v of ir.values) typeOf[v.name] = v.type;
  const leanType = (t) => t === 'int' || t === 'duration' ? 'Int' : t === 'bool' ? 'Bool' : t === 'real' ? 'Float' : t === 'string' ? 'String' : id(t);
  const UNIT = { us: 1n, ms: 1000n, s: 1000000n, min: 60000000n };
  const lit = (t, v) => t === 'bool' ? (String(v) === 'true' ? 'true' : 'false') : t === 'int' || t === 'duration' ? '(' + String(v) + ' : Int)' : t === 'real' ? '(' + realLit(v) + ' : Float)' : t === 'string' ? JSON.stringify(String(v)) : id(t) + '.' + id(String(v));
  const constVal = Object.create(null); for (const c of consts) constVal[c.name] = c.initial;
  const timers = (ir.timers || []).map((t) => t.name).slice().sort(utf8), tOn = (t) => id('t ' + t + ' on'), tAt = (t) => id('t ' + t + ' at'), TIME = id('time');
  // ---- expressions: { t: a Lean term, ty: its type, tot: whether it cannot fail } (a term that can fail is of type Option T: none is the
  // runtime error of V53). What cannot fail stays a plain term (comparisons, logic, names, literals, a negation, abs, min, max, to_real):
  // the same values, and a smaller model for the proofs
  const T = (t, ty) => ({ t, ty, tot: true }), O = (t, ty) => ({ t, ty, tot: false }), opt = (x) => x.tot ? '(some ' + x.t + ')' : x.t;
  // f(a, b) of the plain values; total f: a plain term when a and b are; else a do-block
  const comb = (xs, f, ty, total) => { if (total && xs.every((x) => x.tot)) return T(f(...xs.map((x) => x.t)), ty);
    const ns = xs.map((_, i) => 'x' + i), body = f(...ns); return O('(do ' + xs.map((x, i) => 'let x' + i + ' ← ' + opt(x) + '; ').join('') + (total ? 'pure (' + body + ')' : body) + ')', ty); };
  const expr = (n, s, args) => {
    if (!n) throw new Error('empty');
    switch (n.kind) {
      case 'Literal': {
        if (n.literalType === 'duration') { const m = /^(\d+)(us|ms|s|min)$/.exec(n.value); const v = BigInt(m[1]) * UNIT[m[2]]; return v <= 9007199254740991n ? T('(' + v + ' : Int)', 'duration') : O('none', 'duration'); }
        if (n.literalType === 'int') return T('(' + n.value + ' : Int)', 'int'); // a literal is a safe integer (checked when the model is read)
        if (n.literalType === 'real') return T('(' + realLit(n.value) + ' : Float)', 'real');
        return T(lit(n.literalType, n.value), n.literalType); }
      case 'NameExpression': { const k = n.parts[0];
        if (n.parts.length === 1 && k === 'PI' && !Object.hasOwn(typeOf, k) && !(args && Object.hasOwn(args, k))) return T('(3.141592653589793 : Float)', 'real');
        if (args && Object.hasOwn(args, k)) return T(aid(k), args[k]);
        if (Object.hasOwn(constVal, k)) return T(lit(constVal[k].type, constVal[k].value), constVal[k].type);
        if (Object.hasOwn(typeOf, k)) return T(s + '.' + id(k), typeOf[k]);
        throw new Error('the name ' + k); }
      case 'QualifiedNameExpression': if (n.parts.length === 2 && Object.hasOwn(enums, n.parts[0])) return T(lit(n.parts[0], n.parts[1]), n.parts[0]); throw new Error('the name ' + n.parts.join('.'));
      case 'UnaryExpression': { const a = expr(n.operand, s, args);
        if (n.operator === 'NOT') return comb([a], (x) => '(!' + x + ')', 'bool', true); if (n.operator === '+') return a;
        if (a.ty === 'int') return comb([a], (x) => '(-' + x + ')', 'int', true); // the negation of a safe integer is one
        if (a.ty === 'real') return comb([a], (x) => '(let r := -' + x + '; if r == 0 then 0 else r)', 'real', true); // V53 gives +0 for -0
        throw new Error('the operator ' + n.operator + ' on ' + a.ty); }
      case 'BinaryExpression': { const o = n.operator, a = expr(n.left, s, args), b = expr(n.right, s, args);
        if (o === 'AND' || o === 'OR') { if (a.tot && b.tot) return T('(' + a.t + (o === 'AND' ? ' && ' : ' || ') + b.t + ')', 'bool'); // short-circuit, as V53
          return O(o === 'AND' ? '(do let x ← ' + opt(a) + '; if x then ' + opt(b) + ' else pure false)' : '(do let x ← ' + opt(a) + '; if x then pure true else ' + opt(b) + ')', 'bool'); }
        if (o === 'XOR') return comb([a, b], (x, y) => '(' + x + ' != ' + y + ')', 'bool', true);
        if (o === '==' || o === '!=') return comb([a, b], (x, y) => '(' + x + (o === '==' ? ' == ' : ' != ') + y + ')', 'bool', true);
        if (['<', '<=', '>', '>='].includes(o)) return comb([a, b], (x, y) => '(decide (' + x + ' ' + o + ' ' + y + '))', 'bool', true);
        if (a.ty === 'int') { if (o === '+' || o === '-' || o === '*') return comb([a, b], (x, y) => 'chkI (' + x + ' ' + o + ' ' + y + ')', 'int', false); if (o === '%') return comb([a, b], (x, y) => 'if ' + y + ' == 0 then none else chkI (Int.tmod ' + x + ' ' + y + ')', 'int', false); }
        if (a.ty === 'duration' && (o === '+' || o === '-')) return comb([a, b], (x, y) => 'chkD (' + x + ' ' + o + ' ' + y + ')', 'duration', false);
        if (a.ty === 'real') { if (o === '/') return comb([a, b], (x, y) => 'if ' + y + ' == 0 then none else chkR (' + x + ' / ' + y + ')', 'real', false); if (['+', '-', '*'].includes(o)) return comb([a, b], (x, y) => 'chkR (' + x + ' ' + o + ' ' + y + ')', 'real', false); }
        throw new Error('the operator ' + o + ' on ' + a.ty); }
      case 'CallExpression': { const xs = n.args.map((x) => expr(x, s, args)), t0 = xs[0] && xs[0].ty, f = n.callee, F = (x) => t0 === 'real' ? x : '(Float.ofInt ' + x + ')';
        switch (f) {
          case 'to_real': return comb(xs, (x) => F(x), 'real', true); // a safe integer is a finite real
          case 'abs': return t0 === 'int' ? comb(xs, (x) => '(if ' + x + ' < 0 then -' + x + ' else ' + x + ')', 'int', true) : comb(xs, (x) => x + '.abs', 'real', true);
          case 'min': case 'max': return comb(xs, (...v) => { let acc = v[0]; for (let i = 1; i < v.length; i++) acc = '(if decide (' + v[i] + (f === 'min' ? ' < ' : ' > ') + acc + ') then ' + v[i] + ' else ' + acc + ')'; return acc; }, t0, true);
          case 'floor': return t0 === 'int' ? xs[0] : comb(xs, (x) => 'fToI ' + x + '.floor', 'int', false);
          case 'ceil': return t0 === 'int' ? xs[0] : comb(xs, (x) => 'fToI ' + x + '.ceil', 'int', false);
          case 'round': return t0 === 'int' ? xs[0] : comb(xs, (x) => 'fToI (roundV53 ' + x + ')', 'int', false);
          case 'sqrt': return comb(xs, (x) => 'if ' + F(x) + ' < 0 then none else chkR (Float.sqrt ' + F(x) + ')', 'real', false);
          case 'pow': { const G1 = (y) => xs[1].ty === 'real' ? y : '(Float.ofInt ' + y + ')';
            return comb(xs, (x, y) => 'if ' + F(x) + ' == 0 && ' + G1(y) + ' < 0 then none else if ' + F(x) + ' < 0 && !(isIntF ' + G1(y) + ') then none else chkR (Float.pow ' + F(x) + ' ' + G1(y) + ')', 'real', false); }
          case 'sin': case 'cos': case 'tan': return comb(xs, (x) => 'chkR (Float.' + f + ' ' + F(x) + ')', 'real', false);
          default: throw new Error('the function ' + f); } }
      default: throw new Error('the expression ' + n.kind);
    } };
  // a let in a do-block: plain (:=) or one that can fail (←)
  const bind = (v, e) => e.tot ? 'let ' + v + ' := ' + e.t : 'let ' + v + ' ← ' + e.t;
  // ---- the states ----
  const byName = new Map(ir.states.map((x) => [x.name, x])), parents = new Set(ir.states.map((x) => x.parent).filter(Boolean));
  const leaves = ir.states.filter((x) => !parents.has(x.name)).map((x) => x.name), path = (n) => n.split('.').map((_, i, a) => a.slice(0, i + 1).join('.'));
  const lifecycle = (n, k) => { const m = members(byName.get(n)).find((x) => x.kind === 'Lifecycle' && x.lifecycle === k); return m ? m.body : null; };
  const invariant = (n) => { const m = members(byName.get(n)).find((x) => x.kind === 'Invariant'); return m ? m.expression : null; };
  const srcMatch = (src, leaf) => src.kind === 'GlobalWildcardSource' ? true : src.kind === 'DescendantWildcardSource' ? leaf.startsWith(src.path.join('.') + '.') : (leaf === src.path.join('.') || leaf.startsWith(src.path.join('.') + '.'));
  const rank = (d) => { const PR = { interrupt: 3, high: 2, normal: 1, low: 0 }; return [PR[d.priority] ?? 1, d.source.kind === 'GlobalWildcardSource' ? 0 : d.source.path.length, d.source.kind === 'StateSource' ? 1 : 0]; };
  for (const t of ir.transitions) { const d = t.declaration;
    if (!['EventTrigger', 'TimeoutTrigger', 'AutoTrigger'].includes(d.trigger && d.trigger.kind)) no.push(t.name + ': the trigger ' + (d.trigger && d.trigger.kind));
    if (!['external', 'internal'].includes(d.transitionKind)) no.push(t.name + ': ' + d.transitionKind); }
  if (no.length) return { ok: false, code: 'LEAN_NOT_SUPPORTED', unsupported: [...new Set(no)] };
  const LIMIT = ir.limits.microsteps, hasAuto = ir.transitions.some((t) => t.declaration.trigger.kind === 'AutoTrigger');
  const lines = [];
  try {
    // a block: the statements, one after the other, as lines of a do-block on the state named cur; returns the new name
    let k = 0;
    const block = (b, cur, args, out) => { for (const st of (b ? b.statements : [])) { const nx = 'a' + (k++), v = 'v' + (k++);
      if (st.kind === 'AssignmentStatement') { if (!Object.hasOwn(typeOf, st.target)) throw new Error('the target ' + st.target); out.push(bind(v, expr(st.expression, cur, args)), 'let ' + nx + ' : S := { ' + cur + ' with ' + id(st.target) + ' := ' + v + ' }'); }
      else if (st.kind === 'TimerStartStatement') { const tn = st.timer.join('.'); out.push(bind(v, expr(st.duration, cur, args)), 'let ' + v + 'd ← chkI (' + cur + '.' + TIME + ' + ' + v + ')', 'let ' + nx + ' : S := { ' + cur + ' with ' + tOn(tn) + ' := true, ' + tAt(tn) + ' := ' + v + 'd }'); }
      else if (st.kind === 'TimerCancelStatement') { const tn = st.timer.join('.'); out.push('let ' + nx + ' : S := { ' + cur + ' with ' + tOn(tn) + ' := false, ' + tAt(tn) + ' := 0 }'); }
      else throw new Error('the statement ' + st.kind);
      cur = nx; } return cur; };
    // a transition from the leaf L, as V53 executeTransition; lines of a do-block; the name of the state and the new leaf
    const exec = (d, L, args) => { const out = []; let cur = 's';
      if (d.transitionKind === 'internal') { cur = block(d.action, cur, args, out); return { out, cur, leaf: L }; }
      const leafParts = L.split('.'), sourceParts = d.source.kind === 'StateSource' ? d.source.path : leafParts, targetParts = d.target;
      let common = 0; while (common < sourceParts.length && common < targetParts.length && sourceParts[common] === targetParts[common]) common++;
      if (common === sourceParts.length) common--; const boundary = Math.max(0, common);
      for (let depth = leafParts.length; depth > boundary; depth--) { const n = leafParts.slice(0, depth).join('.'); cur = block(lifecycle(n, 'exit'), cur, args, out);
        const off = timers.filter((t) => t.startsWith(n + '.')); if (off.length) { const nx = 'a' + (k++); out.push('let ' + nx + ' : S := { ' + cur + ' with ' + off.map((t) => tOn(t) + ' := false, ' + tAt(t) + ' := 0').join(', ') + ' }'); cur = nx; } }
      cur = block(d.action, cur, args, out);
      for (let depth = boundary + 1; depth <= targetParts.length; depth++) cur = block(lifecycle(targetParts.slice(0, depth).join('.'), 'entry'), cur, args, out);
      let target = targetParts.join('.'); while (byName.get(target) && byName.get(target).initial) { target = target + '.' + byName.get(target).initial; cur = block(lifecycle(target, 'entry'), cur, args, out); }
      return { out, cur, leaf: target }; };
    // resolve as V53 for the transitions ts of a trigger, in each leaf: Option (Option (S × Nat)): none an error, some none no transition
    // For time-graph proofs, apply the same charge after a successful action so its count law is independent of the guard and action.
    const resolveFn = (fname, ts, params) => {
      const args = Object.fromEntries(params.map((p) => [p.name, p.type])), sig = params.map((p) => ' (' + aid(p.name) + ' : ' + leanType(p.type) + ')').join('');
      const L2 = ['def ' + fname + (checkedMicrosteps ? '_select' : '') + ' (s : S)' + sig +
        (checkedMicrosteps ? ' : Option (Option S) :=' : ' (k : Nat) : Option (Option (S × Nat)) :='), '  match s.st with'];
      for (const L of leaves) { L2.push('  | ' + ctor(L) + ' =>');
        const cs = ts.filter((x) => srcMatch(x.declaration.source, L)); if (!cs.length) { L2.push('    some none'); continue; }
        const sorted = cs.slice().sort((p, q) => { const a = rank(p.declaration), b = rank(q.declaration); return b[0] - a[0] || b[1] - a[1] || b[2] - a[2]; });
        const groups = []; for (const x of sorted) { const g = groups[groups.length - 1], rk = rank(x.declaration).join(','); if (g && g.rk === rk) g.ts.push(x); else groups.push({ rk, ts: [x] }); }
        // every guard is evaluated first (an error in any: GUARD_EVALUATION_ERROR, none)
        L2.push('    do'); sorted.forEach((x, i) => L2.push('      ' + (x.declaration.guard ? bind('g' + i, expr(x.declaration.guard, 's', args)) : 'let g' + i + ' := true')));
        let ind = '      '; const gi = (x) => 'g' + sorted.indexOf(x);
        for (const g of groups) for (const x of g.ts) { const others = g.ts.filter((y) => y !== x).map(gi);
          L2.push(ind + 'if ' + gi(x) + ' then -- ' + x.name); let ind3 = ind + '  ';
          if (others.length) { L2.push(ind3 + 'if ' + others.join(' || ') + ' then none -- TRANSITION_AMBIGUOUS', ind3 + 'else'); ind3 += '  '; }
          const e = exec(x.declaration, L, args); L2.push(ind3 + 'do');
          for (const l of e.out) L2.push(ind3 + '  ' + l);
          const selected = '{ ' + e.cur + ' with st := ' + ctor(e.leaf) + ' }';
          L2.push(ind3 + (checkedMicrosteps ? '  pure (some ' + selected + ')' :
            '  if k + 1 > ' + LIMIT + ' then none else pure (some (' + selected + ', k + 1))'));
          L2.push(ind + 'else'); ind += '  '; }
        L2.push(ind + 'pure none'); }
      if (checkedMicrosteps) {
        const applied = fname + '_select s' + params.map(p => ' ' + aid(p.name)).join('');
        L2.push('', 'def ' + fname + ' (s : S)' + sig + ' (k : Nat) : Option (Option (S × Nat)) :=',
          '  chargeMicrostep ' + (timers.length ? 's ' : '') + 'k (' + applied + ')',
          'theorem ' + fname + '_counts (s : S)' + sig + ' (k : Nat) (next : S) (count : Nat)',
          '    (h : ' + fname + ' s' + params.map(p => ' ' + aid(p.name)).join('') +
            ' k = some (some (next, count))) :',
          '    count = k + 1 ∧ count ≤ ' + LIMIT + ' := chargeMicrostep_counts ' + (timers.length ? '_ ' : '') + '_ _ _ _ h');
        if (timers.length) L2.push(
          'theorem ' + fname + '_time (s : S)' + sig + ' (k : Nat) (next : S) (count : Nat)',
          '    (h : ' + fname + ' s' + params.map(p => ' ' + aid(p.name)).join('') +
            ' k = some (some (next, count))) :',
          '    next.' + TIME + ' = s.' + TIME + ' := chargeMicrostep_time _ _ _ _ _ h');
      }
      return L2; };
    const evTs = (e) => ir.transitions.filter((t) => t.declaration.trigger.kind === 'EventTrigger' && t.declaration.trigger.event === e);
    const toTs = (tn) => ir.transitions.filter((t) => t.declaration.trigger.kind === 'TimeoutTrigger' && t.declaration.trigger.timer.join('.') === tn);
    const autoTs = ir.transitions.filter((t) => t.declaration.trigger.kind === 'AutoTrigger');
    // the value of an argument or an input as V53 coerceValue takes it (out of its type: none)
    const valid = (t, x) => t === 'int' ? '(chkI ' + x + ')' : t === 'duration' ? '(chkD ' + x + ')' : t === 'real' ? '(if ' + x + '.isFinite then some (if ' + x + ' == 0 then 0 else ' + x + ') else none)' : '(some ' + x + ')';
    lines.push('-- Generated by SML (source/adapters/lean-gen.cjs, sml-lean-gen/3) from the model ' + ir.modelName + ' (sha256 ' + sha(source) + '). Do not edit: generate again.', 'namespace ' + id(name), '', ...PRELUDE, '');
    for (const [en, ms] of Object.entries(enums)) lines.push('inductive ' + id(en) + ' where', ...ms.map((m) => '  | ' + id(m)), '  deriving DecidableEq, BEq, Repr', '');
    lines.push('inductive St where', ...leaves.map((n) => '  | ' + id(n.replace(/\./g, '_'))), '  deriving DecidableEq, BEq, Repr', '',
      'structure S where', '  st : St', ...vars.concat(inputs).map((v) => '  ' + id(v.name) + ' : ' + leanType(v.type)), ...(timers.length ? ['  ' + TIME + ' : Int', ...timers.flatMap((t) => ['  ' + tOn(t) + ' : Bool', '  ' + tAt(t) + ' : Int'])] : []), (decidableStateEquality ? '  deriving DecidableEq, Repr' : '  deriving BEq, Repr'), '');
    const patch = inputs.map((v) => ' (' + id('in ' + v.name) + ' : Option ' + leanType(v.type) + ')').join('');
    lines.push('inductive Ev where', ...ir.events.map((e) => '  | ' + id(e.name) + e.parameters.map((p) => ' (' + aid(p.name) + ' : ' + leanType(p.type) + ')').join('') + patch),
      ...(inputs.length ? ['  | ' + id('setInputs') + patch] : []), ...(timers.length ? ['  | ' + id('advance') + ' (d : Int)'] : []), '  deriving Repr', '');
    // the inputs of a patch, each as V53 coerceValue takes it
    const applyPatch = (s0) => { if (!inputs.length) return ['let p : S := ' + s0]; const L = ['let p0 : S := ' + s0]; inputs.forEach((v, i) => { const x = id('in ' + v.name);
      L.push('let p' + (i + 1) + ' ← (match ' + x + ' with | none => some p' + i + ' | some x => do let y ← ' + valid(v.type, 'x') + '; pure { p' + i + ' with ' + id(v.name) + ' := y })'); });
      L.push('let p : S := p' + inputs.length); return L; };
    const timerRows = '[' + timers.map((t, i) => '(' + i + ', s.' + tOn(t) + ', s.' + tAt(t) + ')').join(', ') + ']';
    if (checkedMicrosteps && timers.length) lines.push(
      'def dueTimerRows (s : S) : List (Nat × Bool × Int) := ' + timerRows,
      'def NoPastTimers (s : S) : Prop := ∀ j dl, (j, true, dl) ∈ dueTimerRows s → s.' + TIME + ' ≤ dl',
      'def noPastCheck (s : S) : Bool := (dueTimerRows s).all fun (_, on, dl) => !on || decide (s.' + TIME + ' ≤ dl)',
      'theorem noPastCheck_exact (s : S) : noPastCheck s = true ↔ NoPastTimers s := by',
      '  simp only [noPastCheck, List.all_eq_true, NoPastTimers]',
      '  constructor',
      '  · intro checked j deadline member',
      '    simpa using checked (j, true, deadline) member',
      '  · intro safe timer member',
      '    rcases timer with ⟨j, on, deadline⟩',
      '    cases on with',
      '    | false => rfl',
      '    | true => simpa using safe j deadline member', '');
    if (checkedMicrosteps) lines.push(
      'def chargeMicrostep ' + (timers.length ? '(before : S) ' : '') + '(used : Nat) : Option (Option S) → Option (Option (S × Nat))',
      '  | none => none',
      '  | some none => some none',
      ...(timers.length ? [
        '  | some (some s) =>',
        '    let next := { s with ' + TIME + ' := before.' + TIME + ' }',
        '    if used + 1 > ' + LIMIT + ' then none else',
        '    if noPastCheck next then some (some (next, used + 1)) else none',
      ] : ['  | some (some s) => if used + 1 > ' + LIMIT + ' then none else some (some (s, used + 1))']),
      '',
      'theorem chargeMicrostep_counts ' + (timers.length ? '(before : S) ' : '') + '(used : Nat) (choice : Option (Option S)) (next : S) (count : Nat)',
      '    (h : chargeMicrostep ' + (timers.length ? 'before ' : '') + 'used choice = some (some (next, count))) :',
      '    count = used + 1 ∧ count ≤ ' + LIMIT + ' := by',
      '  cases choice with',
      '  | none => simp [chargeMicrostep] at h',
      '  | some selected =>',
      '    cases selected with',
      '    | none => simp [chargeMicrostep] at h',
      '    | some s =>',
      '      by_cases bound : used + 1 > ' + LIMIT,
      '      · simp [chargeMicrostep, bound] at h',
      '      · simp only [chargeMicrostep, if_neg bound] at h',
      ...(timers.length ? ['        split at h', '        · simp at h; omega', '        · contradiction'] :
        ['        simp at h', '        omega']), '');
    if (checkedMicrosteps && timers.length) lines.push(
      'theorem chargeMicrostep_time (before : S) (used : Nat) (choice : Option (Option S))',
      '    (next : S) (count : Nat) (h : chargeMicrostep before used choice = some (some (next, count))) :',
      '    next.' + TIME + ' = before.' + TIME + ' := by',
      '  cases choice with',
      '  | none => simp [chargeMicrostep] at h',
      '  | some chosen =>',
      '    cases chosen with',
      '    | none => simp [chargeMicrostep] at h',
      '    | some state =>',
      '      by_cases bound : used + 1 > ' + LIMIT,
      '      · simp [chargeMicrostep, bound] at h',
      '      · simp only [chargeMicrostep, if_neg bound] at h',
      '        split at h',
      '        · simp at h; rw [← h.1]',
      '        · contradiction', '',
      'theorem chargeMicrostep_noPast (before : S) (used : Nat) (choice : Option (Option S))',
      '    (next : S) (count : Nat) (h : chargeMicrostep before used choice = some (some (next, count))) :',
      '    NoPastTimers next := by',
      '  cases choice with',
      '  | none => contradiction',
      '  | some selected =>',
      '    cases selected with',
      '    | none => simp [chargeMicrostep] at h',
      '    | some state =>',
      '      by_cases bound : used + 1 > ' + LIMIT,
      '      · simp [chargeMicrostep, bound] at h',
      '      · simp only [chargeMicrostep, if_neg bound] at h',
      '        split at h',
      '        · rename_i good',
      '          simp at h',
      '          rw [← h.1]',
      '          exact (noPastCheck_exact _).mp good',
      '        · contradiction', '');
    for (const e of ir.events) lines.push(...resolveFn('rE' + ir.events.indexOf(e), evTs(e.name), e.parameters), '');
    timers.forEach((t, i) => lines.push(...resolveFn('rT' + i, toTs(t), []), ''));
    if (hasAuto) lines.push(...resolveFn('rA', autoTs, []), '');
    // processAuto: the auto transitions until none is enabled; a state seen again: none
    lines.push('def autoLoop : Nat → List S → S → Nat → Option (S × Nat)');
    const revisit = decidableStateEquality ? "s' ∈ s :: seen" : "(s :: seen).elem s'";
    if (hasAuto) lines.push('  | 0, _, _, _ => none', '  | f + 1, seen, s, k => match rA s k with', '    | none => none', '    | some none => some (s, k)', "    | some (some (s', k')) => if " + revisit + " then none else autoLoop f (s :: seen) s' k'");
    else lines.push('  | _, _, s, k => some (s, k)');
    if (checkedMicrosteps) lines.push('', 'theorem autoLoop_counts (fuel : Nat) (seen : List S)',
      '    (s : S) (used : Nat) (next : S) (count : Nat) (within : used ≤ ' + LIMIT + ')',
      '    (h : autoLoop fuel seen s used = some (next, count)) : used ≤ count ∧ count ≤ ' + LIMIT + ' := by',
      ...(hasAuto ? [
        '  induction fuel generalizing seen s used with',
        '  | zero => simp [autoLoop] at h',
        '  | succ fuel ih =>',
        '    rw [autoLoop] at h',
        '    cases resolved : rA s used with',
        '    | none => simp [resolved] at h',
        '    | some outcome =>',
        '      cases outcome with',
        '      | none =>',
        '        simp [resolved] at h',
        '        omega',
        '      | some transition =>',
        '        obtain ⟨middle, charged⟩ := transition',
        '        have counts := rA_counts s used middle charged resolved',
        '        simp only [resolved] at h',
        '        split at h',
        '        · contradiction',
        '        · have bounded := ih (s :: seen) middle charged counts.2 h',
        '          omega',
      ] : ['  simp [autoLoop] at h', '  omega']), '');
    if (checkedMicrosteps && timers.length) lines.push(
      'theorem autoLoop_time (fuel : Nat) (seen : List S) (s : S) (used : Nat) (next : S) (count : Nat)',
      '    (h : autoLoop fuel seen s used = some (next, count)) : next.' + TIME + ' = s.' + TIME + ' := by',
      ...(hasAuto ? [
        '  induction fuel generalizing seen s used with',
        '  | zero => contradiction',
        '  | succ fuel ih =>',
        '    rw [autoLoop] at h',
        '    cases resolved : rA s used with',
        '    | none => simp [resolved] at h',
        '    | some outcome =>',
        '      cases outcome with',
        '      | none =>',
        '        simp [resolved] at h',
        '        rw [← h.1]',
        '      | some transition =>',
        '        obtain ⟨middle, charged⟩ := transition',
        '        simp only [resolved] at h',
        '        split at h',
        '        · contradiction',
        '        · exact (ih (s :: seen) middle charged h).trans (rA_time s used middle charged resolved)',
      ] : ['  cases h', '  rfl']), '');
    if (checkedMicrosteps) timers.forEach((_, i) => lines.push(
      'theorem rT' + i + '_stabilized_counts (fuel used : Nat) (s middle next : S) (charged count : Nat)',
      '    (timeout : rT' + i + ' s used = some (some (middle, charged)))',
      '    (stabilized : autoLoop fuel [] middle charged = some (next, count)) :',
      '    used < count ∧ count ≤ ' + LIMIT + ' := by',
      '  have initial := rT' + i + '_counts s used middle charged timeout',
      '  have final := autoLoop_counts fuel [] middle charged next count initial.2 stabilized',
      '  omega', ''));
    // checkInvariants of the active path of the leaf (false or an error: none)
    const hasInv = leaves.some((L) => path(L).some((n) => invariant(n)));
    if (!hasInv) lines.push('', 'def invOk (s : S) : Option S := some s -- no state has an invariant');
    else lines.push('', 'def invOk (s : S) : Option S :=', '  match s.st with');
    if (hasInv) for (const L of leaves) { const xs = path(L).map(invariant).filter(Boolean).map((x) => expr(x, 's', null));
      lines.push('  | ' + ctor(L) + ' => ' + (xs.length ? 'do ' + xs.map((x, i) => bind('i' + i, x) + '; ').join('') + 'if ' + xs.map((_, i) => 'i' + i).join(' && ') + ' then some s else none' : 'some s')); }
    const AUTO = (s, kk) => hasAuto ? 'autoLoop ' + (LIMIT + 1) + ' [] ' + s + ' ' + kk : 'some (' + s + ', ' + kk + ')'; // no auto transition: nothing to run
    if (timers.length) {
      // the due timer: the earliest deadline, then the name (the timers are numbered in the order of their names)
      if (checkedMicrosteps) lines.push(
        'private def dueScanStep (target : Int) (best : Option (Nat × Int)) : Nat × Bool × Int → Option (Nat × Int)',
        '  | (j, on, atTime) => if on && decide (atTime ≤ target) then',
        '      (match best with | none => some (j, atTime) | some (_, b) => if decide (atTime < b) then some (j, atTime) else best)',
        '    else best');
      lines.push('', 'def due (s : S) (target : Int) : Option (Nat × Int) :=',
        '  let c : List (Nat × Bool × Int) := ' + (checkedMicrosteps ? 'dueTimerRows s' : timerRows),
        checkedMicrosteps ? '  c.foldl (dueScanStep target) none' :
          '  c.foldl (fun best (i, ok, dl) => if ok && decide (dl ≤ target) then (match best with | none => some (i, dl) | some (_, b) => if decide (dl < b) then some (i, dl) else best) else best) none', '');
      if (checkedMicrosteps) lines.push(
        'private theorem dueScan_preserves (target : Int) (timers : List (Nat × Bool × Int)) (P : Int → Prop)',
        '    (eligible : ∀ j atTime, (j, true, atTime) ∈ timers → atTime ≤ target → P atTime)',
        '    (initial : Option (Nat × Int)) (bound : ∀ j atTime, initial = some (j, atTime) → P atTime)',
        '    (i : Nat) (dl : Int)',
        '    (h : timers.foldl (dueScanStep target) initial = some (i, dl)) : P dl := by',
        '  induction timers generalizing initial with',
        '  | nil => exact bound i dl h',
        '  | cons timer rest ih =>',
        '    rcases timer with ⟨j, on, atTime⟩',
        '    apply ih (fun j atTime member fit => eligible j atTime (List.mem_cons_of_mem _ member) fit) _ _ h',
        '    intro k timestamp picked',
        '    by_cases dueNow : atTime ≤ target',
        '    · cases on with',
        '      | false => exact bound k timestamp (by simpa [dueScanStep] using picked)',
        '      | true =>',
        '        cases initial with',
        '        | none =>',
        '          have equal : atTime = timestamp := (by simpa [dueScanStep, dueNow] using picked : j = k ∧ atTime = timestamp).2',
        '          rw [← equal]',
        '          exact eligible j atTime (by simp) dueNow',
        '        | some previous =>',
        '          rcases previous with ⟨oldId, oldTime⟩',
        '          by_cases earlier : atTime < oldTime',
        '          · have equal : atTime = timestamp :=',
        '              (by simpa [dueScanStep, dueNow, earlier] using picked : j = k ∧ atTime = timestamp).2',
        '            rw [← equal]',
        '            exact eligible j atTime (by simp) dueNow',
        '          · exact bound k timestamp (by simpa [dueScanStep, dueNow, earlier] using picked)',
        '    · exact bound k timestamp (by simpa [dueScanStep, dueNow] using picked)', '',
        'theorem due_bound (s : S) (target : Int) (i : Nat) (dl : Int)',
        '    (h : due s target = some (i, dl)) : dl ≤ target := by',
        '  exact dueScan_preserves target _ (· ≤ target) (fun _ _ _ fit => fit) none (by simp) i dl h', '',
        'theorem due_not_past (s : S) (target : Int) (i : Nat) (dl : Int)',
        '    (valid : NoPastTimers s) (picked : due s target = some (i, dl)) : s.' + TIME + ' ≤ dl := by',
        '  exact dueScan_preserves target _ (s.' + TIME + ' ≤ ·)',
        '    (fun j atTime member _ => valid j atTime member) none (by simp) i dl picked', '');
      if (checkedMicrosteps) lines.push(
        'private def hasDeadlineAtMost (limit : Int) : Option (Nat × Int) → Prop',
        '  | none => False',
        '  | some (_, dl) => dl ≤ limit', '',
        'private theorem dueStep_keeps_bound (target limit : Int) (initial : Option (Nat × Int))',
        '    (row : Nat × Bool × Int) (bound : hasDeadlineAtMost limit initial) :',
        '    hasDeadlineAtMost limit (dueScanStep target initial row) := by',
        '  rcases row with ⟨i, on, d⟩',
        '  cases initial with',
        '  | none => contradiction',
        '  | some best =>',
        '    rcases best with ⟨j, old⟩',
        '    cases on with',
        '    | false => exact bound',
        '    | true =>',
        '      by_cases dueNow : d ≤ target <;> by_cases earlier : d < old <;>',
        '        simp [dueScanStep, dueNow, earlier, hasDeadlineAtMost] at bound ⊢ <;> omega', '',
        'private theorem dueScan_keeps_bound (target limit : Int) (rows : List (Nat × Bool × Int))',
        '    (initial : Option (Nat × Int)) (bound : hasDeadlineAtMost limit initial) :',
        '    hasDeadlineAtMost limit (rows.foldl (dueScanStep target) initial) := by',
        '  induction rows generalizing initial with',
        '  | nil => exact bound',
        '  | cons row rows ih => exact ih _ (dueStep_keeps_bound target limit initial row bound)', '',
        'private theorem dueScan_eligible (target : Int) (rows : List (Nat × Bool × Int))',
        '    (initial : Option (Nat × Int)) (j : Nat) (deadline : Int)',
        '    (member : (j, true, deadline) ∈ rows) (eligible : deadline ≤ target) :',
        '    hasDeadlineAtMost deadline (rows.foldl (dueScanStep target) initial) := by',
        '  induction rows generalizing initial with',
        '  | nil => simp at member',
        '  | cons row rows ih =>',
        '    rcases List.mem_cons.mp member with rfl | tail',
        '    · apply dueScan_keeps_bound target deadline rows',
        '      cases initial with',
        '      | none => simp [dueScanStep, eligible, hasDeadlineAtMost]',
        '      | some previous =>',
        '        rcases previous with ⟨i, old⟩',
        '        by_cases earlier : deadline < old <;>',
        '          simp [dueScanStep, eligible, earlier, hasDeadlineAtMost] <;> omega',
        '    · exact ih _ tail', '',
        'theorem due_minimum (s : S) (target : Int) (i : Nat) (dl : Int)',
        '    (picked : due s target = some (i, dl)) :',
        '    ∀ j deadline, (j, true, deadline) ∈ dueTimerRows s → deadline ≤ target → dl ≤ deadline := by',
        '  intro j deadline member eligible',
        '  have bound := dueScan_eligible target (dueTimerRows s) none j deadline member eligible',
        '  change hasDeadlineAtMost deadline (due s target) at bound',
        '  rw [picked] at bound',
        '  exact bound', '',
        'theorem no_due_no_eligible (s : S) (target : Int) (empty : due s target = none) :',
        '    ∀ j deadline, (j, true, deadline) ∈ dueTimerRows s → target < deadline := by',
        '  intro j deadline member',
        '  by_cases eligible : deadline ≤ target',
        '  · have bound := dueScan_eligible target (dueTimerRows s) none j deadline member eligible',
        '    change hasDeadlineAtMost deadline (due s target) at bound',
        '    rw [empty] at bound',
        '    exact False.elim bound',
        '  · omega', '');
      if (checkedMicrosteps) lines.push(
        'theorem selectedDeadline_noPast (s : S) (target : Int) (i : Nat) (dl : Int)',
        '    (picked : due s target = some (i, dl)) : NoPastTimers { s with ' + TIME + ' := dl } := by',
        '  intro j deadline member',
        '  change (j, true, deadline) ∈ dueTimerRows s at member',
        '  change dl ≤ deadline',
        '  by_cases eligible : deadline ≤ target',
        '  · exact due_minimum s target i dl picked j deadline member eligible',
        '  · have horizon := due_bound s target i dl picked',
        '    omega', '',
        'theorem targetTime_noPast (s : S) (target : Int) (empty : due s target = none) :',
        '    NoPastTimers { s with ' + TIME + ' := target } := by',
        '  intro j deadline member',
        '  change (j, true, deadline) ∈ dueTimerRows s at member',
        '  change target ≤ deadline',
        '  have remaining := no_due_no_eligible s target empty j deadline member',
        '  omega', '');
      if (checkedMicrosteps) {
        const fields = timers.map(t => '(s.' + tOn(t) + ' = true → s.' + TIME + ' ≤ s.' + tAt(t) + ')');
        const fieldProofs = timers.map((_, i) => 'safe' + i);
        const fieldPattern = timers.length === 1 ? fieldProofs[0] : '⟨' + fieldProofs.join(', ') + '⟩';
        lines.push('theorem noPastTimers_fields (s : S) : NoPastTimers s ↔',
          '    ' + fields.join(' ∧ ') + ' := by',
          '  constructor',
          '  · intro safe');
        if (timers.length > 1) lines.push('    refine ⟨' + timers.map(() => '?_').join(', ') + '⟩');
        timers.forEach((t, i) => lines.push(
          (timers.length > 1 ? '    · ' : '    ') +
            'exact fun on => safe ' + i + ' s.' + tAt(t) + ' (by simp [dueTimerRows, on])'));
        lines.push('  · rintro ' + fieldPattern,
          '    intro j deadline member',
          '    simp only [dueTimerRows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member');
        if (timers.length > 1) lines.push('    rcases member with ' + timers.map(() => 'same').join(' | '));
        timers.forEach((_, i) => {
          const prefix = timers.length > 1 ? '    · ' : '    ';
          const evidence = timers.length > 1 ? 'same' : 'member';
          lines.push(prefix + 'rw [' + evidence + '.2.2]; exact safe' + i + ' ' + evidence + '.2.1.symm');
        });
        lines.push('');
        timers.forEach((timer, i) => {
          const unchanged = (changed) => timers.map((_, j) => i === j ? changed : 'safe' + j);
          const finish = (proofs) => proofs.length === 1 ? proofs[0] : '⟨' + proofs.join(', ') + '⟩';
          const update = (running, deadline) =>
            '{ s with ' + tOn(timer) + ' := ' + running + ', ' + tAt(timer) + ' := ' + deadline + ' }';
          const safeName = timers.length === 1 ? '_safe' : 'safe';
          lines.push('theorem timer' + i + '_start_noPast (s : S) (duration deadline : Int)',
            '    (' + safeName + ' : NoPastTimers s) (nonnegative : 0 ≤ duration)',
            '    (computed : chkI (s.' + TIME + ' + duration) = some deadline) :',
            '    NoPastTimers ' + update('true', 'deadline') + ' := by',
            '  have clock := (chkI_some _ _).mp computed',
            '  have lower : s.' + TIME + ' ≤ deadline := by omega',
            '  rw [noPastTimers_fields] at ' + (timers.length === 1 ? '⊢' : 'safe ⊢'),
            ...(timers.length === 1 ? [] : ['  obtain ' + fieldPattern + ' := safe']),
            '  exact ' + finish(unchanged('(fun _ => lower)')), '',
            'theorem timer' + i + '_cancel_noPast (s : S) (' + safeName + ' : NoPastTimers s) :',
            '    NoPastTimers ' + update('false', '0') + ' := by',
            '  rw [noPastTimers_fields] at ' + (timers.length === 1 ? '⊢' : 'safe ⊢'),
            ...(timers.length === 1 ? [] : ['  obtain ' + fieldPattern + ' := safe']),
            '  exact ' + finish(unchanged('(fun impossible => by contradiction)')), '',
            'theorem timer' + i + '_expire_noPast (s : S) (target dl : Int)',
            '    (picked : due s target = some (' + i + ', dl)) :',
            '    NoPastTimers { s with ' + TIME + ' := dl, ' + tOn(timer) + ' := false, ' + tAt(timer) + ' := 0 } := by',
            '  exact timer' + i + '_cancel_noPast { s with ' + TIME + ' := dl }',
            '    (selectedDeadline_noPast s target ' + i + ' dl picked)', '');
        });
      }
      if (!checkedMicrosteps) lines.push(
        'def advanceLoop : Nat → S → Int → Nat → Option S', '  | 0, _, _, _ => none',
        '  | n + 1, s, target, k => match due s target with',
        '    | none => do let (s2, _) ← ' + AUTO('{ s with ' + TIME + ' := target }', 'k') + '; invOk s2',
        '    | some (i, dl) =>',
        '      let s1 : S := match i with ' + timers.map((t, j) => '| ' + j + ' => { s with ' + TIME + ' := dl, ' + tOn(t) + ' := false, ' + tAt(t) + ' := 0 }').join(' ') + ' | _ => s',
        '      match (match i with ' + timers.map((t, j) => '| ' + j + ' => rT' + j + ' s1 k').join(' ') + ' | _ => none) with',
        '      | none => none', '      | some none => none -- EVENT_UNHANDLED', '      | some (some (s2, k2)) => match ' + AUTO('s2', 'k2') + ' with | none => none | some (s3, k3) => advanceLoop n s3 target k3');
      else {
        lines.push('def advanceFinish (s : S) (target : Int) (used : Nat) : Option (S × Nat) := do',
          '  let (next, count) ← ' + AUTO('{ s with ' + TIME + ' := target }', 'used'),
          '  let _ ← invOk next',
          '  pure (next, count)', '',
          'def advanceFire (s : S) (i : Nat) (dl : Int) (used : Nat) : Option (S × Nat) :=',
          '  match i with',
          ...timers.flatMap((t, j) => [
            '  | ' + j + ' => do',
            '    let fired ← rT' + j + ' { s with ' + TIME + ' := dl, ' + tOn(t) + ' := false, ' + tAt(t) + ' := 0 } used',
            '    let (next, charged) ← fired',
            '    ' + AUTO('next', 'charged'),
          ]),
          '  | _ => none', '',
          'def advanceLoop : Nat → S → Int → Nat → Option S',
          '  | 0, _, _, _ => none',
          '  | fuel + 1, s, target, used => match due s target with',
          '    | none => (advanceFinish s target used).map Prod.fst',
          '    | some (i, dl) => (advanceFire s i dl used).bind fun (next, count) => advanceLoop fuel next target count', '',
          'private theorem timedBindSome {A B : Type} (o : Option A) (f : A → Option B) (b : B) :',
          '    o.bind f = some b ↔ ∃ a, o = some a ∧ f a = some b := by',
          '  cases o <;> simp', '',
          'theorem advanceFinish_counts (s : S) (target : Int) (used : Nat) (last : S) (count : Nat)',
          '    (within : used ≤ ' + LIMIT + ') (h : advanceFinish s target used = some (last, count)) :',
          '    used ≤ count ∧ count ≤ ' + LIMIT + ' := by',
          '  simp only [advanceFinish, Option.bind_eq_bind, timedBindSome, Option.pure_def] at h',
          '  obtain ⟨⟨next, charged⟩, stabilized, lastOk, _, eq⟩ := h',
          '  simp only [Option.some.injEq, Prod.mk.injEq] at eq',
          ...(hasAuto ? ['  have bounded := autoLoop_counts _ [] _ used next charged within stabilized', '  omega'] :
            ['  simp at stabilized', '  omega']), '',
          'theorem advanceFinish_time (s : S) (target : Int) (used : Nat) (last : S) (count : Nat)',
          '    (h : advanceFinish s target used = some (last, count)) : last.' + TIME + ' = target := by',
          '  simp only [advanceFinish, Option.bind_eq_bind, timedBindSome, Option.pure_def] at h',
          '  obtain ⟨⟨next, charged⟩, stabilized, _, _, eq⟩ := h',
          '  cases eq',
          ...(hasAuto ? ['  exact autoLoop_time _ [] _ used _ _ stabilized'] : ['  cases stabilized', '  rfl']), '',
          'theorem advanceFire_effect (s : S) (i : Nat) (dl : Int) (used : Nat) (last : S) (count : Nat)',
          '    (h : advanceFire s i dl used = some (last, count)) : used < count ∧ count ≤ ' + LIMIT + ' ∧ last.' + TIME + ' = dl := by',
          '  unfold advanceFire at h',
          '  split at h',
          ...timers.flatMap((_, j) => [
            '  · simp only [Option.bind_eq_bind, timedBindSome] at h',
            '    obtain ⟨selected, fired, after⟩ := h',
            '    cases selected with',
            '    | none => simp at after',
            '    | some transition =>',
            '      obtain ⟨next, charged⟩ := transition',
            '      simp at after',
            '      have firedAt := rT' + j + '_time _ used next charged fired',
            ...(hasAuto ? [
              '      have bounds := rT' + j + '_stabilized_counts _ _ _ _ _ _ _ fired after',
              '      exact ⟨bounds.1, bounds.2, (autoLoop_time _ [] next charged last count after).trans firedAt⟩',
            ] : [
              '      have first := rT' + j + '_counts _ _ _ _ fired',
              '      exact ⟨by omega, by omega, after.1.symm ▸ firedAt⟩',
            ]),
          ]),
          '  · contradiction', '',
          'def PreservesTimerDeadlines (resolve : S → Nat → Option (Option (S × Nat))) : Prop :=',
          '  ∀ s used next count, NoPastTimers s → resolve s used = some (some (next, count)) → NoPastTimers next', '',
          'theorem autoLoop_preserves_deadlines',
          ...(hasAuto ? ['    (autoSafe : PreservesTimerDeadlines rA)'] : []),
          '    (fuel : Nat) (seen : List S) (s : S) (used : Nat) (next : S) (count : Nat)',
          '    (safe : NoPastTimers s) (h : autoLoop fuel seen s used = some (next, count)) : NoPastTimers next := by',
          ...(hasAuto ? [
            '  induction fuel generalizing seen s used with',
            '  | zero => contradiction',
            '  | succ fuel ih =>',
            '    rw [autoLoop] at h',
            '    cases resolved : rA s used with',
            '    | none => simp [resolved] at h',
            '    | some outcome =>',
            '      cases outcome with',
            '      | none =>',
            '        simp [resolved] at h',
            '        exact h.1 ▸ safe',
            '      | some transition =>',
            '        obtain ⟨middle, charged⟩ := transition',
            '        simp only [resolved] at h',
            '        split at h',
            '        · contradiction',
            '        · exact ih (s :: seen) middle charged (autoSafe s used middle charged safe resolved) h',
          ] : ['  cases h', '  exact safe']), '',
          'theorem advanceFire_preserves_deadlines (s : S) (target : Int) (i : Nat) (dl : Int) (used : Nat)',
          '    (last : S) (count : Nat) (picked : due s target = some (i, dl))',
          ...(hasAuto ? ['    (autoSafe : PreservesTimerDeadlines rA)'] : []),
          ...timers.map((_, j) => '    (timerSafe' + j + ' : PreservesTimerDeadlines rT' + j + ')'),
          '    (h : advanceFire s i dl used = some (last, count)) : NoPastTimers last := by',
          '  unfold advanceFire at h',
          '  split at h',
          ...timers.flatMap((_, j) => [
            '  · simp only [Option.bind_eq_bind, timedBindSome] at h',
            '    obtain ⟨selected, fired, after⟩ := h',
            '    cases selected with',
            '    | none => simp at after',
            '    | some transition =>',
            '      obtain ⟨next, charged⟩ := transition',
            '      simp at after',
            '      have atExpiry := timer' + j + '_expire_noPast s target dl (by simpa using picked)',
            '      have afterFire := timerSafe' + j + ' _ used next charged atExpiry fired',
            ...(hasAuto ?
              ['      exact autoLoop_preserves_deadlines autoSafe _ [] next charged last count afterFire after'] :
              ['      exact after.1 ▸ afterFire']),
          ]),
          '  · contradiction', '',
          'theorem advanceFinish_preserves_deadlines (s : S) (target : Int) (used : Nat) (last : S) (count : Nat)',
          '    (empty : due s target = none)',
          ...(hasAuto ? ['    (autoSafe : PreservesTimerDeadlines rA)'] : []),
          '    (h : advanceFinish s target used = some (last, count)) : NoPastTimers last := by',
          '  simp only [advanceFinish, Option.bind_eq_bind, timedBindSome, Option.pure_def] at h',
          '  obtain ⟨⟨next, charged⟩, stabilized, _, _, eq⟩ := h',
          '  cases eq',
          ...(hasAuto ? ['  exact autoLoop_preserves_deadlines autoSafe _ [] _ used _ _',
            '    (targetTime_noPast s target empty) stabilized'] :
            ['  cases stabilized', '  exact targetTime_noPast s target empty']), '',
          'theorem advanceFire_counts (s : S) (i : Nat) (dl : Int) (used : Nat) (last : S) (count : Nat)',
          '    (h : advanceFire s i dl used = some (last, count)) : used < count ∧ count ≤ ' + LIMIT + ' := by',
          '  have effect := advanceFire_effect s i dl used last count h',
          '  exact ⟨effect.1, effect.2.1⟩', '',
          'theorem advanceDue_effect (s : S) (target : Int) (i : Nat) (dl : Int) (used : Nat)',
          '    (last : S) (count : Nat) (picked : due s target = some (i, dl))',
          '    (fired : advanceFire s i dl used = some (last, count)) :',
          '    last.' + TIME + ' = dl ∧ dl ≤ target ∧ used < count ∧ count ≤ ' + LIMIT + ' := by',
          '  have effect := advanceFire_effect s i dl used last count fired',
          '  exact ⟨effect.2.2, due_bound s target i dl picked, effect.1, effect.2.1⟩', '',
          'inductive AdvanceSuccess (target : Int) : S → Nat → Nat → S → Nat → Prop where',
          '  | finish : due s target = none → advanceFinish s target used = some (last, count) →',
          '      AdvanceSuccess target s used 0 last count',
          '  | fire : due s target = some (i, dl) → advanceFire s i dl used = some (next, charged) →',
          '      AdvanceSuccess target next charged n last count → AdvanceSuccess target s used (n + 1) last count', '',
          'inductive AdvanceExpiryTrace (target : Int) : S → Nat → List Int → S → Nat → Prop where',
          '  | finish : AdvanceSuccess target s used 0 last count →',
          '      AdvanceExpiryTrace target s used [] last count',
          '  | fire : due s target = some (i, dl) → advanceFire s i dl used = some (next, charged) →',
          '      next.' + TIME + ' = dl → dl ≤ target → used < charged → charged ≤ ' + LIMIT + ' →',
          '      AdvanceExpiryTrace target next charged times last count →',
          '      AdvanceExpiryTrace target s used (dl :: times) last count', '',
          'theorem advanceSuccess_expiries {target : Int} {s last : S} {used n count : Nat}',
          '    (path : AdvanceSuccess target s used n last count) :',
          '    ∃ times, times.length = n ∧ AdvanceExpiryTrace target s used times last count := by',
          '  induction path with',
          '  | finish noDue settled => exact ⟨[], rfl, .finish (.finish noDue settled)⟩',
          '  | fire picked fired _ ih =>',
          '    obtain ⟨times, length, expiryTrace⟩ := ih',
          '    obtain ⟨clock, horizon, charged, bound⟩ := advanceDue_effect _ target _ _ _ _ _ picked fired',
          '    exact ⟨_ :: times, congrArg Nat.succ length, .fire picked fired clock horizon charged bound expiryTrace⟩', '',
          'theorem expiryTrace_order {target : Int} {s last : S} {used count : Nat} {times : List Int}',
          '    (good : S → Prop)',
          '    (notPast : ∀ state i dl, good state → due state target = some (i, dl) → state.' + TIME + ' ≤ dl)',
          '    (preserved : ∀ state i dl before next after, good state → due state target = some (i, dl) →',
          '      advanceFire state i dl before = some (next, after) → good next)',
          '    (path : AdvanceExpiryTrace target s used times last count) (start : good s) :',
          '    times.Pairwise (· ≤ ·) ∧ ∀ stamp ∈ times, s.' + TIME + ' ≤ stamp ∧ stamp ≤ target := by',
          '  induction path with',
          '  | finish _ => simp',
          '  | fire picked fired clock horizon _ _ _ ih =>',
          '    have lower := notPast _ _ _ start picked',
          '    have nextGood := preserved _ _ _ _ _ _ start picked fired',
          '    obtain ⟨sorted, range⟩ := ih nextGood',
          '    refine ⟨List.pairwise_cons.mpr ⟨?_, sorted⟩, ?_⟩',
          '    · intro stamp member',
          '      have later := (range stamp member).1',
          '      omega',
          '    · intro stamp member',
          '      rcases List.mem_cons.mp member with rfl | member',
          '      · exact ⟨lower, horizon⟩',
          '      · obtain ⟨later, upper⟩ := range stamp member',
          '        exact ⟨by omega, upper⟩', '',
          'theorem expiryTrace_order_of_noPast {target : Int} {s last : S} {used count : Nat} {times : List Int}',
          '    (preserved : ∀ state i dl before next after, NoPastTimers state → due state target = some (i, dl) →',
          '      advanceFire state i dl before = some (next, after) → NoPastTimers next)',
          '    (path : AdvanceExpiryTrace target s used times last count) (start : NoPastTimers s) :',
          '    times.Pairwise (· ≤ ·) ∧ ∀ stamp ∈ times, s.' + TIME + ' ≤ stamp ∧ stamp ≤ target :=',
          '  expiryTrace_order NoPastTimers (fun state i dl safe => due_not_past state target i dl safe) preserved path start', '',
          'theorem advanceLoop_of_success {target : Int} {s last : S} {used n count : Nat}',
          '    (path : AdvanceSuccess target s used n last count) (fuel : Nat) (fits : n < fuel) :',
          '    advanceLoop fuel s target used = some last := by',
          '  induction path generalizing fuel with',
          '  | finish noDue finished =>',
          '    cases fuel with',
          '    | zero => omega',
          '    | succ fuel => simp only [advanceLoop, noDue, finished, Option.map]',
          '  | fire dueNow fired _ ih =>',
          '    cases fuel with',
          '    | zero => omega',
          '    | succ fuel =>',
          '      simp only [advanceLoop, dueNow, fired, Option.bind_some]',
          '      exact ih fuel (by omega)', '',
          'theorem advanceLoop_budget (fuel : Nat) (s : S) (target : Int) (used : Nat) (last : S)',
          '    (within : used ≤ ' + LIMIT + ') (h : advanceLoop fuel s target used = some last) :',
          '    ∃ n count, AdvanceSuccess target s used n last count ∧ n < fuel ∧',
          '      used + n ≤ count ∧ count ≤ ' + LIMIT + ' := by',
          '  induction fuel generalizing s used with',
          '  | zero => contradiction',
          '  | succ fuel ih =>',
          '    rw [advanceLoop] at h',
          '    cases dueNow : due s target with',
          '    | none =>',
          '      cases finished : advanceFinish s target used with',
          '      | none => simp [dueNow, finished] at h',
          '      | some result =>',
          '        obtain ⟨final, count⟩ := result',
          '        simp [dueNow, finished] at h',
          '        subst final',
          '        have bounds := advanceFinish_counts s target used last count within finished',
          '        exact ⟨0, count, .finish dueNow finished, by omega, by omega, bounds.2⟩',
          '    | some timer =>',
          '      obtain ⟨i, dl⟩ := timer',
          '      cases fired : advanceFire s i dl used with',
          '      | none => simp [dueNow, fired] at h',
          '      | some result =>',
          '        obtain ⟨next, charged⟩ := result',
          '        have bounds := advanceFire_effect s i dl used next charged fired',
          '        simp only [dueNow, fired, Option.bind_some] at h',
          '        obtain ⟨n, count, trace, fits, charges, limit⟩ := ih next charged bounds.2.1 h',
          '        exact ⟨n + 1, count, .fire dueNow fired trace, by omega, by omega, limit⟩', '',
          'theorem advanceSuccess_time {target : Int} {s last : S} {used n count : Nat}',
          '    (path : AdvanceSuccess target s used n last count) : last.' + TIME + ' = target := by',
          '  induction path with',
          '  | finish _ finished => exact advanceFinish_time _ target _ _ _ finished',
          '  | fire _ _ _ ih => exact ih', '',
          'theorem advanceLoop_time (fuel : Nat) (s : S) (target : Int) (used : Nat) (last : S)',
          '    (within : used ≤ ' + LIMIT + ') (h : advanceLoop fuel s target used = some last) :',
          '    last.' + TIME + ' = target := by',
          '  obtain ⟨_, _, path, _⟩ := advanceLoop_budget fuel s target used last within h',
          '  exact advanceSuccess_time path', '',
          'theorem advanceLoop_preserves_deadlines (fuel : Nat) (s : S) (target : Int) (used : Nat) (last : S)',
          ...(hasAuto ? ['    (autoSafe : PreservesTimerDeadlines rA)'] : []),
          '    (within : used ≤ ' + LIMIT + ') (h : advanceLoop fuel s target used = some last) :',
          '    NoPastTimers last := by',
          '  obtain ⟨n, count, path, bounds⟩ := advanceLoop_budget fuel s target used last within h',
          '  clear h within bounds',
          '  induction path with',
          '  | finish empty done => exact advanceFinish_preserves_deadlines _ target _ _ _ empty ' +
            (hasAuto ? 'autoSafe ' : '') + 'done',
          '  | fire _ _ _ ih => exact ih', '',
          'theorem advanceLoop_ordered_expiries (fuel : Nat) (s : S) (target : Int) (used : Nat) (last : S)',
          ...(hasAuto ? ['    (autoSafe : PreservesTimerDeadlines rA)'] : []),
          ...timers.map((_, j) => '    (timerSafe' + j + ' : PreservesTimerDeadlines rT' + j + ')'),
          '    (start : NoPastTimers s) (within : used ≤ ' + LIMIT + ')',
          '    (h : advanceLoop fuel s target used = some last) :',
          '    ∃ times count, AdvanceExpiryTrace target s used times last count ∧',
          '      times.Pairwise (· ≤ ·) ∧ ∀ stamp ∈ times, s.' + TIME + ' ≤ stamp ∧ stamp ≤ target := by',
          '  obtain ⟨n, count, path, _⟩ := advanceLoop_budget fuel s target used last within h',
          '  obtain ⟨times, _, trace⟩ := advanceSuccess_expiries path',
          '  refine ⟨times, count, trace, expiryTrace_order_of_noPast ?_ trace start⟩',
          '  intro state i dl before next after _ picked fired',
          '  exact advanceFire_preserves_deadlines state target i dl before next after picked ' +
            (hasAuto ? 'autoSafe ' : '') + timers.map((_, j) => 'timerSafe' + j + ' ').join('') + 'fired', '',
          'theorem advanceLoop_checked_order (fuel : Nat) (s : S) (target : Int) (used : Nat) (last : S)',
          '    (start : NoPastTimers s) (within : used ≤ ' + LIMIT + ')',
          '    (h : advanceLoop fuel s target used = some last) :',
          '    ∃ times count, AdvanceExpiryTrace target s used times last count ∧',
          '      times.Pairwise (· ≤ ·) ∧ ∀ stamp ∈ times, s.' + TIME + ' ≤ stamp ∧ stamp ≤ target := by',
          '  apply advanceLoop_ordered_expiries fuel s target used last',
          ...Array.from({length: timers.length + Number(hasAuto)}, () =>
            '  · intro state index next count _ fired; exact chargeMicrostep_noPast state index _ next count fired'),
          '  · exact start',
          '  · exact within',
          '  · exact h', '',
          'theorem advanceLoop_remainingBudget (s : S) (target : Int) (used : Nat)',
          '    (within : used ≤ ' + LIMIT + ') :',
          '    advanceLoop ' + (LIMIT + 1) + ' s target used =',
          '      advanceLoop (' + LIMIT + ' - used + 1) s target used := by',
          '  have same (last : S) : advanceLoop ' + (LIMIT + 1) + ' s target used = some last ↔',
          '      advanceLoop (' + LIMIT + ' - used + 1) s target used = some last := by',
          '    constructor <;> intro h <;>',
          '      obtain ⟨n, count, trace, _, charges, bound⟩ := advanceLoop_budget _ s target used last within h <;>',
          '      exact advanceLoop_of_success trace _ (by omega)',
          '  cases original : advanceLoop ' + (LIMIT + 1) + ' s target used with',
          '  | some last => exact ((same last).mp original).symm',
          '  | none =>',
          '    cases reduced : advanceLoop (' + LIMIT + ' - used + 1) s target used with',
          '    | none => rfl',
          '    | some last => exact original.symm.trans ((same last).mpr reduced)', '');
      }
    }
    // the steps: an event (its arguments as V53 takes them, the patch, resolve, the auto transitions, the invariants), setInputs, advance
    lines.push('', 'def step (s : S) : Ev → Option S');
    for (const [i, e] of ir.events.entries()) { lines.push('  | .' + id(e.name) + e.parameters.map((p) => ' ' + aid(p.name)).join('') + inputs.map((v) => ' ' + id('in ' + v.name)).join('') + ' => do');
      for (const p of e.parameters) lines.push('    let ' + aid(p.name) + ' ← ' + valid(p.type, aid(p.name)));
      for (const l of applyPatch('s')) lines.push('    ' + l);
      lines.push('    let r ← rE' + i + ' p' + e.parameters.map((x) => ' ' + aid(x.name)).join('') + ' 0', '    match r with', '    | none => none', (hasAuto ? '    | some (s1, k1) => do let (s2, _) ← ' + AUTO('s1', 'k1') + '; invOk s2' : '    | some (s1, _) => invOk s1')); }
    if (inputs.length) { lines.push('  | .' + id('setInputs') + inputs.map((v) => ' ' + id('in ' + v.name)).join('') + ' => do'); for (const l of applyPatch('s')) lines.push('    ' + l); lines.push('    let (s2, _) ← ' + AUTO('p', '0'), '    invOk s2'); }
    if (timers.length) lines.push('  | .' + id('advance') + ' d => do', '    let d ← chkD d', '    let target ← chkI (s.' + TIME + ' + d)', '    advanceLoop ' + (LIMIT + 1) + ' s target 0');
    // start: the inputs of the start, the initial path with its entries, the auto transitions, the invariants
    const sDefault = '{ st := ' + ctor(leaves[0]) + vars.concat(inputs).map((v) => ', ' + id(v.name) + ' := ' + lit(v.type, v.initial.value)).join('') + (timers.length ? ', ' + TIME + ' := 0' + timers.map((t) => ', ' + tOn(t) + ' := false, ' + tAt(t) + ' := 0').join('') : '') + ' }';
    const ip = [ir.modelInitial]; let cur0 = ir.modelInitial; while (byName.get(cur0) && byName.get(cur0).initial) { cur0 = cur0 + '.' + byName.get(cur0).initial; ip.push(cur0); }
    const io = []; let ic = 'p'; for (const n of ip) ic = block(lifecycle(n, 'entry'), ic, null, io);
    lines.push('', 'def initWith' + patch + ' : Option S := do', ...applyPatch(sDefault).map((l) => '  ' + l), ...io.map((l) => '  ' + l),
      '  let (s2, _) ← ' + AUTO('{ ' + ic + ' with st := ' + ctor(cur0) + ' }', '0'), '  invOk s2', '',
      'def init : Option S := initWith' + inputs.map(() => ' none').join(''), '',
      'inductive Reachable : S → Prop where', '  | init {s : S}' + inputs.map((v) => ' {' + id('in ' + v.name) + ' : Option ' + leanType(v.type) + '}').join('') + ' : initWith' + inputs.map((v) => ' ' + id('in ' + v.name)).join('') + ' = some s → Reachable s',
      "  | step {s s' : S} {e : Ev} : Reachable s → step s e = some s' → Reachable s'", '');
    // sml_unfold: every definition made here, for simp (a proof unfolds the model with it)
    const defs = ['step', 'invOk', 'autoLoop', 'initWith', 'init', 'chkI', 'chkD', 'chkR', ...ir.events.map((e, i) => 'rE' + i), ...timers.map((t, i) => 'rT' + i), ...(hasAuto ? ['rA'] : []), ...(timers.length ? ['due', 'advanceLoop'] : [])];
    const D = defs.filter((x) => !['initWith', 'init', 'chkI', 'chkD', 'chkR'].includes(x)).join(', ');
    // sml_cases: for a hypothesis h : step s e = some s' (after cases e), every way the step can go, each with what it gives (the guards,
    // the checks of the numbers, the new state); what remains is closed by simp_all when it follows from them (a proof may need more)
    // smlBindSome is the name of Lean 4.20 and later (Option.bind_eq_some in 4.19, the Lean of the CI): the same lemma
    // proved here under one name, so the macros work on both (a missing name made the whole simp fail, silently under try)
    lines.push('theorem smlBindSome {A B : Type} {o : Option A} {f : A → Option B} {b : B} :', '    o.bind f = some b ↔ ∃ a, o = some a ∧ f a = some b := by', '  cases o <;> simp', '');
    lines.push('set_option hygiene false in', 'macro "sml_cases" : tactic => `(tactic| (',
      '  simp only [' + D + '] at h ⊢',
      '  all_goals (cases hst : s.st <;> simp only [hst] at h)',
      '  all_goals (simp only [Option.bind_eq_bind, smlBindSome, Option.pure_def, Option.some.injEq, chkI_some, chkD_some, Prod.mk.injEq] at h)',
      '  all_goals (repeat\' (first | (split at h) | (obtain ⟨_, h1, h⟩ := h) | (cases h)))',
      '  all_goals (try (simp only [Option.bind_eq_bind, smlBindSome, Option.some.injEq, chkI_some, chkD_some, Prod.mk.injEq, and_assoc, exists_and_left, exists_eq_left\', exists_eq_left, exists_prop] at *))',
      '  all_goals (repeat\' (obtain ⟨_, h1⟩ := h1))',
      '  all_goals (try subst_vars)',
      '  all_goals (try simp_all)))', '',
      'set_option hygiene false in', 'macro "sml_init" : tactic => `(tactic| (simp [initWith, invOk' + (hasAuto ? ', autoLoop, rA' : '') + '] at h; try subst h))', '');
  } catch (err) { return { ok: false, code: 'LEAN_NOT_SUPPORTED', unsupported: [String(err.message)] }; }
  const stNames = leaves;
  let statement = null, theorem = null;
  if (property) { const X = require('./property-parse.cjs'); let tree; try { tree = X.parse(property); } catch (e) { return { ok: false, code: e.code || 'EXPLORE_PROPERTY_INVALID', unsupported: ['the condition: ' + (e.detail || e.message)] }; }
    const ev = on ? ir.events.find((e) => e.name === on) : null; if (on && !ev) return { ok: false, code: 'EXPLORE_SPEC_INVALID', unsupported: ['no event ' + on + ' (on)'] };
    const args = ev ? Object.fromEntries(ev.parameters.map((p) => [p.name, p.type])) : {};
    // the condition as a Bool term of the state after (s'), the state before (s), the arguments; numbers take the type of the other side
    const num = (v, t) => t === 'real' ? '(' + realLit(v) + ' : Float)' : '(' + v + ' : Int)';
    const term = (n) => {
      if ('value' in n) return typeof n.value === 'boolean' ? [n.value ? 'true' : 'false', 'bool'] : typeof n.value === 'number' ? [n.value, 'num'] : [JSON.stringify(n.value), 'string'];
      if (n.name) { const k = n.name;
        if (k === 'state') return ["s'.st", 'state']; if (k === 'before.state') { if (!on) throw Object.assign(new Error('before.state needs "on"'), { code: 'EXPLORE_SPEC_INVALID' }); return ['s.st', 'state']; }
        if (k.startsWith('event.')) { const a = k.slice(6); if (!ev || !Object.hasOwn(args, a)) throw Object.assign(new Error(k + ' is not an argument of the event of "on"'), { code: 'EXPLORE_PROPERTY_UNKNOWN_NAME', name: k }); return [aid(a), args[a]]; }
        if (k.startsWith('before.')) { const a = k.slice(7); if (!on || !Object.hasOwn(typeOf, a)) throw Object.assign(new Error(k + (on ? ' is not a variable or an input of the model' : ' needs "on"')), { code: on ? 'EXPLORE_PROPERTY_UNKNOWN_NAME' : 'EXPLORE_SPEC_INVALID', name: k }); return ['s.' + id(a), typeOf[a]]; }
        if (Object.hasOwn(typeOf, k)) return ["s'." + id(k), typeOf[k]];
        const q = k.split('.'); if (q.length === 2 && Object.hasOwn(enums, q[0]) && enums[q[0]].includes(q[1])) return [lit(q[0], q[1]), q[0]];
        throw Object.assign(new Error(k + ' is not a variable, an input, state, event or an argument of the event'), { code: 'EXPLORE_PROPERTY_UNKNOWN_NAME', name: k }); }
      const o = n.op, fix = (x, t, other) => t === 'num' ? num(x, other) : x;
      if (o === 'NOT') { const [a, t] = term(n.a); if (t !== 'bool') throw Object.assign(new Error('NOT of ' + t), { code: 'EXPLORE_PROPERTY_TYPE' }); return ['(!' + a + ')', 'bool']; }
      if (o === 'neg') { const [a, t] = term(n.a); return t === 'num' ? [-a, 'num'] : ['(-' + a + ')', t]; }
      const [a0, ta] = term(n.a), [b0, tb] = term(n.b), a = fix(a0, ta, tb), b = fix(b0, tb, ta), t = ta === 'num' ? (tb === 'num' ? 'int' : tb) : ta;
      if ((o === '==' || o === '!=') && (ta === 'state' || tb === 'state')) { const sv = ta === 'state' ? a0 : b0, nm = JSON.parse(ta === 'state' ? b0 : a0); if (!stNames.includes(nm)) throw Object.assign(new Error('no state ' + nm + ' (a leaf state of the model, by its full path)'), { code: 'EXPLORE_PROPERTY_UNKNOWN_NAME', name: nm }); return ['(' + (o === '==' ? '' : '!') + '(decide (' + sv + ' = ' + ctor(nm) + ')))', 'bool']; }
      if (o === 'AND' || o === 'OR') return ['(' + a + (o === 'AND' ? ' && ' : ' || ') + b + ')', 'bool'];
      if (o === '==' || o === '!=') return ['(' + (o === '==' ? '' : '!') + '(' + a + ' == ' + b + '))', 'bool'];
      if (['<', '<=', '>', '>='].includes(o)) return ['(decide (' + a + ' ' + o + ' ' + b + '))', 'bool'];
      if (o === '+' || o === '-') return ['(' + a + ' ' + o + ' ' + b + ')', t];
      throw new Error('the operation ' + o); };
    let P; try { P = term(tree); if (P[1] !== 'bool') throw Object.assign(new Error('the condition is not true or false'), { code: 'EXPLORE_PROPERTY_TYPE' }); } catch (e) { return { ok: false, code: e.code || 'EXPLORE_PROPERTY_INVALID', unsupported: ['the condition: ' + e.message], ...(e.name && e.code === 'EXPLORE_PROPERTY_UNKNOWN_NAME' ? { unknownName: e.name } : {}) }; }
    theorem = 'contract';
    const pat = on ? '.' + id(on) + ev.parameters.map((p) => ' ' + aid(p.name)).join('') + inputs.map(() => ' _').join('') : '';
    statement = on
      ? `theorem ${theorem} : ∀ (s s' : S) (e : Ev), Reachable s → step s e = some s' →\n    (match e with\n      | ${pat} => ${P[0]} = true\n      | _ => True)`
      : `theorem ${theorem} : ∀ (s' : S), Reachable s' → ${P[0]} = true`;
    lines.push('-- the condition of the contract: ' + property + (on ? '  (after each ' + on + ')' : '  (in every reachable state)'), '-- sml-statement-begin', statement + ' := by', '-- sml-statement-end', '  sorry', ''); }
  lines.push('end ' + id(name), '');
  const lean = lines.join('\n');
  // the digest of everything up to the end of the statement (the model: S, Ev, step, Reachable .., and the statement), which check
  // compares with the file: only the proof after it is the prover's (before: only the statement was compared, and a file with another
  // step, or with the generated text in a comment and another theorem contract, was accepted)
  const endMark = '-- sml-statement-end\n', at = lean.indexOf(endMark), prefixDigest = statement && at >= 0 ? sha(lean.slice(0, at + endMark.length)) : null;
  return { ok: true, lean, theorem, statement, statementDigest: statement ? sha(statement) : null, prefixDigest, model: sha(source), name, assumes: ['the real functions sin cos tan pow sqrt are those of Lean (the C library); V53 (JavaScript) may give another last bit for some values', 'the limits of V53 other than the microsteps (evaluations, sizes) are not in the model'] };
}
// a file whose statement (the lines between the markers) is the one generated, checked by Lean; the axioms of the theorem read by #print axioms
// Capture Lean's output in the per-run directory. Managed runners can
// allow child file descriptors while denying cleanup of synchronous pipes.
function runLean(lean, args, directory, timeout, maxBytes) {
  const outputs = ['stdout', 'stderr'].map(name => path.join(directory, name));
  const descriptors = outputs.map(file => fs.openSync(file, 'w'));
  let run;
  try {
    run = cp.spawnSync(lean, args, { stdio: ['ignore', ...descriptors], timeout });
  } finally {
    descriptors.forEach(fd => fs.closeSync(fd));
  }
  if (outputs.some(file => fs.statSync(file).size > maxBytes)) {
    return { error: { code: 'OUTPUT_LIMIT' } };
  }
  return { ...run, stdout: fs.readFileSync(outputs[0], 'utf8'),
    stderr: fs.readFileSync(outputs[1], 'utf8') };
}

function check(file, { statementDigest, prefixDigest, source, property, on, theorem = 'contract', name = 'Model', lean = process.env.SML_LEAN || 'lean', timeoutMs = 300000 } = {}) {
  let text; try { text = fs.readFileSync(file, 'utf8'); } catch (e) { return { result: 'UNCHECKED', why: 'the file cannot be read (' + e.code + ')' }; }
  // the text up to the end of the statement must be the generated one, byte for byte (prefixDigest of generate, or generate run again
  // on the source): the model and the statement are not the prover's to change; the statement digest alone is not enough
  if (!prefixDigest && source !== undefined) { const g = generate(source, { name, property, on }); if (!g.ok) return { result: 'UNCHECKED', why: 'the model does not generate' }; prefixDigest = g.prefixDigest; }
  if (!prefixDigest) return { result: 'NOT_ACCEPTED', why: 'no prefixDigest (nor source) given: the model part of the file cannot be compared with the generated one' };
  const endMark = '-- sml-statement-end\n', at = text.indexOf(endMark);
  if (at < 0 || sha(text.slice(0, at + endMark.length)) !== prefixDigest) return { result: 'NOT_ACCEPTED', why: 'the model or the statement is not the one generated (the text before the proof was changed)' };
  const m = /-- sml-statement-begin\n([\s\S]*?) := by\n-- sml-statement-end\n/.exec(text);
  if (!m || (statementDigest && sha(m[1]) !== statementDigest)) return { result: 'NOT_ACCEPTED', why: 'the statement is not the one generated (another theorem would be proved)' };
  const tmp = fs.mkdtempSync(path.join(require('os').tmpdir(), 'sml-lean-')), f = path.join(tmp, 'Check.lean');
  try {
    // a file of this run only, in a new temporary folder it makes (tests/r338u.cjs: a temporary folder it makes)
    fs.writeFileSync(f, text.replace(new RegExp('\\nend ' + id(name).replace(/[«»]/g, (c) => c) + '\\n?$'), '\n#print axioms ' + id(name) + '.' + theorem + '\nend ' + id(name) + '\n'));
    const r = runLean(lean, [f], tmp, timeoutMs, 64 << 20);
    if (r.error) return { result: 'UNCHECKED', why: r.error.code === 'ENOENT' ? 'Lean is not installed (lean not found)' : 'Lean did not run (' + r.error.code + ')' };
    const out = (r.stdout || '') + (r.stderr || ''), errors = out.split('\n').filter((l) => /: error/.test(l));
    // the answer of the #print axioms added at the end of the file: the last such line (before: the first, which a #print axioms of another
    // theorem in the proof could give)
    const hits = [...out.matchAll(/depends on axioms: \[([^\]]*)\]|does not depend on any axioms/g)], last = hits.length ? hits[hits.length - 1] : null;
    const axioms = !last ? null : last[1] !== undefined ? last[1].split(',').map((x) => x.trim()).filter(Boolean) : [];
    // an error first: Lean also marks a theorem whose proof failed as depending on sorryAx
    if (errors.length || r.status !== 0) return { result: 'NOT_PROVED', why: 'Lean refused the proof', errors: errors.slice(0, 10) };
    if (axioms && axioms.includes('sorryAx')) return { result: 'NOT_ACCEPTED', why: 'the proof uses sorry', axioms, errors };
    if (!axioms) return { result: 'UNCHECKED', why: 'the axioms of the theorem were not read' };
    const other = axioms.filter((a) => !ALLOWED_AXIOMS.includes(a)); if (other.length) return { result: 'NOT_ACCEPTED', why: 'axioms not allowed: ' + other.join(', '), axioms };
    return { result: 'PROVED', axioms, version: (runLean(lean, ['--version'], tmp, timeoutMs, 1 << 20).stdout || '').trim() };
  } finally { fs.rmSync(tmp, { recursive: true, force: true }); }
}
// AT-LEAN-05: the generated step and V53 give the same state after the same sequences. Every sequence of the operations given (events with
// their values, { setInputs: [patches] }, { advance: [durations] }), shortest first, up to depth (at most max), is run by V53 (DPP.run) and
// by Lean (#eval of step from init, printed as JSON; a real by its bits); an operation V53 does not take (not OK) is none in Lean
function crossCheck(source, { name = 'Model', events, depth = 4, max = 400, lean = process.env.SML_LEAN || 'lean', DPP = require('./dpp-compat.cjs').DPP } = {}) {
  const g = generate(source, { name, DPP }); if (!g.ok) return { ok: false, why: 'NOT_GENERATED', unsupported: g.unsupported };
  const ir = DPP.ir(source).ir, vals = ir.values.filter((v) => v.storage === 'var' || v.storage === 'input'), inputs = ir.values.filter((v) => v.storage === 'input');
  const enums = Object.fromEntries((ir.enums || []).map((e) => [e.name, e.members])), typeOf = Object.fromEntries(ir.values.map((v) => [v.name, v.type]));
  const parents = new Set(ir.states.map((x) => x.parent).filter(Boolean)), leaves = ir.states.filter((x) => !parents.has(x.name)).map((x) => x.name);
  const C = []; for (const e of events) { if (e.advance) { for (const d of e.advance) C.push({ advance: d }); continue; } if (e.setInputs) { for (const p of e.setInputs) C.push({ setInputs: p }); continue; }
    let combos = [{}]; for (const [k, vs] of Object.entries(e.arguments || {})) combos = combos.flatMap((c) => vs.map((v) => ({ ...c, [k]: v }))); for (const a of combos) C.push({ event: e.event, arguments: a }); }
  const seqs = []; let level = [[]]; for (let d = 1; d <= depth && seqs.length < max; d++) { const nx = []; for (const s of level) for (const c of C) { if (seqs.length >= max) break; const t = s.concat([c]); seqs.push(t); nx.push(t); } level = nx; }
  const N = id(name);
  const val = (v, t) => t === 'bool' ? String(v) : t === 'int' || t === 'duration' ? '(' + v + ' : Int)' : t === 'real' ? '(Float.ofBits ' + floatBits(v) + ')' : t === 'string' ? JSON.stringify(v) : N + '.' + id(t) + '.' + id(v);
  const patchOf = (p) => inputs.map((v) => Object.hasOwn(p || {}, v.name) ? ' (some ' + val(p[v.name], v.type) + ')' : ' none').join('');
  const evOf = (c) => { if (c.advance !== undefined) return N + '.Ev.' + id('advance') + ' (' + c.advance + ' : Int)'; if (c.setInputs) return N + '.Ev.' + id('setInputs') + patchOf(c.setInputs);
    const e = ir.events.find((x) => x.name === c.event); return N + '.Ev.' + id(c.event) + e.parameters.map((p) => ' ' + val(c.arguments[p.name], p.type)).join('') + patchOf(null); };
  const show = (v) => { const x = 's.' + id(v.name), t = v.type; return t === 'int' || t === 'duration' || t === 'bool' ? 'toString ' + x : t === 'real' ? '"\\"" ++ toString ' + x + '.toBits ++ "\\""' : t === 'string' ? x + '.quote' : '"\\"" ++ (match ' + x + ' with ' + enums[t].map((m) => '| .' + id(m) + ' => "' + m + '"').join(' ') + ') ++ "\\""'; };
  const json = ['def ' + N + '.toJson (s : ' + N + '.S) : String :=', '  "{\\"st\\":\\"" ++ (match s.st with ' + leaves.map((x) => '| .' + id(x.replace(/\./g, '_')) + ' => "' + x + '"').join(' ') + ') ++ "\\""' +
    vals.map((v) => ' ++ ",\\"' + v.name + '\\":" ++ ' + show(v)).join('') + ' ++ "}"'];
  const evals = seqs.map((seq) => '#eval IO.println (match ' + seq.reduce((acc, c) => '(Option.bind (' + acc + ') (fun s => ' + N + '.step s (' + evOf(c) + ')))', N + '.init') + ' with | none => "null" | some x => ' + N + '.toJson x)');
  const tmp = fs.mkdtempSync(path.join(require('os').tmpdir(), 'sml-lean-x-')), f = path.join(tmp, 'Cross.lean');
  try {
    fs.writeFileSync(f, g.lean + '\n' + json.join('\n') + '\n' + evals.join('\n') + '\n'); // a temporary folder it makes
    const r = runLean(lean, [f], tmp, 900000, 256 << 20);
    if (r.error) return { ok: false, why: r.error.code === 'ENOENT' ? 'LEAN_NOT_INSTALLED' : 'LEAN_DID_NOT_RUN' };
    if (r.status !== 0) return { ok: false, why: 'LEAN_REFUSED', errors: String(r.stdout + r.stderr).split('\n').filter((l) => /error/.test(l)).slice(0, 5) };
    const got = r.stdout.split('\n').filter((l) => l.startsWith('{') || l === 'null'), bad = [];
    for (const [i, seq] of seqs.entries()) {
      const ops = [{ kind: 'start', inputs: {} }, ...seq.map((c) => c.advance !== undefined ? { kind: 'advance', duration: c.advance } : c.setInputs ? { kind: 'setInputs', inputs: c.setInputs } : { kind: 'dispatch', event: c.event, arguments: c.arguments })];
      let v; try { v = DPP.run(source, ops, { compact: true }); } catch (e) { bad.push({ sequence: seq, v53: 'refused: ' + e.message }); continue; }
      const stop = v.steps.findIndex((x) => !x.ok), last = v.steps[v.steps.length - 1];
      const want = stop >= 0 ? null : { st: last.state, ...Object.fromEntries(vals.map((x) => [x.name, typeOf[x.name] === 'real' ? floatBits(last.values[x.name]) : last.values[x.name]])) };
      const have = got[i] === 'null' ? null : JSON.parse(got[i]);
      if (JSON.stringify(want) !== JSON.stringify(have)) bad.push({ sequence: seq, v53: want, lean: have });
    }
    return { ok: bad.length === 0 && got.length === seqs.length, sequences: seqs.length, mismatches: bad.slice(0, 5), mismatchCount: bad.length };
  } finally { fs.rmSync(tmp, { recursive: true, force: true }); }
}
function floatBits(x) { const b = Buffer.alloc(8); b.writeDoubleBE(x); return b.readBigUInt64BE().toString(); }
// the name of this generator, as the files it writes say it (sml-lean.json said sml-lean-gen/1 after the generator was /3)
const GENERATOR = 'sml-lean-gen/3';
module.exports = { generate, check, crossCheck, ALLOWED_AXIOMS, GENERATOR };

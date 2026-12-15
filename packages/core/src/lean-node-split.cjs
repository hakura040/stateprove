'use strict';


const FIELDS_RE = /^structure S where\n((?:  [^\n]*\n)+)/m;
const fieldList = (text) => FIELDS_RE.exec(text)[1].split('\n').map((l) => /^  («[^»]+»|\w+) : (.*)$/.exec(l)).filter(Boolean).filter((m) => m[1] !== 'st');
const esc = (s) => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
function balanced(s, at) { let d = 0; for (let i = at; i < s.length; i++) { if (s[i] === '(') d++; else if (s[i] === ')') { d--; if (d === 0) return s.slice(at, i + 1); } } return null; }

// the nodes of the invariant by leaf: leaf -> the number of conjuncts (besides the leaf) of each node, and their texts
function nodesByLeaf(text) {
  const leafOf = new Map(); for (const m of text.matchAll(/^\s*\| \.(«[^»]+»|\w+) => (\d+)$/gm)) leafOf.set(m[2], m[1]);
  const inv = /^def Inv \(s : S\) : Prop := (.*)$/m.exec(text)[1];
  const parts = inv.split(/(?=\(\(leafNumber s\.st = \()/).slice(1);
  const by = new Map(), texts = new Map();
  for (const p of parts) {
    const k = /^\(\(leafNumber s\.st = \((\d+) : Int\)\)/.exec(p)[1];
    let d = 0, n = 1;
    for (let i = 0; i < p.length; i++) { const c = p[i]; if (c === '(') d++; else if (c === ')') { d--; if (d === 0) break; } else if (d === 1 && p.startsWith(' ∧ ', i)) n++; }
    const leaf = leafOf.get(k); if (!by.has(leaf)) { by.set(leaf, []); texts.set(leaf, []); }
    by.get(leaf).push(n - 1); texts.get(leaf).push(p);
  }
  return { by, texts };
}

// which per-leaf splits matter at a leaf (the others are bound to True there, so the simp sets stay the same everywhere)
function leafRelevance(text, lemma, nodeText) {
  const fields = fieldList(text).map((m) => m[1]);
  const field = (v) => fields[Number(v.slice(1))];
  const blockOf = (fn) => { const at = text.search(new RegExp('^def ' + fn + ' ', 'm')); if (at < 0) return ''; const next = text.indexOf('\ndef ', at + 4); return next < 0 ? text.slice(at) : text.slice(at, next); };
  const armsOf = (fn) => { const b = blockOf(fn), out = new Map(), hs = [...b.matchAll(/\n  \| St\.(«[^»]+»|\w+) =>/g)];
    hs.forEach((h, i) => out.set(h[1], b.slice(h.index, i + 1 < hs.length ? hs[i + 1].index : undefined))); return out; };
  const ev = /_ev_(\d+)/.exec(lemma);
  const selects = ev ? ['rE' + ev[1] + '_select'] : (text.match(/^def rT\d+_select /gm) || []).map((d) => d.slice(4).trim());
  const params = ev ? [...(/^def rE\d+_select \(s : S\)([^:]*(?::[^:]*)*?) : Option/m.exec(blockOf(selects[0])) || ['', ''])[1].matchAll(/\((«[^»]+»|\w+) :/g)].map((m) => m[1]) : [];
  const arm = (leaf) => selects.map((fn) => armsOf(fn).get(leaf) || '').join('\n');
  return (split, leaf) => {
    const a = arm(leaf); let m;
    if ((m = /by_cases counterFits\w* : -9007199254740991 ≤ (v\d+) ([+-]) (\d+) /.exec(split)))
      return new RegExp(esc(field(m[1])) + '\\); let x1 ← \\(some \\(' + m[3] + ' : Int\\)\\); chkI \\(x0 ' + esc(m[2]) + ' x1\\)').test(a);
    if ((m = /(?:by_cases start_|have hle_)(\d+) /.exec(split))) return a.includes('(' + m[1] + ' : Int)');
    if ((m = /cases a(\d+)$/.exec(split))) return params[Number(m[1])] ? a.includes(params[Number(m[1])]) : true;
    if ((m = /by_cases due\d+ : (v\d+) ≤/.exec(split))) {
      const on = fields[Number(m[1].slice(1)) - 1];
      return !(nodeText.get(leaf) || []).every((n) => n.includes('(¬ (s.' + on + ' = true))'));
    }
    return null; // global
  };
}

// the invariant at one leaf, proved once: a6_inv_L<n> : Inv ⟨.L, v…⟩ ↔ clock ∧ a6_invL<n> v…
function leafInvariants(text, byLeaf, nodeText, fieldTypes) {
  const fields = fieldList(text).map((m) => m[1]);
  const vars = fields.map((_, i) => 'v' + i), binders = vars.map((v, i) => '(' + v + ' : ' + fieldTypes[i] + ')').join(' ');
  const sub = (x) => fields.reduce((acc, f, i) => acc.split('s.' + f).join(vars[i]), x);
  const time = vars[fields.indexOf('«time»')];
  const out = [];
  [...byLeaf.keys()].forEach((leaf, n) => {
    const nodes = nodeText.get(leaf).map((p) => balanced(p, 0).replace(/^\(\(leafNumber s\.st = \(\d+ : Int\)\) ∧ /, '(')).map(sub);
    out.push('def a6_invL' + n + ' ' + binders + ' : Prop := ' + nodes.join(' ∨ '));
    out.push('theorem a6_inv_L' + n + ' ' + binders + ' : Inv (⟨.' + leaf + ', ' + vars.join(', ') + '⟩ : S) ↔ ((-MAXI ≤ ' + time + ' ∧ ' + time + ' ≤ MAXI) ∧ a6_invL' + n + ' ' + vars.join(' ') + ') := by');
    out.push('  simp only [Inv, a6_invL' + n + ', leafNumber, Int.reduceEq, eq_self_iff_true, true_and, and_true, false_and, and_false, false_or, or_false, iff_self]', '');
  });
  return out;
}

// integer atoms that omega decides, as simp rewrites (used only with a discharger)
const ATOMS = ['theorem a6_eqF {a b : Int} (h : ¬ a = b) : (a = b) = False := eq_false h',
  'theorem a6_eqT {a b : Int} (h : a = b) : (a = b) = True := eq_true h',
  'theorem a6_leF {a b : Int} (h : ¬ a ≤ b) : (a ≤ b) = False := eq_false h',
  'theorem a6_leT {a b : Int} (h : a ≤ b) : (a ≤ b) = True := eq_true h',
  'theorem a6_ltF {a b : Int} (h : ¬ a < b) : (a < b) = False := eq_false h',
  'theorem a6_ltT {a b : Int} (h : a < b) : (a < b) = True := eq_true h', ''];

// the proofs of the four lemma kinds, per leaf (math/tests/v53-a-node-split.cjs rewrite with perLeaf)
function rewrite(text) {
  const { by: byLeaf, texts: nodeText } = nodesByLeaf(text);
  const lines = text.split('\n');
  const fieldTypes = fieldList(text).map((m) => m[2]);
  const out = [];
  for (let i = 0; i < lines.length; i++) {
    const L = lines[i];
    const m = /^theorem (step_ev_\d+|noerr_ev_\d+|step_advance|noerr_advance) /.exec(L);
    if (!m) { out.push(L); continue; }
    if (!out.includes(ATOMS[0])) out.push(...ATOMS, ...leafInvariants(text, byLeaf, nodeText, fieldTypes));
    const name = m[1], isStep = name.startsWith('step'), hyp = isStep ? 'ih' : 'inside';
    const body = []; let j = i + 1; while (j < lines.length && lines[j].trim() !== '') body.push(lines[j++]);
    const pat = body.find((x) => /rcases s with/.test(x)).replace(/;\s*cases leaf\s*$/, '').trim();
    const vars = /⟨leaf, ([^⟩]*)⟩/.exec(pat)[1].split(', ');
    const seen = new Map();
    const splits = body.filter((x) => /^\s*all_goals (cases a\d+|by_cases |have hle_)/.test(x) && !/cases v\d+/.test(x))
      .map((x) => x.replace(/(by_cases|have) (\w+) :/, (all, kw, nm) => { const n = seen.get(nm) || 0; seen.set(nm, n + 1); return n ? kw + ' ' + nm + '_' + n + ' :' : all; }));
    const facts = splits.map((x) => (/by_cases (\w+) :/.exec(x) || /have (\w+) :/.exec(x) || [])[1]).filter(Boolean);
    const ev = /_ev_(\d+)/.exec(name); const k = ev ? ev[1] : null;
    const defs = ['step', 'timedStepR', 'timedStepRaw', 'checkInstantClock', 'chargeMicrostep', 'invOk', 'Option.bind_eq_bind', 'Option.some_bind', 'Option.none_bind', 'Option.pure_def', 'Option.join', 'Option.map_some', 'Option.map_none']
      .concat(k !== null ? ['rE' + k, 'rE' + k + '_select'] : []);
    const at = isStep ? ' at edge' : '';
    const rel = leafRelevance(text, name, nodeText);
    const local = splits.filter((x) => [...byLeaf.keys()].some((l) => rel(x, l) !== null));
    const nodePat = (ns) => ns.map((n) => (n <= 1 ? 'h1' : '⟨' + Array.from({ length: n }, (_, q) => 'h' + (q + 1)).join(', ') + '⟩')).join(' | ');
    const leafSplits = (leaf, ind) => local.flatMap((x) => {
      const nm = (/(?:by_cases|have) (\w+) :/.exec(x) || [])[1];
      if (rel(x, leaf)) return [ind + x.trim()];
      return nm ? [ind + 'all_goals have ' + nm + ' : True := trivial'] : [];
    });
    const tail = [];
    tail.push('  all_goals (try subst_vars)');
    const factSimp = '  all_goals (try simp (disch := omega) [if_pos, if_neg, noPastCheck, dueTimerRows, chkI, chkD, MAXI' + facts.map((f) => ', ' + f).join('') + ']' + at + ')';
    if (k !== null) { tail.push('  all_goals (try simp only [' + defs.join(', ') + ']' + at + ')'); tail.push(factSimp); }
    else {
      const timers = (text.match(/^def rT\d+ /gm) || []).length;
      const base = ['step', 'timedStepR', 'timedStepRaw', 'checkInstantClock', 'Option.bind_eq_bind', 'Option.some_bind', 'Option.none_bind', 'Option.pure_def', 'Option.join', 'Option.map_some', 'Option.map_none', 'chkD', 'chkI', 'MAXI'];
      tail.push('  all_goals (try simp only [' + base.join(', ') + ']' + at + ')');
      tail.push(factSimp);
      const round = ['due', 'dueScanStep', 'dueTimerRows', 'List.foldl', 'advanceFire', 'advanceFinish', 'autoLoop', 'chargeMicrostep', 'invOk', 'noPastCheck', 'Option.bind_eq_bind', 'Option.some_bind', 'Option.none_bind', 'Option.pure_def', 'Option.map_some', 'Option.map_none']
        .concat((text.match(/^def (rT\d+(_select)?|rA\d*(_select)?) /gm) || []).map((d) => d.slice(4).trim()));
      for (let r = 0; r <= timers; r++) {
        tail.push('  all_goals (try rw [advanceLoop]' + at + ')');
        tail.push('  all_goals (try simp only [' + round.join(', ') + ']' + at + ')');
        tail.push(factSimp);
      }
    }
    if (isStep) {
      tail.push('  all_goals (try (obtain ⟨_, edge⟩ := edge))');
      tail.push('  all_goals (try subst edge)');
      tail.push('  all_goals (try simp [Inv, leafNumber, MAXI])');
      tail.push('  all_goals (repeat\' apply And.intro)');
      tail.push('  all_goals (try simp (disch := omega) only [a6_eqF, a6_eqT, a6_leF, a6_leT, a6_ltF, a6_ltT, and_false, false_and, or_false, false_or, and_true, true_and, or_true, true_or, and_self, or_self])');
      tail.push('  all_goals (first | ((repeat (first | (left; omega) | right)); omega) | omega)');
    }
    tail.push('  all_goals omega');
    const headLines = ['  have hc := ' + hyp + '.1', '  simp only [MAXI] at hc', ...(isStep ? [] : ['  simp only [Admitted, MAXI] at admitted',
      '  try simp only [eq_self_iff_true, reduceCtorEq, false_or, or_false, true_or, or_true, true_implies, false_implies, imp_self, implies_true, true_and, and_true, forall_const] at admitted']),
    '  have h := ' + hyp + '.2', '  clear ' + hyp];
    const sig = /^theorem \S+ (.*) := by$/.exec(L)[1];
    const binders = vars.map((v, n) => '(' + v + ' : ' + fieldTypes[n] + ')').join(' ');
    const leaves = [...byLeaf.keys()];
    leaves.forEach((leaf, n) => {
      const st = '(⟨.' + leaf + ', ' + vars.join(', ') + '⟩ : S)';
      const lsig = sig.replace(/^\(s target : S\)/, '(target : S) ' + binders).replace(/^\(s : S\)/, binders)
        .replace(/\b(Inv|step|Admitted|timedStepR) s\b/g, '$1 ' + st);
      out.push('theorem ' + name + '_L' + n + ' ' + lsig + ' := by');
      out.push('  rw [a6_inv_L' + n + '] at ' + hyp, ...headLines, '  simp only [a6_invL' + n + ', Bool.not_eq_true] at h',
        tail[1].replace('all_goals (try ', '(try '), '  rcases h with ' + nodePat(byLeaf.get(leaf)));
      const isRange = (x) => k !== null && /by_cases (counterFits\w*|start_\d+) :/.test(x);
      const ranges = splits.filter((x) => isRange(x) && rel(x, leaf) !== false);
      const rangeNames = splits.filter(isRange).map((x) => /by_cases (\w+) :/.exec(x)[1]);
      out.push(...leafSplits(leaf, '  ').filter((x) => !(k !== null && /by_cases (counterFits\w*|start_\d+) :|have (counterFits\w*|start_\d+) : True/.test(x))));
      for (const x of splits) if (!local.includes(x) && !isRange(x)) out.push(x);
      if (!isStep) for (const x of splits.filter(isRange)) { const [, nm, c] = /by_cases (\w+) : (.*)$/.exec(x);
        out.push('  all_goals (first | have ' + nm + ' : ' + c + ' := by omega | have ' + nm + ' : True := trivial)'); }
      const all = leaves.map((_, q) => q);
      const lazy = isStep ? ranges.map((x) => { const [, nm, c] = /by_cases (\w+) : (.*)$/.exec(x);
        return '  all_goals (try (by_cases ' + nm + ' : ' + c + ' <;> simp only [' + nm + ', ↓reduceIte, true_and, and_true, and_self, not_false_eq_true, Option.bind_eq_bind, Option.some_bind, Option.none_bind, reduceCtorEq] at edge))'; }) : [];
      const strip = (x) => (!isStep ? [] : rangeNames).reduce((acc, nm) => acc.split(', ' + nm + ']').join(']').split(', ' + nm + ',').join(','), x);
      const tl = tail.filter((_, q) => q !== 1).map(strip);
      if (lazy.length) { const at2 = tl.indexOf(strip(factSimp)); tl.splice(at2 + 1, 0, ...lazy, strip(factSimp)); }
      out.push(...tl.map((x) => x === '  all_goals (try simp [Inv, leafNumber, MAXI])'
        ? '  all_goals (try simp [' + all.map((q) => 'a6_inv_L' + q).join(', ') + ', ' + all.map((q) => 'a6_invL' + q).join(', ') + ', MAXI])' : x), '');
    });
    const argNames = [...sig.matchAll(/\((\w+) : (?!S\))/g)].map((a) => a[1]).filter((a) => !['ih', 'inside', 'edge', 'admitted'].includes(a));
    const hyps = isStep ? ['ih', 'edge'] : ['inside', 'admitted'];
    out.push(L, '  ' + pat, '  cases leaf');
    leaves.forEach((leaf, n) => out.push("  case' " + leaf + ' => exact ' + name + '_L' + n + ' ' + [...(isStep ? ['target'] : []), ...vars, ...argNames, ...hyps].join(' ')));
    out.push('  all_goals (have h := ' + hyp + '.2; simp only [Inv, leafNumber, Int.reduceEq, false_and, and_false, false_or, or_false] at h)', '');
    i = j;
  }
  return out.join('\n');
}

// A-6 §4: the expiry counter headroom of the Admitted advance can go when, at each leaf where an expiry changes a counter, every node
// of that leaf where the timer can be on bounds the counter on both sides so that the changed value is a safe integer
const MAXI = 9007199254740991;
function bounds(node, field) {
  const f = esc('s.' + field), n = '\\((-?\\d+) : Int\\)';
  let lo = -Infinity, hi = Infinity, m;
  if ((m = new RegExp('\\(' + f + ' = ' + n + '\\)').exec(node))) return [Number(m[1]), Number(m[1])];
  for (m of node.matchAll(new RegExp('\\(' + n + ' (≤|<) ' + f + '\\)', 'g'))) lo = Math.max(lo, Number(m[1]) + (m[2] === '<' ? 1 : 0));
  for (m of node.matchAll(new RegExp('\\(' + f + ' (≤|<) ' + n + '\\)', 'g'))) hi = Math.min(hi, Number(m[2]) - (m[1] === '<' ? 1 : 0));
  return [lo, hi];
}
function headroomNeeded(text, headroom) {
  const { texts } = nodesByLeaf(text);
  const why = [];
  for (const h of headroom.filter((x) => x.event === 'advance')) for (const leaf of h.states) {
    const on = '(¬ (s.«t ' + h.timer + ' on» = true))';
    for (const node of (texts.get('«' + leaf + '»') || [])) {
      if (node.includes(on)) continue;
      const [lo, hi] = bounds(node, '«' + h.value + '»'), d = h.op === '+' ? h.by : -h.by;
      if (!(lo + d >= -MAXI && hi + d <= MAXI)) { why.push(leaf + ': ' + h.value + ' ' + h.op + ' ' + h.by); break; }
    }
  }
  return why;
}
// the Admitted advance without the expiry headroom: the delay and the clock ranges only
function dropHeadroom(text) {
  const re = /^(  \| \.«advance» d => \(\(0 ≤ d ∧ d ≤ MAXI\) ∧ \(-MAXI ≤ s\.«time» \+ d ∧ s\.«time» \+ d ≤ MAXI\)\)) ∧ \(s\.st = .*$/m;
  return re.test(text) ? text.replace(re, '$1 ∧ True') : null;
}

const COMPAT = ['namespace A6Compat',
  'theorem someBind {A B : Type} (value : A) (next : A → Option B) : (some value).bind next = next value := rfl',
  'theorem noneBind {A B : Type} (next : A → Option B) : (none : Option A).bind next = none := rfl',
  'end A6Compat', ''].join('\n');
function stable(text) {
  const body = text.replaceAll('Option.some_bind', 'A6Compat.someBind').replaceAll('Option.none_bind', 'A6Compat.noneBind');
  const at = body.search(/^(namespace|open|set_option) /m);
  return body.slice(0, at) + COMPAT + body.slice(at);
}

// the strongPlain certificate (and its headroom) -> the per-leaf certificate; the advance headroom kept or dropped (A-6 §4)
function nodeSplit(lean, headroom) {
  const split = rewrite(lean);
  const needed = headroomNeeded(lean, headroom), hasAdvance = headroom.some((h) => h.event === 'advance');
  let text = split, kept = headroom;
  if (hasAdvance && !needed.length) { const d = dropHeadroom(split); if (d) { text = d; kept = headroom.filter((h) => h.event !== 'advance'); } }
  const nodes = [...nodesByLeaf(lean).by.values()].reduce((a, b) => a + b.length, 0);
  return { lean: stable(text), headroom: kept, advanceHeadroom: hasAdvance ? (kept.some((h) => h.event === 'advance') ? 'kept: ' + needed.join('; ') : 'dropped') : null, invariantNodes: nodes };
}

module.exports = { nodeSplit, rewrite, nodesByLeaf, headroomNeeded, dropHeadroom, stable, ATOMS };

'use strict';


const FIRST = 200, LAST = 400, REPORT_MS = 3000;

function init(on) {
  return on === false ? null : { where: {}, slow: [], bad: 0, pre: 0, blocked: 0, kept: new Map(), first: 0, ring: [], next: 0, origin: new Map(), blockedIds: [], smt: null };
}
// a copy of the values the step reads (both configurations and the free variables of the operations)
function keep(p, kind, m) {
  const st = p.st; if (!st) return null; const id = st.next++, vals = new Map();
  for (const k of p.E.keys) { for (const n of [p.s[k], p.s2[k]]) if (m.has(n)) vals.set(n, m.get(n)); }
  for (const n of p.inputs) if (m.has(n)) vals.set(n, m.get(n));
  if (st.first < FIRST) { st.first++; st.kept.set(id, { kind, vals }); }
  else { st.kept.set(id, { kind, vals }); st.ring.push(id); if (st.ring.length > LAST) st.kept.delete(st.ring.shift()); }
  return id;
}
function noteBad(p, m) { if (!p.st) return null; p.st.bad++; return keep(p, 'bad', m); }
function notePre(p, m) { if (!p.st) return null; p.st.pre++; return (p.st.lastPre = keep(p, 'pre', m)); }
function noteBlocked(p, id) { if (!p.st) return; p.st.blocked++; if (id != null) p.st.blockedIds.push(id); if (p.st.blockedIds.length > 4 * (FIRST + LAST)) p.st.blockedIds.splice(0, FIRST + LAST); }
function noteAsk(p, t0, lits) {
  const st = p.st; if (!st) return; const ms = Date.now() - t0, w = p.where || 'search';
  const x = st.where[w] || (st.where[w] = { questions: 0, ms: 0 }); x.questions++; x.ms += ms;
  if (ms >= 5 && (st.slow.length < 5 || ms > st.slow[st.slow.length - 1].ms)) { st.slow.push({ part: w, ms, literals: lits }); st.slow.sort((a, b) => b.ms - a.ms); if (st.slow.length > 5) st.slow.pop(); }
}
function smtWhy(S) {
  if (Date.now() > S.deadline) return 'time';
  if (S.nlViolated) return 'products of two variables not settled (' + (S.nlRoundsHere || 0) + ' rounds of lemmas)';
  if (S.branches > S.maxBranches) return 'the limit of the branches on integers (' + S.maxBranches + ')';
  return 'the limit of the conflicts (' + S.maxConflicts + ')';
}
// the part of IC3 a question comes from, for the time by part
const PARTS = ['houdini', 'seed', 'block', 'predecessor', 'generalize', 'inductive', 'lift', 'down', 'refine', 'concrete', 'stepPreds', 'certificate'];
function wrap(p) {
  if (!p.st) return;
  for (const name of PARTS) { const f = p[name]; if (typeof f !== 'function') continue;
    p[name] = function (...a) { const w = this.where; this.where = name; try { return f.apply(this, a); } finally { this.where = w; } }; }
}

// the numbers of a clause replaced by #: clauses of one shape learned for value after value
const NUM = /(?<=[\s(])-?\d+(?:\/\d+)?(?=[\s)])/g;
function shapes(p) {
  const by = new Map();
  (p.F || []).forEach((f, i) => { for (const cl of f) { let text; try { text = cl.length === 1 ? p.litText(cl[0]) : '(or ' + cl.map((l) => p.litText(l)).join(' ') + ')'; } catch { continue; }
    const nums = text.match(NUM) || []; if (!nums.length) continue; const shape = text.replace(NUM, '#'), x = by.get(shape) || { shape, count: 0, values: new Set(), frames: new Set() };
    x.count++; x.values.add(nums.join(' ')); x.frames.add(i); by.set(shape, x); } });
  return [...by.values()].filter((x) => x.values.size >= 3).sort((a, b) => b.values.size - a.values.size).slice(0, 5)
    .map((x) => ({ clause: x.shape, values: x.values.size, some: [...x.values].slice(0, 8), frames: [...x.frames].sort((a, b) => a - b) }));
}
// the parts of the step and of the failure, by name (prove-smt micro, sel.each), as terms of the SMT of the search (parsed, not asserted)
function parts(p, until) {
  const S = p.S, E = p.E, step = [], bad = [];
  const leafName = new Map([...E.leafIx].map(([n, i]) => [i, n]));
  for (const o of p.ops) { if (Date.now() > until) break;
    const opName = o.op.kind === 'event' ? o.op.event : o.op.kind;
    E.micro(p.s, p.s2, o.op, { each: (kind, label, leaf, text) => { let t; try { t = S.parse('(and ' + (o.dom === 'true' ? '' : o.dom + ' ') + text + ')'); } catch { return; }
      (kind === 'step' ? step : bad).push({ label, op: opName, leaf, t }); } }); }
  return { step, bad, leafName };
}
function count(map, key, field) { const x = map.get(key) || { predecessors: 0, blocked: 0, badStates: 0 }; x[field]++; map.set(key, x); }

function report(p, why) {
  const st = p.st; if (!st) return undefined; const t0 = Date.now(), until = t0 + REPORT_MS, S = p.S;
  const out = { stop: { why, ...(st.smt ? { smt: st.smt } : {}) },
    search: { frames: p.F ? p.F.length - 1 : 0, clauses: p.F ? p.F.slice(1).map((f) => f.length) : [], questions: p.queries, badStates: st.bad, predecessors: st.pre, blocked: st.blocked } };
  // the kept configurations against the parts
  let P = null; try { P = parts(p, until); } catch { P = null; }
  const tr = new Map(), lv = new Map(), badKinds = new Map(), blockedSet = new Map(); let read = 0, notRead = 0;
  const tnames = new Set((p.M.transitions || []).map((t) => t.id));
  for (const id of st.blockedIds) blockedSet.set(id, (blockedSet.get(id) || 0) + 1);
  if (P) for (const [id, k] of st.kept) {
    if (Date.now() > until) { notRead++; continue; }
    const leafV = k.vals.get(p.s.leaf), leaf = leafV == null ? null : P.leafName.get(Number(leafV.n !== undefined ? leafV.n : leafV)), nb = blockedSet.get(id) || 0;
    if (k.kind === 'bad') { const hit = P.bad.find((x) => { try { return S.evalTerm(x.t, k.vals) === true; } catch { return false; } });
      const key = hit ? hit.label : 'not read'; badKinds.set(key, (badKinds.get(key) || 0) + 1); read++; continue; }
    const hit = P.step.find((x) => { try { return S.evalTerm(x.t, k.vals) === true; } catch { return false; } });
    const name = !hit ? 'not read' : tnames.has(hit.label) || hit.label === hit.op ? hit.label : hit.op + ': ' + hit.label;
    count(tr, name, 'predecessors'); for (let j = 0; j < nb; j++) count(tr, name, 'blocked');
    const ln = hit ? hit.leaf : leaf; if (ln) { count(lv, ln, 'predecessors'); for (let j = 0; j < nb; j++) count(lv, ln, 'blocked'); }
    read++; }
  const top = (m) => [...m].sort((a, b) => b[1].predecessors - a[1].predecessors).slice(0, 10).map(([name, x]) => ({ name, predecessors: x.predecessors, blocked: x.blocked }));
  out.badStates = [...badKinds].sort((a, b) => b[1] - a[1]).map(([kind, n]) => ({ kind, count: n }));
  out.transitions = top(tr); out.leaves = top(lv);
  out.repeated = shapes(p);
  if (out.repeated.some((r) => r.clause.includes(p.s.leaf))) out.leafNumbers = Object.fromEntries([...p.E.leafIx].map(([n, i]) => [i, n])); // the leaf of a clause is a number of the encoding
  out.time = { byPart: Object.fromEntries(Object.entries(st.where).sort((a, b) => b[1].ms - a[1].ms)), slowest: st.slow };
  out.samples = { read, notRead, of: st.bad + st.pre, meaning: 'the configurations read against the transitions: the first ' + FIRST + ' and the last ' + LAST + ' the SMT gave' };
  // what may help
  const next = [];
  if (why === 'time' || (st.smt === 'time')) next.push('more time (--timeout): the search was stopped by the time limit, not by a failure');
  if (st.smt && st.smt !== 'time') next.push('the SMT gave no answer to one question (' + st.smt + ')' + (/products/.test(st.smt) ? ': bounds on the variables that are multiplied (an invariant or a guard) may let it settle' : ''));
  for (const r of out.repeated.slice(0, 2)) next.push('the clause ' + r.clause + ' was learned for ' + r.values + ' values one at a time (' + r.some.slice(0, 4).join(', ') + ', ...): a bound in one clause (a range that the model keeps, written as an invariant) or the bound widening (prove --search widen, stuck.try) may close it at once');
  const tsum = out.transitions.reduce((a, x) => a + x.predecessors, 0);
  if (out.transitions.length && tsum && out.transitions[0].predecessors * 2 > tsum) next.push('most predecessors (' + out.transitions[0].predecessors + ' of ' + tsum + ' read) are steps of ' + out.transitions[0].name + ': the values it changes are where the search goes back');
  if (out.badStates.length) next.push('the bad states pursued are mostly ' + out.badStates[0].kind + ' (' + out.badStates[0].count + ')');
  out.next = next;
  out.ms = Date.now() - t0;
  out.meaning = 'where the search was when it stopped (counted only; nothing here changes the answer): the bad states it tried to rule out by kind, the transitions of the predecessors it went back through (and how many of those were then blocked), the clauses of the frames that differ only in a number, the time by part of the search';
  return out;
}

module.exports = { init, noteBad, notePre, noteBlocked, noteAsk, smtWhy, wrap, report, shapes };

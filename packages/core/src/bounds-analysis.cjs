'use strict';
// Static evaluation bound, big-step write-set, guard bounds, and 53-bit safe integer expression analysis.
const { sourceMatches } = require('./smt-encoder.cjs');

function evaluationBound(M) {
  const nodes = (n) => { if (!n || typeof n !== 'object') return 0; if (Array.isArray(n)) return n.reduce((a, x) => a + nodes(x), 0);
    return (/Expression$|^Literal$/.test(n.kind || '') ? 1 : 0) + Object.values(n).reduce((a, x) => a + nodes(x), 0); };
  const leaves = M.states.filter((s) => s.leaf).map((s) => s.name), key = (t) => t.triggerKind + ':' + t.trigger;
  const matches = sourceMatches;
  const isAuto = (t) => t.triggerKind === 'auto' || t.trigger === 'auto';
  let choose = 0, auto = 0;
  for (const leaf of leaves) { const by = new Map(); let a = 0;
    for (const t of M.transitions) if (matches(t, leaf)) { by.set(key(t), (by.get(key(t)) || 0) + nodes(t.guard)); if (isAuto(t)) a += nodes(t.guard); }
    for (const v of by.values()) choose = Math.max(choose, v); auto = Math.max(auto, a); }

  const byName = new Map(M.states.map((x) => [x.name, x])), cap = M.states.length;
  const up = (name) => { const c = []; for (let st = byName.get(name), n = 0; st && n <= cap; st = st.parent ? byName.get(st.parent) : null, n += 1) c.push(st); return c; };
  const down = (name) => { const c = []; for (let st = byName.get(name), n = 0; st && n <= cap; st = st.initialChild ? byName.get(st.initialChild) : null, n += 1) c.push(st); return c; };
  const sum = (xs, f) => xs.reduce((a, x) => a + nodes(x[f]), 0);
  const maxExit = Math.max(0, ...leaves.map((l) => sum(up(l), 'exit'))), maxEntry = Math.max(0, ...leaves.map((l) => sum(up(l), 'entry')));
  const fire = Math.max(0, ...M.transitions.map((t) => nodes(t.action) + (t.kind === 'internal' ? 0 : maxExit + maxEntry)));
  const inv = Math.max(0, ...leaves.map((l) => sum(up(l), 'invariant'))), L = M.limits.microsteps;

  const entry0 = sum(down(M.initial), 'entry');
  const bound = entry0 + (L + 1) * choose + L * fire + (L + 1) * auto + inv;
  const limit = M.limits.evaluations;
  // Without timers there is at most one external dispatch, then one
  // automatic chain with its final failed probe. No auto means one firing.
  if (bound > limit && M.timers?.length === 0 &&
      M.transitions.every(t => t.triggerKind === 'event' || t.triggerKind === 'auto')) {
    const firings = M.transitions.some(isAuto) ? L : Math.min(L, 1);
    return { bound:entry0 + choose + firings * fire + (firings + 1) * auto + inv,
      limit, method:'timer-free', firings, autoProbes:firings + 1 };
  }
  return { bound, limit }; }



function bigW(M) {
  const byName = new Map(M.states.map((q) => [q.name, q])), anc = (n) => { const o = []; for (let q = byName.get(n); q; q = q.parent ? byName.get(q.parent) : null) o.push(q); return o; };
  // a leaf has an automatic transition when one of them matches it (from a state, from S.*, or from *: sourceMatches; before: only
  // the source names of the transitions were compared with the ancestors, and a global one (from *) was never found)
  const autos = M.transitions.filter((t) => t.triggerKind === 'auto'), leaves = M.states.filter((q) => q.leaf);
  const autoLeaf = (L) => autos.some((t) => sourceMatches(t, L.name));
  const leafOf = (n) => { let q = byName.get(n); while (q && !q.leaf && q.initialChild) q = byName.get(q.initialChild); return q; };
  const wr = (blk) => (blk ? (blk.kind === 'Block' ? blk.statements : [blk]).filter((x) => x.kind === 'AssignmentStatement').map((x) => x.target) : []);
  const W = new Set();
  let any = false;
  for (const t of M.transitions) {
    // where the step lands: the leaf of the target, or (an internal transition, no target) every leaf the transition is taken in
    // (before: an internal transition was skipped, and what it wrote before an automatic transition was taken as unchanged)
    if (!t.target) { if (leaves.some((L) => sourceMatches(t, L.name) && autoLeaf(L))) { any = true; for (const x of wr(t.action)) W.add(x); } continue; }
    const L = leafOf(t.target); if (!L || !autoLeaf(L)) continue;
    any = true; for (const x of wr(t.action)) W.add(x);
    const path = [...anc(t.target)]; for (let q = byName.get(t.target); q && !q.leaf && q.initialChild;) { q = byName.get(q.initialChild); if (q) path.push(q); }
    for (const q of path) for (const x of wr(q.entry)) W.add(x);
  }
  if (any) for (const q of M.states) for (const x of wr(q.exit)) W.add(x);
  return W;
}
// the parts of the invariant that hold at every boundary of a big-step run: those that read only values outside W (and no leaf, timer or
// time: those change inside a chain); with bigStep false, every part
function partsAtEveryBoundary(M, parts, bigStep) {
  if (!bigStep) return parts || [];
  const W = bigW(M), plain = new Set(M.values.filter((v) => !W.has(v.name)).map((v) => v.name));
  return (parts || []).filter((p) => { if (typeof p !== 'string') return false; const syms = p.match(/\|[^|]*\|/g) || []; return syms.length > 0 && syms.every((y) => { const m = /^\|([^|#]+)#a\|$/.exec(y); return m && plain.has(m[1]); }); });
}

// the bounds a guard gives to names (a conjunction of comparisons with a constant integer; one side may be x + c, c + x or
// x - c), read with the constant integers constVals. Exported for the tests (r346k)
function guardBoundsOf(g, constVals) {
  const evalConstInt = (n) => {
    if (!n) return null;
    if (n.kind === 'Literal' && n.literalType === 'int') return BigInt(n.value);
    if (n.kind === 'NameExpression' && n.parts.length === 1 && constVals.has(n.parts[0])) return constVals.get(n.parts[0]);
    if (n.kind === 'UnaryExpression' && n.operator === '-') { const x = evalConstInt(n.operand); return x === null ? null : -x; }
    return null;
  };
  const bm = new Map();
  const addB = (name, lo, hi) => {
    const cur = bm.get(name) || [null, null];
    const nlo = lo === null ? cur[0] : (cur[0] === null || lo > cur[0] ? lo : cur[0]);
    const nhi = hi === null ? cur[1] : (cur[1] === null || hi < cur[1] ? hi : cur[1]);
    bm.set(name, [nlo, nhi]);
  };
  const walk = (e) => {
    if (!e) return;
    if (e.kind === 'BinaryExpression' && e.operator === 'AND') { walk(e.left); walk(e.right); return; }
    if (e.kind === 'BinaryExpression' && ['>=', '>', '<=', '<', '=='].includes(e.operator)) {
      // (the report §3, reviewed): one side may be x + c, c + x or x - c (c a constant integer): x + c < K is x < K - c.
      // A guard V53 evaluated to true had no overflow in x + c (V53 stops with EVAL_OVERFLOW), so the bound is the one of the
      // integers
      const lin = (ex) => {
        if (!ex) return null;
        const nm = (y) => (y && y.kind === 'NameExpression' && y.parts.length === 1 && !constVals.has(y.parts[0]) ? y.parts[0] : null);
        if (nm(ex)) return { name: nm(ex), off: 0n };
        if (ex.kind === 'BinaryExpression' && (ex.operator === '+' || ex.operator === '-')) {
          const rc0 = evalConstInt(ex.right), lc0 = evalConstInt(ex.left);
          if (nm(ex.left) && rc0 !== null) return { name: nm(ex.left), off: ex.operator === '+' ? rc0 : -rc0 };
          if (ex.operator === '+' && nm(ex.right) && lc0 !== null) return { name: nm(ex.right), off: lc0 };
        }
        return null;
      };
      const lv = lin(e.left), rv = lin(e.right);
      const rc = evalConstInt(e.right), lc = evalConstInt(e.left);
      if (lv && rc !== null) {
        const c = rc - lv.off, ln = lv.name;
        if (e.operator === '>=') addB(ln, c, null);
        else if (e.operator === '>') addB(ln, c + 1n, null);
        else if (e.operator === '<=') addB(ln, null, c);
        else if (e.operator === '<') addB(ln, null, c - 1n);
        else if (e.operator === '==') addB(ln, c, c);
      } else if (rv && lc !== null) {
        const c = lc - rv.off, rn = rv.name;
        if (e.operator === '<=') addB(rn, c, null);
        else if (e.operator === '<') addB(rn, c + 1n, null);
        else if (e.operator === '>=') addB(rn, null, c);
        else if (e.operator === '>') addB(rn, null, c - 1n);
        else if (e.operator === '==') addB(rn, c, c);
      }
    }
  };
  walk(g);
  return bm;
}

function staticExprsInSafe(M, invariantParts, safeStr) {
  const safeBig = BigInt(safeStr);

  const dur = (s) => { const m = /^(\d+)(us|µs|μs|ms|s|min)$/.exec(String(s)); if (!m) return null; return String(BigInt(m[1]) * { us: 1n, 'µs': 1n, 'μs': 1n, ms: 1000n, s: 1000000n, min: 60000000n }[m[2]]); };
  const types = new Map();
  const constVals = new Map();
  for (const v of M.values) {
    types.set(v.name, v.type);
    if (v.storage === 'const' && v.initial && v.initial.value != null) {
      if (v.type === 'int') constVals.set(v.name, BigInt(v.initial.value));
      else if (v.type === 'duration') {
        const dv = typeof v.initial.value === 'string' && !/^\d+$/.test(v.initial.value) ? dur(v.initial.value) : String(v.initial.value);
        if (dv !== null) constVals.set(v.name, BigInt(dv));
      }
    }
  }
  const evParams = new Map();
  for (const ev of M.events) {
    const pm = new Map();
    for (const p of ev.parameters || []) pm.set(p.name, p.type);
    evParams.set(ev.name, pm);
  }
  const baseVarB = new Map();
  for (const v of M.values) {
    if (v.storage === 'const') continue;
    if (v.type === 'int') baseVarB.set(v.name, [-safeBig, safeBig]);
    else if (v.type === 'duration') baseVarB.set(v.name, [-safeBig, safeBig]);
  }
  const tightB = (map, nm, lo, hi) => {
    const cur = map.get(nm) || [-safeBig, safeBig];
    const nlo = lo !== null && lo > cur[0] ? lo : cur[0];
    const nhi = hi !== null && hi < cur[1] ? hi : cur[1];
    map.set(nm, [nlo, nhi]);
  };
  for (const part of invariantParts || []) {
    const m = /^\((<=|>=|<|>|=)\s+\|?([A-Za-z_][A-Za-z0-9_]*)(?:#a\|)?\s+(-?\d+|\(-\s*\d+\))\)$/.exec(String(part).trim());
    if (!m) continue;
    const op = m[1], vn = m[2];
    if (!baseVarB.has(vn)) continue;
    const raw = m[3].startsWith('(-') ? '-' + m[3].replace(/[^0-9]/g, '') : m[3];
    const k = BigInt(raw);
    if (op === '>=') tightB(baseVarB, vn, k, null);
    else if (op === '>') tightB(baseVarB, vn, k + 1n, null);
    else if (op === '<=') tightB(baseVarB, vn, null, k);
    else if (op === '<') tightB(baseVarB, vn, null, k - 1n);
    else if (op === '=') tightB(baseVarB, vn, k, k);
  }
  const evalConst = (e) => {
    if (!e) return null;
    if (e.kind === 'Literal' && e.literalType === 'int') return BigInt(e.value);
    if (e.kind === 'Literal' && e.literalType === 'duration') {
      const dv = typeof e.value === 'string' && !/^\d+$/.test(e.value) ? dur(e.value) : String(e.value);
      return dv === null ? null : BigInt(dv);
    }
    if (e.kind === 'NameExpression' && e.parts.length === 1 && constVals.has(e.parts[0])) return constVals.get(e.parts[0]);
    if (e.kind === 'UnaryExpression' && e.operator === '-') { const x = evalConst(e.operand); return x === null ? null : -x; }
    return null;
  };
  const extractGB = (g) => {
    const bm = new Map();
    const addB = (nm, lo, hi) => {
      const cur = bm.get(nm) || [null, null];
      bm.set(nm, [lo !== null && (cur[0] === null || lo > cur[0]) ? lo : cur[0], hi !== null && (cur[1] === null || hi < cur[1]) ? hi : cur[1]]);
    };
    const walk = (e) => {
      if (!e) return;
      if (e.kind === 'BinaryExpression' && e.operator === 'AND') { walk(e.left); walk(e.right); return; }
      if (e.kind === 'BinaryExpression' && ['<=', '<', '>=', '>', '=='].includes(e.operator)) {
        const ln = e.left.kind === 'NameExpression' && e.left.parts.length === 1 ? e.left.parts[0] : null;
        const rn = e.right.kind === 'NameExpression' && e.right.parts.length === 1 ? e.right.parts[0] : null;
        const lc = evalConst(e.left), rc = evalConst(e.right);
        if (ln && rc !== null) {
          if (e.operator === '<=') addB(ln, null, rc);
          else if (e.operator === '<') addB(ln, null, rc - 1n);
          else if (e.operator === '>=') addB(ln, rc, null);
          else if (e.operator === '>') addB(ln, rc + 1n, null);
          else if (e.operator === '==') addB(ln, rc, rc);
        } else if (rn && lc !== null) {
          if (e.operator === '<=') addB(rn, lc, null);
          else if (e.operator === '<') addB(rn, lc + 1n, null);
          else if (e.operator === '>=') addB(rn, null, lc);
          else if (e.operator === '>') addB(rn, null, lc - 1n);
          else if (e.operator === '==') addB(rn, lc, lc);
        }
      }
    };
    walk(g);
    return bm;
  };
  const refineEnv = (envB, gb) => {
    if (!gb || !gb.size) return envB;
    const out = new Map(envB);
    for (const [k, b] of gb) {
      if (!out.has(k)) continue;
      tightB(out, k, b[0], b[1]);
    }
    return out;
  };
  const exprType = (e, pm) => {
    if (!e) return null;
    if (e.kind === 'Literal') return e.literalType;
    if (e.kind === 'NameExpression' && e.parts.length === 1) {
      const nm = e.parts[0];
      return (pm && pm.has(nm)) ? pm.get(nm) : types.get(nm) || null;
    }
    if (e.kind === 'UnaryExpression') return e.operator === 'NOT' ? 'bool' : exprType(e.operand, pm);
    if (e.kind === 'CallExpression') {
      if (['to_real', 'sqrt', 'sin', 'cos', 'tan', 'pow'].includes(e.callee)) return 'real';
      if (['floor', 'ceil', 'round'].includes(e.callee)) return 'int';
      return e.args && e.args.length ? exprType(e.args[0], pm) : null;
    }
    if (e.kind === 'BinaryExpression') {
      if (['AND', 'OR', 'XOR', '==', '!=', '<', '<=', '>', '>='].includes(e.operator)) return 'bool';
      return exprType(e.left, pm) || exprType(e.right, pm);
    }
    return null;
  };
  const inSafe = (iv) => iv !== null && iv[0] >= -safeBig && iv[1] <= safeBig;
  const mulIv = (a, b) => {
    const ps = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]];
    let lo = ps[0], hi = ps[0];
    for (const v of ps) { if (v < lo) lo = v; if (v > hi) hi = v; }
    return [lo, hi];
  };
  const checkExpr = (e, envB, pm) => {
    if (!e) return { ok: true, iv: null };
    if (e.kind === 'Literal') {
      if (e.literalType === 'int') { const k = BigInt(e.value); return { ok: true, iv: [k, k] }; }
      if (e.literalType === 'duration') {
        const dv = typeof e.value === 'string' && !/^\d+$/.test(e.value) ? dur(e.value) : String(e.value);
        if (dv === null) return { ok: false }; const k = BigInt(dv); return { ok: true, iv: [k, k] };
      }
      return { ok: true, iv: null };
    }
    if (e.kind === 'NameExpression' && e.parts.length === 1) {
      const nm = e.parts[0];
      if (constVals.has(nm)) { const k = constVals.get(nm); return { ok: true, iv: [k, k] }; }
      const b = envB.get(nm);
      return { ok: true, iv: b ? [b[0], b[1]] : null };
    }
    if (e.kind === 'QualifiedNameExpression') return { ok: true, iv: null };
    if (e.kind === 'UnaryExpression') {
      const r = checkExpr(e.operand, envB, pm);
      if (!r.ok) return { ok: false, iv: null };
      if (e.operator === '-' && r.iv) return { ok: true, iv: [-r.iv[1], -r.iv[0]] };
      return { ok: true, iv: null };
    }
    if (e.kind === 'CallExpression') {
      const rs = (e.args || []).map((a) => checkExpr(a, envB, pm));
      if (rs.some((r) => !r.ok)) return { ok: false, iv: null };
      if (['to_real', 'sqrt', 'sin', 'cos', 'tan'].includes(e.callee)) return { ok: true, iv: null };
      if (['floor', 'ceil', 'round'].includes(e.callee)) return { ok: false, iv: null };
      if (e.callee === 'abs' && rs.length === 1) {
        if (exprType(e.args[0], pm) === 'real') return { ok: true, iv: null };
        const x = rs[0].iv;
        if (!x || !inSafe([-x[1], -x[0]])) return { ok: false, iv: null };
        const lo = x[0] <= 0n && x[1] >= 0n ? 0n : (x[0] > 0n ? x[0] : -x[1]);
        const hi = -x[0] > x[1] ? -x[0] : x[1];
        return { ok: true, iv: [lo < 0n ? 0n : lo, hi] };
      }
      if ((e.callee === 'min' || e.callee === 'max') && rs.length >= 2) {
        if (exprType(e.args[0], pm) === 'real') return { ok: true, iv: null };
        if (rs.some((r) => !r.iv)) return { ok: true, iv: null };
        let lo = rs[0].iv[0], hi = rs[0].iv[1];
        for (let i = 1; i < rs.length; i += 1) {
          if (e.callee === 'min') { if (rs[i].iv[0] < lo) lo = rs[i].iv[0]; if (rs[i].iv[1] < hi) hi = rs[i].iv[1]; }
          else { if (rs[i].iv[0] > lo) lo = rs[i].iv[0]; if (rs[i].iv[1] > hi) hi = rs[i].iv[1]; }
        }
        return { ok: true, iv: [lo, hi] };
      }
      if (e.callee === 'pow' && rs.length === 2) {
        return { ok: true, iv: null };
        const pk = evalConst(e.args[1]);
        if (pk === null || pk < 0n || pk > 4n || !rs[0].iv) return { ok: false, iv: null };
        if (pk === 0n) return { ok: true, iv: [1n, 1n] };
        if (pk === 1n) return { ok: true, iv: rs[0].iv };
        let acc = rs[0].iv;
        for (let i = 1n; i < pk; i += 1n) { acc = mulIv(acc, rs[0].iv); if (!inSafe(acc)) return { ok: false, iv: null }; }
        return { ok: true, iv: acc };
      }
      return { ok: false, iv: null };
    }
    if (e.kind === 'BinaryExpression') {
      if (e.operator === 'AND') {
        const l = checkExpr(e.left, envB, pm);
        if (!l.ok) return { ok: false, iv: null };
        const r = checkExpr(e.right, refineEnv(envB, extractGB(e.left)), pm);
        return { ok: r.ok, iv: null };
      }
      const l = checkExpr(e.left, envB, pm), r = checkExpr(e.right, envB, pm);
      if (!l.ok || !r.ok) return { ok: false, iv: null };
      if (['OR', 'XOR', '==', '!=', '<', '<=', '>', '>=', '/'].includes(e.operator)) return { ok: true, iv: null };
      if (e.operator === '%') return { ok: true, iv: null };
      if (['+', '-', '*'].includes(e.operator)) {
        if (exprType(e, pm) === 'real') return { ok: true, iv: null };
        if (!l.iv || !r.iv) return { ok: false, iv: null };
        const iv = e.operator === '+' ? [l.iv[0] + r.iv[0], l.iv[1] + r.iv[1]]
          : e.operator === '-' ? [l.iv[0] - r.iv[1], l.iv[1] - r.iv[0]]
          : mulIv(l.iv, r.iv);
        if (!inSafe(iv)) return { ok: false, iv: null };
        return { ok: true, iv };
      }
      return { ok: false, iv: null };
    }
    return { ok: false, iv: null };
  };
  const checkBlock = (blk, envB, pm) => {
    if (!blk) return true;
    const cur = new Map(envB);
    for (const st of blk.kind === 'Block' ? blk.statements : [blk]) {
      if (st.kind === 'AssignmentStatement') {
        const r = checkExpr(st.expression, cur, pm);
        if (!r.ok) return false;
        if (cur.has(st.target)) cur.set(st.target, r.iv || [-safeBig, safeBig]);
      } else if (st.kind === 'TimerStartStatement') {
        if (!checkExpr(st.duration, cur, pm).ok) return false;
      }
    }
    return true;
  };

  const wr = (blk) => (blk ? (blk.kind === 'Block' ? blk.statements : [blk]).filter((q) => q.kind === 'AssignmentStatement').map((q) => q.target) : []);
  const wExit = new Set(M.states.flatMap((q) => wr(q.exit))), wLate = new Set([...wExit, ...M.transitions.flatMap((q) => wr(q.action)), ...M.states.flatMap((q) => wr(q.entry))]);
  const loosen = (env, written) => { const o = new Map(env); for (const k of written) if (o.has(k)) o.set(k, [-safeBig, safeBig]); return o; };
  const extractGBw = (g, written) => { const gb = extractGB(g); for (const k of written) gb.delete(k); return gb; };
  for (const st of M.states) {
    if (st.invariant && !checkExpr(st.invariant, baseVarB, null).ok) return false;
    if (!checkBlock(st.entry, loosen(baseVarB, wLate), null)) return false;
    if (!checkBlock(st.exit, loosen(baseVarB, wExit), null)) return false;
  }
  for (const tr of M.transitions) {
    const pm = tr.triggerKind === 'event' ? (evParams.get(tr.trigger) || null) : null;
    const trEnv = new Map(baseVarB);
    if (pm) {
      for (const [pn, pt] of pm) {
        if (pt === 'int' || pt === 'duration') trEnv.set(pn, [-safeBig, safeBig]);
      }
    }
    if (tr.guard && !checkExpr(tr.guard, trEnv, pm).ok) return false;
    const actEnv = refineEnv(loosen(trEnv, wExit), extractGBw(tr.guard, wExit));
    if (!checkBlock(tr.action, actEnv, pm)) return false;
  }
  return true;
}

module.exports = { evaluationBound, bigW, partsAtEveryBoundary, guardBoundsOf, staticExprsInSafe };

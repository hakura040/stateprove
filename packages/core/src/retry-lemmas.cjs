'use strict';


const name1 = (e) => (e && e.kind === 'NameExpression' && e.parts.length === 1 ? e.parts[0] : null);
// the integer value of a literal or of a const of the model (null otherwise)
function intOf(M, e) {
  if (!e) return null;
  if (e.kind === 'Literal' && e.literalType === 'int' && /^-?\d+$/.test(String(e.value))) return BigInt(e.value);
  if (e.kind === 'UnaryExpression' && e.operator === '-') { const v = intOf(M, e.operand || e.argument || e.expression); return v == null ? null : -v; }
  const n = name1(e), c = n && M.values.find((v) => v.storage === 'const' && v.name === n && v.type === 'int');
  return c && /^-?\d+$/.test(String(c.initial && c.initial.value)) ? BigInt(c.initial.value) : null;
}
// the parts of a guard joined by AND
function conjuncts(g) { if (!g) return []; if (g.kind === 'BinaryExpression' && /^(AND|and|&&)$/.test(g.operator)) return [...conjuncts(g.left), ...conjuncts(g.right)]; if (g.kind === 'ParenthesizedExpression' || g.kind === 'Group') return conjuncts(g.expression); return [g]; }
// a comparison of the counter c with a number: { c, up: true, K } (the guard is false from K on) or { c, up: false, B } (false from B down)
function bounds(M, part, ints) {
  if (!part || part.kind !== 'BinaryExpression') return [];
  const op = part.operator, l = name1(part.left), r = name1(part.right), out = [];
  const flip = { '<': '>', '<=': '>=', '>': '<', '>=': '<=' };
  const one = (c, o, k) => { if (!c || !ints.has(c) || k == null) return;
    if (o === '<') out.push({ c, up: true, K: k }); else if (o === '<=') out.push({ c, up: true, K: k + 1n });
    else if (o === '>') out.push({ c, up: false, B: k }); else if (o === '>=') out.push({ c, up: false, B: k - 1n }); };
  if (!flip[op]) return out;
  one(l, op, intOf(M, part.right)); one(r, flip[op], intOf(M, part.left));
  // (proto45h/secure_sliding_window_protocol, PongRetry: missedHeartbeats + 1 < MaxMissedHeartbeats): c + a or c - a (a a number)
  // against a number: c against the number less a (or plus a)
  const shifted = (e) => { if (!e || e.kind !== 'BinaryExpression' || (e.operator !== '+' && e.operator !== '-')) return null;
    const n = name1(e.left), a = intOf(M, e.right); if (n && a != null) return { c: n, a: e.operator === '+' ? a : -a };
    if (e.operator === '+') { const n2 = name1(e.right), a2 = intOf(M, e.left); if (n2 && a2 != null) return { c: n2, a: a2 }; } return null; };
  const sl = shifted(part.left), sr = shifted(part.right), kr = intOf(M, part.right), kl = intOf(M, part.left);
  if (sl && kr != null) one(sl.c, op, kr - sl.a); if (sr && kl != null) one(sr.c, flip[op], kl - sr.a);
  return out;
}
// the statements at the top of a block (an if is not followed: the step there may not happen)
const top = (b) => (!b ? [] : b.kind === 'Block' ? b.statements || [] : [b]);
// c = c + d, c = d + c (d > 0): +d; c = c - d: -d; null otherwise
function stepOf(M, st, c) {
  if (!st || st.kind !== 'AssignmentStatement' || st.target !== c) return null;
  const e = st.expression; if (!e || e.kind !== 'BinaryExpression') return null;
  if (e.operator === '+') { const d = name1(e.left) === c ? intOf(M, e.right) : name1(e.right) === c ? intOf(M, e.left) : null; return d != null && d > 0n ? d : null; }
  if (e.operator === '-' && name1(e.left) === c) { const d = intOf(M, e.right); return d != null && d > 0n ? -d : null; }
  return null;
}
function startsTimer(b, timer) { let found = false; const walk = (n) => { if (!n || typeof n !== 'object' || found) return; if (Array.isArray(n)) return n.forEach(walk); if (n.kind === 'TimerStartStatement' && (n.timer || []).join('.') === timer) { found = true; return; } for (const v of Object.values(n)) walk(v); }; walk(b); return found; }
const within = (src, tgt) => src === tgt || String(src).startsWith(tgt + '.');

// the transitions of the shapes above: [{ transition, timer, c, d, up, K | B, state }]
function retryLoops(M) {
  const ints = new Set(M.values.filter((v) => v.storage === 'var' && v.type === 'int').map((v) => v.name)), out = [];
  for (const t of M.transitions || []) {
    if (t.triggerKind !== 'timeout') continue;
    const timer = String(t.trigger).replace(/^timeout\((.*)\)$/, '$1');
    const again = (t.kind === 'external' && within(t.source, t.target)) || startsTimer(t.action, timer);
    if (!again) continue;
    for (const part of conjuncts(t.guard)) for (const b of bounds(M, part, ints)) {
      for (const st of top(t.action)) { const d = stepOf(M, st, b.c); if (d == null || (d > 0n) !== b.up) continue;
        out.push({ transition: t.id, timer, state: t.source, c: b.c, d: d > 0n ? d : -d, up: b.up, ...(b.up ? { K: b.K } : { B: b.B }) }); }
    }
  }
  return out;
}
// the values given to c at the start and by an assignment of a constant (for the other side of the range); null when another assignment
// that is not a step of a loop found sets it
function constantsOf(M, c) {
  const v = M.values.find((x) => x.name === c), vals = []; if (v && v.initial && /^-?\d+$/.test(String(v.initial.value))) vals.push(BigInt(v.initial.value));
  let other = false;
  const walk = (n) => { if (!n || typeof n !== 'object') return; if (Array.isArray(n)) return n.forEach(walk);
    if (n.kind === 'AssignmentStatement' && n.target === c) { const k = intOf(M, n.expression); if (k != null) vals.push(k); else if (stepOf(M, n, c) == null) other = true; }
    for (const x of Object.values(n)) walk(x); };
  walk(M.transitions); walk(M.states);
  return { vals, other };
}

function downs(M, leaves, loops, per, spanOf) {
  const loopIds = new Set(loops.map((l) => l.transition)), memo = new Map(), busy = new Set();
  const chain = (M.transitions || []).filter((t) => (t.triggerKind === 'timeout' || t.triggerKind === 'auto' || t.trigger === 'auto') && !loopIds.has(t.id));
  const span = (leaf) => loops.filter((l) => within(leaf, l.state)).reduce((a, l) => a + spanOf(l), 0n);
  const down = (leaf) => {
    if (memo.has(leaf)) return memo.get(leaf); if (busy.has(leaf)) return Infinity; busy.add(leaf);
    let best = 0n;
    for (const t of chain.filter((x) => within(leaf, x.source))) {
      const to = t.kind === 'internal' || t.target == null ? [leaf] : leaves.filter((n) => within(n, t.target));
      for (const n of to) { const sp = span(n), d = sp === Infinity ? Infinity : down(n); if (d === Infinity || sp === Infinity) { best = Infinity; break; } const v = BigInt(per) + sp + d; if (v > best) best = v; }
      if (best === Infinity) break;
    }
    busy.delete(leaf); memo.set(leaf, best); return best;
  };
  return { down, span };
}

function ups(M, leaves, loops, per, spanOf) {
  const loopIds = new Set(loops.map((l) => l.transition)), memo = new Map(), busy = new Set();
  const chain = (M.transitions || []).filter((t) => (t.triggerKind === 'timeout' || t.triggerKind === 'auto' || t.trigger === 'auto') && !loopIds.has(t.id));
  const span = (leaf) => loops.filter((l) => within(leaf, l.state)).reduce((a, l) => (a === Infinity || spanOf(l) === Infinity ? Infinity : a + spanOf(l)), 0n);
  const into = (leaf) => chain.filter((t) => (t.kind === 'internal' || t.target == null ? within(leaf, t.source) : within(leaf, t.target)));
  const up = (leaf) => {
    if (memo.has(leaf)) return memo.get(leaf); if (busy.has(leaf)) return Infinity; busy.add(leaf);
    let best = BigInt(per);
    for (const t of into(leaf)) {
      for (const m of leaves.filter((n) => within(n, t.source))) { const u = up(m), sp = span(m); if (u === Infinity || sp === Infinity) { best = Infinity; break; } const v = u + sp + BigInt(per); if (v > best) best = v; }
      if (best === Infinity) break;
    }
    busy.delete(leaf); memo.set(leaf, best); return best;
  };
  return { up, span };
}
// the candidates as SMT text over the configuration s (s.micro, s.leaf, s[c]); leaves: the names of the leaf states in the order of leaf
function candidates(M, s, leaves) {
  const loops = retryLoops(M); if (!loops.length || !s.micro) return [];
  const L = BigInt(M.limits && M.limits.microsteps != null ? M.limits.microsteps : 1000), num = (n) => (n < 0n ? '(- ' + (-n) + ')' : String(n));
  const leafOf = (n) => '(= ' + s.leaf + ' ' + leaves.indexOf(n) + ')';
  const inLeaves = (state) => { const ix = leaves.filter((n) => within(n, state)).map(leafOf); return ix.length === 1 ? ix[0] : ix.length ? '(or ' + ix.join(' ') + ')' : null; };
  const out = new Map(), base = new Map(), add = (text, from, b = null) => { if (!out.has(text)) out.set(text, new Set()); out.get(text).add(from); if (b) base.set(text, b); };
  // the range of each counter: the side the guard bounds, and the other side from the constants given to it
  const range = new Map();
  for (const l of loops) {
    const c = s[l.c]; if (!c) continue;
    const k = constantsOf(M, l.c), leafIn = inLeaves(l.state);
    const near = l.up ? l.K - 1n + l.d : l.B + 1n - l.d, far = !k.other && k.vals.length ? (l.up ? k.vals.reduce((a, b) => (a < b ? a : b)) : k.vals.reduce((a, b) => (a > b ? a : b))) : null;
    range.set(l, far);
    const nearT = l.up ? '(<= ' + c + ' ' + num(near) + ')' : '(>= ' + c + ' ' + num(near) + ')', farT = far == null ? null : l.up ? '(>= ' + c + ' ' + num(far) + ')' : '(<= ' + c + ' ' + num(far) + ')';
    for (const f of [nearT, farT]) { if (!f) continue; add(f, l.transition); if (leafIn) add('(or (not ' + leafIn + ') ' + f + ')', l.transition, f); }
  }
  // the most retries of a loop from its counter's first value (Infinity when that value is not known)
  const spanOf = (l) => { const far = range.get(l); if (far == null) return Infinity; const n = l.up ? l.K - far : far - l.B; return n <= 0n ? 0n : (n + l.d - 1n) / l.d; };
  // micro and the retries left, within each leaf of a loop; and micro alone in every leaf the timeouts go on to. One micro-step per
  // transition, and two (the bound is then smaller: it holds only if the other does not) for an encoding that takes more
  for (const per of [1, 2]) {
    const { down } = downs(M, leaves, loops, per, spanOf);
    for (const leaf of leaves) {
      const dn = down(leaf); if (dn === Infinity) continue;
      const mine = loops.filter((l) => within(leaf, l.state) && s[l.c]);
      for (const l of mine) {
        const others = mine.filter((x) => x !== l).reduce((a, x) => (a === Infinity || spanOf(x) === Infinity ? Infinity : a + spanOf(x)), 0n); if (others === Infinity) continue;
        const room = L - dn - others; if (room <= 0n) continue; const c = s[l.c];
        const f = l.up ? '(or (>= ' + c + ' ' + num(l.K) + ') (<= (+ (* ' + l.d + ' ' + s.micro + ') (- ' + num(l.K) + ' ' + c + ')) ' + num(l.d * room) + '))'
          : '(or (<= ' + c + ' ' + num(l.B) + ') (<= (+ (* ' + l.d + ' ' + s.micro + ') (- ' + c + ' ' + num(l.B) + ')) ' + num(l.d * room) + '))';
        add('(or (not ' + leafOf(leaf) + ') ' + f + ')', l.transition);
      }
      // micro alone (in a leaf of a loop micro grows with the retries, so only what follows them is taken off): it also bounds micro once
      // the counter is past its guard, where the candidate above says nothing
      if (dn > 0n && L - dn > 0n) add('(or (not ' + leafOf(leaf) + ') (<= ' + s.micro + ' ' + num(L - dn) + '))', mine.length ? mine.map((l) => l.transition).join(',') : 'after ' + loops.map((l) => l.transition).join(','));
    }
  }
  // micro from above: within a leaf, at most what may come before it and its retries so far (a counter c from its first value far
  // by d: d*micro - c <= d*(up + the others' retries) - far); micro alone at most up and all its retries
  for (const per of [1, 2]) {
    const { up, span } = ups(M, leaves, loops, per, spanOf);
    for (const leaf of leaves) {
      const u = up(leaf), sp = span(leaf); if (u === Infinity || sp === Infinity || u + sp >= L) continue;
      const mine = loops.filter((l) => within(leaf, l.state) && s[l.c] && range.get(l) != null);
      for (const l of mine) {
        const others = sp - spanOf(l), far = range.get(l), c = s[l.c];
        const f = l.up ? '(<= (- (* ' + l.d + ' ' + s.micro + ') ' + c + ') ' + num(l.d * (u + others) - far) + ')' : '(<= (+ (* ' + l.d + ' ' + s.micro + ') ' + c + ') ' + num(l.d * (u + others) + far) + ')';
        add('(or (not ' + leafOf(leaf) + ') ' + f + ')', 'up ' + l.transition);
      }
      add('(or (not ' + leafOf(leaf) + ') (<= ' + s.micro + ' ' + num(u + sp) + '))', 'up ' + (mine.length ? mine.map((l) => l.transition).join(',') : leaf));
    }
  }
  return [...out].map(([text, from]) => ({ text, from: [...from].flatMap((x) => x.split(',')).filter((x, i, a) => a.indexOf(x) === i).sort(), ...(base.has(text) ? { base: base.get(text) } : {}) }));
}
module.exports = { retryLoops, candidates, intOf, ups };

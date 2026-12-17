'use strict';


// ---- fractions (BigInt), its own
const gcd = (a, b) => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while (b) [a, b] = [b, a % b]; return a; };
const F = (n, d = 1n) => { if (d === 0n) throw new Error('check-unsat: division by zero'); if (d < 0n) { n = -n; d = -d; } const g = gcd(n, d) || 1n; return { n: n / g, d: d / g }; };
const parseF = (s) => { const m = /^(-?\d+)(?:\/(\d+))?$/.exec(String(s)); if (!m) throw new Error('check-unsat: not a rational ' + s); return F(BigInt(m[1]), m[2] ? BigInt(m[2]) : 1n); };
const add = (a, b) => F(a.n * b.d + b.n * a.d, a.d * b.d), mul = (a, b) => F(a.n * b.n, a.d * b.d), neg = (a) => ({ n: -a.n, d: a.d });
const sign = (a) => (a.n > 0n ? 1 : a.n < 0n ? -1 : 0), isZero = (a) => a.n === 0n;
const floor = (a) => { const q = a.n / a.d; return a.n < 0n && q * a.d !== a.n ? q - 1n : q; };

// ---- (C-161, math/SML_C_Check_Unsat_All.lean acceptEnc_sound; C-155 SML_C_Enclose_Trig_Pow): the enclosures of sin, cos, tan and
// pow at a rational point, computed again here with the checker's own fractions (the same steps as smt.cjs's enclose, not its code): an
// enclosure lemma of the record (enc) is accepted only when the bound it states contains the one computed here
const sub = (a, b) => add(a, neg(b)), div = (a, b) => { if (b.n === 0n) throw new Error('check-unsat: division by zero'); return F(a.n * b.d, a.d * b.n); }, cmp = (a, b) => sign(sub(a, b));
const ONE = F(1n), ZERO = F(0n), MONE = F(-1n), ESC = 1n << 64n;
const PILO = F(3141592653589793238462643383279502884197n, 10n ** 39n), PIHI = add(PILO, F(1n, 10n ** 39n));
const nbits = (x) => (x < 0n ? -x : x).toString(2).length;
const encOut = (lo, hi) => { const f = (x, up) => { const n = x.n * ESC, t = n / x.d; return F(up ? (n > t * x.d ? t + 1n : t) : (n < t * x.d ? t - 1n : t), ESC); }; return [f(lo, false), f(hi, true)]; };
function encTaylor(op, r) {
  let term = op === 'sin' ? r : ONE, sum = ZERO, n = op === 'sin' ? 1 : 0;
  for (let i = 0; i < 80; i += 1) { sum = add(sum, term); const next = div(mul(mul(term, r), r), F(BigInt((n + 1) * (n + 2)))); n += 2; term = neg(next);
    const rem = sign(next) < 0 ? neg(next) : next; if (n > 6 && cmp(rem, F(1n, 1n << 70n)) < 0) return [sub(sum, rem), add(sum, rem)]; }
  return null;
}
function encSinCos(op, a) {
  if (nbits(a.n) > 4096 || nbits(a.d) > 4096) return null;
  if (cmp(sign(a) < 0 ? neg(a) : a, F(1n << 40n)) > 0) return null;
  const k = floor(add(div(a, mul(F(2n), PILO)), F(1n, 2n))), r1 = sub(a, mul(F(2n * k), PILO)), r2 = sub(a, mul(F(2n * k), PIHI));
  const [rl, rh] = cmp(r1, r2) <= 0 ? [r1, r2] : [r2, r1], rp = encOut(rl, rl)[0], w = add(sub(rh, rp), F(1n, ESC));
  if (cmp(sign(rp) < 0 ? neg(rp) : rp, F(4n)) > 0) return null;
  const t = encTaylor(op, rp); if (!t) return null;
  let lo = sub(t[0], w), hi = add(t[1], w); if (cmp(lo, MONE) < 0) lo = MONE; if (cmp(hi, ONE) > 0) hi = ONE;
  return encOut(lo, hi);
}
function encRoot(t, qd) {
  let lo = ZERO, hi = cmp(t, ONE) > 0 ? t : ONE; const pw = (y) => { let x = ONE; for (let i = 0; i < qd; i += 1) x = mul(x, y); return x; };
  for (let i = 0; i < 140; i += 1) { const mid = encOut(div(add(lo, hi), F(2n)), ZERO)[0]; if (cmp(pw(mid), t) <= 0) lo = mid; else hi = mid; if (cmp(sub(hi, lo), F(1n, ESC)) <= 0) break; }
  return [lo, hi];
}
function encPow(a, b) {
  if (nbits(a.n) > 512 || nbits(a.d) > 512 || b.d > 16n || (b.n < 0n ? -b.n : b.n) > 64n) return null;
  if (isZero(a)) return sign(b) > 0 ? [ZERO, ZERO] : null;
  if (sign(a) < 0 && b.d !== 1n) return null;
  let t = ONE; const p = b.n < 0n ? -b.n : b.n, ab = sign(a) < 0 ? neg(a) : a; for (let i = 0n; i < p; i += 1n) t = mul(t, ab);
  if (b.n < 0n) t = div(ONE, t);
  let lo, hi; if (b.d === 1n) { lo = t; hi = t; } else [lo, hi] = encRoot(t, Number(b.d));
  if (sign(a) < 0 && p % 2n === 1n) [lo, hi] = [neg(hi), neg(lo)];
  return encOut(lo, hi);
}
function encloseAgain(op, a, b) {
  try {
    if (op === 'sin' || op === 'cos') return encSinCos(op, a);
    if (op === 'tan') { const s = encSinCos('sin', a), c = encSinCos('cos', a); if (!s || !c || (sign(c[0]) <= 0 && sign(c[1]) >= 0)) return null;
      const qs = [div(s[0], c[0]), div(s[0], c[1]), div(s[1], c[0]), div(s[1], c[1])].sort(cmp); return encOut(qs[0], qs[3]); }
    if (op === 'pow') return encPow(a, b);
  } catch (e) { return null; }
  return null;
}

// ---- linear constraints: { a: Map(var -> F), strict: bool, c: F } meaning sum a x <= c (or < c)
function literalConstraint(atom, positive) {
  const a = new Map(atom.lin.map(([x, k]) => [String(x), parseF(k)])), c = parseF(atom.c);
  const le = (m, cc, strict) => ({ a: m, strict, c: cc }), flip = (m) => new Map([...m].map(([x, k]) => [x, neg(k)]));
  let op = atom.op;
  if (!positive) {
    if (atom.allInt) { // integer atoms are <= or >= after rounding: not (s <= c) is s >= c + 1, not (s >= c) is s <= c - 1
      if (op === '<=') return le(flip(a), neg(add(c, F(1n))), false);
      if (op === '>=') return le(a, add(c, F(-1n)), false);
      throw new Error('check-unsat: an integer atom ' + op);
    }
    op = { '<=': '>', '<': '>=', '>=': '<', '>': '<=' }[op];
  }
  if (op === '<=') return le(a, c, false); if (op === '<') return le(a, c, true);
  if (op === '>=') return le(flip(a), neg(c), false); if (op === '>') return le(flip(a), neg(c), true);
  throw new Error('check-unsat: an atom ' + op);
}
// the rounding of a constraint whose variables are all integers: integer coefficients of gcd g, the bound floor(c / g) (strict: one less)
function round(k, isInt, audit) {
  if (![...k.a.keys()].every((x) => isInt(x)) || k.a.size === 0) return k;
  let l = 1n; for (const v of k.a.values()) l = l / gcd(l, v.d) * v.d;
  const a = new Map([...k.a].map(([x, v]) => [x, v.n * (l / v.d)])); let g = 0n; for (const v of a.values()) g = gcd(g, v);
  if (g === 0n) return k; // every coefficient 0 (a constant constraint, never an atom of the SMT; a forged record): as it is, not a division by 0
  let c = mul(k.c, F(l)); // sum a x <= c (or < c), integers on the left
  let cc = floor(c); if (k.strict && F(cc).n * c.d === c.n * F(cc).d) cc -= 1n; // < c with c an integer: <= c - 1
  const ge = cc >= 0n ? cc / g : -((-cc + g - 1n) / g); // floor(cc / g)
  const result = { a: new Map([...a].map(([x, v]) => [x, F(v / g)])), strict: false, c: F(ge) };
  if (audit) audit.add(result, { kind: 'round', multiplier: l.toString(), divisor: g.toString(), parent: audit.ids.get(k) });
  return result;
}
// Fourier-Motzkin: true when the constraints have no solution (over the integers when ints, with the rounding), null when too large
function infeasible(ks, ints, isInt, limit = 4000, certificate) {
  let audit;
  if (certificate) {
    const ids = new Map();
    audit = {
      ids,
      add(row, step) {
        ids.set(row, ks.length + certificate.steps.length);
        certificate.steps.push(step);
      }
    };
    for (const [i, row] of ks.entries()) {
      ids.set(row, i);
      // literalConstraint replaces the complement of an integer atom by
      // an already-rounded closed row. Reproduce that from its strict row.
      if (certificate.integerNegations[i]) {
        audit.add(row, { kind: 'round', multiplier: '1', divisor: '1', parent: i });
      }
    }
  }
  let cur = ks.map((k) => (ints ? round(k, isInt, audit) : k));
  for (;;) {
    for (const k of cur) if (k.a.size === 0) {
      const s = sign(k.c);
      if (s < 0 || (k.strict && s === 0)) {
        if (audit) certificate.conclusion = audit.ids.get(k);
        return true;
      }
    }
    cur = cur.filter((k) => k.a.size > 0);
    if (!cur.length) return false;
    const vars = new Map(); for (const k of cur) for (const [x, v] of k.a) { const e = vars.get(x) || [0, 0]; e[sign(v) > 0 ? 0 : 1]++; vars.set(x, e); }
    let best = null; for (const [x, [p, q]] of vars) if (best === null || p * q < best[1]) best = [x, p * q];
    const x = best[0], pos = [], negs = [], rest = [];
    for (const k of cur) { const v = k.a.get(x); if (!v) rest.push(k); else (sign(v) > 0 ? pos : negs).push(k); }
    const next = rest.slice();
    for (const p of pos) for (const q of negs) {
      const ap = p.a.get(x), aq = neg(q.a.get(x)); // p: ap x + ... <= cp, q: -aq x + ... <= cq; aq * p + ap * q
      const a = new Map(); for (const [y, v] of p.a) if (y !== x) a.set(y, mul(v, aq)); for (const [y, v] of q.a) if (y !== x) { const w = add(a.get(y) || F(0n), mul(v, ap)); if (isZero(w)) a.delete(y); else a.set(y, w); }
      let k = { a, strict: p.strict || q.strict, c: add(mul(p.c, aq), mul(q.c, ap)) };
      if (audit) audit.add(k, { kind: 'pair', column: x, positive: audit.ids.get(p), negative: audit.ids.get(q) });
      if (ints) k = round(k, isInt, audit);
      next.push(k); if (next.length > limit) return null;
    }
    cur = next;
  }
}


function equalitySolve(ks, isInt, limit) {
  const rows = ks.map((k) => round(k, isInt)).map((k) => ({ a: new Map([...k.a].map(([x, v]) => [x, v])), strict: k.strict, c: k.c }));
  if (!rows.every((k) => !k.strict && [...k.a].every(([x, v]) => isInt(x) && v.d === 1n) && k.c.d === 1n)) return false;
  const big = rows.map((k) => ({ a: new Map([...k.a].map(([x, v]) => [x, v.n])), c: k.c.n }));
  const key = (a) => [...a].sort((p, q) => (p[0] < q[0] ? -1 : 1)).map(([x, v]) => x + ':' + v).join(','), negA = (a) => new Map([...a].map(([x, v]) => [x, -v]));
  const eqs = [], le = [], used = new Set(), byKey = new Map();
  big.forEach((k, i) => { const kk = key(k.a); (byKey.get(kk) || byKey.set(kk, []).get(kk)).push(i); });
  big.forEach((k, i) => { if (used.has(i) || !k.a.size) return; const o = (byKey.get(key(negA(k.a))) || []).find((j) => !used.has(j) && j !== i && big[j].c === -k.c);
    if (o !== undefined) { used.add(i); used.add(o); eqs.push({ a: new Map(k.a), c: k.c }); } });
  big.forEach((k, i) => { if (!used.has(i)) le.push(k); });
  if (!eqs.length) return false;
  let fresh = 0; const ints = new Set(); const isI = (x) => ints.has(x) || isInt(x);
  const fdiv = (a, b) => { const q = a / b; return (a % b !== 0n && (a < 0n) !== (b < 0n)) ? q - 1n : q; };
  const subst = (k, x, e) => { const v = k.a.get(x); if (!v) return; k.a.delete(x); for (const [y, w] of e.a) { const t = (k.a.get(y) || 0n) + v * w; if (t === 0n) k.a.delete(y); else k.a.set(y, t); } k.c += v * e.c; };
  // e: x_k = sum e.a y - e.c, so that a row v x_k + rest <= c (or = c) becomes v sum e.a y + rest <= c + v e.c
  for (let steps = 0; eqs.length; steps++) {
    if (steps > 10000) return null;
    const q = eqs[eqs.length - 1];
    let g = 0n; for (const v of q.a.values()) g = gcd(g, v);
    if (g === 0n) { if (q.c !== 0n) return true; eqs.pop(); continue; }
    if (q.c % g !== 0n) return true;
    if (g !== 1n) { for (const [x, v] of q.a) q.a.set(x, v / g); q.c /= g; }
    let k = null; for (const [x, v] of q.a) if (k === null || (v < 0n ? -v : v) < (q.a.get(k) < 0n ? -q.a.get(k) : q.a.get(k))) k = x;
    const ak = q.a.get(k), s = ak > 0n ? 1n : -1n, abs = ak * s;
    let e;
    if (abs === 1n) {
      // x_k = s c - s sum_{i != k} a_i x_i
      e = { a: new Map([...q.a].filter(([x]) => x !== k).map(([x, v]) => [x, -s * v])), c: -s * q.c };
      eqs.pop();
    } else {
      const m = abs + 1n, mh = (v) => v - m * fdiv(2n * v + m, 2n * m), sigma = '#sigma' + fresh++; ints.add(sigma);
      e = { a: new Map([...q.a].filter(([x]) => x !== k).map(([x, v]) => [x, s * mh(v)]).filter(([, v]) => v !== 0n)), c: s * mh(q.c) };
      e.a.set(sigma, -s * m);
    }
    const sub = (r) => subst(r, k, { a: e.a, c: e.c });
    for (const r of eqs) sub(r); for (const r of le) sub(r);
  }
  const back = le.map((k) => ({ a: new Map([...k.a].map(([x, v]) => [x, F(v)])), strict: false, c: F(k.c) }));
  return infeasible(back, true, isI, limit);
}

// ---- clauses and reverse unit propagation (two watched literals)
class Clauses {
  constructor(recordRup, entries) {
    // Never allocate by a literal ID from an external proof. Ordinary IDs
    // are dense; sparse IDs retain their exact numeric keys in the map.
    this.values = new Int8Array(Math.min(262144, 64 + entries * 2));
    this.sparse = new Map();
    this.trail = [];
    this.watch = new Map();
    this.qhead = 0;
    this.dead = false;
    this.audit = recordRup ? { indices: new WeakMap(), next: 0, roots: [], units: null, closing: null } : null;
  }
  value(l) {
    const id = Math.abs(l);
    const v = Number.isInteger(id) && id < this.values.length ? this.values[id] : this.sparse.get(id);
    return !v ? 0 : (l > 0 ? v : -v);
  }
  set(l) {
    const id = Math.abs(l), v = l > 0 ? 1 : -1;
    if (Number.isInteger(id) && id < this.values.length) this.values[id] = v;
    else this.sparse.set(id, v);
    this.trail.push(l);
  }
  unset(l) {
    const id = Math.abs(l);
    if (Number.isInteger(id) && id < this.values.length) this.values[id] = 0;
    else this.sparse.delete(id);
  }
  w(l) { let a = this.watch.get(l); if (!a) { a = []; this.watch.set(l, a); } return a; }
  watchReason(c) {
    return { index: this.audit.indices.get(c), other: c[0], failed: c[1], tail: c.slice(2) };
  }
  propagate() {
    while (this.qhead < this.trail.length) {
      const p = this.trail[this.qhead++], ws = this.watch.get(p); // the clauses watching -p (now false)
      if (!ws) continue;
      // Compact in watch order. A replacement cannot watch -p: it must
      // be non-false, and -p is false under this assignment.
      let kept = 0;
      for (let i = 0; i < ws.length; i++) {
        const c = ws[i];
        if (c[0] === -p) { c[0] = c[1]; c[1] = -p; }
        if (this.value(c[0]) > 0) { ws[kept++] = c; continue; }
        let moved = false;
        for (let k = 2; k < c.length; k++) if (this.value(c[k]) >= 0) { c[1] = c[k]; c[k] = -p; this.w(-c[1]).push(c); moved = true; break; }
        if (moved) continue;
        ws[kept++] = c;
        if (this.value(c[0]) < 0) {
          if (this.audit) this.audit.closing = { kind: 'watchedConflict', reason: this.watchReason(c) };
          // A temporary conflict must not discard unvisited watches.
          for (let j = i + 1; j < ws.length; j++) ws[kept++] = ws[j];
          ws.length = kept;
          return true;
        }
        if (this.audit?.units) this.audit.units.push(this.watchReason(c));
        else if (this.audit) this.audit.roots.push([this.audit.indices.get(c), c[0]]);
        this.set(c[0]);
      }
      ws.length = kept;
    }
    return false;
  }
  // add a clause (at the root): false when the clauses have become unsatisfiable
  add(lits) {
    // Clause indices count every add, including tautologies and inputs after
    // a root contradiction, so they refer to the chronological proof log.
    const index = this.audit ? this.audit.next++ : undefined;
    if (this.dead) return;
    const c = [...new Set(lits)];
    if (this.audit) this.audit.indices.set(c, index);
    if (c.some((l) => c.includes(-l))) return;
    const open = c.filter((l) => this.value(l) >= 0);
    if (c.some((l) => this.value(l) > 0)) { if (c.length >= 2) this.attach(c); return; }
    if (open.length === 0) {
      if (this.audit) this.audit.closing = { kind: 'clauseConflict', index };
      this.dead = true;
      return;
    }
    if (open.length === 1) {
      if (this.audit) this.audit.roots.push([index, open[0]]);
      this.set(open[0]);
      if (this.propagate()) this.dead = true;
      if (c.length >= 2) this.attach(c);
      return;
    }
    this.attach(c);
  }
  attach(c) { c.sort((x, y) => (this.value(y) >= 0) - (this.value(x) >= 0)); this.w(-c[0]).push(c); this.w(-c[1]).push(c); }
  // reverse unit propagation: the negation of every literal of lits leads to a conflict
  rup(lits) {
    if (this.audit) this.audit.units = [];
    let ok = this.dead;
    if (!this.dead) {
      if (this.audit) this.audit.closing = null;
      const mark = this.trail.length, q = this.qhead;
      for (const l of lits) {
        const v = this.value(l);
        if (v > 0) {
          if (this.audit) this.audit.closing = { kind: 'assumptionConflict', lit: l };
          ok = true;
          break;
        }
        if (v === 0) this.set(-l);
      }
      if (!ok) ok = this.propagate();
      while (this.trail.length > mark) this.unset(this.trail.pop());
      this.qhead = Math.min(q, mark);
    }
    if (this.audit) {
      this.lastRupTrace = ok
        ? { roots: this.audit.roots.slice(), units: this.audit.units, closing: this.audit.closing }
        : null;
      this.audit.units = null;
    }
    return ok;
  }
}


function farkasHolds(ks, m) {
  const sum = new Map(); let c = F(0n), strict = false;
  for (let i = 0; i < ks.length; i++) {
    let l; try { l = parseF(String(m[i])); } catch (e) { return false; }
    if (l.n < 0n) return false; if (l.n === 0n) continue;
    for (const [x, k] of ks[i].a) { const v = add(sum.get(x) || F(0n), mul(l, k)); if (v.n === 0n) sum.delete(x); else sum.set(x, v); }
    c = add(c, mul(l, ks[i].c)); if (ks[i].strict) strict = true;
  }
  return sum.size === 0 && (c.n < 0n || (c.n === 0n && strict));
}

function nlChecker(atoms, isInt, prods, prodOf) {
  // (Q__設計案.md 1 and 3.2): a lemma of a product (nl) is accepted only when it is an instance of its kind for a product
  // the record names (prod: m is the variable of x y): its literals are, as linear constraints, exactly those of the kind at its a, b
  // (compared after the same rounding of integer constraints, and over the rationals after scaling the first coefficient to 1 or -1).
  // The kinds, each true for every x, y and m = x y: sx (x = a -> m = a y), sy (y = b -> m = b x), as two inequalities each; t1..t4 the
  // tangent planes, (x - a)(y - b) = m - b x - a y + a b with its sign fixed by x > a or x < a and y > b or y < b; sq (x x) the tangent
  // m >= 2 a x - a a, sqx (x = a -> m = a a). Their proofs: math C, 第 12 期 item 2 (asked)
  const nlKey = (k) => { const r = round(k, isInt); const es = [...r.a].filter(([, v]) => !isZero(typeof v === 'bigint' ? F(v) : v)).map(([x, v]) => [x, typeof v === 'bigint' ? F(v) : v]).sort((p, q) => (p[0] < q[0] ? -1 : p[0] > q[0] ? 1 : 0));
    if (!es.length) return 'const ' + (typeof r.c === 'bigint' ? r.c : r.c.n + '/' + r.c.d) + (r.strict ? '<' : '<=');
    const f = es[0][1], s0 = F(f.n < 0n ? -f.n : f.n, f.d), sc = (v) => { const q = mul(v, F(s0.d, s0.n)); return q.n + '/' + q.d; }, cc = typeof r.c === 'bigint' ? F(r.c) : r.c;
    return es.map(([x, v]) => x + ':' + sc(v)).join(',') + (r.strict ? '<' : '<=') + sc(cc); };
  const nlExpected = (e) => { const a = parseF(e.a), b = parseF(e.b), x = String(e.x), y = String(e.y), m = String(e.m), C = (pairs, c, strict) => { const a = new Map(); for (const [t, v] of pairs) a.set(t, a.has(t) ? add(a.get(t), v) : v); for (const [t, v] of [...a]) if (isZero(v)) a.delete(t); return { a, c, strict }; }; // the coefficients of one variable added (x x: y is x)
    const xlt = C([[x, F(1n)]], a, true), xgt = C([[x, F(-1n)]], neg(a), true), xle = C([[x, F(1n)]], a, false), xge = C([[x, F(-1n)]], neg(a), false);
    const ylt = C([[y, F(1n)]], b, true), ygt = C([[y, F(-1n)]], neg(b), true), yle = C([[y, F(1n)]], b, false), yge = C([[y, F(-1n)]], neg(b), false);
    const tp = (strictUp, strict = true) => (strictUp ? C([[m, F(-1n)], [x, b], [y, a]], mul(a, b), strict) : C([[m, F(1n)], [x, neg(b)], [y, neg(a)]], neg(mul(a, b)), strict)); // > 0 : < 0 (>= 0 : <= 0 not strict)
    switch (e.kind) {
      case 'sx<=': return [xlt, xgt, C([[m, F(1n)], [y, neg(a)]], F(0n), false)]; case 'sx>=': return [xlt, xgt, C([[m, F(-1n)], [y, a]], F(0n), false)];
      case 'sy<=': return [ylt, ygt, C([[m, F(1n)], [x, neg(b)]], F(0n), false)]; case 'sy>=': return [ylt, ygt, C([[m, F(-1n)], [x, b]], F(0n), false)];
      case 't1': return [xle, yge, tp(false)]; case 't2': return [xge, yle, tp(false)]; case 't3': return [xle, yle, tp(true)]; case 't4': return [xge, yge, tp(true)];
      // (NRA Tier 4, math OP-140, C-173 math/SML_C_McCormick.lean): McCormick's lemmas with the bounds, (x - a)(y - b) <= 0 or >= 0
      case 'm1': return [xlt, ygt, tp(false, false)]; case 'm2': return [xgt, ylt, tp(false, false)]; case 'm3': return [xgt, ygt, tp(true, false)]; case 'm4': return [xlt, ylt, tp(true, false)];
      case 'sub<=': case 'sub>=': return subExpected(e, x, y, m, C);
      case 'sq': return x === y ? [C([[m, F(-1n)], [x, add(a, a)]], mul(a, a), false)] : null;
      case 'sqx<=': return x === y ? [xlt, xgt, C([[m, F(1n)]], mul(a, a), false)] : null; case 'sqx>=': return x === y ? [xlt, xgt, C([[m, F(-1n)]], neg(mul(a, a)), false)] : null;
      default: return null; } };
  // sub (x = lx and y = ly -> m = lx ly multiplied out, as two inequalities; lx, ly linear forms the entry gives, x or y itself when
  // not given): the literals x - lx < 0, x - lx > 0 (the same for y; once when x is y) and m - (lx ly) <= 0 or >= 0, every product of two
  // variables in lx ly a product the record names before (the same pair in either order)
  const subExpected = (e, x, y, m, C) => { const L = (o, t) => (o ? { m: o.m.map(([v, k]) => [String(v), parseF(k)]), c: parseF(o.c) } : { m: [[t, F(1n)]], c: F(0n) });
    if (e.kind.length !== 5 || (!e.lx && !e.ly)) return null; const lx = L(e.lx, x), ly = x === y ? L(e.lx, x) : L(e.ly, y);
    const acc = new Map(), put = (v, k) => acc.set(v, add(acc.get(v) || F(0n), k));
    for (const [u, ku] of lx.m) for (const [w, kw] of ly.m) { const [p, q] = Number(u) <= Number(w) ? [u, w] : [w, u], pm = prodOf.get(p + '|' + q); if (pm === undefined) return null; put(pm, mul(ku, kw)); }
    for (const [w, kw] of ly.m) put(w, mul(lx.c, kw)); for (const [u, ku] of lx.m) put(u, mul(ly.c, ku)); const c0 = mul(lx.c, ly.c);
    put(m, F(-1n)); const dm = [...acc].map(([v, k]) => [v, neg(k)]); // m - ex as pairs; m - ex <= 0 is sum <= c0
    const out = [], ne = (t, l) => { out.push(C([[t, F(1n)], ...l.m.map(([v, k]) => [v, neg(k)])], l.c, true), C([[t, F(-1n)], ...l.m], neg(l.c), true)); };
    if (e.lx) ne(x, lx); if (x !== y && e.ly) ne(y, ly);
    out.push(e.kind === 'sub<=' ? C(dm, c0, false) : C(dm.map(([v, k]) => [v, neg(k)]), neg(c0), false)); return out; };
  const nlCheck = (e) => { const p = prods.get(String(e.m)); if (!p || p.x !== String(e.x) || p.y !== String(e.y)) return 'not a product the record names';
    const want = nlExpected(e); if (!want) return 'an unknown kind of product lemma ' + e.kind;
    const got = []; for (const l of e.lits) { const atom = atoms[Math.abs(l)]; if (!atom) return 'a literal that is not an atom'; got.push(nlKey(literalConstraint(atom, l > 0))); }
    // every literal of the kind must be in the clause (more literals only make a weaker clause, still true)
    const gs = new Set(got); for (const k of want.map(nlKey)) if (!gs.has(k)) return 'a literal of the kind ' + e.kind + ' is missing: ' + k;
    return null; };
  // (C-161 acceptEnc): an enclosure lemma x = a (and y = b) -> lo <= v (or v <= hi) for v = f(x) (f(x, y)) of a function the
  // record names before (fun): the bound contains the enclosure computed here, and every literal of the kind is in the clause
  nlCheck.enc = (e, funs) => { const f = funs.get(String(e.v)); if (!f || f.op !== e.op || f.x !== String(e.x) || (f.op === 'pow' && f.y !== String(e.y))) return 'not a function the record names';
    const a = parseF(e.a), b = e.op === 'pow' ? parseF(e.b) : null;
    // pow(x, x): one variable, so one point; the guards name x only, so a and b must be the same value (before: a = 2, b = 3 gave the
    // lemma x = 2 -> pow(x, x) >= 8 and a forged unsat of x = 2 and pow(x, x) = 4 was ok)
    if (b && String(e.y) === String(e.x) && cmp(a, b) !== 0) return 'pow(x, x) at two different values of x';
    const iv = encloseAgain(e.op, a, b); if (!iv) return 'no enclosure of ' + e.op + ' at the point';
    const bd = parseF(e.bound); if (e.side === 'lo' ? cmp(bd, iv[0]) > 0 : e.side === 'hi' ? cmp(bd, iv[1]) < 0 : true) return 'the bound ' + e.side + ' ' + e.bound + ' does not contain the enclosure computed again';
    const L = (pairs, c, strict) => ({ a: new Map(pairs), c, strict }), x = String(e.x), v = String(e.v);
    const want = [L([[x, ONE]], a, true), L([[x, MONE]], neg(a), true)];
    if (b) { const y = String(e.y); if (y !== x) want.push(L([[y, ONE]], b, true), L([[y, MONE]], neg(b), true)); }
    want.push(e.side === 'lo' ? L([[v, MONE]], neg(bd), false) : L([[v, ONE]], bd, false));
    const got = new Set(); for (const l of e.lits) { const atom = atoms[Math.abs(l)]; if (!atom) return 'a literal that is not an atom'; got.add(nlKey(literalConstraint(atom, l > 0))); }
    for (const k of want.map(nlKey)) if (!got.has(k)) return 'a literal of the enclosure is missing: ' + k;
    return null; };
  return nlCheck;
}
// deadline (ms since the epoch), optional: past it the check stops and the answer is not ok (unverified 'time'), never ok
function checkProof(proof, { limit = 4000, assumptions, recordRup = false, recordArithmetic = false, deadline = null } = {}) {
  const atoms = proof.atoms, isInt = (x) => proof.ints[x] === true, db = new Clauses(recordRup, proof.log.length);
  const out = { ok: false, finals: 0, theory: 0, int: 0, learned: 0, farkas: 0, nl: 0, enc: 0, unverified: [], assumed: new Set() }, prods = new Map(), prodOf = new Map(), funs = new Map();
  if (recordRup) out.rupTraces = [];
  if (recordArithmetic) out.arithmeticTraces = [];
  const lemma = (lits, ints, at, farkas) => {
    const ks = [];
    const certificate = recordArithmetic ? { steps: [], integerNegations: [], conclusion: null } : undefined;
    for (const l of lits) {
      const atom = atoms[Math.abs(l)];
      if (!atom) return 'a literal that is not an atom';
      ks.push(literalConstraint(atom, l < 0));
      if (certificate) certificate.integerNegations.push(l > 0 && atom.allInt === true);
    }
    // (solver analysis report 3.1): the Farkas multipliers the solver gave (one per literal, >= 0): the sum of the constraints
    // times them must have no variable left and a constant below 0 (or 0 with a strict constraint). Linear in the size of the lemma; when
    // the multipliers are missing or do not add up, the elimination as before
    // the elimination's steps for a replay (math/tests/smt-proof-boundaries.cjs). With recordArithmetic the elimination comes first, so a
    // lemma it shows keeps its replayable steps; the multipliers only when it cannot (a trace with method 'farkas' and no steps)
    if (farkas && !certificate && farkasHolds(ks, farkas)) { out.farkas += 1; return null; }
    let result = infeasible(ks, ints, isInt, limit, certificate);
    if (result !== true && certificate && farkas && farkasHolds(ks, farkas)) { out.farkas += 1; out.arithmeticTraces.push({ at, method: 'farkas', farkas: farkas.slice() }); return null; }
    // an integer lemma that the elimination alone cannot show (the integer equalities of integerEqualities, a Gomory cut over
    // several rows) is tried once more after the integer equalities are solved (equalitySolve); without a certificate only, so the
    // arithmetic traces of a lemma the elimination shows are as before
    // (solver analysis report 3.1): with a certificate too (before: skipped, so recordArithmetic made such a lemma unverified); its
    // trace has method 'equalitySolve' and no elimination steps (a replay must take it as not replayable)
    if (result !== true && ints) { const r2 = equalitySolve(ks, isInt, limit); if (r2 === true) { if (certificate) { out.arithmeticTraces.push({ at, method: 'equalitySolve' }); return null; } result = true; } }
    if (result !== true) return result === null ? 'too large for the elimination' : 'the constraints have a solution';
    if (certificate) out.arithmeticTraces.push({ at, steps: certificate.steps, conclusion: certificate.conclusion });
    return null;
  };
  const nlCheck = nlChecker(atoms, isInt, prods, prodOf);
  const lastFinal = proof.log.findLastIndex((e) => e.k === 'final');
  for (const [i, e] of proof.log.entries()) {
    if (deadline != null && (i & 15) === 0 && Date.now() > deadline) { out.unverified.push('time: the check of the record stopped at the deadline'); out.ok = false; out.assumed = [...out.assumed]; out.time = true; return out; }
    if (e.k === 'input') { db.add(e.lits); continue; }
    if (e.k === 'prod') { prods.set(String(e.m), { x: String(e.x), y: String(e.y) }); prodOf.set(Number(e.x) <= Number(e.y) ? e.x + '|' + e.y : e.y + '|' + e.x, String(e.m)); continue; }
    // (C-161): fun names v = f(x) (f(x, y)); enc is an enclosure lemma, checked by enclosing again (no longer an input clause)
    if (e.k === 'fun') { funs.set(String(e.v), { op: e.op, x: String(e.x), y: e.y === undefined ? undefined : String(e.y) }); continue; }
    if (e.k === 'enc') { const why = nlCheck.enc(e, funs); if (why) out.unverified.push({ at: i, k: e.k, why }); else out.enc += 1; db.add(e.lits); continue; }
    if (e.k === 'nl') { const why = nlCheck(e); if (why) out.unverified.push({ at: i, k: e.k, why }); else out.nl += 1; db.add(e.lits); continue; }
    if (e.k === 'theory' || e.k === 'int') { const why = lemma(e.lits, e.k === 'int' || e.lits.every((l) => atoms[Math.abs(l)] && atoms[Math.abs(l)].allInt), i, e.k === 'theory' && Array.isArray(e.farkas) && e.farkas.length === e.lits.length ? e.farkas : undefined);
      if (why) out.unverified.push({ at: i, k: e.k, why }); else out[e.k] += 1; db.add(e.lits); continue; }
    // (solver soundness report 2.4): the assumptions are those of the last answer (the last final): an earlier final of a
    // query under push (its activation literal) is checked by RUP as before, but its assumptions are not the caller's (before: push,
    // unsat, pop, unsat failed on the first final)
    if (e.k === 'final' && e.lits.length && i === lastFinal) { for (const l of e.lits) out.assumed.add(-l);
      if (assumptions && !e.lits.every((l) => assumptions.includes(-l))) { out.unverified.push({ at: i, k: e.k, why: 'unsat only under assumptions the caller did not give: ' + e.lits.map((l) => -l).join(' ') }); continue; } }
    if (e.k === 'learned' || e.k === 'final') {
      if (!db.rup(e.lits)) out.unverified.push({ at: i, k: e.k, why: 'not by unit propagation' });
      else {
        out[e.k === 'learned' ? 'learned' : 'finals'] += 1;
        if (recordRup) out.rupTraces.push({ at: i, ...db.lastRupTrace });
      }
      if (e.k === 'learned') db.add(e.lits);
      continue;
    }
    out.unverified.push({ at: i, k: e.k, why: 'an unknown kind' });
  }
  out.ok = out.finals > 0 && out.unverified.length === 0; out.assumed = [...out.assumed].sort((x, y) => x - y);
  return out;
}
module.exports = { encloseAgain, checkProof, infeasible, literalConstraint, parseF, equalitySolve, farkasHolds, nlChecker };

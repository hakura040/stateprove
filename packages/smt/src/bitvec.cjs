'use strict';


const OPS = new Set(['bvnot', 'bvand', 'bvor', 'bvxor', 'bvnand', 'bvnor', 'bvxnor', 'bvneg', 'bvadd', 'bvsub', 'bvmul', 'bvudiv', 'bvurem',
  'bvshl', 'bvlshr', 'bvashr', 'concat', 'extract', 'zero_extend', 'sign_extend', 'repeat', 'rotate_left', 'rotate_right', 'bvcomp']);
const PREDS = new Set(['bvult', 'bvule', 'bvugt', 'bvuge', 'bvslt', 'bvsle', 'bvsgt', 'bvsge']);
const isBV = (s) => typeof s === 'string' && s.startsWith('BV');
const width = (s) => Number(s.slice(2));
const sortName = (s) => (Array.isArray(s) && s[0] === '_' && s[1] === 'BitVec' ? 'BV' + Number(s[2]) : s);
const mask = (n) => (1n << BigInt(n)) - 1n;

function install(Solver, Unsupported) {
  const P = Solver.prototype;

  // a constant: the value (BigInt) and the width
  P.bvConst = function (value, n) { if (!(n > 0)) throw new Unsupported('a bit-vector of width ' + n); return this.mk('bvconst', [], 'BV' + n, n + ':' + (BigInt(value) & mask(n)).toString()); }; // the width in the key: #b11 is not #b0011
  P.bvLiteral = function (s) {
    if (/^#b[01]+$/.test(s)) return this.bvConst(BigInt('0b' + s.slice(2)), s.length - 2);
    if (/^#x[0-9a-fA-F]+$/.test(s)) return this.bvConst(BigInt('0x' + s.slice(2)), 4 * (s.length - 2));
    return null;
  };

  // a term of a bit-vector operation: its sort from the arguments (SMT-LIB)
  P.bvTerm = function (h, A, idx = []) {
    const S = A.map((x) => this.sortOf(x)), n0 = isBV(S[0]) ? width(S[0]) : 0;
    if (!A.length || !S.every(isBV)) throw new Unsupported('the function ' + h + ' of sorts ' + S.join(' '));
    const same = () => { if (!S.every((s) => s === S[0])) throw new Unsupported('the function ' + h + ' of sorts ' + S.join(' ')); };
    const unary = ['bvnot', 'bvneg', 'extract', 'zero_extend', 'sign_extend', 'repeat', 'rotate_left', 'rotate_right'];
    const assoc = ['concat', 'bvand', 'bvor', 'bvxor', 'bvadd', 'bvmul'];
    if (unary.includes(h) ? A.length !== 1 : A.length < 2 || (!assoc.includes(h) && A.length !== 2)) throw new Unsupported('the function ' + h + ' with ' + A.length + ' arguments');
    let n;
    switch (h) {
      case 'concat': return A.slice(1).reduce((acc, x) => this.mk('concat', [acc, x], 'BV' + (width(this.sortOf(acc)) + width(this.sortOf(x)))), A[0]);
      case 'extract': { const [i, j] = idx; if (!(Number.isInteger(i) && Number.isInteger(j) && n0 > i && i >= j && j >= 0)) throw new Unsupported('extract ' + idx); n = i - j + 1; break; }
      case 'zero_extend': case 'sign_extend': { if (!(Number.isInteger(idx[0]) && idx[0] >= 0)) throw new Unsupported(h + ' ' + idx); n = n0 + idx[0]; break; }
      case 'repeat': { if (!(Number.isInteger(idx[0]) && idx[0] >= 1)) throw new Unsupported('repeat ' + idx); n = n0 * idx[0]; break; }
      case 'rotate_left': case 'rotate_right': { if (!(Number.isInteger(idx[0]) && idx[0] >= 0)) throw new Unsupported(h + ' ' + idx); n = n0; break; }
      case 'bvcomp': same(); n = 1; break;
      default: same(); n = n0;
        // the associative ones over more than two arguments, left to right
        if (A.length > 2) return A.slice(1).reduce((acc, x) => this.mk(h, [acc, x], S[0]), A[0]);
    }
    return this.mk(h, A, 'BV' + n, idx.length ? idx.join(',') : undefined);
  };
  P.bvPredTerm = function (h, A) {
    if (A.length !== 2 || !isBV(this.sortOf(A[0])) || this.sortOf(A[0]) !== this.sortOf(A[1])) throw new Unsupported('the function ' + h + ' of sorts ' + A.map((x) => this.sortOf(x)).join(' '));
    return this.mk(h, A, 'Bool');
  };

  // ---- gates (constant folding with the literal true)
  P.gT = function () { return this.trueLit(); };
  P.gAnd = function (a, b) {
    const T = this.gT();
    if (a === -T || b === -T || a === -b) return -T; if (a === T) return b; if (b === T || a === b) return a;
    const k = 'g&|' + Math.min(a, b) + '|' + Math.max(a, b); if (this.key.has(k)) return this.key.get(k);
    const v = this.newVar(); this.addClause([-v, a]); this.addClause([-v, b]); this.addClause([v, -a, -b]); this.key.set(k, v); return v;
  };
  P.gOr = function (a, b) { return -this.gAnd(-a, -b); };
  P.gXor = function (a, b) {
    const T = this.gT();
    if (a === -T) return b; if (b === -T) return a; if (a === T) return -b; if (b === T) return -a; if (a === b) return -T; if (a === -b) return T;
    const k = 'g^|' + Math.min(a, b) + '|' + Math.max(a, b); if (this.key.has(k)) return this.key.get(k);
    const v = this.newVar(); this.addClause([-v, a, b]); this.addClause([-v, -a, -b]); this.addClause([v, -a, b]); this.addClause([v, a, -b]); this.key.set(k, v); return v;
  };
  P.gMux = function (c, a, b) { // c ? a : b
    const T = this.gT();
    if (c === T || a === b) return a; if (c === -T) return b;
    const k = 'g?|' + c + '|' + a + '|' + b; if (this.key.has(k)) return this.key.get(k);
    const v = this.newVar(); this.addClause([-c, -a, v]); this.addClause([-c, a, -v]); this.addClause([c, -b, v]); this.addClause([c, b, -v]); this.key.set(k, v); return v;
  };
  P.gAndAll = function (ls) { const T = this.gT(), rest = []; for (const l of ls) { if (l === -T) return -T; if (l !== T) rest.push(l); } if (!rest.length) return T; if (rest.length === 1) return rest[0]; return this.andLit(rest); };

  // ---- words (arrays of literals, the least significant first)
  P.wAdd = function (x, y, cin) { const out = []; let c = cin; for (let i = 0; i < x.length; i++) { const t = this.gXor(x[i], y[i]); out.push(this.gXor(t, c)); c = this.gOr(this.gAnd(x[i], y[i]), this.gAnd(c, t)); } return { out, carry: c }; };
  P.wNot = function (x) { return x.map((l) => -l); };
  P.wZero = function (n) { const F = -this.gT(); return Array(n).fill(F); };
  P.wMul = function (x, y) {
    const n = x.length; let acc = this.wZero(n);
    for (let i = 0; i < n; i++) { const part = this.wZero(n); for (let j = 0; j + i < n; j++) part[j + i] = this.gAnd(y[i], x[j]); acc = this.wAdd(acc, part, -this.gT()).out; }
    return acc;
  };
  P.wUlt = function (x, y) { let lt = -this.gT(); for (let i = 0; i < x.length; i++) lt = this.gOr(this.gAnd(-x[i], y[i]), this.gAnd(-this.gXor(x[i], y[i]), lt)); return lt; };
  // (fuzzing report 3.1): two words of one width only (term() refuses = of two widths; this is the guard behind it)
P.wEq = function (x, y) { if (x.length !== y.length) throw new Error('bitvec: = of widths ' + x.length + ' and ' + y.length); return this.gAndAll(x.map((l, i) => -this.gXor(l, y[i]))); };
  P.wMux = function (c, x, y) { return x.map((l, i) => this.gMux(c, l, y[i])); };
  // a shift by a word: the stages of 2^k; a shift by n or more: all fill
  P.wShift = function (x, s, dir, fill) {
    const n = x.length; let cur = x.slice(), big = -this.gT();
    for (let k = 0; k < s.length; k++) {
      const d = 2 ** k;
      if (d >= n) { big = this.gOr(big, s[k]); continue; }
      const sh = cur.map((_, i) => (dir === 'left' ? (i - d >= 0 ? cur[i - d] : fill) : (i + d < n ? cur[i + d] : fill)));
      cur = this.wMux(s[k], sh, cur);
    }
    return cur.map((l) => this.gMux(big, fill, l));
  };
  // x = q y + r with r < y (unsigned), the products in 2n bits (no wrap); y = 0: q all ones, r = x
  P.wDivRem = function (t, x, y) {
    const k = 'bvdiv|' + t; if (this.key.has(k)) return this.key.get(k);
    const n = x.length, q = Array.from({ length: n }, () => this.newVar()), r = Array.from({ length: n }, () => this.newVar()), F = -this.gT();
    const ext = (w) => [...w, ...Array(n).fill(F)];
    const prod = this.wMul(ext(q), ext(y)), sum = this.wAdd(prod, ext(r), F).out;
    const yz = this.wEq(y, this.wZero(n));
    const ok = this.gAndAll([this.wEq(sum, ext(x)), this.wUlt(r, y)]);
    const zero = this.gAndAll([this.wEq(q, Array(n).fill(this.gT())), this.wEq(r, x)]);
    this.addClause([yz, ok]); this.addClause([-yz, zero]);
    const d = { q, r }; this.key.set(k, d); return d;
  };

  P.bits = function (t) {
    if (!this.bvBits) this.bvBits = new Map();
    if (this.bvBits.has(t)) return this.bvBits.get(t);
    const T = this.terms[t], n = width(T.sort), B = (i) => this.bits(T.args[i]), idx = T.extra === undefined ? [] : String(T.extra).split(',').map(Number), F = -this.gT();
    let w;
    switch (T.op) {
      case 'var': w = Array.from({ length: n }, () => this.newVar()); break;
      case 'bvconst': { const v = BigInt(String(T.extra).split(':')[1]); w = Array.from({ length: n }, (_, i) => ((v >> BigInt(i)) & 1n ? this.gT() : F)); break; }
      case 'ite': { const c = this.lit(T.args[0]); w = this.wMux(c, B(1), B(2)); break; }
      case 'bvnot': w = this.wNot(B(0)); break;
      case 'bvand': w = B(0).map((l, i) => this.gAnd(l, B(1)[i])); break;
      case 'bvor': w = B(0).map((l, i) => this.gOr(l, B(1)[i])); break;
      case 'bvxor': w = B(0).map((l, i) => this.gXor(l, B(1)[i])); break;
      case 'bvnand': w = B(0).map((l, i) => -this.gAnd(l, B(1)[i])); break;
      case 'bvnor': w = B(0).map((l, i) => -this.gOr(l, B(1)[i])); break;
      case 'bvxnor': w = B(0).map((l, i) => -this.gXor(l, B(1)[i])); break;
      case 'bvneg': w = this.wAdd(this.wNot(B(0)), this.wZero(n), this.gT()).out; break;
      case 'bvadd': w = this.wAdd(B(0), B(1), F).out; break;
      case 'bvsub': w = this.wAdd(B(0), this.wNot(B(1)), this.gT()).out; break;
      case 'bvmul': w = this.wMul(B(0), B(1)); break;
      case 'bvudiv': w = this.wDivRem(T.args.join(','), B(0), B(1)).q; break;
      case 'bvurem': w = this.wDivRem(T.args.join(','), B(0), B(1)).r; break;
      case 'bvshl': w = this.wShift(B(0), B(1), 'left', F); break;
      case 'bvlshr': w = this.wShift(B(0), B(1), 'right', F); break;
      case 'bvashr': { const x = B(0); w = this.wShift(x, B(1), 'right', x[x.length - 1]); break; }
      case 'concat': w = [...B(1), ...B(0)]; break;
      case 'extract': w = B(0).slice(idx[1], idx[0] + 1); break;
      case 'zero_extend': w = [...B(0), ...Array(idx[0]).fill(F)]; break;
      case 'sign_extend': { const x = B(0); w = [...x, ...Array(idx[0]).fill(x[x.length - 1])]; break; }
      case 'repeat': w = [].concat(...Array(idx[0]).fill(B(0))); break;
      case 'rotate_left': { const x = B(0), m = x.length, k = idx[0] % m; w = x.map((_, i) => x[(i - k + m) % m]); break; }
      case 'rotate_right': { const x = B(0), m = x.length, k = idx[0] % m; w = x.map((_, i) => x[(i + k) % m]); break; }
      case 'bvcomp': w = [this.wEq(B(0), B(1))]; break;
      default: throw new Unsupported('a bit-vector term ' + T.op);
    }
    if (w.length !== n) throw new Error('smt: the width of ' + T.op + ' is ' + w.length + ', not ' + n);
    this.bvBits.set(t, w); return w;
  };
  // a formula over bit-vectors: = and the comparisons
  P.bvLit = function (T) {
    const x = this.bits(T.args[0]), y = this.bits(T.args[1]), sgn = (w) => [...w.slice(0, -1), -w[w.length - 1]];
    switch (T.op) {
      case '=': return this.wEq(x, y);
      case 'bvult': return this.wUlt(x, y); case 'bvugt': return this.wUlt(y, x);
      case 'bvule': return -this.wUlt(y, x); case 'bvuge': return -this.wUlt(x, y);
      case 'bvslt': return this.wUlt(sgn(x), sgn(y)); case 'bvsgt': return this.wUlt(sgn(y), sgn(x));
      case 'bvsle': return -this.wUlt(sgn(y), sgn(x)); case 'bvsge': return -this.wUlt(sgn(x), sgn(y));
      default: throw new Unsupported('a formula ' + T.op);
    }
  };
  // the value of a bit-vector term in the model (BigInt), by the semantics (not by the circuit), for the check of a model
  P.bvValue = function (name, t) { const w = this.bits(t); let v = 0n; for (let i = 0; i < w.length; i++) if (this.val(w[i]) > 0) v |= 1n << BigInt(i); return v; };
  P.bvEval = function (T, E) {
    const n = isBV(T.sort) ? width(T.sort) : 1, m = mask(n), a = T.args.map(E), idx = T.extra === undefined ? [] : String(T.extra).split(',').map(Number);
    const w0 = T.args.length ? width(this.sortOf(T.args[0])) : n, signed = (v, k) => (v >> BigInt(k - 1) ? v - (1n << BigInt(k)) : v);
    switch (T.op) {
      case 'bvconst': return BigInt(String(T.extra).split(':')[1]);
      case 'bvnot': return ~a[0] & m; case 'bvand': return a[0] & a[1]; case 'bvor': return a[0] | a[1]; case 'bvxor': return a[0] ^ a[1];
      case 'bvnand': return ~(a[0] & a[1]) & m; case 'bvnor': return ~(a[0] | a[1]) & m; case 'bvxnor': return ~(a[0] ^ a[1]) & m;
      case 'bvneg': return -a[0] & m; case 'bvadd': return (a[0] + a[1]) & m; case 'bvsub': return (a[0] - a[1]) & m; case 'bvmul': return (a[0] * a[1]) & m;
      case 'bvudiv': return a[1] === 0n ? m : a[0] / a[1]; case 'bvurem': return a[1] === 0n ? a[0] : a[0] % a[1];
      case 'bvshl': return a[1] >= BigInt(n) ? 0n : (a[0] << a[1]) & m; case 'bvlshr': return a[1] >= BigInt(n) ? 0n : a[0] >> a[1];
      case 'bvashr': { const s = signed(a[0], n); return (a[1] >= BigInt(n) ? (s < 0n ? -1n : 0n) : s >> a[1]) & m; }
      case 'concat': return (a[0] << BigInt(width(this.sortOf(T.args[1])))) | a[1];
      case 'extract': return (a[0] >> BigInt(idx[1])) & m;
      case 'zero_extend': return a[0]; case 'sign_extend': return signed(a[0], w0) & m;
      case 'repeat': { let v = 0n; for (let i = 0; i < idx[0]; i++) v = (v << BigInt(w0)) | a[0]; return v; }
      case 'rotate_left': { const k = BigInt(idx[0] % n); return ((a[0] << k) | (a[0] >> (BigInt(n) - k))) & m; }
      case 'rotate_right': { const k = BigInt(idx[0] % n); return ((a[0] >> k) | (a[0] << (BigInt(n) - k))) & m; }
      case 'bvcomp': return a[0] === a[1] ? 1n : 0n;
      case 'bvult': return a[0] < a[1]; case 'bvule': return a[0] <= a[1]; case 'bvugt': return a[0] > a[1]; case 'bvuge': return a[0] >= a[1];
      case 'bvslt': return signed(a[0], w0) < signed(a[1], w0); case 'bvsle': return signed(a[0], w0) <= signed(a[1], w0);
      case 'bvsgt': return signed(a[0], w0) > signed(a[1], w0); case 'bvsge': return signed(a[0], w0) >= signed(a[1], w0);
      default: throw new Error('eval ' + T.op);
    }
  };
}

module.exports = { install, OPS, PREDS, isBV, sortName };

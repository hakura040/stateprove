'use strict';
// Exact rationals on BigInt (proposal I §3.2: no floating point anywhere in the solver), and delta-rationals r + k·δ for the strict
// bounds of the simplex (Dutertre and de Moura 2006: x < c is x <= c - δ, δ a positive infinitesimal fixed only when a model is read).
// A rational is { n, d } with d > 0 and gcd(|n|, d) = 1. A delta-rational is { r, k } (both rationals).

const ZERO_N = 0n, ONE_N = 1n;
const babs = (x) => (x < 0n ? -x : x);
function gcd(a, b) { a = babs(a); b = babs(b); while (b) { const t = a % b; a = b; b = t; } return a; }

function q(n, d = ONE_N) {
  n = BigInt(n); d = BigInt(d);
  if (d === ONE_N) return { n, d }; // integers (most values of the solver) need no gcd
  if (d === ZERO_N) throw new Error('rational: division by zero');
  if (d < 0n) { n = -n; d = -d; }
  const g = gcd(n, d);
  return g > ONE_N ? { n: n / g, d: d / g } : { n, d };
}
const ZERO = q(0), ONE = q(1), MINUS_ONE = q(-1);
// Adding an integer to a reduced fraction preserves its denominator:
// gcd(n + k*d, d) = gcd(n, d). Two fractions still require normalization.
function add(a, b) {
  if (a.d === ONE_N) {
    if (b.d === ONE_N) return { n: a.n + b.n, d: ONE_N };
    return { n: a.n * b.d + b.n, d: b.d };
  }
  if (b.d === ONE_N) return { n: a.n + b.n * a.d, d: a.d };
  return a.d === b.d ? q(a.n + b.n, a.d) : q(a.n * b.d + b.n * a.d, a.d * b.d);
}
function sub(a, b) {
  if (a.d === ONE_N) {
    if (b.d === ONE_N) return { n: a.n - b.n, d: ONE_N };
    return { n: a.n * b.d - b.n, d: b.d };
  }
  if (b.d === ONE_N) return { n: a.n - b.n * a.d, d: a.d };
  return a.d === b.d ? q(a.n - b.n, a.d) : q(a.n * b.d - b.n * a.d, a.d * b.d);
}
function mul(a, b) {
  if (a.d === ONE_N && b.d === ONE_N) return { n: a.n * b.n, d: ONE_N };
  if (a.d === ONE_N && (a.n === 1n || a.n === -1n)) return { n: a.n * b.n, d: b.d };
  if (b.d === ONE_N && (b.n === 1n || b.n === -1n)) return { n: a.n * b.n, d: a.d };
  return q(a.n * b.n, a.d * b.d);
}
function div(a, b) {
  if (b.d === ONE_N && (b.n === 1n || b.n === -1n)) return { n: a.n * b.n, d: a.d };
  return q(a.n * b.d, a.d * b.n);
}
const neg = (a) => ({ n: -a.n, d: a.d });
const cmp = (a, b) => { if (a.d === b.d) return a.n < b.n ? -1 : a.n > b.n ? 1 : 0; const x = a.n * b.d, y = b.n * a.d; return x < y ? -1 : x > y ? 1 : 0; };
const eq = (a, b) => a.n === b.n && a.d === b.d;
const isZero = (a) => a.n === ZERO_N;
const sign = (a) => (a.n < 0n ? -1 : a.n > 0n ? 1 : 0);
const isInt = (a) => a.d === ONE_N;
// floor and ceiling toward -inf / +inf (BigInt division truncates toward 0)
function floor(a) { if (a.d === ONE_N) return a; const t = a.n / a.d; return q(a.n < 0n ? t - ONE_N : t); }
function ceil(a) { if (a.d === ONE_N) return a; const t = a.n / a.d; return q(a.n > 0n ? t + ONE_N : t); }
// a decimal or integer text (SMT-LIB numeral or decimal), or a JS integer
function parse(text) {
  const s = String(text).trim(); const m = /^(-?)(\d+)(?:\.(\d+))?$/.exec(s);
  if (!m) throw new Error('rational: not a number: ' + s);
  const sgn = m[1] ? -1n : 1n, f = m[3] || '';
  return q(sgn * BigInt(m[2] + f), 10n ** BigInt(f.length));
}
const str = (a) => (a.d === ONE_N ? String(a.n) : a.n + '/' + a.d);
// to an SMT-LIB term (for the certificate checks and the differential tests)
const smt = (a) => { const n = a.n < 0n ? '(- ' + (-a.n) + ')' : String(a.n); return a.d === ONE_N ? n : '(/ ' + n + ' ' + a.d + ')'; };

// ---- delta-rationals ----
const D = (r, k = ZERO) => ({ r, k });
const dZERO = D(ZERO);
const dadd = (a, b) => D(add(a.r, b.r), a.k === ZERO && b.k === ZERO ? ZERO : add(a.k, b.k));
const dsub = (a, b) => D(sub(a.r, b.r), a.k === b.k ? ZERO : sub(a.k, b.k));
const dscale = (c, a) => D(mul(c, a.r), a.k.n === ZERO_N ? ZERO : mul(c, a.k));
const dcmp = (a, b) => cmp(a.r, b.r) || (a.k === b.k ? 0 : cmp(a.k, b.k));
const deq = (a, b) => eq(a.r, b.r) && eq(a.k, b.k);
// a value of δ small enough that every strict inequality between the given pairs (a < b as delta-rationals) still holds with
// the real numbers r + k·δ (de Moura and Dutertre §3: δ = min over pairs with a.r < b.r and a.k > b.k of (b.r - a.r)/(a.k - b.k))
function deltaFor(pairs) {
  let d = ONE;
  for (const [a, b] of pairs) {
    if (cmp(a.r, b.r) < 0 && cmp(a.k, b.k) > 0) { const c = div(sub(b.r, a.r), sub(a.k, b.k)); if (cmp(c, d) < 0) d = c; }
  }
  return d;
}
const dvalue = (a, delta) => a.k.n === ZERO_N ? { n:a.r.n, d:a.r.d } : add(a.r, mul(a.k, delta));

module.exports = { q, ZERO, ONE, MINUS_ONE, add, sub, mul, div, neg, cmp, eq, isZero, sign, isInt, floor, ceil, parse, str, smt, gcd,
  D, dZERO, dadd, dsub, dscale, dcmp, deq, deltaFor, dvalue };

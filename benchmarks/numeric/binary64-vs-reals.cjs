'use strict';
// math/SML_Binary64_vs_Reals.lean: the rounding fl of the Lean file (written again here with BigInt, the same steps) gives the binary64
// number JavaScript gives, for the literals of the proof and for random positive rationals n / d in the normal range; and the two
// counterexamples read in the engine (V53) as the proof says. Same AI as the change: NOT independent.
const assert = require('assert');
const lg = (n) => { let t = 0n; while (n >= 2n) { n /= 2n; t++; } return t; };
function flog(n, d) { if (d <= n) return lg(n / d); let t = 0n; while (n * 2n ** t < d) t++; return n * 2n ** t < 2n * d ? -t : -t - 1n; }
function rneInt(n, d) { const q = n / d, r = n % d; return 2n * r < d ? q : 2n * r > d ? q + 1n : q % 2n === 0n ? q : q + 1n; }
function fl(n, d) { const k = flog(n, d) - 52n; return k < 0n ? { num: rneInt(n * 2n ** -k, d), p: -k } : { num: rneInt(n, d * 2n ** k) * 2n ** k, p: 0n }; }
// the exact value of a JavaScript number as num / 2^p
function exact(x) { const b = new DataView(new ArrayBuffer(8)); b.setFloat64(0, x); const hi = b.getUint32(0), lo = b.getUint32(4);
  const e = (hi >>> 20) & 0x7ff, m = (BigInt(hi & 0xfffff) << 32n) | BigInt(lo); assert(e > 0 && e < 0x7ff, 'normal');
  const sig = m | (1n << 52n), k = BigInt(e) - 1075n; return k < 0n ? { num: sig, p: -k } : { num: sig * 2n ** k, p: 0n }; }
const same = (a, b) => a.num * 2n ** b.p === b.num * 2n ** a.p;
function exactS(x) { if (x === 0) return { s: 0n, num: 0n, p: 0n }; const e = exact(Math.abs(x)); return { s: x < 0 ? -1n : 1n, ...e }; }
const abs = (e) => ({ num: e.num, p: e.p });
const sameS = (e, k, j) => (k === 0n ? e.num === 0n : e.s * e.num * 2n ** j === k * 2n ** e.p);
let n = 0;
for (const [a, b] of [[1n, 10n], [2n, 10n], [3n, 10n], [9007199254740993n, 1n], [9007199254740992n, 1n], [1n, 3n], [2n, 3n]]) { assert(same(fl(a, b), exact(Number(a) / Number(b))), a + '/' + b); n++; }
// random n / d: JavaScript's n / d of exact integers below 2^53 is the correctly rounded quotient (IEEE 754)
for (let i = 0; i < 20000; i++) { const a = BigInt(1 + Math.floor(Math.random() * 2 ** 53 - 1)), b = BigInt(1 + Math.floor(Math.random() * 2 ** (1 + Math.floor(Math.random() * 52)))); assert(same(fl(a, b), exact(Number(a) / Number(b))), a + '/' + b); n++; }
// the two counterexamples in V53 itself (its numbers are those of JavaScript)
assert.equal(0.1 + 0.2 !== 0.3, true, 'Float.dpp: Bad reached in binary64'); assert.equal(2 ** 53 + 1 !== 2 ** 53, false, 'Big.dpp: Bad not reached in binary64');
// SML_Real_Equality.lean exact_on_grid: binary64 leaves k / 2^j alone when |k| <= 2^53, so a sum or a difference of two such values
// whose result is within 2^53 units is computed without rounding (the hypothesis hr, for + and - in JavaScript)
let g = 0;
for (let i = 0; i < 20000; i++) { const j = BigInt(Math.floor(Math.random() * 60)), r = () => BigInt(Math.floor((Math.random() * 2 - 1) * 2 ** 52));
  const a = r(), b = r(), x = Number(a) / 2 ** Number(j), y = Number(b) / 2 ** Number(j);
  assert(same(abs(exactS(x)), { num: a < 0n ? -a : a, p: j }), 'k / 2^j representable'); assert(sameS(exactS(x + y), a + b, j), 'sum exact'); assert(sameS(exactS(x - y), a - b, j), 'difference exact'); g++; }
assert.equal(2 ** 53 + 1 === 2 ** 53, true, 'beyond 2^53 units: rounded (fits_needed)');
console.log('binary64-vs-reals: ' + n + ' roundings agree with JavaScript; the two counterexamples as the proof says; ' + g + ' sums and differences on a grid exact');

'use strict';
// Re-check candidates on a rounded transition relation.
const {encoder, Unsupported} = require('./smt-encoder.cjs');
function certifyB64(M, parts, end) {
  const t0 = Date.now(); let big = 1;
  const seen = new Set(), walk = (x) => { if (!x || typeof x !== 'object' || seen.has(x)) return; seen.add(x);
    if (x.kind === 'Literal' && (x.literalType === 'real' || x.literalType === 'int')) { const v = Math.abs(Number(x.value)); if (Number.isFinite(v) && v > big) big = v; }
    for (const v of Object.values(x)) walk(v); };
  walk(M); for (const v of M.values) if (v.initial && v.initial.value != null) { const x = Math.abs(Number(v.initial.value)); if (Number.isFinite(x) && x > big) big = x; }
  { const fns = new Set(), s2 = new Set(), w2 = (x) => { if (!x || typeof x !== 'object' || s2.has(x)) return; s2.add(x); if (x.kind === 'CallExpression' && ['sqrt', 'sin', 'cos', 'tan', 'pow'].includes(x.callee)) fns.add(x.callee); for (const v of Object.values(x)) w2(v); }; w2(M);
    if (fns.size) return { status: 'NOT_SUPPORTED', why: 'the function ' + [...fns].sort().join(', ') + ' (V53 takes the platform\'s value, whose rounding has no stated bound)', ms: Date.now() - t0 }; }
  const p0 = Math.max(0, Math.ceil(Math.log2(4 * big))), ps = [p0, p0 + 8, p0 + 24].filter((p) => p <= 1000), tried = [];
  const pow2 = (p) => (p >= 0 ? (1n << BigInt(p)) + '.0' : '(/ 1 ' + (1n << BigInt(-p)) + ')');
  const { ic3prove } = require('./ic3ia.cjs');
  for (let i = 0; i < ps.length; i++) { const p = ps[i], left = end - Date.now(); if (left < 300) break;
    let E; try { E = encoder(M, { math: true, bigStep: false, accel: false, rint: { B: pow2(p), eps: pow2(p - 52) } }); } catch (e) { if (e instanceof Unsupported) return { status: 'NOT_SUPPORTED', why: e.detail, ms: Date.now() - t0 }; throw e; }
    // the first bound has most of the time: a larger bound is tried only when the range failed (FAILS), not after the time (UNKNOWN)
    let r; try { r = ic3prove(E, M, { deadline: Date.now() + (i === ps.length - 1 ? left : Math.floor(left * 0.7)), candidates: parts }); } catch (e) { if (e instanceof Unsupported) return { status: 'NOT_SUPPORTED', why: e.detail, tried, ms: Date.now() - t0 }; r = { result: 'UNKNOWN', why: String(e.message || e) }; }
    const ok = r.result === 'PROVED' && r.cert && r.cert.init && r.cert.step && r.cert.safe; tried.push({ bound: '2^' + p, result: ok ? 'PROVED' : r.result, ms: r.ms });
    if (ok) return { status: 'CERTIFIED_BINARY64', bound: '2^' + p, error: '2^' + (p - 52), tried, ms: Date.now() - t0, invariant: r.invariant,
      meaning: 'proved again with every real +, -, *, / of the model as V53 computes it in binary64 (round to nearest even): the exact result of its operands plus an error within 2^' + (p - 52) + ', with every such result within +-2^' + p + ' proved as part of the invariant (math OP-146); so this PROVED is of the model in V53' };
    if (r.result !== 'FAILS') break; }
  return { status: 'NOT_CERTIFIED', tried, ms: Date.now() - t0, meaning: 'not proved with the reals rounded as V53 rounds them within the time (a bound, the rounding, or the time): the answer stays PROVED_EXACT_REALS' };
}

module.exports = {certifyB64};

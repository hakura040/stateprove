'use strict';
// @stateprove/dpp/lean — Full Lean 4 model generation & certificate issuance (Node.js).
const leanGen = require('./lean-gen.cjs');
const leanCertificate = require('./lean-certificate.cjs');
const leanIc3Certificate = require('./lean-ic3-certificate.cjs');
const { DPP } = require('./dpp-compat.cjs');

function generateLean(source, opts = {}) {
  return leanGen.generate(source, { DPP, ...opts });
}

function checkLean(leanText, opts = {}) {
  return leanGen.check(leanText, opts);
}

function crossCheckLean(source, opts = {}) {
  return leanGen.crossCheck(source, { DPP, ...opts });
}

function buildIc3Certificate(source, invariantText, opts = {}) {
  const name = typeof opts === 'string' ? opts : (opts.name || 'SML_IC3_Cert');
  return leanIc3Certificate.build(source, invariantText, name);
}

function certifyIc3(source, opts = {}) {
  let invariant = opts.invariant || null;
  if (!invariant) {
    const { proveDpp } = require('../index.cjs');
    const r = proveDpp(source, { timeoutMs: opts.timeoutMs || 30000 });
    if ((r.result !== 'PROVED' && r.result !== 'PROVED_EXACT_REALS') || !r.invariant) {
      return {
        ok: false,
        result: 'UNCHECKED', proofResult: r.result || 'UNKNOWN',
        why: r.message || r.why || 'Model was not proved with an inductive invariant',
      };
    }
    invariant = r.invariant;
  }
  return leanIc3Certificate.certify(source, invariant, opts);
}

function certifyIc3FromInvariant(source, invariantText, opts = {}) {
  return leanIc3Certificate.certifyFromInvariant(source, invariantText, opts);
}

function buildGraphCertificate(source, graph, opts = {}) {
  return leanCertificate.build(DPP, source, graph, opts);
}

function certifyGraph(source, graph, opts = {}) {
  return leanCertificate.certify(DPP, source, graph, opts);
}

function buildTimedCertificate(source, graph, opts = {}) {
  return leanCertificate.buildTimed(DPP, source, graph, opts);
}

function certifyTimed(source, graph, opts = {}) {
  return leanCertificate.certifyTimed(DPP, source, graph, opts);
}

module.exports = {
  // High-level convenience API
  generateLean,
  checkLean,
  crossCheckLean,
  buildIc3Certificate,
  certifyIc3,
  certifyIc3FromInvariant,
  buildGraphCertificate,
  certifyGraph,
  buildTimedCertificate,
  certifyTimed,
  // Underlying modules
  leanGen,
  leanCertificate,
  leanIc3Certificate,
};

'use strict';

// Report recorded checks only. Missing evidence cannot establish success.
function certificateStatus(result) {
  const cert = result.certificate ?? result.ic3ia?.cert;
  const checks = ['init', 'step', 'safe'];
  const summarize = record => {
    if (checks.some(key => record?.[key] === false)) return 'FAILED';
    return checks.every(key => record?.[key] === true) ? 'PASSED' : 'UNAVAILABLE';
  };
  const obligations = summarize(cert);
  const independent = summarize(cert?.independent);
  const verified = obligations === 'PASSED' && independent === 'PASSED'
    && !cert.notIndependent && cert.ok !== false;
  return { obligations, independent, verified };
}

function assessProof(report, { strictCi = false } = {}) {
  const status = certificateStatus(report);
  const reasons = [];
  if (report.result !== 'PROVED') reasons.push(report.result);
  if (report.overflow?.result !== 'NONE') reasons.push('OVERFLOW_' + (report.overflow?.result || 'UNAVAILABLE'));
  if (!status.verified) reasons.push('CERTIFICATE_UNVERIFIED');
  const ci = { passed: reasons.length === 0, reasons };
  const passed = strictCi ? ci.passed : report.ci?.passed !== false &&
    ['PROVED', 'PROVED_EXACT_REALS'].includes(report.result);
  return { certificateStatus: status, ci, exitCode: report.result === 'FAILS' || report.overflow?.result === 'FOUND' ? 1 : passed ? 0 : 2 };
}
module.exports = { certificateStatus, assessProof };

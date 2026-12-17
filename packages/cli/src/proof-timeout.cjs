'use strict';
const vm = require('node:vm');
// Only the fixed call below is evaluated. Model source remains data passed
// to the DPP parser. This interrupts CPU-bound JS between solver checks.
const invoke = new vm.Script('prove()');
module.exports = function withProofTimeout(model, timeoutMs, prove) {
  const start = Date.now();
  try {
    return invoke.runInNewContext({prove}, {timeout:Math.min(Math.ceil(timeoutMs), 2147483647)});
  } catch (err) {
    if (err.code !== 'ERR_SCRIPT_EXECUTION_TIMEOUT') throw err;
    return {model, result:'UNKNOWN', code:'TIMEOUT', ms:Date.now()-start,
      why:'DPP proof exceeded the time budget'};
  }
};

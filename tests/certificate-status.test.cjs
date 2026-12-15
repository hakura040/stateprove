'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const { certificateStatus } = require('../packages/cli/src/certificate-status.cjs');
const { runCli } = require('@stateprove/cli');
test('certificate requires complete and independent checks', () => {
  const pass = { init:true, step:true, safe:true };
  const certificate = { ...pass, independent:pass };
  assert.equal(certificateStatus({certificate}).verified, true);
  assert.equal(certificateStatus({ic3ia:{cert:certificate}}).verified,true);
  for (const c of [null, {}, pass, {...certificate, ok:false}, {...certificate, notIndependent:'reason'}])
    assert.equal(certificateStatus({certificate:c}).verified, false);
  for (const key of Object.keys(pass)) {
    for (const value of [false, undefined, 'true']) {
      const bad = {...pass, [key]:value};
      assert.equal(certificateStatus({certificate:{...certificate, ...bad}}).verified,false);
      assert.equal(certificateStatus({certificate:{...certificate, independent:bad}}).verified,false);
    }
  }
});
test('CLI reports the recorded DPP certificate in human and machine output', async () => {
  for (const flag of ['', '--json', '--json-trace']) {
    let out = '';
    const args = ['examples/payment-checkout.dpp','--verify-cert',flag].filter(Boolean);
    assert.equal(await runCli(args,{stdout:{write:s=>out+=s},stderr:process.stderr}),0);
    if (flag) assert.equal(JSON.parse(out).certificateStatus.verified,true);
    else assert.match(out,/independent checks: PASSED, verified: true/);
  }
});

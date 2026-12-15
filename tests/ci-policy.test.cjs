'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const {toSarif,runCli} = require('@stateprove/cli');
function run(...args) {
  let text='', err='';
  const code=runCli(args,{stdout:{write:s=>text+=s},stderr:{write:s=>err+=s}});
  return {text,err,code};
}
const safe = 'examples/payment-checkout.dpp';
test('CI preserves incomplete verdicts and overflow status',()=>{
  for (const result of ['UNKNOWN','NOT_SUPPORTED','NOT_CONFIRMED','NOT_CERTIFIED','FAILS_BEYOND_DEPTH']) {
    assert.equal(toSarif('x',{result}).runs[0].results[0].ruleId,'STATEPROVE_'+result);
  }
  const warn=toSarif('x',{result:'PROVED',overflow:{result:'NOT_EXCLUDED'}});
  assert.equal(warn.runs[0].results[0].level,'warning');
  const r=run(safe,'--skip-overflow','--junit');
  assert.equal(r.code,0);
  assert.match(r.text,/stateprove.overflow" value="SKIPPED"/);
});
test('strict policy preserves verdict but rejects missing checks',()=>{
  const pass=run(safe,'--strict-ci','--json');
  assert.equal(pass.code,0);
  assert.equal(JSON.parse(pass.text).ci.passed,true);
  const skip=run(safe,'--strict-ci','--skip-overflow','--json');
  assert.equal(skip.code,2);
  assert.equal(JSON.parse(skip.text).result,'PROVED');
  assert.match(skip.err,/OVERFLOW_SKIPPED/);
  assert.match(run(safe,'--strict-ci','--skip-overflow','--junit').text,/errors="1"/);
  assert.equal(run('benchmarks/consumer/payment.dpp','--strict-ci').code,1);
  assert.equal(run('verify','x.ts','--strict-ci').code,2);
});

'use strict';
const {test} = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const dpp = require('@stateprove/dpp');
const load = id => fs.readFileSync(path.join(__dirname,'../benchmarks/prove/models',id+'.dpp'),'utf8');

function confirm(source,r,code) {
  assert.equal(r.result,'FAILS');
  assert.equal(r.code,code);
  const session=dpp.createV53StepEngineFactory(source).createSession();
  for (const [i,op] of r.replay.entries()) {
    const result=i===0 ? session.start(op.inputs) : session.dispatch(op.event,op.args);
    if (i===r.replay.length-1) {
      assert.equal(result.ok,false);
      assert.equal(result.code,code);
    } else assert.equal(result.ok,true);
  }
}

for (const name of ['Start','Step']) test('real literals without real variables at '+name,async ()=>{
  const source=load(name==='Start'?'228-Numeric':'229-Numeric2');
  for (const prove of [dpp.proveDpp,dpp.proveDppAsync]) {
    const r=await prove(source);
    confirm(source,r,'INVARIANT_FALSE');
    assert.equal(r.binary64.found,true);
    assert.equal(r.replay.length,name==='Start'?1:2);
  }
  // A disabled runtime probe still cannot certify binary64 via rational arithmetic.
  assert.equal(dpp.proveDpp(source,{binary64:false}).result,'PROVED_EXACT_REALS');
});
test('a fixed rounding comparison requires a second proof for binary64',()=>{
  const source=load('228-Numeric').replace('== 0.3','< 0.4');
  assert.equal(dpp.proveDpp(source,{realInterval:false}).result,'PROVED_EXACT_REALS');
  const r=dpp.proveDpp(source);
  assert.equal(r.result,'PROVED');
  assert.equal(r.realInterval.status,'CERTIFIED_BINARY64');
});
test('guard-directed search solves an affine payload after repeated events',()=>{
  const source=load('222-ConcolicWideDeepBug');
  const r=dpp.proveDpp(source,{timeoutMs:5000});
  confirm(source,r,'INVARIANT_FALSE');
  assert.equal(r.replay.at(-1).args.code,137);
});
test('repeated multiplication reaches a non-finite runtime value',()=>{
  const source=load('243-Mul');
  confirm(source,dpp.proveDpp(source,{timeoutMs:10000}),'EVAL_NON_FINITE');
});
test('DPP deadline stops JS and preserves ordinary exceptions',()=>{
  const timed=require('../packages/cli/src/proof-timeout.cjs');
  const r=timed('Slow',10,()=>{while(true){}});
  assert.equal(r.result,'UNKNOWN');
  assert.equal(r.code,'TIMEOUT');
  assert.throws(()=>timed('Broken',500,()=>{throw Error('broken');}),/broken/);
  assert.equal(timed('Next',500,()=>42),42);
});

'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const core = require('@stateprove/core');
const dpp = require('@stateprove/dpp');
test('only six or more cores schedule delayed BMC',()=>{
  for (const n of [1,2,3,4,5,6,8]) {
    const s=core.choosePortfolioStrategy(n);
    assert.equal(s.workers.includes('bmc'),n>=6);
    if(n>=6) assert.equal(s.bmcDelayMs,1000);
  }
});
test('BMC supplies a concrete counterexample and never proves bounded safety',()=>{
  const src = `language dpp 1.0;
model Counter {
  var n: int = 0;
  event GO;
  initial A;
  state A { invariant n <= 1; }
  transition Set from A on GO internal priority normal { action { n = 2; } }
}`;
  function run(source,budgetMs) {
    return core.quickBmc(dpp.modelOf(source),dpp.createV53StepEngineFactory(source),{budgetMs});
  }
  const hit = run(src,2000);
  assert.equal(hit.result,'FAILS');
  assert.equal(hit.replay.at(-1).code,'INVARIANT_FALSE');
  assert.equal(run(src.replace('n = 2','n = 1'),100).result,'UNKNOWN');
  assert.equal(run(src,0).result,'UNKNOWN');
  assert.equal(run(dpp.SAMPLES['pump.dpp'],100).result,'UNKNOWN');
});

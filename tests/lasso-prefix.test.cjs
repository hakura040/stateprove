'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const {readFileSync} = require('node:fs');
const {modelOf,createV53StepEngineFactory} = require('@stateprove/dpp');
const {encoder} = require('../packages/core/src/smt-encoder.cjs');
const {unroll,unrollPrefix} = require('../packages/core/src/bmc-and-runners.cjs');
const {atMost,search} = require('../packages/core/src/overflow-lasso.cjs');
const source = id => readFileSync(__dirname+'/../benchmarks/prove/models/'+id+'.dpp','utf8');

for (const id of ['163-TwoPhase','215-SlidingWindowArq','096-InputToggleCycle']) {
  test('prefix preserves fresh declarations and formulas: '+id,()=>{
    const m = modelOf(source(id));
    const E = encoder(m,{math:true});
    let calls = 0;
    const extend = unrollPrefix({...E,ops:n=>{calls++; return E.ops(n);}});
    for (const k of [0,2,3,3,6]) {
      const got = extend(k), expected = unroll(encoder(m,{math:true}),k);
      assert.deepEqual([...got.free],[...expected.free]);
      assert.deepEqual(got,expected);
      assert.equal(calls,k);
    }
    assert.throws(()=>extend(2),RangeError);
    assert.equal(unrollPrefix(E)(1).tried.length,1);
  });
}

test('lasso replay rejects the bounded loop and confirms the same growing loop',()=>{
  const src = source('163-TwoPhase'), m = modelOf(src);
  const run = runners => atMost(createV53StepEngineFactory(src),m,encoder(m,{math:true}),
    runners,['x','y'],{deadline:Date.now()+15000});
  const fresh = run({unroll});
  assert.equal(fresh.integer,'y');
  assert.equal(fresh.steps.y,'2');
  assert.ok(fresh.example.turn.length);
  assert.deepEqual(run({unroll,unrollPrefix}),fresh);
});

test('expired search cannot build or reuse a prefix',()=>{
  const m = modelOf(source('163-TwoPhase'));
  const r = search({unrollPrefix:()=>assert.fail('expired')},encoder(m,{math:true}),['y'],{deadline:0});
  assert.equal(r.tried,0);
  assert.equal(r.why,'the time limit');
});

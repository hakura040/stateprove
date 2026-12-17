'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const {readFileSync} = require('node:fs');
const {modelOf} = require('@stateprove/dpp');
const {timerPlan} = require('../packages/core/src/timer-plan.cjs');
const {encoder} = require('../packages/core/src/smt-encoder.cjs');
for (const [id,expected] of [
  ['088-Factory82','compose'],['294-Hetero82','slot'],
  ['220-Asymmetric60','compose'],['214-MultiDelta8','slot']
]) {
  test('timer plan and exclusions '+id,()=>{
    const m = modelOf(readFileSync(__dirname+'/../benchmarks/prove/models/'+id+'.dpp','utf8'));
    const e = encoder(m,{math:true});
    assert.equal(timerPlan({...m,name:'anonymous'},e,10000),expected);
    assert.equal(timerPlan(m,e,9999),null);
    for (const excluded of [{bigStep:true},{hasReal:true},{accel:{loops:[{}]}},{timers:[]}])
      assert.equal(timerPlan(m,{...e,...excluded},120000),null);
  });
}

const heterogeneous = readFileSync(__dirname+'/../benchmarks/prove/models/045-Het30.dpp','utf8');
function planFor(source, remaining=30000) {
  const m = modelOf(source);
  return timerPlan(m,encoder(m,{math:true}),remaining);
}

test('slice only when sufficient time remains and each part owns its writes',()=>{
  assert.equal(planFor(heterogeneous.replace('model Het30','model Renamed')), 'slice');
  assert.equal(planFor(heterogeneous,29999),null);
  const shared = heterogeneous.replace('vB = vB + 1;', 'vB = vB + 1; vA = 0;');
  assert.notEqual(shared,heterogeneous);
  assert.equal(planFor(shared),null);
  const missing = heterogeneous.replace('vA = vA + 1;', '');
  assert.equal(planFor(missing),null);
});

test('small folded groups and flat models do not trigger automatic slicing',()=>{
  for (const id of ['042-PatP46','296-NoTimer152','046-Het6']) {
    assert.equal(planFor(readFileSync(__dirname+'/../benchmarks/prove/models/'+id+'.dpp','utf8'),120000),null);
  }
});

test('a locally written variable can still violate its invariant',()=>{
  const bug = heterogeneous.replace('vA = vA + 1;', 'vA = MAXA + 1;');
  assert.equal(planFor(bug),'slice');
  const result = require('@stateprove/dpp').proveDpp(bug,{timeoutMs:60000});
  assert.equal(result.result,'FAILS');
  assert.equal(result.replay.length,2);
  assert.equal(result.replay.at(-1).ok,false);
});

test('automatic slices can borrow time without consuming the certificate reserve',t=>{
  const m = modelOf(heterogeneous);
  const {run} = require('../packages/core/src/compose-slice.cjs').make({});
  let now = 100000;
  t.mock.method(Date,'now',()=>now);
  const deadlines = [];
  const opts = {
    deadline:now+32000,
    encoder:()=>({}),
    ic3prove:(_e,_m,opts)=>{
      deadlines.push(opts.deadline);
      now += 1500;
      return {result:'UNKNOWN'};
    }
  };
  run(m,{}, {...opts,autoSlice:true});
  assert.equal(deadlines[0],102000);
  assert.equal(deadlines.at(-1),116000);
  assert.equal(deadlines.length,11);
  now = 100000;
  deadlines.length = 0;
  run(m,{},opts);
  assert.equal(deadlines[0],100000+16000/30);
});

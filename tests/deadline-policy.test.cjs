'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const {createMachine}=require('xstate');
const {exploreDeadlineRaces}=require('@stateprove/xstate');
const {proveParallelAuto,proveParallel}=require('@stateprove/core');
const {protocol,replay}=require('../benchmarks/deadlines/parallel.cjs');
const request=require('../examples/xstate-request.cjs');

test('replay before, at and after timeout and preserve incomplete scope',()=>{
  const opts={events:[],timeStepMs:1,invokeOutcomes:{request:[{output:1}]},invariant:s=>s.value!=='timeout'};
  const sweep={ids:['request'],deadlineMs:200};
  const r=exploreDeadlineRaces(request,opts,sweep);
  assert.equal(r.violations,2);
  const stall=exploreDeadlineRaces(request,opts,{...sweep,includeStalls:true}).scenarios.at(-1);
  assert.equal(stall.delays.request,null);
  assert.equal(stall.report.result,'FAILS');
  assert.equal(stall.report.replays.trace.matched,true);
  assert.deepEqual(r.scenarios.filter(s=>s.report.result==='FAILS').map(s=>s.delays.request),[200,201]);
  for(const s of r.scenarios.filter(s=>s.report.result==='FAILS')) assert.equal(s.report.replays.trace.matched,true);
  assert.equal(exploreDeadlineRaces(request,{...opts,invariant:()=>true},{...sweep,maxScenarios:1}).result,'UNKNOWN');
  assert.throws(()=>exploreDeadlineRaces(request,opts,{...sweep,ids:['missing']}));
  assert.throws(()=>exploreDeadlineRaces(request,opts,{...sweep,deadlineMs:1}));
});

test('both callback orders are possible on a tied tick',()=>{
  const m=createMachine({initial:'waiting',states:{
    waiting:{invoke:['a','b'].map(id=>({id,src:'fetch',onDone:id}))},
    a:{type:'final'},b:{type:'final'}}});
  for(const blocked of ['a','b']) {
    const r=exploreDeadlineRaces(m,{events:[],timeStepMs:1,invokeOutcomes:{a:[{output:1}],b:[{output:2}]},
      invariant:s=>s.value!==blocked},{ids:['a','b'],deadlineMs:10});
    assert.equal(r.total,9);
    assert.equal(r.scenarios[0].report.result,'FAILS');
    assert.equal(r.violations,6);
  }
});

test('auto matches the explicit product and replays complete and overlapping barriers',()=>{
  for(const partial of [false,true]) for(const bug of [false,true]) {
    const [machines,opts]=protocol(5,bug,partial);
    const r=proveParallelAuto(machines,{...opts,maxStates:64});
    assert.equal(r.attempts[0].reason,partial?'overlapping-barriers':'barrier-cohort');
    assert.equal(r.result,proveParallel(machines,{...opts,decompose:false}).result);
    if(bug) replay(machines,r.trace);
    assert.equal(proveParallelAuto(machines,{...opts,por:false}).attempts[0].reason,'finite-options');
  }
});

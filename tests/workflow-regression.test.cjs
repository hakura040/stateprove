'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const api=require('@stateprove/xstate');
const {cases,make}=require('../benchmarks/workflows/models.cjs');
const {createMachine}=require('xstate');

function fixture(machine,options) {
  const model=api.xstateToIR(machine,options);
  const r=api.proveXState(machine,{...options,replayOnActor:true});
  assert.equal(r.actorReplay.failed,true);
  return {steps:r.replay,eventParameters:options.eventParameters,
    expected:model.states.filter(s=>s.invariant).map(s=>[s.name,s.invariant])};
}

test('nine real actors reproduce the defect and accept the repair',()=>{
  for (const name of Object.keys(cases)) {
    const {machine,options}=make(name);
    const example=fixture(machine,options);
    assert.throws(()=>api.runActorRegression(machine,example),/INVARIANT_VIOLATION/);
    api.runActorRegression(make(name,true).machine,example);
  }
});

test('removing the assertion, rejecting a prefix or tampering with arguments cannot turn the test green',()=>{
  const {machine,options}=make('balance');
  const f=fixture(machine,options);
  const root=machine.config;
  assert.throws(()=>api.runActorRegression(createMachine({...root,meta:{}}),f),/INVARIANT_CHANGED/);
  const idle={on:{OPEN:{target:'active',guard:({context})=>context.balance<0}}};
  const disabled=createMachine({...root,states:{...root.states,idle}});
  assert.throws(()=>api.runActorRegression(disabled,f),/REJECTED_STEP/);
  assert.throws(()=>api.runActorRegression(machine,{...f,steps:[...f.steps,{op:'unknown'}]}),/INVALID_TRACE/);
  f.steps.at(-1).args.type='OPEN';
  assert.throws(()=>api.runActorRegression(machine,f),/INVALID_ARGUMENTS/);
});

test('generated node:test is executable and rejects the original implementation',()=>{
  require('../benchmarks/workflows/regressions.cjs').check('node',['balance']);
});

test('timer regression checks intermediate deadlines',()=>{
  const m=createMachine({id:'Timer',context:{},initial:'start',states:{
    start:{after:{5:'invalid'}},invalid:{meta:{invariant:'false'},after:{5:'end'}},end:{}
  }});
  assert.throws(()=>api.runActorRegression(m,{steps:[{op:'start'},{op:'advance',d:20}]}),/INVARIANT_VIOLATION/);
});

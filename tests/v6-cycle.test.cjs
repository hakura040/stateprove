'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const v=require('@stateprove/xstate/v6.cjs');
const {runtime:x,model,options,actorInvariant}=require('../examples/v6/child-deadline.cjs');
const toggle=x.createMachine({initial:'a',states:{
  a:{on:{NEXT:{target:'b'}}},b:{on:{NEXT:{target:'a'},OK:{target:'done'}}},done:{}
}});
const done=s=>s.value==='done';
const opts={events:[{type:'NEXT'}]};
const copy=r=>JSON.parse(JSON.stringify(r));

test('delivery deadline includes the boundary and expires only on the next tick',()=>{
  const input=(min,max)=>({...options,deliveries:[{...options.deliveries[0],notBeforeMs:min,notAfterMs:max}]});
  const run=o=>v.exploreSystem(x,model,o);
  assert.equal(run(input(5,5)).result,'BOUNDED');
  assert.equal(run(input(10,10)).code,'INVARIANT_VIOLATION');
  const o={...input(5,5),requireDelivery:true};
  const r=run(o);
  assert.equal(r.blocked[0].reason,'EXPIRED');
  assert.equal(r.blocked[0].now,10);
  assert.equal(v.replay(x,model,o,r.trace,{system:true,actorInvariant}).mode,'ACTOR');
  for (const deadline of [null,-5,0,7,15]) assert.equal(run(input(5,deadline)).reason,'INVALID_DELIVERY_DEADLINE');
  assert.equal(run({...input(0,5),untilMs:undefined}).result,'UNKNOWN');
});
test('cycle replay rejects a changed goal, tampered edges, open loops and exhausted budgets',()=>{
  const f=['F',done],r=copy(v.ltl(x,toggle,opts,f));
  const check=(w,formula=f,o=opts)=>v.replayCycle(x,toggle,o,w,formula);
  assert.equal(check(r).confirmed,true);
  assert.equal(check(r,['F',()=>true]).reason,'VERDICT_MISMATCH');
  assert.equal(check({...r,loop:r.loop.slice(0,1)}).reason,'OPEN_CYCLE');
  assert.equal(check({...r,loop:[]}).reason,'INVALID_CYCLE');
  assert.equal(check({...r,loop:[{kind:'stutter'}]}).reason,'INVALID_STEP');
  assert.equal(check(r,f,{...opts,maxStates:1}).reason,'LIMIT');
  const input={events:[...opts.events,{type:'OK'}]};
  const action=({state,op})=>state.value==='b' && op.event.type==='OK';
  assert.equal(check(r,f,{...input,fairness:[{kind:'weak',action}]}).confirmed,true);
  assert.equal(check(r,f,{...input,fairness:[{kind:'strong',action}]}).reason,'UNFAIR_CYCLE');
});
test('replay checks the property over both stem and loop',()=>{
  const m=x.createMachine({initial:'a',states:{a:{on:{GO:{target:'b'}}},b:{}}});
  const o={events:[{type:'GO'}]},a=s=>s.value==='a',b=s=>s.value==='b';
  for (const f of [['G',b],['GF',a],['FG',a],['response',a,done]]) {
    const r=v.ltl(x,m,o,f);
    assert.equal(v.replayCycle(x,m,o,copy(r),f).confirmed,true);
    assert.equal(v.replayCycle(x,m,o,r,['response',a,b]).confirmed,false);
  }
});
test('silence replay checks effect identity and response fairness without executing external logic',()=>{
  const pending=require('../examples/v6/pending.cjs');
  const o={events:[],responses:pending.options.responses};
  const r=copy(v.stall(x,pending.model,o));
  assert.equal(v.replayCycle(x,pending.model,o,r).confirmed,true);
  assert.equal(v.replayCycle(x,pending.model,o,{...r,effectId:'missing'}).reason,'INVALID_EFFECT');
  assert.equal(v.replayCycle(x,pending.model,{...o,responseFairness:'weak'},r).reason,'UNFAIR_CYCLE');
});
test('progress diagnosis distinguishes no input, ignored input and changing cycles',()=>{
  const run=events=>v.diagnoseProgress(x,toggle,{events},done);
  assert.equal(run([]).diagnosis,'DEADLOCK_CANDIDATE');
  const root=x.createMachine({id:'final',initial:'end',states:{end:{type:'final'}}});
  assert.equal(v.diagnoseProgress(x,{root},{events:[],system:true},()=>false).diagnosis,'TERMINATED_WITHOUT_GOAL');
  assert.equal(run([{type:'IGNORE'}]).diagnosis,'NO_PROGRESS');
  assert.equal(run(opts.events).diagnosis,'LIVELOCK_CANDIDATE');
  assert.equal(run(opts.events).confirmation.cycleSteps,2);
  assert.equal(v.diagnoseProgress(x,toggle,opts,()=>true).result,'HOLDS');
});

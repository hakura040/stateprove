'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const v=require('@stateprove/xstate/v6.cjs');
const {runtime:x,model,options,actorInvariant}=require('../examples/v6/child-deadline.cjs');
const race=require('../examples/v6/delivery-race.cjs');

test('timer wins at release time on a child and the real clock agrees',()=>{
  const r=v.exploreSystem(x,model,options);
  assert.deepEqual(r.trace.map(op=>op.time??op.address),[5,10,'order/pay']);
  const settings={system:true,actorInvariant};
  assert.deepEqual(v.replay(x,model,options,r.trace,settings),{confirmed:true,mode:'ACTOR',step:3});
  assert.equal(v.replay(x,model,options,[r.trace[2]],settings).reason,'INVALID_STEP');
  assert.equal(v.replay(x,model,options,r.trace,{...settings,actorInvariant:()=>true}).reason,'ACTOR_MISMATCH');
  for (const notBeforeMs of [-5,2,11,null,1.5]) {
    const deliveries=[{...options.deliveries[0],notBeforeMs}];
    assert.equal(v.exploreSystem(x,model,{...options,deliveries}).reason,'INVALID_DELIVERY_TIME');
  }
  assert.equal(v.exploreSystem(x,model,{...options,untilMs:undefined}).reason,'INVALID_DELIVERY_TIME');
  assert.equal(v.reduceDeliveries(x,model,options).reason,'DELIVERY_BATCH_ONLY');
});
test('live tree verifies the stopped recipients after a child send and parent close',()=>{
  const r=v.reduceDeliveries(x,race.model,race.options);
  assert.equal(r.trace[0].address,'checkout/payment');
  const actual=v.replay(x,race.model,race.options,r.trace,{system:true,actorInvariant:()=>true});
  assert.equal(actual.mode,'ACTOR');
  assert.deepEqual(actual.blocked,r.blocked);
  const tampered=structuredClone(r.trace);
  tampered[0].incarnation='999';
  assert.equal(v.replay(x,race.model,race.options,tampered,{system:true,actorInvariant:()=>true}).reason,'INVALID_STEP');
});
test('per-request fairness permits silence only when no response is enabled',()=>{
  const {model,options:o}=require('../examples/v6/pending.cjs');
  const opts={events:[],responses:o.responses};
  for (const responseFairness of ['weak','strong']) {
    assert.equal(v.stall(x,model,{...opts,responseFairness}).result,'HOLDS');
    const r=v.stall(x,model,{...opts,responseFairness,responses:()=>[]});
    assert.equal(r.code,'PERMANENT_WAIT');
    assert.deepEqual(r.loop,[{kind:'silence'}]);
  }
  assert.equal(v.stall(x,model,{...opts,responseFairness:'always'}).reason,'INVALID_RESPONSE_FAIRNESS');
  assert.equal(v.stall(x,model,opts).code,'PERMANENT_WAIT');
  assert.equal(v.replay(x,model,o,[],{system:true,actorInvariant:()=>true}).reason,'MODEL_REPLAY_ONLY');
});
test('diamond checks reuse each first step only at the current prefix',()=>{
  let calls=0;
  const runtime={...x,systemTransition(...args){calls++;return x.systemTransition(...args);}};
  const deliveries=Array.from({length:5},(_,i)=>({...race.options.deliveries[0],event:{type:'ACK',id:i}}));
  const opts={events:[],deliveries,invariant:()=>true};
  const r=v.dependencies(runtime,race.model,opts);
  assert.equal(r.pairs.length,10);
  assert.equal(calls,5+2*10);
  assert.equal(v.reduceDeliveries(x,race.model,opts).result,v.exploreSystem(x,race.model,opts).result);
});
test('a payment response does not discharge a pending inventory effect',()=>{
  let calls=0;
  const invoke=['pay','stock'].map(id=>({id,src:x.createAsyncLogic({id,run:async()=>{calls++;}})}));
  const model={root:x.createMachine({id:'order',initial:'waiting',states:{waiting:{invoke}}})};
  const effects=Object.values(x.initialSystemTransition(model)[0].externalEffects);
  const inventory=effects.find(e=>e.source['@actor']==='order/stock');
  const responses=()=>[{kind:'resolve',data:true}];
  const opts={events:[],responseFairness:'weak',responses};
  assert.equal(v.stall(x,model,opts).result,'HOLDS');
  const r=v.stall(x,model,{...opts,responses:e=>e.id===inventory.id?[]:responses()});
  assert.equal(r.effectId,inventory.id);
  assert.equal(r.trace[0].address,'order/pay');
  assert.equal(r.code,'PERMANENT_WAIT');
  assert.equal(calls,0);
});

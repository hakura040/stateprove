'use strict';
const test=require('node:test'),assert=require('node:assert/strict');
const v=require('@stateprove/xstate/v6.cjs');
const {checkout}=require('../examples/v6/late-payment.cjs');
for (const [name,config,expected] of [
  ['cancel',{cancelBug:true},[0,2]],
  ['retry',{},[0,1,2]],
  ['duplicate',{repair:true,deduplicate:false},[0,1,3,4]]
]) test('checkout '+name+' reproduces on live actors',()=>{
  const {runtime:x,model:m,options:o,actorInvariant}=checkout(config);
  const r=v.exploreSystem(x,m,o);
  assert.equal(r.result,'FAILS');
  assert.deepEqual(r.trace.map(t=>t.delivery),expected);
  assert.deepEqual(v.replay(x,m,o,r.trace,{system:true,actorInvariant}),
    {confirmed:true,mode:'ACTOR',step:expected.length});
  assert.equal(v.replay(x,m,o,r.trace.slice(1),{system:true}).reason,'INVALID_STEP');
  const p=v.reduceDeliveries(x,m,{...o,symmetry:true});
  assert.equal(p.result,'FAILS');
  assert.ok(v.replay(x,m,o,p.trace,{system:true,actorInvariant}).confirmed);
});
test('checkout checks generation and idempotency',()=>{
  const {runtime:x,model:m,options:o}=checkout({repair:true});
  assert.equal(v.exploreSystem(x,m,o).result,'EXHAUSTED');
  for (const symmetry of [true,false])
    assert.equal(v.reduceDeliveries(x,m,{...o,symmetry}).result,'EXHAUSTED');
});
test('invalid or impossible dependencies cannot pass',()=>{
  const {runtime:x,model:m,options:o}=checkout();
  const run=(a,b)=>v.exploreSystem(x,m,{...o,...(a.notBeforeMs?{untilMs:6}:{}),deliveries:[{...o.deliveries[0],...a},{...o.deliveries[1],...b}]});
  for (const afterDeliveries of [null,1,[1],[-1],[2],[0,0],[0.5]])
    assert.equal(run({},{afterDeliveries}).reason,'INVALID_DELIVERY_ORDER');
  assert.equal(run({afterDeliveries:[1]},{}).reason,'CYCLIC_DELIVERY_ORDER');
  assert.equal(run({afterDeliveries:[1]},{afterDeliveries:[]}).result,'EXHAUSTED');
  assert.equal(run({notBeforeMs:5},{notAfterMs:4}).reason,'IMPOSSIBLE_DELIVERY_WINDOW');
});
test('identical sends can unlock different successors',()=>{
  const {runtime:x}=checkout();
  const root=x.createMachine({id:'r',initial:'start',states:{
    start:{on:{A:{target:'one'}}},one:{on:{A:{target:'two'},B:{target:'bad'}}},two:{},bad:{}
  }});
  const [s]=x.initialSystemTransition({root});
  const deliveries=['A','A','B'].map(type=>({address:s.root,incarnation:s.actors[s.root].incarnation,event:{type}}));
  const o={events:[],deliveries,invariant:t=>t.actors[t.root].snapshot.value!=='bad'};
  deliveries[2].afterDeliveries=[1];
  for (const r of [v.exploreSystem(x,{root},o),v.reduceDeliveries(x,{root},{...o,symmetry:true})])
    assert.deepEqual(r.trace.map(t=>t.delivery),[1,2]);
  deliveries[2].afterDeliveries=[0,1];
  assert.equal(v.reduceDeliveries(x,{root},{...o,symmetry:true}).result,'EXHAUSTED');
});

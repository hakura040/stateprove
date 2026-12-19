'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const v=require('@stateprove/xstate/v6.cjs');
const race=require('../examples/v6/refund-race.cjs');
const stock=require('../examples/v6/stock-payment.cjs');
const closing=require('../examples/v6/delivery-race.cjs');

function check(f,extra={}) {
  const {runtime,model,options,actorInvariant}=f;
  const input={...options,...extra};
  const full=v.exploreSystem(runtime,model,input);
  const r=v.dporDeliveries(runtime,model,input);
  assert.equal(r.result,full.result,r.reason);
  if (r.result==='FAILS') {
    const replay=v.replay(runtime,model,input,r.trace,{system:true,actorInvariant});
    assert.ok(replay.confirmed,replay.reason);
    if (actorInvariant) assert.equal(replay.mode,'ACTOR');
    assert.deepEqual(replay.blocked,r.blocked);
  }
  return r;
}
test('a dynamic reversal exposes a stale read through the shared ledger',()=>{
  const r=check(race);
  assert.ok(r.backtracks>0);
  assert.deepEqual(r.trace.map(t=>t.delivery),[0,2,1,3]);
  assert.equal(check(race.race({atomic:true})).result,'EXHAUSTED');
  assert.equal(check(race.race({keys:['A','B']})).result,'EXHAUSTED');
});
test('commuting endpoints cannot hide an unsafe intermediate state',()=>{
  assert.deepEqual(check(stock).trace.map(t=>t.delivery),[1]);
  for(const symmetry of [false,true]) {
    assert.equal(check(stock.order({copies:2}),{symmetry}).result,'FAILS');
    assert.equal(check(stock.order({copies:2,repair:true}),{symmetry}).result,'EXHAUSTED');
  }
  assert.equal(check(closing).code,'UNDELIVERABLE');
});
test('limits and unsupported schedules stay inconclusive',()=>{
  const {runtime,model,options}=race;
  for(const extra of [{maxDepth:0},{maxStates:1},{maxDepth:3},{untilMs:1},
    {events:[{type:'A'}]},{fairness:[]},{symmetry:1}]) {
    assert.equal(v.dporDeliveries(runtime,model,{...options,...extra}).result,'UNKNOWN');
  }
  assert.equal(v.dporDeliveries(runtime,model,{...options,deliveries:[]}).result,'EXHAUSTED');
});
test('order constraints and actor replacement retain concrete witnesses',()=>{
  for(const f of ['refund-restart','transfer-recovery','transfer-skip','late-payment'])
    for(const symmetry of [false,true]) assert.equal(check(require('../examples/v6/'+f+'.cjs'),{symmetry}).result,'FAILS');
});
test('reverse a conflict before exploring an unrelated pending delivery',()=>{
  const x=race.runtime;
  const root=x.createMachine({id:'r',initial:'open',states:{
    open:{on:{A:{target:'safe'},B:{target:'bad'}}},safe:{},bad:{}
  }});
  const [s]=x.initialSystemTransition({root});
  const deliveries=['A','IGNORE','B'].map(type=>({
    address:s.root,incarnation:s.actors[s.root].incarnation,event:{type}
  }));
  const actorInvariant=t=>t.value!=='bad';
  const options={events:[],deliveries,invariant:t=>actorInvariant(t.actors[t.root].snapshot)};
  const r=check({runtime:x,model:{root},options,actorInvariant});
  assert.equal(r.backtracks,1);
  assert.deepEqual(r.trace.map(t=>t.delivery),[2]);
  assert.deepEqual(v.reduceDeliveries(x,{root},options).trace.map(t=>t.delivery),[1,2]);
});

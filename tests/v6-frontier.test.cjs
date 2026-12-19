'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const x=require('xstate-v6');
const v=require('@stateprove/xstate/v6.cjs');

function batch(count) {
  const root=x.createMachine({id:'counter',initial:'active',context:{n:0},states:{
    active:{on:{ADD:({context})=>({context:{n:context.n+1}}),POLL:{}}}
  }});
  const [start]=x.initialSystemTransition({root});
  const deliveries=Array.from({length:count},()=>({
    address:start.root,incarnation:start.actors[start.root].incarnation,event:{type:'ADD'}
  }));
  return {model:{root},options:{events:[],deliveries,invariant:()=>true}};
}

test('layer-local keys preserve subset counts, limits and deep live witnesses',()=>{
  const {model,options}=batch(7);
  const full=v.exploreSystem(x,model,{...options,maxStates:128});
  assert.equal(full.result,'EXHAUSTED');
  assert.equal(full.states,128);
  assert.equal(full.transitions,448);
  for(const limit of [{maxStates:127},{maxDepth:6}])
    assert.equal(v.exploreSystem(x,model,{...options,...limit}).code,'LIMIT');
  const actorInvariant=s=>s.context.n<7;
  options.invariant=s=>actorInvariant(s.actors[s.root].snapshot);
  const r=v.exploreSystem(x,model,options);
  assert.equal(r.result,'FAILS');
  assert.deepEqual(r.trace.map(o=>o.delivery),[0,1,2,3,4,5,6]);
  assert.deepEqual(v.replay(x,model,options,r.trace,{system:true,actorInvariant}),
    {confirmed:true,mode:'ACTOR',step:7});
});

test('repeatable inputs preserve observable system counters and single-machine cycles',()=>{
  const {model,options}=batch(3);
  const events=[{type:'POLL'}];
  const r=v.exploreSystem(x,model,{...options,events,invariant:s=>s.counters.sequence<4});
  assert.equal(r.result,'FAILS');
  assert.equal(r.trace.length,4);
  const single=v.explore(x,model.root,{events,invariant:()=>true,maxStates:1});
  assert.equal(single.result,'EXHAUSTED');
  assert.equal(single.states,1);
});

test('different orders with identical pending deliveries can reach different states',()=>{
  const {runtime,model,options}=require('../examples/v6/refund-race.cjs').race();
  const r=v.exploreSystem(runtime,model,options);
  assert.equal(r.result,'FAILS');
  assert.deepEqual(r.trace.map(t=>t.delivery),[0,2,1,3]);
});

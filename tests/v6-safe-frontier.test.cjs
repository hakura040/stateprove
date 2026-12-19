'use strict';
const test=require('node:test'),assert=require('node:assert/strict');
const x=require('xstate-v6'),v=require('@stateprove/xstate/v6.cjs');
const {fixture,measure}=require('../benchmarks/v6-safe-frontier.cjs');
function compare(model,options) {
  const actual=v.exploreSystem(x,model,options);
  assert.deepEqual(actual,v.exploreSystem(x,model,{...options,reuseSteps:false}));
  return actual;
}
test('all subsets are still checked even when runtime steps can be shared',()=>{
  for (const name of ['refund','inventory','clients']) {
    const r=measure(name,6);
    assert.equal(r.states,64);
    assert.equal(r.edges,192);
    if (name!=='clients') assert.ok(r.calls<r.edges);
    const {model,options}=fixture(name,6);
    const full=compare(model,options);
    assert.equal(full.result,'EXHAUSTED');
    for (const limits of [{maxStates:63},{maxDepth:5},{maxFrontier:full.peakFrontier-1}])
      assert.equal(compare(model,{...options,...limits}).result,'UNKNOWN');
  }
});
test('different payloads, same pending set and different state preserve exact trace and live replay',()=>{
  const root=x.createMachine({id:'order',initial:'open',context:{n:0},states:{
    open:{on:{ADD:({context,event})=>({context:{n:(context.n*2+event.value)%11}})}}
  }});
  const model={root},[s]=x.initialSystemTransition(model);
  const deliveries=[0,0,1,2,0,1].map((value,i)=>({address:s.root,
    incarnation:s.actors[s.root].incarnation,event:{type:'ADD',value},
    ...(i===5?{afterDeliveries:[0,2]}:{})}));
  for (let bad=1;bad<=11;bad++) {
    const actorInvariant=t=>t.context.n!==bad;
    const options={events:[],deliveries,maxStates:5000,invariant:t=>actorInvariant(t.actors[t.root].snapshot)};
    const r=compare(model,options);
    assert.equal(r.result,bad===11?'EXHAUSTED':'FAILS');
    if (r.trace) assert.ok(v.replay(x,model,options,r.trace,{system:true,actorInvariant}).confirmed);
  }
});
test('pending masks and array fallback agree at the boundary',()=>{
  const {model,options}=fixture('refund',5);
  for (const n of [29,30,31,32,33]) {
    const deliveries=Array.from({length:n},(_,i)=>({...options.deliveries[0],
      ...(i?{afterDeliveries:[i-1]}:{})}));
    const r=compare(model,{...options,deliveries,maxStates:100,requireDelivery:true});
    assert.equal(r.states,n+1);
    assert.equal(r.result,'EXHAUSTED');
  }
});

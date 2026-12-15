'use strict';
const assert=require('node:assert/strict');
const x=require('xstate-v6');
const v=require('@stateprove/xstate/v6.cjs');
const root=x.createMachine({id:'stock',initial:'open',context:{units:0},states:{
  open:{on:{ADD:({context})=>({context:{units:context.units+1}})}}
}});
const model={root};
const {incarnation}=x.initialSystemTransition(model)[0].actors.stock;
for (const distinct of [false,true]) for (const count of [4,6,8]) {
  const deliveries=Array.from({length:count},(_,i)=>({
    address:'stock',incarnation,event:{type:'ADD',sku:distinct?i:0}
  }));
  const opts={events:[],deliveries,invariant:s=>s.actors.stock.snapshot.context.units<=count};
  for (const mode of ['full','sleep','sleep+symmetry']) {
    const run=mode==='full'?v.exploreSystem:v.reduceDeliveries;
    const input={...opts,symmetry:mode==='sleep+symmetry'};
    const start=performance.now();
    const {result,states,transitions,diamonds=0,symmetric=0}=run(x,model,input);
    const ms=+(performance.now()-start).toFixed(2);
    assert.equal(result,'EXHAUSTED');
    assert.equal(states,!distinct && input.symmetry?count+1:2**count);
    console.log(JSON.stringify({distinct,count,mode,states,transitions,diamonds,symmetric,ms}));
    const unsafe={...input,invariant:s=>s.actors.stock.snapshot.context.units<count};
    const failure=run(x,model,unsafe);
    assert.equal(failure.result,'FAILS');
    assert.equal(failure.trace.length,count);
    assert.ok(v.replay(x,model,unsafe,failure.trace,{system:true}).confirmed);
  }
}

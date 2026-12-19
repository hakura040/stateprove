'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const x=require('xstate-v6');
const v=require('@stateprove/xstate/v6.cjs');
const methods=[v.reduceDeliveries,v.dporDeliveries];
function fixture(n,change) {
  const root=x.createMachine({id:'stock',initial:'open',context:{units:0},states:{
    open:{on:{ADD:({context,event})=>({context:{units:change(context.units,event.i)}})}}
  }});
  const model={root};
  const {incarnation}=x.initialSystemTransition(model)[0].actors.stock;
  const deliveries=Array.from({length:n},(_,i)=>({address:'stock',incarnation,event:{type:'ADD',i}}));
  return {model,options:{events:[],deliveries,invariant:s=>s.actors.stock.snapshot.context.units<=n}};
}
test('different pending sets reuse only the same local pair verdict',()=>{
  const {model,options}=fixture(7,n=>n+1);
  for (const run of methods) {
    const r=run(x,model,options);
    assert.equal(r.result,'EXHAUSTED');
    assert.ok(r.pairCacheHits>0 && r.pairCacheHits<r.diamonds);
    assert.equal(run(x,model,{...options,maxDepth:1}).result,'UNKNOWN');
    assert.equal(run(x,model,{...options,maxStates:1}).result,'UNKNOWN');
  }
});
test('state-dependent conflicts match BFS, including witnesses at intermediate prefixes',()=>{
  for (let seed=0;seed<12;seed++) {
    const {model,options}=fixture(5,(n,i)=>n<2?n+1:(n*(i+1)+seed+i)%9);
    for (const bad of [3,5,8,10]) {
      const input={...options,invariant:s=>s.actors.stock.snapshot.context.units!==bad};
      const full=v.exploreSystem(x,model,input);
      assert.notEqual(full.result,'UNKNOWN');
      for (const run of methods) {
        const result=run(x,model,input);
        assert.equal(result.result,full.result);
        if (result.result==='FAILS') assert.ok(v.replay(x,model,input,result.trace,{system:true}).confirmed);
      }
    }
  }
});
test('automatic selection distinguishes payloads and preserves required delivery order',()=>{
  const {model,options}=fixture(6,n=>n+1);
  assert.equal(v.exploreSystem(x,model,{...options,strategy:'auto'}).selection.method,'bfs');
  const same=options.deliveries.map(()=>({...options.deliveries[0]}));
  const reduced=v.exploreSystem(x,model,{...options,deliveries:same,strategy:'auto'});
  assert.equal(reduced.selection.method,'por-symmetry');
  assert.equal(reduced.states,7);
  const ordered=same.map((d,i)=>({...d,afterDeliveries:i?[i-1]:[]}));
  assert.equal(v.exploreSystem(x,model,{...options,deliveries:ordered,strategy:'auto'}).selection.method,'bfs');
});

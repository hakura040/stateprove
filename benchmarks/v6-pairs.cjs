'use strict';
// Optional comparison module must be from a trusted checkout.
const assert=require('node:assert/strict');
const x=require('xstate-v6');
const v=require('@stateprove/xstate/v6.cjs');
const base=process.argv[2]?require(require('node:path').resolve(process.argv[2])):null;
const runs=7;
const root=x.createMachine({id:'stock',initial:'open',context:{units:0},states:{
  open:{on:{ADD:({context})=>({context:{units:context.units+1}})}}
}});
const model={root};
const {incarnation}=x.initialSystemTransition(model)[0].actors.stock;
for (const distinct of [false,true]) {
  const deliveries=Array.from({length:8},(_,i)=>({address:'stock',incarnation,event:{type:'ADD',sku:distinct?i:0}}));
  const opts={events:[],deliveries,invariant:s=>s.actors.stock.snapshot.context.units<=8};
  const jobs=[
    ['full',v.exploreSystem,opts],
    ['sleep',v.reduceDeliveries,opts],
    ['dpor',v.dporDeliveries,opts],
    ['auto',v.exploreSystem,{...opts,strategy:'auto'}]
  ];
  if (base) jobs.push(['baselineSleep',base.reduceDeliveries,opts]);
  const samples=new Map(jobs.map(([name])=>[name,[]]));
  for (let i=0;i<=runs;i++) {
    for (const [name,run,input] of jobs) {
      const start=performance.now();
      const r=run(x,model,input);
      const ms=performance.now()-start;
      assert.equal(r.result,'EXHAUSTED',r.reason);
      if (i) samples.get(name).push(ms);
      if (i===runs) {
        const median=samples.get(name).sort((a,b)=>a-b)[Math.floor(runs/2)];
        const unsafe={...input,invariant:s=>s.actors.stock.snapshot.context.units<8};
        const fail=run(x,model,unsafe);
        assert.equal(fail.result,'FAILS');
        assert.ok(v.replay(x,model,unsafe,fail.trace,{system:true}).confirmed);
        console.log(JSON.stringify({distinct,name,medianMs:+median.toFixed(2),states:r.states,
          pairs:r.diamonds,hits:r.pairCacheHits,method:r.selection?.method}));
      }
    }
    jobs.push(jobs.shift());
  }
}

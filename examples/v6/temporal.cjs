'use strict';
// Run with node examples/v6/temporal.cjs. All effects stay in the model.
const assert=require('node:assert/strict');
const x=require('xstate-v6');
const v=require('@stateprove/xstate/v6.cjs');

const order=x.createMachine({initial:'reserved',states:{
  reserved:{on:{SHIP:{target:'shipped'}}},shipped:{}
}});
const shipped=s=>s.value==='shipped';
const input={events:[{type:'SHIP'},{type:'POLL'}]};
const reachable=v.ctl(x,order,input,['AG',['EF',shipped]]);
const progress=v.ltl(x,order,input,['F',shipped]);
const fair=v.ltl(x,order,{...input,fairness:[
  {kind:'weak',action:({op})=>op.event?.type==='SHIP'}
]},['F',shipped]);
assert.equal(reachable.result,'HOLDS');
assert.equal(progress.result,'FAILS');
assert.equal(fair.result,'HOLDS');
console.log('shipping',{reachable,progress,fair});

const payment=require('./pending.cjs');
const stall=v.stall(x,payment.model,{events:[],responses:payment.options.responses});
assert.equal(stall.code,'PERMANENT_WAIT');
console.log('payment',stall);

const root=x.createMachine({id:'warehouse',initial:'open',context:{stock:1},states:{
  open:{on:{RESERVE:({context})=>({context:{stock:context.stock-1}})}}
}});
const {incarnation}=x.initialSystemTransition({root})[0].actors.warehouse;
const options={events:[],symmetry:true,invariant:s=>s.actors.warehouse.snapshot.context.stock>=0,
  deliveries:['AUDIT','RESERVE','RESERVE'].map(type=>({address:'warehouse',incarnation,event:{type}}))};
const failure=v.reduceDeliveries(x,{root},options);
assert.equal(failure.result,'FAILS');
const shortest=v.minimize(x,{root},options,failure.trace,{system:true});
assert.deepEqual(shortest.trace.map(op=>op.event.type),['RESERVE','RESERVE']);
console.log('stock',shortest);

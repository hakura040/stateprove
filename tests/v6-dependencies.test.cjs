'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const v=require('@stateprove/xstate/v6.cjs');
const race=require('../examples/v6/refund-race.cjs');
const close=require('../examples/v6/delivery-race.cjs');
const stock=require('../examples/v6/stock-payment.cjs');
const inspect=({runtime,model,options},prefix)=>v.dependencies(runtime,model,options,prefix);

test('a sibling read conflicts with a commit via the parent ledger',()=>{
  const initial=inspect(race);
  assert.deepEqual(initial.enabled,[0,2]);
  assert.equal(initial.pairs[0].reason,'COMMUTES');
  const next=inspect(race,[0]);
  assert.deepEqual(next.pairs,[{left:1,right:2,independent:false,
    reason:'DIFFERENT_STATE',changedActors:['ledger/right']}]);
  assert.equal(inspect(race.race({keys:['A','B']}),[0]).pairs[0].independent,true);
  assert.equal(inspect(race,[2]).pairs[0].changedActors[0],'ledger/left');
  assert.equal(inspect(race,[0,2,1,3]).currentViolation,'INVARIANT_VIOLATION');
});

test('equal endpoints can have unsafe prefixes and disabled inputs are distinct',()=>{
  const r=inspect(stock);
  assert.equal(r.pairs[0].independent,true);
  assert.deepEqual(r.violations,[{delivery:1,code:'INVARIANT_VIOLATION'}]);
  assert.equal(inspect(stock,[1]).currentViolation,'INVARIANT_VIOLATION');
  const c=inspect(close);
  assert.deepEqual(c.pairs.map(p=>p.reason),['COMMUTES','DISABLED','DISABLED']);
  assert.deepEqual(c.violations,[{delivery:2,code:'UNDELIVERABLE'}]);
  assert.deepEqual(inspect(close,[2]).enabled,[]);
});

test('prefix validation enforces prerequisites, availability and one-shot indices',()=>{
  for(const prefix of [[1],[0,0],[-1],['0'],[4],null,{}])
    assert.equal(inspect(race,prefix).reason,'INVALID_DELIVERY_PREFIX');
  assert.equal(inspect(close,[2,0]).reason,'INVALID_DELIVERY_PREFIX');
});

test('duplicate pair work is shared without merging delivery indices or payloads',()=>{
  let calls=0;
  const {model,options,runtime:x}=stock.order({copies:4});
  const runtime={...x,systemTransition(...args){calls++;return x.systemTransition(...args);}};
  const r=v.dependencies(runtime,model,options);
  assert.equal(r.pairs.length,28);
  assert.equal(calls,8+2*3);
  assert.deepEqual(r.violations.map(v=>v.delivery),[4,5,6,7]);
  const reduced=v.reduceDeliveries(runtime,model,options);
  assert.equal(reduced.result,'FAILS');
  assert.ok(v.replay(runtime,model,options,reduced.trace,{system:true}).confirmed);
});

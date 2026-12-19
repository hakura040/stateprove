'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const v=require('@stateprove/xstate/v6.cjs');
const {order}=require('../examples/v6/stock-payment.cjs');
const {runtime,model,options}=order({copies:4,repair:true});
const run=extra=>v.exploreSystem(runtime,model,{...options,...extra});
test('frontier stops auto before reduction and reports an incomplete result',()=>{
  const r=run({strategy:'auto',maxFrontier:2});
  assert.equal(r.selection.reason,'FRONTIER_BUDGET');
  assert.equal(r.selection.method,'bfs');
  assert.equal(r.result,'UNKNOWN');
  assert.equal(r.code,'FRONTIER_LIMIT');
  assert.equal(r.peakFrontier,2);
  assert.equal(r.states,3);
});
test('exact waiting capacity preserves reports and does not count duplicates',()=>{
  const baseline=run({});
  const {peakFrontier,...actual}=run({maxFrontier:10000});
  assert.equal(actual.result,'EXHAUSTED');
  assert.deepEqual(actual,baseline);
  assert.equal(run({maxFrontier:peakFrontier}).result,'EXHAUSTED');
  assert.equal(run({maxFrontier:peakFrontier-1}).code,'FRONTIER_LIMIT');
});
test('invalid budgets and initial violations',()=>{
  for (const maxFrontier of [0,-1,1.5,Infinity,null,'2'])
    assert.equal(run({maxFrontier}).reason,'INVALID_MAX_FRONTIER');
  const r=run({maxFrontier:1,invariant:()=>false});
  assert.equal(r.result,'FAILS');
  assert.deepEqual(r.trace,[]);
});
test('a chain needs only one waiting slot even with a terminal self-loop',()=>{
  const stock=runtime.createMachine({id:'stock',initial:'open',context:{units:3},states:{
    open:{on:{TAKE:({context})=>({context:{units:Math.max(0,context.units-1)}})}}
  }});
  const r=v.explore(runtime,stock,{events:[{type:'TAKE'}],invariant:s=>s.context.units>=0,maxFrontier:1});
  assert.equal(r.result,'EXHAUSTED');
  assert.equal(r.peakFrontier,1);
  assert.equal(r.states,4);
});

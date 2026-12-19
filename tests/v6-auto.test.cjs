'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const v=require('@stateprove/xstate/v6.cjs');
const {order}=require('../examples/v6/stock-payment.cjs');
function run({runtime,model,options},extra={}) {
  return v.exploreSystem(runtime,model,{...options,...extra,strategy:'auto'});
}
test('auto selects repeated callbacks and checks local independence',()=>{
  const fixture=order({copies:4,repair:true});
  const r=run(fixture);
  assert.equal(r.result,'EXHAUSTED');
  assert.equal(r.selection.method,'por-symmetry');
  assert.equal(r.selection.subsets,256);
  assert.equal(r.selection.grouped,25);
  assert.ok(r.selection.attempts[0].independent>0);
  assert.equal(r.states,25);
  assert.equal(run(fixture,{symmetry:false}).selection.method,'bfs');
  const bad=order({copies:4});
  const failure=run(bad);
  assert.equal(failure.result,'FAILS');
  assert.equal(failure.selection.restarted,false);
  assert.equal(failure.selection.method,'shallow');
  assert.equal(failure.trace.length,1);
  assert.equal(r.selection.attempts[0].probed,2);
  assert.equal(failure.code,'INVARIANT_VIOLATION');
  assert.equal(v.replay(bad.runtime,bad.model,bad.options,failure.trace,
    {system:true,actorInvariant:bad.actorInvariant}).mode,'ACTOR');
});
test('auto retains BFS for general, distinct, small or referenced inputs',()=>{
  assert.equal(run(require('../examples/v6/expiry.cjs')).selection.reason,'GENERAL_INPUT');
  assert.equal(run(order()).selection.reason,'SMALL_BATCH');
  const f=order({copies:3});
  const d=f.options.deliveries;
  assert.equal(run(f,{deliveries:d.map((op,i)=>({...op,event:{type:'OK',i}}))}).selection.reason,'LOW_SAVINGS');
  assert.equal(run(f,{deliveries:d.map((op,i)=>({...op,afterDeliveries:i?[i-1]:[]}))}).selection.method,'bfs');
  d[0].afterDeliveries=[0];
  assert.equal(run(f).reason,'INVALID_DELIVERY_ORDER');
});
test('restart from the root on limits, keeping the original bounds',()=>{
  const f=order({copies:3,repair:true});
  for (const limit of [{maxStates:2},{maxDepth:1}]) {
    const {selection,...actual}=run(f,limit);
    assert.equal(selection.restarted,true);
    assert.equal(selection.attempts[0].retryReason,'LIMIT');
    assert.deepEqual(actual,v.exploreSystem(f.runtime,f.model,{...f.options,...limit}));
    assert.equal(actual.result,'UNKNOWN');
  }
});
test('diamond overhead triggers one fresh BFS attempt',()=>{
  const f=order({copies:3});
  const d=f.options.deliveries;
  for(let i=0;i<4;i++) d.push({...d[0],event:{type:'OK',i}});
  assert.equal(run(f,{maxStates:1000}).selection.method,'shallow');
  const r=run(f,{maxStates:1000,invariant:s=>!s.actors[s.root].snapshot.context.reserved ||
    !s.actors[s.root].snapshot.context.paid});
  assert.equal(r.selection.attempts[0].retryReason,'DIAMOND_COST');
  assert.equal(r.selection.method,'bfs');
  assert.equal(r.result,'FAILS');
  assert.equal(r.trace.length,2);
});
test('single machines keep breadth first and replay mismatch restarts',()=>{
  const {runtime,model,options}=require('../examples/v6/payment.cjs');
  const {selection,...actual}=v.explore(runtime,model,{...options,strategy:'auto'});
  assert.equal(selection.reason,'SINGLE_MACHINE');
  assert.deepEqual(actual,v.explore(runtime,model,options));
  const {autoSearch}=require('../packages/xstate/v6-auto.cjs');
  const r=autoSearch(order({copies:4}).options,()=>({result:'UNKNOWN'}),
    ()=>({result:'FAILS',trace:[]}),()=>false);
  assert.equal(r.result,'UNKNOWN');
  assert.equal(r.selection.attempts[0].retryReason,'REPLAY_MISMATCH');
});
test('probe checks the root and respects both bounds',()=>{
  const f=order({copies:4});
  const root=run(f,{invariant:()=>false,maxDepth:0,maxStates:1});
  assert.equal(root.selection.method,'shallow');
  assert.deepEqual(root.trace,[]);
  for (const limit of [{maxDepth:0},{maxStates:1}]) {
    const r=run(f,limit);
    assert.equal(r.result,'UNKNOWN');
    assert.equal(r.selection.attempts[0].probed,0);
  }
});
test('estimate counts only initially eligible groups and avoids costly pairs',()=>{
  const f=order({copies:3,repair:true});
  const d=f.options.deliveries;
  for(let i=0;i<3;i++) d.push({...d[0],event:{type:'OK',i}});
  const r=run(f);
  assert.equal(r.selection.reason,'HIGH_PAIR_COST');
  assert.equal(r.selection.width,5);
  assert.equal(r.selection.pairs,10);
  assert.equal(r.result,'EXHAUSTED');
  const late=require('../examples/v6/late-payment.cjs').checkout({copies:6,repair:true});
  const delayed=run(late);
  assert.equal(delayed.selection.width,1);
  assert.equal(delayed.selection.pairs,0);
  assert.equal(delayed.result,'EXHAUSTED');
});
test('unconfirmed shallow witness cannot escape or start another reduction',()=>{
  const {autoSearch}=require('../packages/xstate/v6-auto.cjs');
  const result=autoSearch(order({copies:4}).options,()=>({result:'UNKNOWN'}),
    ()=>assert.fail('unexpected reduction'),()=>false,()=>({witness:{result:'FAILS',trace:[]}}));
  assert.equal(result.result,'UNKNOWN');
  assert.equal(result.selection.restarted,true);
});

'use strict';
const test=require('node:test'),assert=require('node:assert/strict');
const v=require('@stateprove/xstate/v6.cjs');
const {runtime:x,model,options:o,actorInvariant,parent}=require('../examples/v6/late-recipient.cjs');
const [open,ack]=o.deliveries;
const run=options=>v.exploreSystem(x,model,options);
const restart={...parent('RESTART'),afterDeliveries:[0]};
test('a child created by a send is pinned and its counterexample replays on the actor',()=>{
  const r=run(o);
  assert.equal(r.result,'FAILS',r.reason);
  assert.equal(r.selection.reason,'DYNAMIC_BINDING');
  assert.deepEqual(r.trace.map(t=>t.delivery),[0,1]);
  assert.notEqual(r.trace[1].address,open.address);
  const trace=JSON.parse(JSON.stringify(r.trace));
  const c=v.replay(x,model,o,trace,{system:true,actorInvariant});
  assert.equal(c.mode,'ACTOR',c.reason);
  assert.ok(c.confirmed);
  trace[1].incarnation+='-tampered';
  assert.equal(v.replay(x,model,o,trace,{system:true}).confirmed,false);
});
test('a stale ACK is blocked, while binding after RESTART reaches the new worker',()=>{
  const options={...o,deliveries:[open,{...ack,afterDeliveries:[2]},restart]};
  assert.equal(run(options).result,'EXHAUSTED');
  const required={...options,requireDelivery:true};
  const r=run(required);
  assert.equal(r.code,'UNDELIVERABLE');
  assert.equal(r.blocked[0].reason,'REPLACED');
  const live=v.replay(x,model,required,r.trace,{system:true,actorInvariant});
  assert.equal(live.mode,'ACTOR',live.reason);
  assert.deepEqual(live.blocked,r.blocked);
  const fresh={...o,deliveries:[open,{...ack,bindAfter:2},restart]};
  const b=run(fresh);
  assert.deepEqual(b.trace.map(t=>t.delivery),[0,2,1]);
  assert.notEqual(b.trace[2].incarnation,r.blocked[0].incarnation);
  assert.ok(v.replay(x,model,fresh,b.trace,{system:true,actorInvariant}).confirmed);
});
test('prefix budgets, unresolved children and invalid binding constraints never prove safety',()=>{
  for (const patch of [{childPath:[]},{childPath:['missing']},{bindAfter:1},{bindAfter:3},
    {bindAfter:-1},{childPath:[null]},{address:'order'},{incarnation:'2'},{childPath:undefined}])
    assert.equal(run({...o,deliveries:[open,{...ack,...patch}]}).result,'UNKNOWN');
  assert.equal(run({...o,deliveries:[{...open,afterDeliveries:[1]},ack]}).reason,'CYCLIC_DELIVERY_ORDER');
  assert.equal(run({...o,maxDepth:1}).result,'UNKNOWN');
  for (const method of [v.dependencies,v.dporDeliveries,v.reduceDeliveries])
    assert.equal(method(x,model,o).reason,'DYNAMIC_BINDING_REQUIRES_BFS');
});
test('binding time is independent of delivery windows and prerequisites',()=>{
  const options={...o,untilMs:2,requireDelivery:true,deliveries:[open,{...ack,notAfterMs:1}]};
  const r=run({...options,invariant:()=>true});
  assert.equal(r.code,'UNDELIVERABLE',r.reason);
  assert.equal(r.blocked[0].reason,'EXPIRED');
  assert.equal(r.blocked[0].delivery,1);
  assert.equal(run({...options,deliveries:[{...open,notBeforeMs:2},options.deliveries[1]]}).reason,'IMPOSSIBLE_DELIVERY_WINDOW');
});
test('a bound send may trigger another binding but a repeatable input may not',()=>{
  const options={...o,events:[{type:'PING'}],
    deliveries:[open,{...ack,event:{type:'PING'}},{...ack,bindAfter:1}]};
  const r=run(options);
  assert.equal(r.result,'FAILS',r.reason);
  assert.deepEqual(r.trace.map(t=>t.delivery),[0,1,2]);
  assert.equal(r.trace[2].incarnation,r.trace[1].incarnation);
  assert.ok(v.replay(x,model,options,r.trace,{system:true,actorInvariant}).confirmed);
});

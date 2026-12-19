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
  assert.deepEqual(v.dependencies(x,model,o,[0]).enabled,[1]);
  for (const method of [v.dporDeliveries,v.reduceDeliveries]) {
    assert.equal(method(x,model,o).result,'FAILS');
    assert.equal(method(x,model,{...o,maxDepth:1}).result,'UNKNOWN');
  }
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

function spawned(timed=false,multiple=false) {
  const child=x.createMachine({id:'child',initial:'ok',states:{ok:{on:{
    ACK:({parent},enq)=>{enq.sendTo(parent,{type:'POST'});return {};}
  }}}});
  function create(_,enq) {
    enq.spawn(child,{id:'kid'});
    if (multiple) enq.spawn(child,{id:'another'});
    return {target:'go'};
  }
  const root=x.createMachine({id:'order',initial:'wait',context:{posted:false},
    on:{POST:()=>({context:{posted:true}})},
    states:{wait:timed?{after:{2:create}}:{on:{OPEN:create}},go:{}}});
  return {root,actors:{child}};
}
test('bind a spawned child on first appearance or on a clock edge and replay',()=>{
  for (const timed of [false,true]) {
    const m=spawned(timed);
    for (const trigger of [{bindOn:'spawn'},{bindOn:'spawn',childPath:['kid']},
      ...(timed?[{bindAtMs:2,childPath:['kid']}]:[])]) {
      const input={...o,events:timed?[]:[{type:'OPEN'}],...(timed?{untilMs:3}:{}),
        deliveries:[{...trigger,event:ack.event}]};
      const r=v.exploreSystem(x,m,input);
      assert.equal(r.result,'FAILS',r.reason);
      assert.equal(r.trace.at(-1).address,'order/kid');
      const c=v.replay(x,m,input,r.trace,{system:true,actorInvariant});
      assert.ok(c.confirmed,c.reason);
      assert.equal(c.mode,'ACTOR');
      assert.equal(v.exploreSystem(x,{root:m.root},input).result,'UNKNOWN');
    }
  }
});
test('ambiguity, missing timed targets, invalid times and mixed triggers fail closed',()=>{
  const run=(d,m=spawned(true))=>v.exploreSystem(x,m,{...o,untilMs:4,tickMs:2,
    deliveries:[{event:ack.event,...d}]});
  assert.equal(run({bindOn:'spawn'},spawned(true,true)).reason,'AMBIGUOUS_SPAWN');
  assert.equal(run({bindOn:'spawn',childPath:['kid']},spawned(true,true)).result,'FAILS');
  for (const d of [{bindAtMs:0},{bindAtMs:1},{bindAtMs:6},{bindAtMs:2,bindOn:'spawn'},
    {bindAtMs:2,bindAfter:0},{bindOn:'other'},{bindAtMs:2,childPath:['other']}])
    assert.equal(run({childPath:['kid'],...d}).result,'UNKNOWN');
});
test('dynamic POR preserves required, replaced and newly enabled recipients',()=>{
  for (const scheduling of [{bindAfter:0},{bindOn:'spawn'}]) {
    for (const requireDelivery of [false,true]) for (const delayed of [false,true]) {
      const reply={event:ack.event,childPath:['worker'],...scheduling,
        ...(delayed?{afterDeliveries:[2]}:{})};
      const input={...o,strategy:undefined,requireDelivery,
        deliveries:[open,reply,restart,parent('NOP'),parent('NOP')]};
      const bfs=run(input);
      assert.notEqual(bfs.result,'UNKNOWN');
      for (const method of [v.reduceDeliveries,v.dporDeliveries]) for (const symmetry of [true,false]) {
        const r=method(x,model,{...input,symmetry});
        assert.equal(r.result,bfs.result,r.reason);
        if (r.result==='FAILS')
          assert.ok(v.replay(x,model,input,r.trace,{system:true,actorInvariant}).confirmed);
      }
    }
  }
});
test('automatic reduction collapses identical messages only after pinning',()=>{
  const input={...o,invariant:()=>true,deliveries:[open,...Array(7).fill(ack)]};
  const bfs=run({...input,strategy:undefined}),auto=run(input);
  assert.equal(bfs.result,'EXHAUSTED');
  assert.equal(auto.result,bfs.result,auto.reason);
  assert.equal(auto.selection.method,'por-symmetry');
  assert.ok(auto.states<bfs.states);
});
test('equal runtime snapshots can leave distinct pending incarnations',()=>{
  const mark={...parent('MARK'),afterDeliveries:[0]};
  const reply={...ack,bindAfter:1,afterDeliveries:[2]};
  const input={...o,deliveries:[open,mark,restart,reply]};
  const report=v.dependencies(x,model,input,[0]);
  assert.deepEqual(report.enabled,[1,2]);
  assert.equal(report.pairs[0].reason,'DIFFERENT_CONFIGURATION');
  assert.deepEqual(v.dependencies(x,model,input,[0,1,2]).enabled,[]);
  assert.deepEqual(v.dependencies(x,model,input,[0,2,1]).enabled,[3]);
  for (const method of [v.exploreSystem,v.dporDeliveries,v.reduceDeliveries]) {
    const r=method(x,model,input);
    assert.equal(r.result,'FAILS',r.reason);
    assert.deepEqual(r.trace.map(t=>t.delivery),[0,2,1,3]);
  }
});

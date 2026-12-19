'use strict';
const test=require('node:test'),assert=require('node:assert/strict');
const x=require('xstate-v6'),v=require('@stateprove/xstate/v6.cjs');
const bench=require('../benchmarks/v6-concurrency.cjs');
const late=require('../examples/v6/late-recipient.cjs');
const deadline=require('../examples/v6/child-deadline.cjs');
const methods=[v.reduceDeliveries,v.dporDeliveries];
test('all fault families replay and broad first-level failures survive the budget',()=>{
  for (const name of Object.keys(bench.cases)) for (const method of ['exploreSystem','dporDeliveries'])
    assert.equal(bench.measure(name,2,method).confirmed,true);
  for (const n of [16,32]) assert.equal(bench.measure('agent',n,'dporDeliveries').confirmed,true);
});
test('closed local safety projects onto one actor, aggregate safety keeps all',()=>{
  const child={initial:'ready',states:{ready:{on:{OPEN:{target:'busy'}}},
    busy:{on:{CLOSE:{target:'done'}}},done:{},error:{}}};
  const run=extra=>v.exploreReplicas(x,{child,count:3,events:['CLOSE','OPEN'],...extra});
  for (const id of Object.keys(child.states)) {
    const plain=run({forbidStates:[id],symmetry:false});
    const small=run({forbidStates:[id],staticReduction:true});
    assert.equal(small.result,plain.result);
    if (id==='error') {
      assert.equal(small.result,'EXHAUSTED');
      assert.equal(small.states,3);
      assert.ok(plain.states>small.states);
    } else assert.ok(small.confirmation.confirmed);
  }
  const multi=run({staticReduction:true,invariant:c=>c.done<2});
  assert.equal(multi.confirmation.step,4);
  assert.equal(run({staticReduction:true,forbidStates:['done'],maxDepth:1}).result,'UNKNOWN');
  for (const extra of [{forbidStates:['bad']},{forbidStates:[]},
    {forbidStates:['done'],invariant:()=>true},{forbidStates:['done'],child:{...child,entry:()=>{}}}])
    assert.equal(run({staticReduction:true,...extra}).result,'UNKNOWN');
});
test('cache shares duplicates but never conflates a binding trigger or its incarnation',()=>{
  const {model,options:o,parent}=late;
  const [open,ack]=o.deliveries;
  const mark={...parent('MARK'),afterDeliveries:[0]};
  const restart={...parent('RESTART'),afterDeliveries:[0]};
  for (const run of methods) {
    const input={...o,invariant:()=>true,deliveries:[open,...Array(5).fill(ack)]};
    const cached=run(x,model,input);
    assert.ok(cached.pairCacheHits>0);
    assert.deepEqual({...cached,pairCacheHits:0},run(x,model,{...input,dynamicPairCache:false}));
    const deliveries=[open,mark,mark,restart,{...ack,bindAfter:2,afterDeliveries:[3]}];
    for (const dynamicPairCache of [true,false]) {
      const r=run(x,model,{...o,deliveries,dynamicPairCache});
      assert.equal(r.result,'FAILS');
      assert.ok(v.replay(x,model,{...o,deliveries},r.trace,{system:true,actorInvariant:late.actorInvariant}).confirmed);
    }
  }
});
test('time never sleeps, even when deadlines, timers and binding coincide',()=>{
  const {model,options:o,actorInvariant}=deadline;
  const [ack]=o.deliveries;
  for (const start of [0,5,10]) for (const end of [start,10]) for (const required of [false,true]) {
    const input={...o,timedPor:true,requireDelivery:required,deliveries:[
      {...ack,notBeforeMs:start,notAfterMs:end},{...ack,notBeforeMs:0},
      {bindAtMs:5,childPath:['pay'],event:{type:'PING'}}]};
    const bfs=v.exploreSystem(x,model,input);
    assert.notEqual(bfs.result,'UNKNOWN');
    for (const run of methods) {
      const r=run(x,model,{...input,symmetry:true});
      assert.equal(r.result,bfs.result,r.reason);
      if (r.trace) {
        const c=v.replay(x,model,input,r.trace,{system:true,actorInvariant});
        assert.ok(c.confirmed,c.reason);
      }
    }
  }
  for (const run of methods) {
    const input={...o,timedPor:true,invariant:()=>true};
    const safe=run(x,model,input);
    assert.equal(safe.result,'BOUNDED');
    assert.equal(safe.untilMs,10);
    for (const extra of [{maxDepth:1},{maxStates:1},{responses:()=>[]},{events:[{type:'ACK'}]},
      {maxFrontier:3},{timedPor:false},{fairness:[]}])
      assert.equal(run(x,model,{...input,...extra}).result,'UNKNOWN');
  }
});

'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const x=require('xstate-v6');
const {exploreReplicas}=require('@stateprove/xstate/v6.cjs');
const basic={count:6,child:{initial:'waiting',states:{
  waiting:{on:{ACK:{target:'done'}}},done:{}
}},events:['ACK'],invariant:c=>c.waiting+c.done===6};
const run=extra=>exploreReplicas(x,{...basic,...extra});

test('replicas collapse subsets and keep concrete replay addresses',()=>{
  const full=run({symmetry:false}),small=run({});
  assert.equal(full.result,'EXHAUSTED');
  assert.equal(small.result,'EXHAUSTED');
  assert.deepEqual([full.states,small.states],[64,7]);
  for (const symmetry of [true,false]) {
    const r=run({symmetry,invariant:c=>c.done<3});
    assert.equal(r.result,'FAILS');
    assert.equal(new Set(r.trace.map(t=>t.address)).size,3);
    assert.deepEqual(r.confirmation,{confirmed:true,mode:'ACTOR',step:3});
  }
  for (const limit of [{maxDepth:5},{maxStates:6}]) assert.equal(run(limit).code,'LIMIT');
});

test('same counts with different remaining deliveries stay distinct',()=>{
  const child={initial:'idle',states:{
    idle:{on:{OPEN:{target:'open'}}},
    open:{on:{CLOSE:{target:'closed'}}},closed:{}
  }};
  for (const count of [1,2,3]) for (const threshold of [1,2,3,4]) {
    const config={child,count,events:['CLOSE','OPEN'],invariant:c=>c.closed<threshold};
    const full=run({...config,symmetry:false}),small=run(config);
    assert.equal(small.result,threshold<=count?'FAILS':'EXHAUSTED');
    assert.equal(small.result,full.result);
    assert.equal(small.trace?.length,full.trace?.length);
    if (small.trace) assert.equal(small.confirmation.step,2*threshold);
  }
});

test('replica verification rejects identity-sensitive extensions and hidden actions',()=>{
  for(const child of [
    {...basic.child,context:{at:()=>1}},
    {...basic.child,context:()=>({id:1})},
    {...basic.child,entry:()=>{}},
    {initial:'a',states:{a:{invoke:{id:'other'}}}},
    {initial:'a',states:{a:{on:{ACK:{target:'a',guard:'named'}}}}},
    {initial:'a',states:{a:{on:{ACK:{target:'missing'}}}}}
  ]) assert.equal(run({child}).result,'UNKNOWN');
  for (const extra of [{deliveries:[]},{untilMs:10},{count:0},{events:['xstate.stop']},
    {invariant:()=>undefined},{invariant:c=>{c.waiting=0;return true;}}])
    assert.equal(run(extra).result,'UNKNOWN');
});

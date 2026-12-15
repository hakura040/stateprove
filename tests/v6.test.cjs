'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const x = require('xstate-v6');
const v6 = require('@stateprove/xstate/v6.cjs');
const counter = x.createMachine({id:'count',initial:'a',context:{n:0},states:{
  a:{on:{ADD:({context})=>({context:{n:context.n+1}})}}
}});
const events=[{type:'ADD'}];
const invariant=s=>s.context.n<3;
test('v6 is isolated from v5',()=>{
  assert.equal(require('xstate-v6/package.json').version,v6.version);
  assert.throws(()=>v6.adapter(require('xstate')),/Missing/);
  const a=v6.adapter(x), [s]=a.initial(counter);
  assert.equal(a.step(counter,s,events[0])[0].context.n,1);
  assert.equal(s.context.n,0);
});
test('shortest violation, finite exhaustion and budget',()=>{
  for (const key of ['deliveries','responses','untilMs','tickMs']) {
    assert.equal(v6.explore(x,counter,{events:[],invariant,[key]:1}).result,'UNKNOWN');
  }
  const r=v6.explore(x,counter,{events,invariant});
  assert.equal(r.result,'FAILS',r.reason);
  assert.equal(r.trace.length,3);
  assert.equal(v6.explore(x,counter,{events,invariant,maxDepth:2}).result,'UNKNOWN');
  assert.equal(v6.explore(x,counter,{events:[{type:'IGNORE'}],invariant}).result,'EXHAUSTED');
  assert.equal(v6.explore(x,counter,{events,invariant:async()=>true}).result,'UNKNOWN');
});
const systemInvariant=s=>invariant(s.actors[s.root].snapshot);
test('system exploration dispatches to the root from the same snapshot',()=>{
  const r=v6.exploreSystem(x,{root:counter},{events,invariant:systemInvariant});
  assert.equal(r.result,'FAILS',r.reason);
  assert.deepEqual(r.trace.map(op=>op.address),['count','count','count']);
  const ignored=v6.exploreSystem(x,{root:counter},{events:[{type:'OTHER'}],invariant:systemInvariant});
  assert.equal(ignored.code,'LIMIT');
});
test('snapshot keys retain counters, order, numeric boundaries and missing fields',()=>{
  const key=require('../packages/xstate/v6-key.cjs').keyFactory();
  const values=[{}, {x:undefined},{x:null},{x:-0},{x:0},{x:1,y:2},{y:2,x:1},
    {timers:[1,2]},{timers:[2,1]},{sequence:1},{sequence:2}];
  assert.equal(new Set(values.map(key)).size,values.length);
  for (const v of values) assert.equal(key(v),key(structuredClone(v)));
  for (const v of [NaN,()=>{},new Date(),Array(2)]) assert.throws(()=>key(v));
});
const timed={root:x.createMachine({id:'timer',initial:'waiting',states:{
  waiting:{after:{10:{target:'late'}},on:{OK:{target:'paid'}}},
  late:{on:{OK:{target:'duplicate'}}},paid:{},duplicate:{}
}})};
test('deadline precedes an external event at that instant',()=>{
  const opts={events:[{type:'OK'}],untilMs:10,tickMs:5,
    invariant:s=>s.actors[s.root].snapshot.value!=='duplicate'};
  const r=v6.exploreSystem(x,timed,opts);
  assert.equal(r.result,'FAILS',r.reason);
  assert.deepEqual(r.trace.map(op=>op.time??op.event.type),[5,10,'OK']);
  assert.equal(v6.exploreSystem(x,timed,{...opts,tickMs:4,untilMs:12}).reason,'OFF_GRID_TIMER');
  assert.equal(v6.exploreSystem(x,timed,{...opts,events:[]}).result,'BOUNDED');
});
test('promise outcomes and absence of response through the deadline require no IO',()=>{
  let calls=0;
  const pay=x.createAsyncLogic({id:'pay',run:async()=>{calls++;return 1;}});
  const root=x.createMachine({id:'order',initial:'waiting',states:{
    waiting:{invoke:{id:'pay',src:pay,onDone:{target:'paid'},onError:{target:'error'}}},
    paid:{},error:{}
  }});
  const opts={events:[],untilMs:2,responses:()=>[{kind:'resolve',data:1},{kind:'reject',data:'failed'}]};
  for (const bad of ['paid','error','waiting']) {
    const r=v6.exploreSystem(x,{root},{...opts,invariant:s=>
      s.actors.order.snapshot.value!==bad || (bad==='waiting' && s.now<2)});
    assert.equal(r.result,'FAILS',r.reason);
    assert.equal(r.trace[0].kind,bad==='waiting'?'advance':'respond');
  }
  assert.equal(calls,0);
});
test('one-shot child deliveries explore both orders and enforce incarnation',()=>{
  const child=x.createMachine({id:'c',initial:'a',states:{a:{on:{OK:{target:'b'}}},b:{}}});
  const root=x.createMachine({id:'r',initial:'a',states:{
    a:{invoke:[{id:'left',src:child},{id:'right',src:child}]}
  }});
  const [s]=x.initialSystemTransition({root});
  const deliveries=Object.values(s.actors.r.snapshot.children).map(ref=>({
    address:ref['@actor'],incarnation:ref.incarnation,event:{type:'OK'}
  }));
  const opts={events:[],deliveries,invariant:()=>true};
  const all=v6.exploreSystem(x,{root},opts);
  assert.equal(all.result,'EXHAUSTED',all.reason);
  assert.equal(all.transitions,4);
  for(const d of deliveries) {
    const r=v6.exploreSystem(x,{root},{...opts,invariant:t=>t.actors[d.address].snapshot.value==='a'});
    assert.equal(r.trace[0].address,d.address);
  }
  deliveries[0].incarnation='other';
  assert.equal(v6.exploreSystem(x,{root},opts).reason,'UNKNOWN_RECIPIENT');
});
test('fresh actor agrees with the replay, invalid steps and verdicts fail closed',()=>{
  const opts={events,invariant};
  const steps=JSON.parse(JSON.stringify(v6.explore(x,counter,opts).trace));
  assert.equal(v6.replay(x,counter,opts,steps,{actorInvariant:invariant}).mode,'ACTOR');
  assert.equal(v6.replay(x,counter,opts,steps,{actorInvariant:()=>true}).confirmed,false);
  assert.equal(v6.replay(x,counter,opts,steps.slice(1)).confirmed,false);
  steps[0].event.type='OTHER';
  assert.equal(v6.replay(x,counter,opts,steps).reason,'INVALID_STEP');
});
test('deadline trace agrees with a live simulated clock',()=>{
  const opts={events:[{type:'OK'}],tickMs:5,untilMs:10,
    invariant:s=>s.actors.timer.snapshot.value!=='duplicate'};
  const r=v6.exploreSystem(x,timed,opts);
  assert.equal(v6.replay(x,timed,opts,r.trace,{system:true}).mode,'MODEL');
  const check=v6.replay(x,timed,opts,r.trace,{system:true,actorInvariant:s=>s.value!=='duplicate'});
  assert.equal(check.mode,'ACTOR',check.reason);
});
test('v6 CLI separates exhaustion, modeled failure, live failure and errors',()=>{
  function run(file,format='--json') {
    let text='';
    const code=require('@stateprove/cli').runCli(['v6','examples/v6/'+file+'.cjs',format],
      {stdout:{write:s=>text+=s},stderr:process.stderr});
    return {code,text};
  }
  assert.equal(run('payment').code,0);
  assert.equal(run('pending').code,1);
  assert.equal(JSON.parse(run('pending').text).confirmation.mode,'MODEL');
  assert.equal(JSON.parse(run('retry').text).confirmation.mode,'ACTOR');
  assert.match(run('retry','--junit').text,/failures="1"/);
  assert.equal(run('absent','--sarif').code,2);
  assert.match(run('absent','--sarif').text,/STATEPROVE_UNKNOWN/);
});

'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const x=require('xstate-v6');
const v=require('@stateprove/xstate/v6.cjs');
const m=x.createMachine({initial:'wait',states:{wait:{on:{OK:{target:'done'}}},done:{}}});
const o={events:[{type:'OK'},{type:'IDLE'}]};
const done=s=>s.value==='done', wait=s=>!done(s);
test('closed CTL, strong until, terminal stuttering and limits',()=>{
  const check=(f,p=o)=>v.ctl(x,m,p,f).result;
  assert.equal(check(['AG',['EF',done]]),'HOLDS');
  assert.equal(check(['AU',wait,done]),'FAILS');
  assert.equal(check(['EU',wait,done]),'HOLDS');
  assert.equal(check(['AF',done],{...o,maxStates:1}),'UNKNOWN');
  assert.equal(check(['AX',wait],{events:[]}),'HOLDS');
  assert.equal(check(['EG',wait],{...o,system:true,untilMs:1}),'UNKNOWN');
  assert.equal(check(['XX',done]),'UNKNOWN');
});
test('universal LTL returns executable stem and nonempty cycle',()=>{
  const check=(f,p=o)=>v.ltl(x,m,p,f);
  for (const f of [['F',done],['GF',done],['FG',done],['response',wait,done]]) {
    assert.equal(check(f).loop[0].event.type,'IDLE');
    assert.equal(check(f,{events:[o.events[0]]}).result,'HOLDS');
  }
  assert.equal(check(['G',wait]).trace[0].event.type,'OK');
  assert.equal(check(['F',done],{events:[]}).loop[0].kind,'stutter');
  assert.equal(check(['F',done],{...o,maxDepth:0}).result,'UNKNOWN');
});
test('weak vs strong action fairness, including disabled subcycles',()=>{
  const toggle=x.createMachine({initial:'a',states:{
    a:{on:{NEXT:{target:'b'}}},b:{on:{NEXT:{target:'a'},OK:{target:'done'}}},done:{}
  }});
  const check=(kind,extra=[])=>v.ltl(x,toggle,{events:[{type:'NEXT'},{type:'OK'},...extra],
    fairness:[{kind,action:({state,op})=>state.value==='b' && op.event.type==='OK'}]},['F',done]);
  // Ignore the no-op OK at a by requiring NEXT to occur infinitely often.
  const run=kind=>v.ltl(x,toggle,{events:[{type:'NEXT'},{type:'OK'}],fairness:[
    {kind:'weak',action:({op})=>op.event.type==='NEXT'},
    {kind,action:({state,op})=>state.value==='b' && op.event.type==='OK'}
  ]},['F',done]);
  assert.equal(run('weak').result,'FAILS');
  assert.equal(run('strong').result,'HOLDS');
  assert.equal(check('strong').loop[0].event.type,'OK');
  assert.equal(check('invalid').result,'UNKNOWN');
  assert.equal(v.ltl(x,m,{...o,fairness:[{kind:'weak',action:({op})=>op.event.type==='OK'}]},['F',done]).result,'HOLDS');
});
test('untimed pending effect permits silence unless response is fair',()=>{
  const {model,options}=require('../examples/v6/pending.cjs');
  const input={events:[],responses:options.responses};
  const r=v.stall(x,model,input);
  assert.equal(r.code,'PERMANENT_WAIT',r.reason);
  assert.deepEqual(r.loop,[{kind:'silence'}]);
  assert.equal(v.stall(x,model,{...input,fairness:[
    {kind:'weak',action:({op})=>op.kind==='respond'}
  ]}).result,'HOLDS');
  assert.equal(v.stall(x,model,options).result,'UNKNOWN');
  assert.equal(v.stall(x,model,{...input,maxStates:1}).result,'UNKNOWN');
});

function batch(types) {
  const root=x.createMachine({id:'r',initial:'a',states:{
    a:{on:{A:{target:'b'},B:{target:'c'}}},b:{},c:{}
  }});
  const {incarnation}=x.initialSystemTransition({root})[0].actors.r;
  const deliveries=types.map(type=>({address:'r',incarnation,event:{type}}));
  return [{root},{events:[],deliveries,invariant:()=>true}];
}
test('local diamond compares both orders, even for the same actor',()=>{
  const r=v.dependencies(x,...batch(['A','B','IGNORE']));
  assert.deepEqual(r.pairs.map(p=>p.independent),[false,true,true]);
  assert.equal(v.dependencies(x,{root:m},o).result,'UNKNOWN');
});
test('sleep sets preserve all prefixes and dependent order violations',()=>{
  for (const types of [['IGNORE','A','B'],['B','A','IGNORE'],['A','A','B','IGNORE']]) {
    const [model,options]=batch(types);
    for (const avoid of ['a','b','c','never']) {
      const input={...options,invariant:s=>s.actors.r.snapshot.value!==avoid};
      const r=v.reduceDeliveries(x,model,input);
      assert.equal(r.result,v.exploreSystem(x,model,input).result);
      if (r.trace) assert.ok(v.replay(x,model,input,r.trace,{system:true}).confirmed);
      else assert.ok(r.skipped>0);
    }
    assert.equal(v.reduceDeliveries(x,model,{...options,maxDepth:1}).result,'UNKNOWN');
  }
});
test('interchangeable deliveries preserve multiplicity and event data',()=>{
  const [model,opts]=batch(['A','A','A','A']);
  const reduced=v.reduceDeliveries(x,model,{...opts,symmetry:true});
  assert.equal(reduced.states,5);
  assert.equal(reduced.symmetric,6);
  assert.equal(reduced.result,v.exploreSystem(x,model,opts).result);
  opts.deliveries[2].event.amount=1;
  assert.ok(v.reduceDeliveries(x,model,{...opts,symmetry:true}).states>5);
  const [m2,o2]=batch(['B','B','A']);
  const input={...o2,symmetry:true,invariant:s=>s.actors.r.snapshot.value!=='b'};
  const failure=v.reduceDeliveries(x,m2,input);
  assert.equal(failure.result,'FAILS');
  assert.ok(v.replay(x,m2,input,failure.trace,{system:true}).confirmed);
});
test('minimize replays every deletion, including live predicate',()=>{
  const input={...o,invariant:wait};
  const steps=['IDLE','IDLE','OK'].map(type=>({kind:'event',event:{type}}));
  const r=v.minimize(x,m,input,steps,{actorInvariant:wait});
  assert.deepEqual(r.trace,steps.slice(-1));
  assert.equal(r.confirmation.mode,'ACTOR');
  assert.equal(r.minimal,true);
  assert.equal(v.minimize(x,m,input,steps,{maxChecks:1}).minimal,false);
  assert.equal(v.minimize(x,m,input,[]).result,'UNKNOWN');
});
test('invalid response predicates fail closed even if the goal is always true',()=>{
  assert.equal(v.ltl(x,m,o,['response',undefined,()=>true]).result,'UNKNOWN');
});
test('shipping, external payment and stock examples',()=>{
  const {execFileSync}=require('node:child_process');
  execFileSync(process.execPath,[require.resolve('../examples/v6/temporal.cjs')]);
});

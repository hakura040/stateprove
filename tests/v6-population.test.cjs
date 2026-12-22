'use strict';
// Identical children that notify a coordinating parent. Each child has
// its own state, so the safe-frontier step reuse never hits. A permutation
// quotient may merge them only when no condition observes names or
// generations: the parent handler sees its context and a message type, the
// invariant sees the per-state counts and that context.
const test=require('node:test');
const assert=require('node:assert/strict');
const x=require('xstate-v6');
const v6=require('@stateprove/xstate/v6.cjs');
const {exploreReplicas,exploreSystem}=v6;
const client={initial:'ready',states:{ready:{on:{SEND:{target:'sent',send:'TAKE'}}},sent:{}}};
const ledger=n=>({context:{units:n,refunded:false},on:{
  TAKE:c=>({...c,units:c.units-1}),
  REFUND:c=>({units:c.refunded?c.units:c.units-1,refunded:true})
}});
const run=(n,extra)=>exploreReplicas(x,{count:n,child:client,events:['SEND'],parent:ledger(n),
  invariant:(counts,c)=>c.units===counts.ready,maxStates:5000,...extra});

// The same system written for exploreSystem, where the condition names each child.
function named(n,invariant) {
  const child=x.createMachine({id:'client',initial:'ready',states:{
    ready:{on:{SEND:({parent},enq)=>{enq.sendTo(parent,{type:'TAKE'});return {target:'sent'};}}},sent:{}}});
  const invoke=Array.from({length:n},(_,i)=>({id:'c'+i,src:child}));
  const root=x.createMachine({id:'ledger',initial:'active',context:{units:n},
    states:{active:{invoke,on:{TAKE:({context:c})=>({context:{units:c.units-1}})}}}});
  const model={root},[s]=x.initialSystemTransition(model);
  const ref=(t,i)=>t.actors[t.root].snapshot.children['c'+i];
  const deliveries=invoke.map((_,i)=>({address:ref(s,i)['@actor'],incarnation:ref(s,i).incarnation,event:{type:'SEND'}}));
  const value=(t,i)=>t.actors[ref(t,i)['@actor']].snapshot.value;
  return {model,options:{events:[],deliveries,maxStates:5000,invariant:t=>invariant(t,value)}};
}

test('a population with a parent collapses to one state per count and context', () => {
  for (const n of [1,3,6,9]) {
    const small=run(n),full=run(n,{symmetry:false});
    assert.equal(small.result,'EXHAUSTED');
    assert.equal(full.result,'EXHAUSTED');
    assert.deepEqual([small.states,full.states],[n+1,2**n]);
    assert.equal(full.transitions,n*2**(n-1));
    // the same model through exploreSystem with names agrees with the full search
    const {model,options}=named(n,(t,value)=>t.actors[t.root].snapshot.context.units===
      Array.from({length:n},(_,i)=>value(t,i)).filter(v=>v==='ready').length);
    const plain=exploreSystem(x,model,options);
    assert.deepEqual([plain.result,plain.states,plain.transitions],['EXHAUSTED',full.states,full.transitions]);
  }
  // the documented example (docs/xstate-v6.md): 12 children, 13 states
  assert.equal(run(12).states,13);
  // a larger population stays linear
  const big=run(40);
  assert.deepEqual([big.result,big.states,big.transitions],['EXHAUSTED',41,40]);
});

test('violations replay on real actors with concrete children, with the shortest length', () => {
  // the parent input REFUND breaks units === ready at once
  for (const symmetry of [true,false]) {
    const r=run(4,{parentEvents:['REFUND'],symmetry});
    assert.equal(r.result,'FAILS');
    assert.equal(r.trace.length,1);
    assert.equal(r.trace[0].event.type,'REFUND');
    assert.deepEqual(r.confirmation,{confirmed:true,mode:'ACTOR',step:1});
  }
  // three different children must notify before the condition fails
  for (const symmetry of [true,false]) {
    const r=run(5,{invariant:(counts,c)=>c.units>2,symmetry});
    assert.equal(r.result,'FAILS');
    assert.equal(r.trace.length,3);
    assert.equal(new Set(r.trace.map(op=>op.address)).size,3);
    assert.deepEqual(r.confirmation,{confirmed:true,mode:'ACTOR',step:3});
  }
});

// A small deterministic generator. Every handler is pure, so the quotient
// must agree with the unreduced search in verdict and counterexample length.
function rng(seed) { return ()=>((seed=Math.imul(seed^seed>>>15,0x2c1b3c6d)+0x9e3779b9|0)>>>0)/2**32; }
const handlers={
  INC:c=>({...c,a:Math.min(c.a+1,3)}),
  DEC:c=>({...c,a:Math.max(c.a-1,-3)}),
  FLIP:c=>({...c,b:!c.b}),
  DBL:c=>({...c,a:Math.max(-3,Math.min(3,c.a*2))}),
  NEG:c=>({...c,a:c.b?-c.a:c.a}),
  ZERO:c=>({...c,a:0})
};
test('randomized populations: the quotient agrees with the full search', () => {
  // Non-commuting handlers make the parent context depend on the order of
  // messages, so a key that dropped the context fails here (checked).
  const types=Object.keys(handlers);
  let fails=0,decided=0;
  for (let seed=1;seed<=60;seed++) {
    const r=rng(seed),pick=a=>a[Math.floor(r()*a.length)];
    const names=['s0','s1','s2'].slice(0,2+Math.floor(r()*2)),events=['E0','E1','E2'].slice(0,1+Math.floor(r()*3));
    const states={};
    for (const id of names) {
      const on={};
      for (const e of events) if (r()<0.85) {
        on[e]={target:pick(names)};
        if (r()<0.75) on[e].send=pick(types);
      }
      states[id]=Object.keys(on).length?{on}:{};
    }
    const parentEvents=types.filter(()=>r()<0.3);
    const k=Math.floor(r()*7)-3,probe=pick(names),m=Math.floor(r()*3),form=Math.floor(r()*3);
    const invariant=form===0?(counts,c)=>c.a!==k:form===1?(counts,c)=>!(c.a===k && counts[probe]>=m):(counts,c)=>!(c.b && c.a===k);
    const config={count:1+Math.floor(r()*3),child:{initial:names[0],states},events,
      parent:{context:{a:0,b:false},on:handlers},parentEvents,invariant,maxStates:50000};
    const full=exploreReplicas(x,{...config,symmetry:false});
    if (full.result==='UNKNOWN') continue;
    decided++;
    for (const extra of [{},{staticReduction:true}]) {
      const small=exploreReplicas(x,{...config,...extra});
      assert.equal(small.result,full.result,'seed '+seed+' '+JSON.stringify(full));
      assert.ok(small.states<=full.states,'seed '+seed);
      if (full.result==='FAILS') {
        assert.equal(small.trace.length,full.trace.length,'seed '+seed);
        assert.equal(small.confirmation.confirmed,true,'seed '+seed);
      }
    }
    if (full.result==='FAILS') fails++;
  }
  assert.ok(decided>=55 && fails>=10 && fails<=decided-10,'both verdicts are exercised: '+fails+'/'+decided);
});

test('unsent parent inputs stay in the key even when the context is equal', () => {
  // From a = 1, DEC and ZERO both give a = 0. Only a pending DEC can then
  // reach a = -1, and only after ZERO was sent first.
  const r=exploreReplicas(x,{count:1,events:['E'],parentEvents:['DEC','ZERO'],
    child:{initial:'s0',states:{s0:{}}},
    parent:{context:{a:1,b:false},on:handlers},invariant:(counts,c)=>c.a!==-1});
  assert.equal(r.result,'FAILS');
  assert.deepEqual(r.trace.map(op=>op.event.type),['ZERO','DEC']);
  assert.equal(r.confirmation.confirmed,true);
});

test('conditions that observe names keep exploreSystem and are never merged', () => {
  // "c0 notifies before c3": the order of named children matters. The
  // reduced search of exploreSystem must keep both recipients distinct.
  const {model,options}=named(4,(t,value)=>!(value(t,3)==='sent' && value(t,0)==='ready'));
  for (const strategy of [undefined,'auto']) {
    const r=exploreSystem(x,model,{...options,strategy});
    assert.equal(r.result,'FAILS',String(strategy));
    const last=r.trace[r.trace.length-1];
    assert.equal(last.address,options.deliveries[3].address);
    assert.equal(v6.replay(x,model,options,r.trace,{system:true}).confirmed,true);
    assert.equal(r.trace.length,1);
  }
  // exploreReplicas gives the condition no names: only state counts and the parent context
  const seen=[];
  run(3,{invariant:(counts,c)=>{seen.push([Object.keys(counts),Object.keys(c)]);return true;}});
  for (const [states,fields] of seen) {
    assert.deepEqual(states,['ready','sent']);
    assert.deepEqual(fields,['refunded','units']);
  }
});

test('an update replaces the whole parent context, so a key can disappear', () => {
  const base={count:2,parentEvents:undefined,child:{initial:'a',states:{a:{on:{SEND:{target:'b',send:'TAKE'}}},b:{}}},
    parent:{context:{open:true,units:2},on:{TAKE:c=>({units:c.units-1})}}};
  for (const symmetry of [true,false]) {
    assert.equal(run(2,{...base,symmetry,invariant:(k,c)=>k.b===0 || !('open' in c)}).result,'EXHAUSTED');
    assert.equal(run(2,{...base,symmetry,invariant:(k,c)=>'open' in c}).trace.length,1);
  }
});

test('the parent API rejects identity, hidden state and non-data', () => {
  let calls=0;
  const bad=[
    [{child:{initial:'a',states:{a:{on:{SEND:{target:'a',send:'TAKE'}}}}},parent:undefined},'SEND_REQUIRES_PARENT'],
    [{child:{initial:'a',states:{a:{on:{SEND:{target:'a',send:'MISSING'}}}}}},'UNKNOWN_PARENT_EVENT'],
    [{parent:undefined,parentEvents:['REFUND']},'INVALID_PARENT_EVENTS'],
    [{parentEvents:['MISSING']},'UNKNOWN_PARENT_EVENT'],
    [{parentEvents:['REFUND','REFUND']},'INVALID_PARENT_EVENTS'],
    [{parent:{context:{units:3},on:{TAKE:'units-1'}}},'INVALID_PARENT_HANDLER'],
    [{parent:{context:{units:3},on:{}}},'INVALID_PARENT_EVENTS'],
    [{parent:{context:{units:3},on:{TAKE:c=>c},entry:()=>{}}},'UNSUPPORTED_REPLICA_CONFIG'],
    [{parent:{context:{at:new Date(0)},on:{TAKE:c=>c}}},'Expected a dense array or plain object'],
    [{parent:{context:{units:3},on:{TAKE:()=>({units:++calls})}}},'IMPURE_PARENT'],
    [{parent:{context:{units:3},on:{TAKE:()=>({units:()=>1})}}},/plain data tree|structured|clone|data/i],
    [{parent:{context:{units:3},on:{TAKE:()=>undefined}}},/plain data tree|structured|clone|data/i],
    [{parent:{context:{units:3},on:{TAKE:c=>{c.units--;return c;}}}},/read only/],
    [{invariant:(counts,c)=>{c.units=0;return true;}},/read only/],
    [{child:{initial:'a',states:{a:{on:{SEND:{target:'a',send:'TAKE',guard:'g'}}}}}},'INVALID_CHILD_CALLBACK']
  ];
  for (const [extra,reason] of bad) {
    const r=run(3,extra);
    assert.equal(r.result,'UNKNOWN',JSON.stringify(Object.keys(extra))+' '+JSON.stringify(r));
    // the reason shows that the intended check rejected it, not a later crash
    if (typeof reason==='string') assert.equal(r.reason,reason); else assert.match(r.reason,reason);
  }
});

test('limits and self-loops that notify the parent', () => {
  for (const [limit,code] of [[{maxStates:3},'LIMIT'],[{maxDepth:2},'LIMIT'],[{maxFrontier:1,symmetry:false},'FRONTIER_LIMIT']])
    assert.equal(run(6,limit).code,code);
  // a self-loop with a message changes the parent, so staticReduction keeps it
  const ping={initial:'on',states:{on:{on:{PING:{target:'on',send:'TAKE'}}}}};
  for (const staticReduction of [false,true]) {
    const r=run(3,{child:ping,events:['PING'],invariant:(counts,c)=>c.units>0,staticReduction});
    assert.equal(r.result,'FAILS');
    assert.equal(r.trace.length,3);
  }
});

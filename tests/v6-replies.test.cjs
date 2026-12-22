'use strict';
// A parent that answers the sender or tells every child, compared with
// an independent reference.
const test=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs');
const x=require('xstate-v6');
const {exploreReplicas}=require('@stateprove/xstate/v6.cjs');
const {reference}=require('./population-reference.cjs');

function compare(config,label,variants=[{},{symmetry:false},{staticReduction:true}]) {
  const want=reference(config);
  for (const extra of variants) {
    const got=exploreReplicas(x,{...config,maxStates:100000,...extra}),where=label+' '+JSON.stringify([extra,want,got]);
    assert.equal(got.result,want.result,where);
    if (want.result==='FAILS') {
      assert.equal(got.trace.length,want.depth,where);
      assert.deepEqual(got.confirmation,{confirmed:true,mode:'ACTOR',step:want.depth},where);
    } else if (extra.symmetry===false) assert.ok(got.states>=want.full,where);
    // Ordinary BFS also keys the runtime message counter, so only the
    // quotient has exactly one state per orbit of the reference.
    else if (!extra.staticReduction) assert.equal(got.states,want.orbits,where);
  }
  return want;
}
const buyer={initial:'idle',states:{
  idle:{on:{ASK:{target:'waiting',send:'TAKE'}}},
  waiting:{on:{GRANT:{target:'held'},DENY:{target:'refused'}}},held:{},refused:{}}};
const shop=(count,units,enough=1)=>({count,child:buyer,events:['ASK'],
  parent:{context:{units},replies:['GRANT','DENY'],on:{TAKE:{
    update:c=>({units:Math.max(0,c.units-1)}),reply:c=>c.units>=enough?'GRANT':'DENY'}}},
  invariant:(counts,c)=>counts.held+c.units===units});

test('a reply reaches only the sender and uses the context before the update',()=>{
  for (const count of [1,2,4,5]) assert.equal(compare(shop(count,2),'shop '+count).result,'EXHAUSTED');
  assert.deepEqual(reference(shop(5,2)),{result:'EXHAUSTED',full:86,orbits:6});
  // granting without stock oversells on the third request
  assert.deepEqual(compare(shop(4,2,0),'oversell'),{result:'FAILS',depth:3});
});

test('a broadcast reaches every child, from a child or an external parent input',()=>{
  const child={initial:'on',states:{on:{on:{STOP:{target:'on',send:'HALT'},CLOSED:{target:'off'}}},off:{}}};
  const parent={context:{},replies:['CLOSED'],on:{HALT:{broadcast:()=>'CLOSED'}}};
  const base={count:3,child,events:['STOP'],parent,invariant:c=>c.on===0||c.off===0};
  assert.equal(compare(base,'child').result,'EXHAUSTED');
  assert.equal(compare({...base,parentEvents:['HALT']},'external').result,'EXHAUSTED');
  assert.deepEqual(compare({...base,invariant:c=>c.off===0},'closed'),{result:'FAILS',depth:1});
  // an answer only to the sender leaves the others on
  assert.deepEqual(compare({...base,parent:{...parent,on:{HALT:{reply:()=>'CLOSED'}}}},'sender only'),{result:'FAILS',depth:1});
});

test('randomized conversations agree with the independent reference',()=>{
  const rng=seed=>()=>((seed=Math.imul(seed^seed>>>15,0x2c1b3c6d)+0x9e3779b9|0)>>>0)/2**32;
  const updates=[c=>({a:Math.min(c.a+1,3)}),c=>({a:Math.max(c.a-1,-3)}),c=>({a:c.a?0:1}),c=>({a:0-c.a})];
  const seen={FAILS:0,EXHAUSTED:0};
  let answers=0;
  for (let seed=1;seed<=250;seed++) {
    const r=rng(seed),pick=a=>a[Math.floor(r()*a.length)];
    const names=['s0','s1','s2','s3'].slice(0,2+Math.floor(r()*3)),events=['E0','E1'].slice(0,1+Math.floor(r()*2));
    const replies=['R0','R1'],states={};
    for (const id of names) {
      const on={};
      for (const e of events) if (r()<0.8) { on[e]={target:pick(names)}; if (r()<0.75) on[e].send=pick(['M0','M1']); }
      for (const e of replies) if (r()<0.7) on[e]={target:pick(names)};
      states[id]={on};
    }
    for (const e of replies) states.s0.on[e]??={target:pick(names)};
    const on={};
    for (const type of ['M0','M1']) {
      const k=Math.floor(r()*4)-1,yes=pick(replies),no=pick([...replies,null]);
      on[type]={update:pick(updates)};
      if (r()<0.7) { on[type].reply=c=>{answers++;return c.a>=k?yes:no;}; }
      if (r()<0.4) { on[type].broadcast=c=>{answers++;return c.a<k?yes:no;}; }
    }
    const k=Math.floor(r()*5)-2,probe=pick(names),m=1+Math.floor(r()*3);
    const config={count:1+Math.floor(r()*3),child:{initial:'s0',states},events,
      parent:{context:{a:0},replies,on},parentEvents:['M0','M1'].filter(t=>!on[t].reply && r()<0.5),
      invariant:(c,s)=>!(s.a===k && c[probe]>=m)};
    // the unreduced runtime search is slower: sample it
    seen[compare(config,'seed '+seed,[{},{staticReduction:true},...(seed%10?[]:[{symmetry:false}])]).result]++;
  }
  assert.ok(seen.FAILS>=40 && seen.EXHAUSTED>=40 && answers>1000,JSON.stringify([seen,answers]));
});

test('callbacks see no sender, and every rejection names its reason',()=>{
  const calls=[];
  const spy=value=>(...args)=>{calls.push(args);return value;};
  assert.equal(exploreReplicas(x,{...shop(3,3),invariant:()=>true,parent:{context:{units:3},replies:['GRANT','DENY'],
    on:{TAKE:{update:spy({units:3}),reply:spy('GRANT'),broadcast:spy('DENY')}}}}).result,'EXHAUSTED');
  assert.ok(calls.length>0);
  for (const args of calls) {
    assert.deepEqual(args,[{units:3},{type:'TAKE'}]);
    assert.ok(args.every(Object.isFrozen));
  }
  const base=shop(2,2),{parent}=base;
  let hidden=0;
  const rule=TAKE=>({parent:{...parent,on:{TAKE}}});
  const edge=on=>({child:{...buyer,states:{...buyer.states,waiting:{on}}}});
  for (const [extra,reason] of [
    [{parent:{...parent,replies:undefined}},'REPLIES_REQUIRED'],
    [{parent:{...parent,replies:'GRANT'}},'INVALID_REPLIES'],
    [{parent:{...parent,replies:['GRANT','GRANT']}},'INVALID_REPLIES'],
    [{parent:{...parent,replies:['GRANT','DENY','LATER']}},'UNHANDLED_REPLY'],
    [rule({}),'INVALID_PARENT_HANDLER'],
    [rule({reply:'GRANT'}),'INVALID_PARENT_HANDLER'],
    [rule(null),'INVALID_PARENT_HANDLER'],
    [rule({reply:()=>'GRANT',target:()=>'unit0'}),'UNSUPPORTED_REPLICA_CONFIG'],
    [rule({reply:()=>'OTHER'}),'UNDECLARED_REPLY'],
    [rule({broadcast:()=>'OTHER'}),'UNDECLARED_REPLY'],
    [rule({reply:()=>hidden++%2?'GRANT':'DENY'}),'IMPURE_PARENT'],
    [{parentEvents:['TAKE']},'REPLY_REQUIRES_SENDER'],
    // an answer that sends again could keep one step running forever
    [edge({GRANT:{target:'waiting',send:'TAKE'},DENY:{target:'refused'}}),'SEND_ON_REPLY']
  ]) {
    const r=exploreReplicas(x,{...base,...extra});
    assert.equal(r.result,'UNKNOWN',reason);
    assert.equal(r.reason,reason);
  }
});

test('the guide example runs as documented in both languages',()=>{
  for (const file of ['docs/xstate-v6.md','docs/xstate-v6.en.md']) {
    const code=[...fs.readFileSync(file,'utf8').matchAll(/```js\r?\n([\s\S]*?)```/g)].map(m=>m[1]).filter(s=>s.includes('replies:') && !s.includes('replyDelivery'));
    assert.equal(code.length,1,file);
    const result=new Function('exploreReplicas','require',code[0]+'\nreturn result;')(exploreReplicas,require);
    assert.deepEqual([result.result,result.states],['EXHAUSTED',6],file);
  }
});

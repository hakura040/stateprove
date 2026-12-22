'use strict';
// Answers that arrive twice or never, and children that wait forever.
const test=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs');
const x=require('xstate-v6');
const {exploreReplicas}=require('@stateprove/xstate/v6.cjs');
const {reference}=require('./population-reference.cjs');
const run=(config,extra)=>exploreReplicas(x,{maxStates:30000,maxDepth:1000,...config,...extra});
function compare(config,label,variants=[{},{symmetry:false}]) {
  const want=reference(config);
  for (const extra of variants) {
    const got=run(config,extra),where=label+' '+JSON.stringify([extra,want,got]);
    // Ordinary BFS keys the message counter, so an endless exchange reaches a limit there.
    if ((want.endless || want.code==='ENDLESS_EXCHANGE') && extra.symmetry===false) { assert.equal(got.result,'UNKNOWN',where); continue; }
    assert.equal(got.result,want.result,where);
    if (want.result==='UNKNOWN') assert.equal(got.code,want.code,where);
    else if (want.result==='FAILS') {
      const code=want.either?got.code:want.code??'INVARIANT_VIOLATION';
      assert.equal(got.code,code,where);
      assert.equal(got.trace.length,want.depth,where);
      assert.deepEqual(got.confirmation,{confirmed:true,mode:'ACTOR',step:want.depth,...(code==='STUCK'?{code}:{})},where);
    } else if (extra.symmetry===false) assert.ok(got.states>=want.full,where);
    else if (!extra.staticReduction) assert.equal(got.states,want.orbits,where);
  }
  return want;
}
// A cancelled buyer gives a late GRANT back and moves to the state `after`.
const shop=(after,extra)=>({count:2,replyDelivery:'unordered',events:['ASK','CANCEL'],
  child:{initial:'idle',states:{idle:{on:{ASK:{target:'waiting',send:'TAKE'}}},
    waiting:{on:{GRANT:{target:'held'},DENY:{target:'refused'},CANCEL:{target:'cancelled'}}},held:{},refused:{},
    cancelled:{on:{GRANT:{target:after,send:'RETURN'}}},returned:{}}},
  parent:{context:{units:2},replies:['GRANT','DENY'],on:{RETURN:c=>({units:c.units+1}),
    TAKE:{update:c=>({units:Math.max(0,c.units-1)}),reply:c=>c.units>0?'GRANT':'DENY'}}},
  invariant:(counts,c,f)=>counts.held+c.units+f.GRANT<=2,...extra});

test('a repeated answer returns the same unit twice unless the child remembers it',()=>{
  for (const replyDelivery of ['ordered','unordered']) {
    assert.equal(compare(shop('cancelled',{replyDelivery}),'single').result,'EXHAUSTED');
    assert.deepEqual(compare(shop('cancelled',{replyDelivery,duplicateReplies:1}),'twice'),{result:'FAILS',depth:4});
    for (const duplicateReplies of [1,2]) assert.equal(compare(shop('returned',{replyDelivery,duplicateReplies}),'fixed').result,'EXHAUSTED');
  }
  assert.deepEqual(run(shop('cancelled',{duplicateReplies:1})).trace.slice(2).map(op=>op.event),[
    {type:'stateprove.deliver',to:'unit0',message:'GRANT',repeat:true},{type:'stateprove.deliver',to:'unit0',message:'GRANT',copy:true}]);
});

test('a lost answer leaves a child waiting only when it has no way out',()=>{
  const wait=extra=>shop('returned',{awaiting:['waiting'],...extra});
  assert.equal(compare(wait({events:['ASK']}),'no loss').result,'EXHAUSTED');
  assert.equal(compare(wait({events:['ASK'],lostReplies:1}),'lost').code,'STUCK');
  assert.equal(compare(wait({lostReplies:2}),'may cancel').result,'EXHAUSTED');
  // Without awaiting the same loss is not reported, and it breaks an exact stock count at once.
  assert.equal(compare(shop('returned',{events:['ASK'],lostReplies:1}),'not asked').result,'EXHAUSTED');
  assert.deepEqual(compare(shop('returned',{lostReplies:1,invariant:(k,c,f)=>k.held+c.units+f.GRANT===2}),'leak'),{result:'FAILS',depth:2});
});

test('a parent that never answers is found with immediate delivery too',()=>{
  const child={initial:'idle',states:{idle:{on:{ASK:{target:'waiting',send:'TAKE'}}},waiting:{on:{GRANT:{target:'held'}}},held:{}}};
  const config=reply=>({count:3,child,events:['ASK'],awaiting:['waiting'],invariant:()=>true,
    parent:{context:{units:2},replies:['GRANT'],on:{TAKE:{update:c=>({units:Math.max(0,c.units-1)}),reply}}}});
  assert.deepEqual(compare(config(c=>c.units>0?'GRANT':null),'silent'),{result:'FAILS',depth:3,code:'STUCK'});
  assert.equal(compare(config(()=>'GRANT'),'answers').result,'EXHAUSTED');
  // A pending parent input that wakes the child is not a dead end.
  const open={...config(()=>null),parentEvents:['OPEN']};
  open.parent={...open.parent,on:{...open.parent.on,OPEN:{broadcast:()=>'GRANT'}}};
  assert.equal(compare(open,'opened too early').code,'STUCK');
});

test('an input without effect is kept, and forbidStates does not project away the other children',()=>{
  // CANCEL sent while idle does nothing. Using it up would report a false dead end.
  const r=run(shop('returned',{count:1,awaiting:['waiting'],lostReplies:1}));
  assert.equal(r.result,'EXHAUSTED');
  const plain={count:2,child:{initial:'a',states:{a:{on:{GO:{target:'b'}}},b:{}}},events:['GO'],forbidStates:['b'],staticReduction:true};
  assert.equal(run(plain).result,'FAILS');
  const quiet={...plain,child:{initial:'a',states:{a:{on:{GO:{target:'b'}}},b:{},c:{}}},forbidStates:['c'],awaiting:['a']};
  assert.equal(run(quiet).result,'EXHAUSTED');
});

test('an endless exchange cannot hide a waiting child',()=>{
  const child={initial:'idle',states:{idle:{on:{PLAY:{target:'play',send:'PING'},ASK:{target:'waiting',send:'TAKE'}}},
    play:{on:{PONG:{target:'play',send:'PING'}}},waiting:{on:{GRANT:{target:'held'}}},held:{}}};
  const config={count:2,child,replyDelivery:'ordered',events:['PLAY','ASK'],awaiting:['waiting'],invariant:()=>true,
    parent:{context:{},replies:['PONG','GRANT'],on:{PING:{reply:()=>'PONG'},TAKE:{reply:()=>'GRANT'}}}};
  assert.equal(compare(config,'endless').code,'ENDLESS_EXCHANGE');
  assert.equal(compare({...config,awaiting:undefined},'not asked',[{}]).result,'EXHAUSTED');
});

test('randomized faults agree with the independent reference',()=>{
  const rng=seed=>()=>((seed=Math.imul(seed^seed>>>15,0x2c1b3c6d)+0x9e3779b9|0)>>>0)/2**32;
  const updates=[c=>({a:Math.min(c.a+1,2)}),c=>({a:Math.max(c.a-1,-2)}),c=>({a:c.a?0:1})];
  const seen={};
  for (let seed=1;seed<=260;seed++) {
    const r=rng(seed),pick=a=>a[Math.floor(r()*a.length)];
    const names=['s0','s1','s2'],events=['E0','E1'].slice(0,1+Math.floor(r()*2)),replies=['R0','R1'],states={};
    for (const id of names) {
      const on={};
      for (const e of events) if (r()<0.6) { on[e]={target:pick(names)}; if (r()<0.8) on[e].send=pick(['M0','M1']); }
      for (const e of replies) if (r()<0.6) { on[e]={target:pick(names)}; if (r()<(seed%3?0.3:0.95)) on[e].send=pick(['M0','M1']); }
      states[id]={on};
    }
    for (const e of replies) states.s0.on[e]??={target:pick(names)};
    const on={};
    for (const type of ['M0','M1']) {
      const k=Math.floor(r()*3)-1,yes=pick(replies),no=pick([...replies,null]);
      on[type]={update:pick(updates)};
      if (r()<0.8) on[type].reply=c=>c.a>=k?yes:no;
      if (r()<0.2) on[type].broadcast=c=>c.a<k?yes:no;
    }
    const k=Math.floor(r()*3)-1,probe=pick(names),loose=r()<0.4,flying=r()<0.3?1:0;
    const config={count:1+Math.floor(r()*2),child:{initial:'s0',states},events,parent:{context:{a:0},replies,on},
      replyDelivery:pick(['ordered','unordered']),duplicateReplies:Math.floor(r()*3),lostReplies:Math.floor(r()*2),
      ...(r()<0.6?{awaiting:[pick(['s1','s2'])]}:{}),
      invariant:(c,s,f)=>loose || !(s.a===k && c[probe]>=1 && f.R0>=flying)};
    const want=reference(config,1500);
    const kind=want.code??want.result;
    seen[kind]=(seen[kind]??0)+1;
    if (kind!=='UNKNOWN') compare(config,'seed '+seed,seed%10?[{},{staticReduction:true}]:[{},{symmetry:false}]);
  }
  assert.ok(seen.FAILS>=25 && seen.STUCK>=25 && seen.EXHAUSTED>=60 && seen.ENDLESS_EXCHANGE>=3 && (seen.UNKNOWN??0)<=60,JSON.stringify(seen));
});

test('fault options are validated with their reasons',()=>{
  for (const [extra,reason] of [[{duplicateReplies:-1},'INVALID_REPLY_FAULTS'],[{lostReplies:1.5},'INVALID_REPLY_FAULTS'],[{duplicateReplies:17},'INVALID_REPLY_FAULTS'],
    [{duplicateReplies:1,replyDelivery:undefined,child:{initial:'a',states:{a:{on:{GRANT:{target:'a'},DENY:{target:'a'}}}}}},'REPLY_DELIVERY_REQUIRED'],
    [{lostReplies:1,replyDelivery:undefined},'REPLY_DELIVERY_REQUIRED'],
    [{awaiting:[]},'INVALID_AWAITING_STATES'],[{awaiting:['missing']},'INVALID_AWAITING_STATES'],[{awaiting:'waiting'},'INVALID_AWAITING_STATES'],
    [{count:1024,events:['ASK'],duplicateReplies:1,lostReplies:1},'INVALID_REPLICA_OPTIONS']]) {
    const r=run({...shop('returned'),...extra});
    assert.equal(r.result,'UNKNOWN');
    assert.equal(r.reason,reason);
  }
});

test('the guide example runs as documented in both languages',()=>{
  for (const file of ['docs/xstate-v6.md','docs/xstate-v6.en.md']) {
    const code=[...fs.readFileSync(file,'utf8').matchAll(/```js\r?\n([\s\S]*?)```/g)].map(m=>m[1]).filter(s=>s.includes('duplicateReplies'));
    assert.equal(code.length,1,file);
    const load=text=>new Function('exploreReplicas','require',text+'\nreturn result;')(exploreReplicas,require);
    const change=(text,a,b)=>{ assert.ok(text.includes(a),a); return text.replace(a,b); };
    const bad=load(code[0]);
    assert.deepEqual([bad.code,bad.trace.length,bad.confirmation.confirmed],['INVARIANT_VIOLATION',4,true],file);
    const fixed=change(code[0],"{target: 'cancelled', send: 'RETURN'}","{target: 'returned', send: 'RETURN'}");
    assert.equal(load(fixed).result,'EXHAUSTED',file);
    assert.equal(load(change(fixed,"events: ['ASK', 'CANCEL']","events: ['ASK']")).code,'STUCK',file);
  }
});

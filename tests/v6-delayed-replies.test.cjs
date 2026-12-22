'use strict';
// Answers wait in the parent, so other inputs may arrive first.
const test=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs');
const x=require('xstate-v6');
const {exploreReplicas}=require('@stateprove/xstate/v6.cjs');
const {reference}=require('./population-reference.cjs');
const LIMIT=20000;
const run=(config,extra)=>exploreReplicas(x,{maxStates:LIMIT,maxDepth:1000,...config,...extra});
function compare(config,label,variants=[{},{symmetry:false},{staticReduction:true}]) {
  const want=reference(config);
  for (const extra of variants) {
    const got=run(config,extra),where=label+' '+JSON.stringify([extra,want,got]);
    assert.equal(got.result,want.result,where);
    if (want.result==='FAILS') {
      assert.equal(got.trace.length,want.depth,where);
      assert.deepEqual(got.confirmation,{confirmed:true,mode:'ACTOR',step:want.depth},where);
    } else if (extra.symmetry===false) assert.ok(got.states>=want.full,where);
    else if (!extra.staticReduction) assert.equal(got.states,want.orbits,where);
  }
  return want;
}
// A buyer may cancel while waiting. Without RETURN a late GRANT is dropped and its unit is lost.
const shop=(count,fixed,replyDelivery)=>({count,replyDelivery,events:['ASK','CANCEL'],
  child:{initial:'idle',states:{idle:{on:{ASK:{target:'waiting',send:'TAKE'}}},
    waiting:{on:{GRANT:{target:'held'},DENY:{target:'refused'},CANCEL:{target:'cancelled'}}},held:{},refused:{},
    cancelled:fixed?{on:{GRANT:{target:'cancelled',send:'RETURN'}}}:{}}},
  parent:{context:{units:2},replies:['GRANT','DENY'],on:{RETURN:c=>({units:c.units+1}),
    TAKE:{update:c=>({units:Math.max(0,c.units-1)}),reply:c=>c.units>0?'GRANT':'DENY'}}},
  invariant:(counts,c,inFlight)=>counts.held+c.units+(inFlight?inFlight.GRANT:0)===2});

test('a late answer after a cancel is found only when answers are delayed',()=>{
  assert.equal(compare(shop(3,false,undefined),'immediate').result,'EXHAUSTED');
  for (const mode of ['ordered','unordered']) {
    assert.deepEqual(compare(shop(3,false,mode),mode),{result:'FAILS',depth:3});
    assert.equal(compare(shop(3,true,mode),mode+' fixed').result,'EXHAUSTED');
  }
  const {trace}=run(shop(3,false,'ordered'));
  assert.deepEqual(trace.map(op=>op.event),[{type:'ASK'},{type:'CANCEL'},{type:'stateprove.deliver',to:'unit0',message:'GRANT'}]);
  assert.deepEqual(trace.map(op=>op.address),['population/unit0','population/unit0','population']);
});

test('overtaking is explored only when answers are unordered',()=>{
  // CLOSED ends a session. A GRANT that arrives after it reopens the session.
  const config=replyDelivery=>({count:2,replyDelivery,events:['ASK'],parentEvents:['CLOSE'],
    child:{initial:'idle',states:{idle:{on:{ASK:{target:'waiting',send:'TAKE'},CLOSED:{target:'closed'}}},
      waiting:{on:{GRANT:{target:'open'},CLOSED:{target:'closed'}}},open:{on:{CLOSED:{target:'closed'}}},
      closed:{on:{GRANT:{target:'open'}}}}},
    parent:{context:{closed:false},replies:['GRANT','CLOSED'],on:{
      TAKE:{reply:c=>c.closed?null:'GRANT'},CLOSE:{update:()=>({closed:true}),broadcast:()=>'CLOSED'}}},
    invariant:(counts,c,f)=>!(c.closed && f.CLOSED===0 && f.GRANT===0 && counts.open>0)});
  assert.equal(compare(config('ordered'),'ordered').result,'EXHAUSTED');
  assert.equal(compare(config('unordered'),'unordered').result,'FAILS');
});

test('randomized delayed conversations agree with the independent reference',()=>{
  const rng=seed=>()=>((seed=Math.imul(seed^seed>>>15,0x2c1b3c6d)+0x9e3779b9|0)>>>0)/2**32;
  const updates=[c=>({a:Math.min(c.a+1,3)}),c=>({a:Math.max(c.a-1,-3)}),c=>({a:c.a?0:1}),c=>({a:0-c.a})];
  const seen={FAILS:0,EXHAUSTED:0,skipped:0};
  let chained=0,orderMatters=0;
  for (let seed=1;seed<=130;seed++) {
    const r=rng(seed),pick=a=>a[Math.floor(r()*a.length)];
    const names=['s0','s1','s2'].slice(0,2+Math.floor(r()*2)),events=['E0','E1'].slice(0,1+Math.floor(r()*2));
    const replies=['R0','R1'],states={};
    for (const id of names) {
      const on={};
      for (const e of events) if (r()<0.8) { on[e]={target:pick(names)}; if (r()<0.8) on[e].send=pick(['M0','M1']); }
      for (const e of replies) if (r()<0.7) { on[e]={target:pick(names)}; if (r()<0.15) { on[e].send=pick(['M0','M1']); chained++; } }
      states[id]={on};
    }
    for (const e of replies) states.s0.on[e]??={target:pick(names)};
    const on={};
    for (const type of ['M0','M1']) {
      const k=Math.floor(r()*4)-1,yes=pick(replies),no=pick([...replies,null]);
      on[type]={update:pick(updates)};
      if (r()<0.7) on[type].reply=c=>c.a>=k?yes:no;
      if (r()<0.3) on[type].broadcast=c=>c.a<k?yes:no;
    }
    const k=Math.floor(r()*3)-1,probe=pick(names),m=1,flying=Math.floor(r()*1.7);
    const config={count:1+Math.floor(r()*2),child:{initial:'s0',states},events,parent:{context:{a:0},replies,on},
      invariant:(c,s,f)=>!(s.a===k && c[probe]>=m && f.R0>=flying)};
    const wants=['ordered','unordered'].map(replyDelivery=>{
      const c={...config,replyDelivery},want=reference(c,2000);
      // An endless exchange has no finite result. The search reports its limit.
      if (want.result==='UNKNOWN') { seen.skipped++; return want; }
      seen[want.result]++;
      return compare(c,'seed '+seed+' '+replyDelivery,seed%10?[{},{staticReduction:true}]:undefined);
    });
    if (JSON.stringify(wants[0])!==JSON.stringify(wants[1])) orderMatters++;
  }
  assert.ok(seen.FAILS>=50 && seen.EXHAUSTED>=100 && seen.skipped<=20 && chained>=30 && orderMatters>=5,
    JSON.stringify([seen,chained,orderMatters]));
});

test('an endless exchange stops at the limit instead of running forever',()=>{
  const ping={count:1,replyDelivery:'ordered',events:['GO'],child:{initial:'a',states:{a:{on:{GO:{target:'a',send:'PING'},PONG:{target:'a',send:'PING'}}}}},
    parent:{context:{n:0},replies:['PONG'],on:{PING:{update:c=>({n:c.n+1}),reply:()=>'PONG'}}},invariant:()=>true};
  const r=run(ping,{maxStates:50});
  assert.deepEqual([r.result,r.code,r.states],['UNKNOWN','LIMIT',50]);
  // The same machine is refused when the runtime would drain it in one step.
  assert.equal(run(ping,{replyDelivery:'immediate'}).reason,'SEND_ON_REPLY');
});

test('conditions see totals only, and callbacks never see the waiting answers',()=>{
  const facts=[],inputs=[];
  const base=shop(2,true,'ordered'),spy=fn=>(...args)=>{ inputs.push(args); return fn(...args); };
  const {TAKE,RETURN}=base.parent.on;
  const r=run({...base,parent:{...base.parent,on:{RETURN,TAKE:{update:spy(TAKE.update),reply:spy(TAKE.reply)}}},
    invariant:(...args)=>{ facts.push(args); return true; }});
  assert.equal(r.result,'EXHAUSTED');
  for (const args of facts) {
    assert.deepEqual(args.map(a=>Object.keys(a)),[['idle','waiting','held','refused','cancelled'],['units'],['GRANT','DENY']]);
    assert.ok(args.every(Object.isFrozen));
  }
  assert.ok(facts.some(([,,f])=>f.GRANT===2));
  for (const args of inputs) assert.deepEqual([Object.keys(args[0]),args[1]],[['units'],{type:'TAKE'}]);
  for (const [extra,reason] of [[{replyDelivery:'late'},'INVALID_REPLY_DELIVERY'],[{replyDelivery:null},'INVALID_REPLY_DELIVERY'],
    [{parent:undefined,child:{initial:'a',states:{a:{}}}},'REPLIES_REQUIRED'],
    [{parent:{context:{},on:{TAKE:c=>c,RETURN:c=>c}}},'REPLIES_REQUIRED'],
    [{count:1024,events:['ASK'],parent:{...base.parent,replies:Array.from({length:10},(_,i)=>'R'+i)}},'INVALID_REPLICA_OPTIONS']]) {
    const bad=run({...base,...extra});
    assert.deepEqual([bad.result,bad.reason],['UNKNOWN',reason]);
  }
});

test('the guide example runs as documented in both languages',()=>{
  for (const file of ['docs/xstate-v6.md','docs/xstate-v6.en.md']) {
    const code=[...fs.readFileSync(file,'utf8').matchAll(/```js\r?\n([\s\S]*?)```/g)].map(m=>m[1]).filter(s=>s.includes('replyDelivery') && !/duplicateReplies|attempts/.test(s));
    assert.equal(code.length,1,file);
    const load=text=>new Function('exploreReplicas','require',text+'\nreturn result;')(exploreReplicas,require);
    const result=load(code[0]);
    assert.deepEqual([result.result,result.trace.length,result.confirmation.confirmed],['FAILS',3,true],file);
    // the fix and the immediate mode described below the example
    const fixed=code[0].replace('cancelled: {}',"cancelled: {on: {GRANT: {target: 'cancelled', send: 'RETURN'}}}");
    assert.notEqual(fixed,code[0]);
    assert.equal(load(fixed).result,'EXHAUSTED');
  }
});

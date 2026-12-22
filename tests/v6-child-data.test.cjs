'use strict';
// Children with their own data, guards and data in messages.
const test=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs');
const x=require('xstate-v6');
const {exploreReplicas}=require('@stateprove/xstate/v6.cjs');
const {reference}=require('./population-reference.cjs');
const run=(config,extra)=>exploreReplicas(x,{maxStates:30000,maxDepth:1000,...config,...extra});
const forbid=({forbidStates,...config})=>forbidStates?{...config,invariant:k=>forbidStates.every(id=>k[id]===0)}:config;
function compare(config,label,variants=[{},{symmetry:false},{staticReduction:true}]) {
  const want=reference(forbid(config));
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
const order=c=>({order:c.order,amount:c.amount});
// A payment is sent again after a timeout. `once` lets the parent remember orders.
const pay=(once,extra)=>({count:2,replyDelivery:'ordered',events:['PAY','TIMEOUT','TIMEOUT'],
  child:{initial:'idle',context:[{order:'A',amount:10,attempts:1},{order:'B',amount:20,attempts:1}],states:{
    idle:{on:{PAY:{target:'waiting',send:'CHARGE',data:order}}},
    waiting:{on:{PAID:{target:'paid'},TIMEOUT:[{guard:c=>c.attempts<2,target:'waiting',send:'CHARGE',data:order,
      update:c=>({...c,attempts:c.attempts+1})},{target:'gaveUp'}]}},paid:{},gaveUp:{}}},
  parent:{context:{charged:{}},replies:['PAID'],on:{CHARGE:{reply:()=>'PAID',
    update:(c,{data:d})=>once && c.charged[d.order]?c:{charged:{...c.charged,[d.order]:(c.charged[d.order]??0)+d.amount}}}}},
  invariant:(counts,c,f,children)=>children.every(({context:o})=>(c.charged[o.order]??0)<=o.amount),...extra});

test('a retry before the answer charges one order twice',()=>{
  assert.deepEqual(compare(pay(false),'twice'),{result:'FAILS',depth:2});
  assert.equal(compare(pay(true),'once').orbits,324);
  // the retry limit comes from the child's own data
  const tries=n=>pay(true,{invariant:(k,c,f,children)=>children.every(({context:o})=>o.attempts<n)});
  assert.deepEqual(compare(tries(2),'second try'),{result:'FAILS',depth:2});
  assert.equal(compare(tries(3),'no third try').result,'EXHAUSTED');
});

test('children with equal data are merged and children with different data are not',()=>{
  const same=pay(true,{child:{...pay(true).child,context:{order:'A',amount:10,attempts:1}}});
  const one=compare(same,'same'),two=compare(pay(true),'different');
  assert.ok(one.orbits<one.full*0.6,JSON.stringify(one));
  assert.equal(two.orbits,two.full);
  // Only B can reach the state, so a check of the first child alone would miss it.
  const plain=context=>({count:2,events:['GO'],forbidStates:['big'],child:{initial:'a',context,
    states:{a:{on:{GO:[{guard:c=>c.n>5,target:'big'},{target:'small'}]}},big:{},small:{}}}});
  assert.deepEqual(compare(plain([{n:1},{n:9}]),'only the second'),{result:'FAILS',depth:1});
  assert.equal(compare(plain({n:1}),'shared').result,'EXHAUSTED');
  assert.equal(compare(plain({n:9}),'shared').result,'FAILS');
});

test('a self-loop that changes data is an effect, and one that does not is optional',()=>{
  const count=(update,extra)=>({count:2,events:['ADD','ADD','END'],child:{initial:'a',context:{n:0},states:{
    a:{on:{ADD:{target:'a',update},END:{guard:c=>c.n===2,target:'z'}}},z:{}}},invariant:()=>true,...extra});
  assert.deepEqual(compare(count(c=>({n:c.n+1}),{invariant:k=>k.z===0}),'needs both'),{result:'FAILS',depth:3});
  // END is useless until both ADD inputs arrived. It is kept, so no child gets stuck.
  assert.equal(compare(count(c=>({n:c.n+1}),{awaiting:['a']}),'gets there').result,'EXHAUSTED');
  assert.deepEqual(compare(count(c=>({n:c.n}),{awaiting:['a']}),'never'),{result:'FAILS',depth:0,code:'STUCK'});
});

test('callbacks and conditions see values only, whole updates and a fixed order',()=>{
  const seen=[],facts=[],spy=fn=>(...args)=>{ seen.push(args); return fn(...args); };
  const child={initial:'a',context:[{z:1,id:'B'},{z:2,id:'A'}],states:{
    a:{on:{GO:{guard:spy(()=>true),target:'b',send:'TELL',data:spy(c=>c.id),update:spy(c=>({id:c.id}))}}},b:{}}};
  const parent={context:{log:[]},on:{TELL:spy((c,e)=>({log:[...c.log,e.data]})),OPEN:spy(c=>c)}};
  const r=run({count:2,child,parent,events:['GO'],parentEvents:['OPEN'],invariant:(...args)=>{ facts.push(args); return true; }});
  assert.equal(r.result,'EXHAUSTED');
  for (const [context,event] of seen) {
    assert.ok(Object.isFrozen(context) && Object.isFrozen(event));
    if (event.type==='GO') assert.deepEqual([Object.keys(context),Object.keys(event)],[['id','z'],['type']]);
    else assert.deepEqual(Object.keys(event),event.type==='TELL'?['type','data']:['type']);
  }
  for (const [counts,,inFlight,children] of facts) {
    assert.equal(inFlight,undefined);
    assert.ok(Object.isFrozen(counts) && Object.isFrozen(children) && children.every(k=>Object.isFrozen(k) && Object.isFrozen(k.context)));
    // sorted by content: unit0 holds B but is not listed first
    if (counts.b!==1) assert.deepEqual(children.map(k=>k.context.id),['A','B']);
    for (const k of children) assert.deepEqual(Object.keys(k.context),k.state==='b'?['id']:['id','z']);
  }
  const bare=[];
  run({count:1,child:{initial:'a',context:{n:0},states:{a:{}}},events:['GO'],invariant:(...args)=>{ bare.push(args); return true; }});
  assert.deepEqual(bare[0],[{a:1},undefined,undefined,[{state:'a',context:{n:0}}]]);
});

test('insertion order of keys does not separate states',()=>{
  const child={initial:'a',context:[{id:'A'},{id:'B'}],states:{a:{on:{GO:{target:'b',send:'TELL',data:c=>c.id}}},b:{}}};
  const r=compare({count:2,child,events:['GO'],parent:{context:{},on:{TELL:(c,e)=>({...c,[e.data]:1})}},invariant:()=>true},'keys');
  assert.equal(r.orbits,4);
});

test('randomized children with data agree with the independent reference',()=>{
  const rng=seed=>()=>((seed=Math.imul(seed^seed>>>15,0x2c1b3c6d)+0x9e3779b9|0)>>>0)/2**32;
  const seen={};
  for (let seed=1;seed<=300;seed++) {
    const r=rng(seed),pick=a=>a[Math.floor(r()*a.length)],int=(a,b)=>a+Math.floor(r()*(b-a+1));
    const names=['s0','s1','s2'].slice(0,int(2,3)),events=pick([['E0'],['E0','E1'],['E0','E0'],['E0','E1','E0']]),replies=['R0','R1'],states={};
    const hub=r()<0.8,mode=pick(['immediate','ordered','unordered']),delayed=hub && mode!=='immediate';
    const updates=[c=>({...c,n:Math.min(c.n+1,2)}),c=>({...c,n:0}),c=>({n:2-c.n,id:c.id}),c=>({...c})];
    const datas=[c=>c.n,c=>({id:c.id,n:c.n}),(c,e)=>[e.type,c.id]];
    const edge=(guard,send)=>{
      const e={target:pick(names)},k=int(0,2);
      if (guard) e.guard=r()<0.5?c=>c.n>=k:c=>c.n!==k;
      if (r()<0.6) e.update=pick(updates);
      if (send) { e.send=pick(['M0','M1']); if (r()<0.7) e.data=pick(datas); }
      return e;
    };
    for (const id of names) {
      const on={};
      for (const e of ['E0','E1']) if (r()<0.75) {
        const send=()=>hub && r()<0.7;
        on[e]=r()<0.5?[edge(true,send()),edge(r()<0.4,send())]:edge(r()<0.5,send());
      }
      if (hub) for (const e of replies) if (r()<0.6) on[e]=edge(r()<0.4,delayed && r()<0.2);
      states[id]={on};
    }
    if (hub) for (const e of replies) states.s0.on[e]??={target:pick(names)};
    const value=d=>typeof d==='number'?d:Array.isArray(d)?1:d?.n??0,on={};
    for (const type of ['M0','M1']) {
      const k=int(0,2),yes=pick(replies),no=pick([...replies,null]),byId=r()<0.3;
      on[type]={update:byId?(c,e)=>({...c,['k'+(e.data?.id??'')]:1}):(c,e)=>({...c,a:(c.a+value(e.data)+1)%3})};
      if (r()<0.7) on[type].reply=(c,e)=>value(e.data)+c.a>=k?yes:no;
      if (r()<0.2) on[type].broadcast=c=>c.a<k?yes:no;
    }
    const count=int(1,2),n=int(0,2),a=int(0,2),probe=pick(names),loose=r()<0.15,joint=r()<0.4;
    const context=r()<0.5?{n:int(0,1),id:'x'}:Array.from({length:count},(_,i)=>({n:int(0,1),id:'xy'[i]}));
    const config={count,events,child:{initial:'s0',context,states},
      ...(r()<0.4 && names.length>1?{awaiting:[pick(names.slice(1))]}:{}),
      ...(hub?{parent:{context:{a:0},replies,on}}:{}),
      ...(delayed?{replyDelivery:mode,duplicateReplies:int(0,1),lostReplies:int(0,1)}:{}),
      ...(!hub && r()<0.5?{forbidStates:[names[names.length-1]]}:
        {invariant:(k,c,f,kids)=>loose || !((!c || !joint || c.a===a) && kids.some(o=>o.state===probe && o.context.n>=n))})};
    const want=reference(forbid(config),1500),kind=want.code??want.result;
    seen[kind]=(seen[kind]??0)+1;
    if (kind!=='UNKNOWN') compare(config,'seed '+seed,seed%5?[{},{staticReduction:true}]:[{},{symmetry:false}]);
  }
  assert.ok(seen.FAILS>=80 && seen.EXHAUSTED>=80 && seen.STUCK>=15 && (seen.UNKNOWN??0)<=40,JSON.stringify(seen));
});

test('errors in child callbacks and invalid data give UNKNOWN with the reason',()=>{
  let n=0;
  const one=(edge,context={n:0},extra={})=>({count:2,events:['GO'],invariant:()=>true,
    child:{initial:'a',...(context===null?{}:{context}),states:{a:{on:{GO:edge}},b:{}}},...extra});
  const b={target:'b'};
  for (const [config,reason] of [
    [one({...b,update:()=>({n:++n})}),'IMPURE_CHILD'],[one({...b,guard:()=>++n%2===0}),'IMPURE_CHILD'],
    [one({...b,guard:()=>1}),'INVALID_GUARD_RESULT'],[one({...b,update:()=>5}),'INVALID_CHILD_CONTEXT'],
    [one({...b,update:()=>[1]}),'INVALID_CHILD_CONTEXT'],[one({...b,update:()=>undefined}),/plain data/],
    [one({...b,update:c=>{ c.n++; return c; }}),/read only/],[one({...b,guard:()=>{ throw Error('MINE'); }}),'MINE'],
    [one(b,[{n:0}]),'INVALID_CHILD_CONTEXT'],[one(b,[{n:0},3]),'INVALID_CHILD_CONTEXT'],[one(b,7),'INVALID_CHILD_CONTEXT'],
    [one(b,{at:new Date(0)}),/plain object/],[one({...b,update:c=>c},null),'CHILD_CONTEXT_REQUIRED'],
    [one({...b,data:c=>c}),'DATA_REQUIRES_SEND'],[one({...b,update:'x'}),'INVALID_CHILD_CALLBACK'],
    [one([]),'INVALID_REPLICA_EVENTS'],[one([b,{target:'a'}]),'UNREACHABLE_CHILD_EDGE'],
    [one({...b,actions:[]}),'UNSUPPORTED_REPLICA_CONFIG'],
    [one([{...b,guard:()=>false},{target:'b',send:'M'}]),'SEND_REQUIRES_PARENT'],
    [one({...b,send:'M',data:()=>()=>1},{n:0},{parent:{context:{},on:{M:c=>c}}}),/plain data/]]) for (const symmetry of [true,false]) {
    n=0;
    const r=run(config,{symmetry}),where=JSON.stringify([String(reason),r]);
    assert.equal(r.result,'UNKNOWN',where);
    if (typeof reason==='string') assert.equal(r.reason,reason,where); else assert.match(r.reason,reason,where);
  }
});

test('an error while a child handles an answer is reported, not a verdict on the others',()=>{
  const child={initial:'a',context:{n:0},states:{a:{on:{GO:{target:'b',send:'M'}}},
    b:{on:{R:{guard:()=>{ throw Error('MINE'); },target:'a'}}}}};
  for (const replyDelivery of ['immediate','ordered']) for (const way of ['reply','broadcast']) for (const symmetry of [true,false]) {
    const r=run({count:2,child,replyDelivery,symmetry,events:['GO'],invariant:()=>true,
      parent:{context:{},replies:['R'],on:{M:{[way]:()=>'R'}}}});
    assert.deepEqual([r.result,r.reason],['UNKNOWN','MINE']);
  }
});

test('the guide example runs as documented in both languages',()=>{
  for (const file of ['docs/xstate-v6.md','docs/xstate-v6.en.md']) {
    const code=[...fs.readFileSync(file,'utf8').matchAll(/```js\r?\n([\s\S]*?)```/g)].map(m=>m[1]).filter(s=>s.includes('attempts'));
    assert.equal(code.length,1,file);
    const load=text=>new Function('exploreReplicas','require',text+'\nreturn result;')(exploreReplicas,require);
    const bad=load(code[0]);
    assert.deepEqual([bad.result,bad.trace.map(op=>op.event.type).join(),bad.confirmation.confirmed],['FAILS','PAY,TIMEOUT',true],file);
    const fixed=code[0].replace('(c, {data}) => ({charged','(c, {data}) => c.charged[data.order] ? c : ({charged');
    assert.notEqual(fixed,code[0]);
    const good=load(fixed);
    assert.deepEqual([good.result,good.states],['EXHAUSTED',324],file);
  }
});

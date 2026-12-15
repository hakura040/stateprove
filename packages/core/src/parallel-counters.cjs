'use strict';
// Synchronous integer counters. Each rule reads and writes its own
// coordinate only. One input per label makes the joint update atomic.
const lit = value => ({kind:'Literal',literalType:'int',value});
const ref = i => ({kind:'NameExpression',parts:['x'+i]});
const op = (operator,left,right) => ({kind:'BinaryExpression',operator,left,right});
function fold(operator,xs) {
  while (xs.length>1) {
    const next=[];
    for (let i=0;i<xs.length;i+=2) next.push(i+1<xs.length ? op(operator,xs[i],xs[i+1]) : xs[i]);
    xs=next;
  }
  return xs[0];
}
function check(ok) {
  if (!ok) throw new TypeError('Expected integer counters, bounded options and nonempty forbidden intervals');
}
function interval(x,rule) {
  check(x && Object.getPrototypeOf(x)===Object.prototype &&
    Object.keys(x).every(k=>['min','max'].includes(k) || (rule && ['event','delta'].includes(k))));
  for (const k of ['min','max']) if (Object.hasOwn(x,k)) check(Number.isSafeInteger(x[k]));
  check(x.min===undefined || x.max===undefined || x.min<=x.max);
  if (!rule) check(x.min!==undefined || x.max!==undefined);
}
function matches(v,x) {
  return (x.min===undefined || v>=BigInt(x.min)) && (x.max===undefined || v<=BigInt(x.max));
}
function conditions(i,x,negate) {
  const xs=[];
  if (x.min!==undefined) xs.push(op(negate?'<':'>=',ref(i),lit(x.min)));
  if (x.max!==undefined) xs.push(op(negate?'>':'<=',ref(i),lit(x.max)));
  return xs;
}
function compile(machines,forbidden) {
  const ids=new Map(), labels=new Map();
  const values=machines.map(({id,initial,transitions},i)=>{
    check(typeof id==='string' && id && !ids.has(id) && Number.isSafeInteger(initial) && Array.isArray(transitions));
    ids.set(id,i);
    for (const t of transitions) {
      interval(t,true);
      check(typeof t.event==='string' && t.event && Number.isSafeInteger(t.delta));
      if (!labels.has(t.event)) labels.set(t.event,new Map());
      const row=labels.get(t.event);
      check(!row.has(i));
      row.set(i,t);
    }
    return {name:'x'+i,storage:'var',type:'int',initial:{type:'int',value:initial}};
  });
  const bad=forbidden.map(p=>{
    check(p && [Object.prototype,null].includes(Object.getPrototypeOf(p)) && Object.keys(p).length);
    return Object.entries(p).map(([id,x])=>{
      check(ids.has(id));
      interval(x,false);
      return [ids.get(id),x];
    });
  });
  const invariant=fold('AND',bad.map(p=>fold('OR',p.flatMap(([i,x])=>conditions(i,x,true)))));
  const events=[],transitions=[];
  for (const row of labels.values()) {
    const trigger='E'+events.length;
    events.push({name:trigger,parameters:[]});
    const guards=[...row].flatMap(([i,x])=>conditions(i,x,false));
    transitions.push({id:'T'+trigger,source:'Run',sourceKind:'state',trigger,triggerKind:'event',
      kind:'internal',target:null,rank:[1,1,1],guard:fold('AND',guards) ?? null,
      action:{kind:'Block',statements:[...row].map(([i,t])=>({kind:'AssignmentStatement',
        target:'x'+i,expression:op('+',ref(i),lit(t.delta))}))}});
  }
  const states=[{name:'Run',parent:null,leaf:true,initialChild:null,entry:null,exit:null,invariant}];
  const model={name:'Counters',initial:'Run',values,events,states,transitions,enums:[],timers:[],
    limits:{microsteps:64,evaluations:100000}};
  return {model,labels,bad};
}

// Search concrete prefixes with exact integers. Exhaustion or limits never
// turn an unconfirmed symbolic counterexample into a proof.
function replay(machines,labels,bad,maxStates,deadline) {
  const first=machines.map(m=>BigInt(m.initial));
  const queue=[{v:first}], seen=new Set([first.join(',')]);
  for (let node of queue) {
    const index=bad.findIndex(p=>p.every(([i,x])=>matches(node.v[i],x)));
    if (index>=0) {
      const trace=[], snapshots=[];
      for (;node;node=node.prev) {
        snapshots.push(node.v.map(String));
        if (node.prev) trace.push(node.event);
      }
      return {result:'FAILS',code:'FORBIDDEN',index,trace:trace.reverse(),snapshots:snapshots.reverse()};
    }
    if (Date.now()>=deadline) return null;
    for (const [event,row] of labels) {
      const v=node.v.slice();
      let enabled=true;
      for (const [i,t] of row) {
        if (!matches(v[i],t)) { enabled=false; break; }
        v[i]+=BigInt(t.delta);
      }
      const key=v.join(',');
      if (!enabled || seen.has(key) || seen.size>=maxStates) continue;
      seen.add(key);
      queue.push({v,event,prev:node});
    }
  }
  return null;
}
function createCounters(encoder,ic3prove) {
  return function proveParallelCounters(machines,{forbidden,maxStates=10000,timeoutMs=5000,checkDeadlock=false}={}) {
    check(Array.isArray(machines) && machines.length && Array.isArray(forbidden) && forbidden.length &&
      !checkDeadlock && [maxStates,timeoutMs].every(n=>Number.isSafeInteger(n)&&n>0));
    const {model,labels,bad}=compile(Array.from(machines),Array.from(forbidden));
    const deadline=Date.now()+timeoutMs;
    const {result,queries,ms}=ic3prove(encoder(model,{math:true}),model,{deadline});
    const symbolic={result,queries,ms,rules:labels.size};
    if (result==='PROVED') return {result,code:'IC3_INDUCTIVE',symbolic};
    if (result==='FAILS') {
      const witness=replay(machines,labels,bad,maxStates,deadline);
      if (witness) return {...witness,symbolic};
    }
    return {result:'UNKNOWN',code:result==='FAILS'?'REPLAY_LIMIT':'IC3_INCONCLUSIVE',symbolic};
  };
}
module.exports={createCounters};

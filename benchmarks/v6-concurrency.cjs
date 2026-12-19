'use strict';
// Synthetic fault-injection workloads. Each client submits one request.
// The coordinator deliberately lacks a check for duplicates or stale work.
const x=require('xstate-v6'),v=require('@stateprove/xstate/v6.cjs');
const cases={
  refund:['REFUND',{balance:1},c=>({balance:c.balance-1}),c=>c.balance>=0],
  inventory:['RESERVE',{reserved:0},c=>({reserved:c.reserved+1}),c=>c.reserved<=1],
  charger:['START',{charging:false},()=>({charging:true}),(c,s)=>s!=='expired'||!c.charging],
  protocol:['ACK',{accepted:false},()=>({accepted:true}),(c,s)=>s!=='expired'||!c.accepted],
  lock:['ACQUIRE',{holders:0},c=>({holders:c.holders+1}),c=>c.holders<=1],
  stop:['RUN',{stopped:false,running:false},(c,i)=>i===0?{stopped:true,running:false}:{...c,running:true},
    c=>!c.stopped||!c.running],
  agent:['EXECUTE',{authorized:false,executed:false},(c,i)=>i===0?{...c,authorized:true}:{...c,executed:true},
    c=>!c.executed||c.authorized]
};
function fixture(name,n) {
  const [type,context,update,holds]=cases[name];
  const timed=['charger','protocol'].includes(name);
  const child=x.createMachine({id:'client',initial:'ready',states:{ready:{on:{
    SEND:({event,parent},enq)=>{enq.sendTo(parent,{type,i:event.i});return {target:'sent'};}
  }},sent:{}}});
  const invoke=Array.from({length:n},(_,i)=>({id:'client'+i,src:child}));
  const root=x.createMachine({id:'coordinator',context,invoke,initial:'open',
    on:{[type]:({context,event})=>({context:update(context,event.i)})},
    states:{open:timed?{after:{1:{target:'expired'}}}:{},expired:{}}});
  const model={root},[s]=x.initialSystemTransition(model);
  const deliveries=invoke.map(({id},i)=>{
    const ref=s.actors[s.root].snapshot.children[id];
    return {address:ref['@actor'],incarnation:ref.incarnation,event:{type:'SEND',i},
      ...(timed?{notBeforeMs:1}:{})};
  });
  const actorInvariant=t=>holds(t.context,t.value);
  const options={events:[],deliveries,maxStates:256,invariant:t=>actorInvariant(t.actors[t.root].snapshot),
    ...(timed?{untilMs:1,timedPor:true}:{})};
  return {model,options,actorInvariant};
}
function measure(name,n,method) {
  const {model,options,actorInvariant}=fixture(name,n);
  const start=performance.now();
  const r=v[method](x,model,options);
  const ms=performance.now()-start;
  const confirmed=r.trace && v.replay(x,model,options,r.trace,{system:true,actorInvariant}).confirmed;
  if (r.result!=='UNKNOWN' && !confirmed) throw Error(JSON.stringify({name,n,method,r}));
  return {name,n,method,result:r.result,reason:r.reason||r.code,confirmed,states:r.states,
    transitions:r.transitions,ms:+ms.toFixed(2),peakKiB:process.resourceUsage().maxRSS};
}
module.exports={fixture,cases,measure};
if (require.main===module) {
  const [name,n,method]=process.argv.slice(2);
  if (name) console.log(JSON.stringify(measure(name,Number(n),method)));
  else for (const scenario of Object.keys(cases)) for (const count of [2,4,8,16,32])
    for (const algo of ['exploreSystem','dporDeliveries']) {
      const line=require('node:child_process').execFileSync(process.execPath,
        [__filename,scenario,String(count),algo],{encoding:'utf8'});
      process.stdout.write(line);
    }
}

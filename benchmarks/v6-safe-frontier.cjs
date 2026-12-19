'use strict';
// Run each case in a fresh process. Every delivery is optional and one-shot.
const x=require('xstate-v6'),v=require('@stateprove/xstate/v6.cjs');
function fixture(name,n) {
  if (!Number.isInteger(n)||n<1||n>18) throw Error('Expected 1..18 deliveries');
  const clients=name==='clients';
  if (!clients && !['refund','inventory'].includes(name)) throw Error('Unknown scenario');
  const child=x.createMachine({id:'client',initial:'ready',states:{
    ready:{on:{SEND:({parent},enq)=>{enq.sendTo(parent,{type:'TAKE'});return {target:'sent'};}}},
    sent:{}
  }});
  const invoke=clients?Array.from({length:n},(_,i)=>({id:'c'+i,src:child})):[];
  const root=x.createMachine({id:'ledger',initial:'active',context:{units:n,refunded:false},
    states:{active:{invoke,on:{
      REFUND:({context:c})=>({context:{units:c.refunded?c.units:c.units-1,refunded:true}}),
      TAKE:({context:c})=>({context:{...c,units:c.units-1}})
    }}}});
  const model={root},[s]=x.initialSystemTransition(model);
  const deliveries=Array.from({length:n},(_,i)=>{
    const address=clients?s.actors[s.root].snapshot.children['c'+i]['@actor']:s.root;
    const event=clients?{type:'SEND'}:name==='refund'?{type:'REFUND'}:{type:'TAKE',line:i};
    return {address,incarnation:s.actors[address].incarnation,event};
  });
  const invariant=t=>{
    const c=t.actors[t.root].snapshot.context;
    if (clients) return c.units===invoke.filter(({id})=>
      t.actors[t.actors[t.root].snapshot.children[id]['@actor']].snapshot.value==='ready').length;
    return name==='refund'?c.units===n-Number(c.refunded):c.units>=0 && c.units<=n;
  };
  return {model,options:{events:[],deliveries,invariant,maxStates:2**n,maxFrontier:2**n}};
}
function measure(name,n,reuseSteps=true) {
  const {model,options}=fixture(name,n);
  let calls=0;
  const runtime={...x,systemTransition(...args){calls++;return x.systemTransition(...args);}};
  const start=performance.now();
  const r=v.exploreSystem(runtime,model,{...options,reuseSteps});
  const ms=performance.now()-start;
  if (r.result!=='EXHAUSTED'||r.states!==2**n||r.transitions!==n*2**(n-1))
    throw Error(JSON.stringify(r));
  return {name,n,states:r.states,edges:r.transitions,frontier:r.peakFrontier,calls,
    ms:+ms.toFixed(2),peakKiB:process.resourceUsage().maxRSS};
}
module.exports={fixture,measure};
if(require.main===module) console.log(JSON.stringify(measure(process.argv[2],Number(process.argv[3]),process.argv[4]!=="off")));

'use strict';
const runtime=require('xstate-v6');

// Two refund obligations. RESTART replaces only the worker. The parent
// observes requests and models a ledger that survives worker replacement.
function refunds({policy='last',restart=true}={}) {
  if (!['last','worker','ledger'].includes(policy)) throw Error('INVALID_POLICY');
  const worker=runtime.createMachine({id:'processor',initial:'active',context:{seen:[]},
    states:{active:{on:{
      REFUND:({parent,context:{seen},event},enq)=>{
        if (policy==='ledger' || !seen.includes(event.key)) {
          enq.sendTo(parent,{type:'POST',key:event.key});
          if (policy!=='ledger') return {context:{seen:policy==='last'?[event.key]:[...seen,event.key]}};
        }
        return {};
      }
    }}}});
  const invoke={id:'worker',src:worker};
  const root=runtime.createMachine({id:'refunds',initial:'first',
    context:{requested:{A:false,B:false},posts:{A:0,B:0}},
    states:{first:{invoke,on:{RESTART:{target:'second'}}},second:{invoke}},
    on:{
      REFUND:({event,context:c},enq)=>{
        enq.sendTo('worker',event);
        return {context:{...c,requested:{...c.requested,[event.key]:true}}};
      },
      POST:({event:{key},context:c})=>{
        if (policy==='ledger' && c.posts[key]) return {};
        return {context:{...c,posts:{...c.posts,[key]:c.posts[key]+1}}};
      }
    }});
  const model={root};
  const [s]=runtime.initialSystemTransition(model);
  const input=event=>({address:s.root,incarnation:s.actors[s.root].incarnation,event});
  const deliveries=['A','B','A','B'].map(key=>input({type:'REFUND',key}));
  if (restart) deliveries.push(input({type:'RESTART'}));
  const actorInvariant=({context:c})=>['A','B'].every(k=>c.posts[k]===Number(c.requested[k]));
  const invariant=t=>actorInvariant(t.actors[t.root].snapshot);
  return {runtime,model,system:true,options:{events:[],deliveries,invariant},actorInvariant};
}
module.exports={...refunds({restart:false}),refunds};

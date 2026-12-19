'use strict';
const runtime=require('xstate-v6');

function order({repair=false,copies=1}={}) {
  // Independent webhooks. Each worker acknowledges its first success once.
  function worker(id,ack) {
    return runtime.createMachine({id,initial:'waiting',states:{
      waiting:{on:{OK:({parent},enq)=>{
        enq.sendTo(parent,{type:ack});
        return {target:'complete'};
      }}},
      complete:{}
    }});
  }
  const root=runtime.createMachine({id:'order',initial:'open',
    context:{reserved:false,paid:false,shipped:false},
    states:{open:{
      invoke:[{id:'stock',src:worker('stock','RESERVED')},{id:'payment',src:worker('payment','PAID')}],
      on:{
        RESERVED:({context})=>({context:{...context,reserved:true,shipped:context.paid}}),
        PAID:({context})=>({context:{...context,paid:true,shipped:!repair || context.reserved}})
      }
    }}
  });
  const model={root};
  const [s]=runtime.initialSystemTransition(model);
  const deliveries=Object.values(s.actors[s.root].snapshot.children).flatMap(ref=>
    Array.from({length:copies},()=>({address:ref['@actor'],incarnation:ref.incarnation,event:{type:'OK'}})));
  const actorInvariant=({context:c})=>c.shipped===(c.reserved && c.paid);
  const invariant=t=>actorInvariant(t.actors[t.root].snapshot);
  return {runtime,model,system:true,options:{events:[],deliveries,invariant,maxStates:20000},actorInvariant};
}
module.exports={...order(),order};

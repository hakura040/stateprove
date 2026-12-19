'use strict';
const runtime=require('xstate-v6');

// Each worker handles one request. CHECK and COMMIT are separate scheduling
// points. The ledger serializes messages, but a previous read can be stale.
function race({atomic=false,keys=['A','A']}={}) {
  if (!Array.isArray(keys) || keys.length!==2 || ![0,1].every(i=>['A','B'].includes(keys[i]))) throw Error('INVALID_REFUND_KEYS');
  function worker(id,key) {
    return runtime.createMachine({id,initial:'idle',states:{
      idle:{on:{CHECK:({parent},enq)=>{
        enq.sendTo(parent,{type:'READ',id,key});
        return {target:'checking'};
      }}},
      checking:{on:{FREE:{target:'approved'},TAKEN:{target:'done'}}},
      approved:{on:{COMMIT:({parent},enq)=>{
        enq.sendTo(parent,{type:'POST',key});
        return {target:'done'};
      }}},
      done:{}
    }});
  }
  const ids=['left','right'];
  const root=runtime.createMachine({id:'ledger',initial:'active',context:{A:0,B:0},
    states:{active:{
      invoke:ids.map((id,i)=>({id,src:worker(id,keys[i])})),
      on:{
        READ:({context,event},enq)=>{
          enq.sendTo(event.id,{type:context[event.key]?'TAKEN':'FREE'});
          return {};
        },
        POST:({context,event:{key}})=>{
          if (atomic && context[key]) return {};
          return {context:{...context,[key]:context[key]+1}};
        }
      }
    }}
  });
  const model={root};
  const [s]=runtime.initialSystemTransition(model);
  const deliveries=ids.flatMap((id,i)=>{
    const ref=s.actors[s.root].snapshot.children[id];
    const send=type=>({address:ref['@actor'],incarnation:ref.incarnation,event:{type}});
    return [send('CHECK'),{...send('COMMIT'),afterDeliveries:[2*i]}];
  });
  const actorInvariant=({context:c})=>c.A<=1 && c.B<=1;
  const invariant=t=>actorInvariant(t.actors[t.root].snapshot);
  return {runtime,model,system:true,options:{events:[],deliveries,invariant},actorInvariant};
}
module.exports={...race(),race};

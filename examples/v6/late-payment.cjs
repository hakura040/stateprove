'use strict';
// Each attempt owns a different worker. Webhooks are external inputs to
// the checkout, which survives cancellation and replacement of the worker.
const runtime=require('xstate-v6');
function checkout({repair=false,cancelBug=false,copies=2,deduplicate=true}={}) {
  const worker=runtime.createMachine({id:'worker',initial:'waiting',states:{waiting:{}}});
  const invoke={id:'payment',src:worker};
  const charge=({context,event})=>{
    if (repair && (event.attempt!==context.attempt || (deduplicate && context.charges!==0))) return {};
    return {context:{...context,charges:context.charges+1,credited:event.attempt}};
  };
  const root=runtime.createMachine({id:'checkout',initial:'first',context:{attempt:1,charges:0,credited:0},states:{
    first:{invoke,on:{CANCEL:{target:'cancelled'}}},
    cancelled:{on:{RETRY:({context})=>({target:'second',context:{...context,attempt:2}}),
      ...(cancelBug && !repair?{CONFIRM:charge}:{})}},
    second:{invoke,on:{CONFIRM:charge}}
  }});
  const model={root};
  const [s]=runtime.initialSystemTransition(model);
  const input=(type,afterDeliveries=[],attempt)=>({
    address:s.root,incarnation:s.actors[s.root].incarnation,afterDeliveries,
    event:attempt===undefined?{type}:{type,attempt}
  });
  const deliveries=[input('CANCEL'),input('RETRY',[0]),input('CONFIRM',[0],1),
    ...Array.from({length:copies},()=>input('CONFIRM',[1],2))];
  const actorInvariant=({value,context:c})=>c.charges<=1 &&
    (!c.charges || (value==='second' && c.credited===c.attempt));
  const invariant=state=>actorInvariant(state.actors[state.root].snapshot);
  return {runtime,model,system:true,options:{events:[],deliveries,invariant,maxStates:20000},actorInvariant};
}
module.exports={...checkout(),checkout};

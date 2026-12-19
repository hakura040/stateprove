'use strict';
const runtime=require('xstate-v6');

// One durable intent. Only the dispatcher crashes. The provider retains
// its own records and may acknowledge an accepted transfer later.
function transfer({policy='retry'}={}) {
  if (!['retry','skip','keyed'].includes(policy)) throw Error('INVALID_POLICY');
  const provider=runtime.createMachine({id:'provider',initial:'online',
    context:{key:null,transfers:0,attempts:0},states:{online:{on:{
      PAY:({context:c,event})=>({context:{
        key:event.key,attempts:c.attempts+1,
        transfers:c.transfers+Number(policy!=='keyed' || c.key!==event.key)
      }}),
      ACK:({context:c,parent},enq)=>{
        if (c.transfers) enq.sendTo(parent,{type:'RECEIPT',key:c.key});
        return {};
      }
    }}}});
  const worker=runtime.createMachine({id:'dispatcher',initial:'ready',states:{
    ready:{on:{SEND:({parent},enq)=>{
      enq.sendTo(parent,{type:'DISPATCH'});
      return {target:'sent'};
    }}},sent:{}
  }});
  const invoke={id:'worker',src:worker};
  const root=runtime.createMachine({id:'ledger',initial:'pending',
    context:{key:'transfer-1',confirmed:false},invoke:{id:'provider',src:provider},
    on:{
      DISPATCH:({context:c},enq)=>{
        enq.sendTo('provider',{type:'PAY',key:c.key});
        return {};
      },
      RECEIPT:({context:c,event})=>event.key===c.key?{context:{...c,confirmed:true}}:{}
    },
    states:{
      pending:{invoke,on:{
        SEND:(_,enq)=>{enq.sendTo('worker',{type:'SEND'});return {};},
        CRASH:{target:'down'}
      }},
      down:{on:{RECOVER:{target:'recovered'}}},
      recovered:{invoke,entry:({context:c},enq)=>{
        if (!c.confirmed && policy!=='skip') enq.sendTo('worker',{type:'SEND'});
      }}
    }});
  const model={root};
  const [s]=runtime.initialSystemTransition(model);
  const ref=s.actors[s.root].snapshot.children.provider;
  const input=(type,afterDeliveries=[])=>({address:s.root,incarnation:s.actors[s.root].incarnation,
    event:{type},afterDeliveries});
  const ack=()=>({address:ref['@actor'],incarnation:ref.incarnation,event:{type:'ACK'}});
  const deliveries=[input('SEND'),input('CRASH'),input('RECOVER',[1]),ack(),ack()];
  const safe=(snapshot,posts)=>posts<=1 &&
    (!(snapshot.context.confirmed || snapshot.value==='recovered') || posts===1);
  const invariant=t=>safe(t.actors[t.root].snapshot,t.actors[ref['@actor']].snapshot.context.transfers);
  const actorInvariant=t=>safe(t,t.children.provider.getSnapshot().context.transfers);
  return {runtime,model,system:true,options:{events:[],deliveries,invariant},actorInvariant};
}
module.exports={...transfer(),transfer};

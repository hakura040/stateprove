'use strict';
// The worker exists only after OPEN. A delayed ACK for the first worker
// must never be delivered to its replacement.
const runtime=require('xstate-v6');
const child=runtime.createMachine({id:'worker',initial:'ready',states:{
  ready:{on:{ACK:({parent},enq)=>{enq.sendTo(parent,{type:'POST'});return {};}}}
}});
const invoke={id:'worker',src:child};
const root=runtime.createMachine({id:'order',initial:'closed',context:{posted:false},
  on:{POST:()=>({context:{posted:true}})},
  states:{
    closed:{on:{OPEN:{target:'running'}}},
    running:{invoke,on:{RESTART:{target:'replacement'}}},
    replacement:{invoke}
  }});
const model={root};
const [s]=runtime.initialSystemTransition(model);
const parent=type=>({address:s.root,incarnation:s.actors[s.root].incarnation,event:{type}});
const deliveries=[parent('OPEN'),{bindAfter:0,childPath:['worker'],event:{type:'ACK'}}];
const actorInvariant=snapshot=>!snapshot.context.posted;
const options={strategy:'auto',events:[],deliveries,invariant:s=>actorInvariant(s.actors[s.root].snapshot)};
module.exports={runtime,model,system:true,options,actorInvariant,parent};

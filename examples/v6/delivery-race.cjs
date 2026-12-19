'use strict';
// A checkout can close while an acknowledgement is still in transit.
const runtime=require('xstate-v6');
const child=runtime.createMachine({id:'worker',initial:'waiting',states:{
  waiting:{on:{ACK:{target:'received'}}},received:{}
}});
const root=runtime.createMachine({id:'checkout',initial:'open',states:{
  open:{invoke:[{id:'payment',src:child},{id:'stock',src:child}],on:{CLOSE:{target:'closed'}}},
  closed:{}
}});
const model={root};
const [start]=runtime.initialSystemTransition(model);
const parent=start.actors[start.root];
const deliveries=Object.values(parent.snapshot.children).map(ref=>({
  address:ref['@actor'],incarnation:ref.incarnation,event:{type:'ACK'}
}));
deliveries.push({address:start.root,incarnation:parent.incarnation,event:{type:'CLOSE'}});
module.exports={runtime,model,system:true,options:{events:[],deliveries,requireDelivery:true,invariant:()=>true}};

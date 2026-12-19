'use strict';
// A late acknowledgement after the timeout must not trigger a second charge.
const runtime=require('xstate-v6');
const payment=runtime.createMachine({id:'payment',initial:'waiting',states:{
  waiting:{after:{10:{target:'late'}},on:{ACK:{target:'paid'}}},
  late:{on:{ACK:{target:'duplicate'}}},paid:{},duplicate:{}
}});
const root=runtime.createMachine({id:'order',initial:'open',states:{
  open:{invoke:{id:'pay',src:payment}}
}});
const model={root};
const [s]=runtime.initialSystemTransition(model);
const ref=s.actors.order.snapshot.children.pay;
const options={
  events:[],untilMs:10,tickMs:5,
  deliveries:[{address:ref['@actor'],incarnation:ref.incarnation,event:{type:'ACK'},notBeforeMs:10}],
  invariant:state=>state.actors[ref['@actor']].snapshot.value!=='duplicate'
};
const actorInvariant=snapshot=>snapshot.children.pay.getSnapshot().value!=='duplicate';
module.exports={runtime,model,system:true,options,actorInvariant};

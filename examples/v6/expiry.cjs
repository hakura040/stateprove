'use strict';
const runtime=require('xstate-v6');

// One reservation and one payment ID. Duplicate notifications refer to the same ID.
function reservation({fault='missingRefund',paymentAt=10}={}) {
  function source(id,type) {
    return runtime.createMachine({id,initial:'active',states:{active:{on:{
      NOTIFY:({parent},enq)=>{ enq.sendTo(parent,{type}); return {}; }
    }}}});
  }
  const root=runtime.createMachine({id:'order',initial:'held',
    invoke:[{id:'stock',src:source('stock','EXPIRE')},{id:'payment',src:source('payment','PAID')}],
    context:{paid:false,releases:0,refunds:0,shipped:false},
    states:{
      held:{
        after:{10:{target:'expired',context:{releases:1}}},
        on:{
          EXPIRE:{target:'expired',context:{releases:1}},
          PAID:{target:'fulfilled',context:{paid:true,shipped:true}}
        }
      },
      fulfilled:{},
      expired:{on:{
        EXPIRE:({context:c})=>fault==='doubleRelease'?{context:{...c,releases:c.releases+1}}:{},
        PAID:({context:c})=>({context:{...c,paid:true,shipped:fault==='lateShip',
          refunds:fault==='missingRefund'?0:fault==='doubleRefund'?c.refunds+1:1}})
      }}
    }
  });
  const model={root};
  const [s]=runtime.initialSystemTransition(model);
  const children=s.actors[s.root].snapshot.children;
  const notify=(ref,time)=>({address:ref['@actor'],incarnation:ref.incarnation,
    event:{type:'NOTIFY'},notBeforeMs:time,notAfterMs:time});
  const deliveries=[notify(children.payment,paymentAt),notify(children.payment,paymentAt),
    notify(children.stock,10),notify(children.stock,10)];
  const actorInvariant=({value,context:c})=>
    c.shipped===(value==='fulfilled') && c.releases===Number(value==='expired') &&
    c.refunds===Number(value==='expired' && c.paid) && (value==='expired' || c.paid===c.shipped);
  const invariant=t=>actorInvariant(t.actors[t.root].snapshot);
  return {runtime,model,system:true,options:{events:[],deliveries,invariant,untilMs:15,tickMs:5},actorInvariant};
}
module.exports={...reservation(),reservation};

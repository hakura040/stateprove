'use strict';
const {DeliveryBindingMachine}=require('./v6-binding-machine.cjs');

const index=item=>typeof item==='number'?item:item.delivery;
const deferred=d=>d?.childPath!==undefined || d?.bindAfter!==undefined;

function schedule(deliveries) {
  return deliveries.map((d,i)=>{
    if (!deferred(d)) return d;
    if (d.address!==undefined || d.incarnation!==undefined ||
        !Array.isArray(d.childPath) || !d.childPath.length ||
        !Array.from(d.childPath).every(s=>typeof s==='string' && s.length) ||
        !Number.isSafeInteger(d.bindAfter) || d.bindAfter<0 ||
        d.bindAfter>=deliveries.length || d.bindAfter===i)
      throw Error('INVALID_DELIVERY_BINDING');
    const before=d.afterDeliveries===undefined?[]:d.afterDeliveries;
    if (!Array.isArray(before)) throw Error('INVALID_DELIVERY_ORDER');
    return {...d,afterDeliveries:before.includes(d.bindAfter)?before:[...before,d.bindAfter]};
  });
}

// Follow public invoke names, never construct an address by joining strings.
function resolve(snapshot,path) {
  let record=snapshot.actors[snapshot.root];
  for (const name of path) {
    const children=record.snapshot.children;
    if (!children || !Object.hasOwn(children,name)) return;
    const ref=children[name];
    const address=ref['@actor'],incarnation=ref.incarnation;
    record=snapshot.actors[address];
    if (!record || record.incarnation!==incarnation) return;
  }
  return record;
}

function bindRecipients(deliveries,snapshot,pending,op) {
  const next=[];
  for (const item of pending) {
    const delivery=index(item), d=deliveries[delivery];
    if (delivery===op.delivery) continue;
    if (typeof item!=='number' || !deferred(d)) { next.push(item); continue; }
    const triggered=op.delivery===d.bindAfter;
    const actor=triggered && resolve(snapshot,d.childPath);
    const machine=new DeliveryBindingMachine();
    machine.start();
    machine.dispatch('OBSERVE',{triggered,present:!!actor});
    if (machine.state==='Missing') throw Error('BINDING_TARGET_MISSING');
    if (machine.state==='Bound') {
      next.push({delivery,address:actor.address,incarnation:actor.incarnation});
    } else if (machine.state==='Waiting') next.push(item);
    else throw Error('INVALID_BINDING_STATE');
  }
  return next;
}
module.exports={schedule,index,deferred,bindRecipients};

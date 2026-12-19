'use strict';
const {DeliveryBindingMachine}=require('./v6-binding-machine.cjs');

const index=item=>typeof item==='number'?item:item.delivery;
const deferred=d=>d?.childPath!==undefined || d?.bindAfter!==undefined ||
  d?.bindOn!==undefined || d?.bindAtMs!==undefined;

function schedule(deliveries,horizon,tickMs) {
  return deliveries.map((d,i)=>{
    if (!deferred(d)) return d;
    const anySpawn=d.bindOn==='spawn' && d.childPath===undefined;
    if (d.address!==undefined || d.incarnation!==undefined ||
        !anySpawn && (!Array.isArray(d.childPath) || !d.childPath.length ||
        !Array.from(d.childPath).every(s=>typeof s==='string' && s.length)) ||
        [d.bindAfter,d.bindOn,d.bindAtMs].filter(v=>v!==undefined).length!==1)
      throw Error('INVALID_DELIVERY_BINDING');
    if (d.bindOn==='spawn') return d;
    if (d.bindAtMs!==undefined) {
      if (horizon===undefined || !Number.isSafeInteger(d.bindAtMs) || d.bindAtMs<=0 ||
          d.bindAtMs>horizon || d.bindAtMs%tickMs || d.bindAtMs>d.notAfterMs)
        throw Error('INVALID_BINDING_TIME');
      return d;
    }
    if (!Number.isSafeInteger(d.bindAfter) || d.bindAfter<0 ||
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

// Match a unique new descendant when its local ID is allocated at runtime.
function newlyCreated(previous,snapshot) {
  const created=Object.values(snapshot.actors).filter(a=>a.address!==snapshot.root &&
    previous.actors[a.address]?.incarnation!==a.incarnation);
  if (created.length>1) throw Error('AMBIGUOUS_SPAWN');
  return created[0];
}

function bindRecipients(deliveries,snapshot,pending,op,previous) {
  const next=[];
  for (const item of pending) {
    const delivery=index(item), d=deliveries[delivery];
    if (delivery===op.delivery) continue;
    if (typeof item!=='number' || !deferred(d)) { next.push(item); continue; }
    // Convert observations into inputs for the generated binding machine.
    const spawn=d.bindOn==='spawn';
    const prior=spawn && d.childPath && resolve(previous,d.childPath);
    const actor=d.childPath?resolve(snapshot,d.childPath):newlyCreated(previous,snapshot);
    const triggered=spawn ? !!actor && (actor.address!==prior?.address ||
      actor.incarnation!==prior?.incarnation) : d.bindAtMs!==undefined ?
      op.kind==='advance' && op.time===d.bindAtMs : op.delivery===d.bindAfter;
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

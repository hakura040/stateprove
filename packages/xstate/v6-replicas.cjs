'use strict';
// Construct a closed population. Arbitrary XState actions, actor references
// and predicates over concrete identities cannot be assumed equivariant.
const {dataKey}=require('./src/data-key.cjs');
function fields(obj,allowed) {
  if (!obj || Object.getPrototypeOf(obj)!==Object.prototype ||
      Reflect.ownKeys(obj).some(k=>!allowed.includes(k) ||
        !('value' in Object.getOwnPropertyDescriptor(obj,k)))) throw Error('UNSUPPORTED_REPLICA_CONFIG');
}
function name(s) {
  if (typeof s!=='string' || !/^[a-zA-Z][a-zA-Z0-9_]*$/.test(s) || s in Object.prototype)
    throw Error('INVALID_REPLICA_NAME');
}
function prepare(runtime,input) {
  fields(input,['count','child','events','invariant','forbidStates','staticReduction','symmetry','maxStates','maxDepth','maxFrontier']);
  const local=input.forbidStates!==undefined;
  const {count,child,events,staticReduction=false,symmetry=true,maxStates,maxDepth,maxFrontier}=input;
  if (!Number.isSafeInteger(count) || count<1 || count>1024 ||
      !Array.isArray(events) || !events.length || events.length*count>10000 ||
      typeof staticReduction!=='boolean' || typeof symmetry!=='boolean' ||
      (local ? input.invariant!==undefined : typeof input.invariant!=='function')) throw Error('INVALID_REPLICA_OPTIONS');
  dataKey(events);
  events.forEach(name);
  dataKey(child);
  fields(child,['initial','states']);
  const {initial,states}=child;
  name(initial);
  if (!states || Object.getPrototypeOf(states)!==Object.prototype || !Object.hasOwn(states,initial))
    throw Error('INVALID_REPLICA_STATES');
  const names=Object.keys(states);
  for (const id of names) {
    name(id);
    const state=states[id];
    fields(state,['on']);
    if (!Object.hasOwn(state,'on')) continue;
    if (!state.on || Object.getPrototypeOf(state.on)!==Object.prototype) throw Error('INVALID_REPLICA_EVENTS');
    for (const [type,edge] of Object.entries(state.on)) {
      name(type);
      fields(edge,['target']);
      name(edge.target);
      if (!Object.hasOwn(states,edge.target)) throw Error('INVALID_REPLICA_TARGET');
    }
  }
  // This closed grammar has no context, messages, effects, guards or timers.
  // Every run projects onto independent copies of one transition table.
  // Local safety violations have a witness using just one copy. A counts
  // callback can observe combinations, so it never licenses this projection.
  const forbidden=local?input.forbidStates:[];
  dataKey(forbidden);
  if (!Array.isArray(forbidden) || (local && !forbidden.length) ||
      !Array.from(forbidden).every(id=>typeof id==='string' && Object.hasOwn(states,id)))
    throw Error('INVALID_FORBIDDEN_STATES');
  const invariant=local?counts=>forbidden.every(id=>counts[id]===0):input.invariant;
  const src=runtime.createMachine(child);
  const invoke=Array.from({length:count},(_,i)=>({id:'unit'+i,src}));
  const root=runtime.createMachine({id:'population',initial:'active',states:{active:{invoke}}});
  const model={root};
  const [s]=runtime.initialSystemTransition(model);
  const refs=invoke.map(({id})=>s.actors[s.root].snapshot.children[id]);
  const addresses=refs.map(r=>r['@actor']);
  const representatives=staticReduction && local?refs.slice(0,1):refs;
  const deliveries=representatives.flatMap(ref=>events.map(type=>({
    address:ref['@actor'],incarnation:ref.incarnation,event:{type}
  })));
  function check(values) {
    const counts=Object.fromEntries(names.map(k=>[k,0]));
    for (const v of values) counts[v]++;
    return invariant(Object.freeze(counts));
  }
  const values=t=>addresses.map(a=>t.actors[a].snapshot.value);
  const actorInvariant=t=>check(invoke.map(({id})=>t.children[id].getSnapshot().value));
  const options={events:[],deliveries,maxStates,maxDepth,maxFrontier,invariant:t=>check(values(t))};

  // Each actor carries its remaining inputs through a permutation. Equal
  // state counts alone would merge histories with different future choices.
  function signatures(t,pending) {
    const rows=values(t).map(value=>[value]);
    for (const i of pending) rows[Math.floor(i/events.length)].push(i%events.length);
    return rows.map(row=>JSON.stringify(row));
  }
  function quotient(graph) {
    // A delivery that leaves this local state unchanged is optional. Any
    // continuation can omit it while retaining the unused input forever.
    if (staticReduction) {
      const all=graph.choices;
      graph.choices=(t,pending)=>all(t,pending).filter(op=>{
        const id=t.actors[op.address].snapshot.value;
        const target=states[id].on?.[op.event.type]?.target;
        return target!==undefined && target!==id;
      });
    }
    if (!symmetry) return graph;
    const choices=graph.choices;
    graph.populationKey=(t,pending)=>JSON.stringify(signatures(t,pending).sort());
    graph.choices=(t,pending)=>{
      const rows=signatures(t,pending),seen=new Set();
      return choices(t,pending).filter(op=>{
        const i=op.delivery;
        const key=rows[Math.floor(i/events.length)]+'#'+(i%events.length);
        if (seen.has(key)) return false;
        seen.add(key);
        return true;
      });
    };
    return graph;
  }
  return {model,options,actorInvariant,quotient};
}
module.exports={prepare};

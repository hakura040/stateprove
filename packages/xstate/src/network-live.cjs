'use strict';
const { fairCycle } = require('./liveness.cjs');

// Exact synchronous product. The pending bit is part of the state so
// that two equal configurations with different obligations stay distinct.
function networkLive(parts,locals,options,predicate,deadline) {
  const {maxStates=10000,liveness:live}=options;
  const {from,to,weakFairness=[],strongFairness=[]}=live;
  const labels=new Map(), names=new Set();
  for (const [i,l] of locals.entries()) {
    for (const label of l.table.events) {
      if (!labels.has(label)) labels.set(label,[]);
      labels.get(label).push(i);
    }
    for (const event of parts[i].events) {
      if (event.type==='$time') throw new TypeError('Reserved clock label');
      names.add(event.type);
    }
  }
  if (labels.has('$time')) names.add('$time');
  if (!Number.isSafeInteger(maxStates) || maxStates<1 || !Array.isArray(weakFairness) ||
      !Array.isArray(strongFairness) || [...weakFairness,...strongFairness].some(x=>!names.has(x)) ||
      Object.keys(live).some(k=>!['from','to','weakFairness','strongFairness'].includes(k))) {
    throw new TypeError('Expected a response property and declared fairness labels');
  }
  function condition(pattern) {
    if (!pattern || !Object.keys(pattern).length) throw new TypeError('Empty response condition');
    const checks=Object.entries(pattern).map(([id,test])=>{
      const i=parts.findIndex(p=>p.id===id);
      if (i<0) throw new TypeError('Unknown participant: '+id);
      const holds=predicate(parts[i],test);
      return {i,truth:locals[i].snapshots.map(holds)};
    });
    return value=>checks.every(({i,truth})=>truth[value[i]]);
  }
  const trigger=from===undefined ? null : condition(from), response=condition(to);
  const queue=[], seen=new Map();
  let triggered=false, transitions=0;
  const answer=(result,code,extra)=>({result,code,states:queue.length,transitions,triggered,...extra});
  function add(value,parent,action) {
    const start=trigger ? trigger(value) : !parent;
    triggered ||= start;
    const age=(start || parent?.age===0) && !response(value) ? 0 : null;
    const key=JSON.stringify([value,age]);
    let node=seen.get(key);
    if (!node) {
      if (seen.size>=maxStates) return false;
      node={value,age,parent,action,edges:[],predecessors:[],snapshot:{value}};
      seen.set(key,node);
      queue.push(node);
    }
    if (parent) {
      transitions++;
      parent.edges.push({action,to:node});
      node.predecessors.push(parent);
    }
    return true;
  }
  function pathTo(node) {
    const steps=[];
    for (;node;node=node.parent) steps.push(node.action);
    return steps.reverse();
  }
  const trace=steps=>steps.slice(1).map(a=>a.label);
  add(locals.map(l=>l.table.initial),null,{});
  for (const node of queue) {
    if (Date.now()>=deadline) return answer('UNKNOWN','TIME_LIMIT');
    for (const [label,users] of labels) {
      const edges=users.map(i=>locals[i].edges[node.value[i]].get(label));
      if (edges.some(e=>!e)) continue;
      const value=node.value.slice();
      users.forEach((i,k)=>{value[i]=edges[k].to;});
      const type=label==='$time' ? '$time' : edges[0].action.event.type;
      if (!add(value,node,{label,event:{type}})) return answer('UNKNOWN','STATE_LIMIT');
    }
    if (node.age!==null && !node.edges.length) {
      return answer('FAILS','RESPONSE_MISSING',{trace:trace(pathTo(node))});
    }
  }
  let cycle;
  try { cycle=fairCycle(queue,weakFairness,pathTo,deadline,strongFairness); }
  catch (e) {
    if (e.message==='Liveness time limit') return answer('UNKNOWN','TIME_LIMIT');
    throw e;
  }
  if (cycle) return answer('FAILS','RESPONSE_CYCLE',{cycleStart:cycle.cycleStart,trace:trace(cycle.trace)});
  return answer('PROVED',triggered?'RESPONSE_HOLDS':'UNREACHABLE_TRIGGER');
}
module.exports={networkLive};

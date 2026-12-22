'use strict';
// Keep the experimental runtime separate from the v5 adapter and Playground.
const version = '6.0.0-beta.12';
function adapter(runtime) {
  for (const name of ['initialTransition','transition','initialSystemTransition','systemTransition','advanceSystemTime']) {
    if (typeof runtime?.[name] !== 'function') throw new TypeError('Missing XState v6 API: '+name);
  }
  return {
    initial: (machine,input)=>runtime.initialTransition(machine,input),
    step: (machine,state,event)=>runtime.transition(machine,state,event),
    system: (logic,input)=>runtime.initialSystemTransition(logic,{input}),
    send: (logic,state,address,event)=>runtime.systemTransition(logic,state,address,event),
    advance: (logic,state,time)=>runtime.advanceSystemTime(logic,state,{time})
  };
}
module.exports = {version,adapter};

function requireData(value) {
  require('./src/data-key.cjs').dataKey(value);
  return value;
}
function validateEvent(event) {
  requireData(event);
  if (!event || typeof event.type !== 'string' || !event.type || event.type.startsWith('xstate.'))
    throw Error('INVALID_EVENT');
}
function predicate(check, state) {
  const value = check(state);
  if (typeof value !== 'boolean') throw Error('EXPECTED_BOOLEAN');
  return value;
}
function trace(node) {
  const steps = [];
  for (;node.parent;node=node.parent) steps.push(node.op);
  return steps.reverse();
}
// Remove states without remaining predecessors. Whatever is left lies on or
// behind a cycle, that is on a run that never comes to rest.
function hasCycle(successors) {
  const incoming=new Uint32Array(successors.length);
  for (const next of successors) for (const to of next) incoming[to]++;
  const ready=[];
  incoming.forEach((n,i)=>{ if (!n) ready.push(i); });
  let done=0;
  while (ready.length) {
    done++;
    for (const to of successors[ready.pop()]) if (!--incoming[to]) ready.push(to);
  }
  return done<successors.length;
}
function search(options, build, collect) {
  let states=0, transitions=0, head=0, peakFrontier=0;
  const frontierLimit=Symbol('frontier limit');
  const maxFrontier=options?.maxFrontier;
  const report=(result,code,extra={})=>({result,code,states,transitions,...(maxFrontier===undefined?{}:{peakFrontier}),...extra});
  try {
    const {maxStates=1000,maxDepth=100,invariant,events}=options;
    if (!Number.isSafeInteger(maxStates) || maxStates<1 || !Number.isSafeInteger(maxDepth) ||
        maxDepth<0 || typeof invariant!=='function' || !Array.isArray(events)) throw Error('INVALID_OPTIONS');
    if (maxFrontier!==undefined && (!Number.isSafeInteger(maxFrontier) || maxFrontier<1))
      throw Error('INVALID_MAX_FRONTIER');
    if (collect && options.requireDelivery) throw Error('DELIVERY_SAFETY_ONLY');
    for (const event of events) validateEvent(event);
    const graph=build();
    const order=collect?undefined:require('./v6-access.cjs').order(options);
    const queue=[], seen=new Map();
    // Only untimed, one-shot system inputs consume exactly one delivery
    // per edge. Remaining batch length then uniquely determines BFS depth.
    const layered=!collect && graph.pending?.length>0 && !events.length &&
      graph.horizon===undefined && options.responses===undefined;
    // Only pure system sends to fixed recipients. At a given BFS depth the
    // same complete snapshot may occur with many distinct pending subsets.
    // The delivery index fixes address, incarnation and payload. Reuse only
    // the runtime step, never eligibility, invariant checks or trace nodes.
    const reuse=layered && !graph.populationKey && !graph.advancePending &&
      graph.pending.length>=5 && options.reuseSteps!==false;
    const steps=reuse?new Map():null;
    const mask=reuse && graph.pending.length<=30?(1<<graph.pending.length)-1:0;
    let truncated=false;
    const successors=graph.stuck?[]:undefined;
    function enqueue(state, parent, op, cachedKey) {
      const depth=parent ? parent.depth+1 : 0;
      // A bit represents a pending index, never a recipient or an event
      // type. Keep the array form for long batches and dynamic bindings.
      const pending=mask ? (parent ? parent.pending & ~(1<<op.delivery) : mask)
        : !parent ? graph.pending || [] : graph.advancePending
        ? graph.advancePending(state,parent.pending,op,parent.state) : parent.pending.filter(i=>i!==op.delivery);
      const snapshotKey=graph.populationKey?undefined:cachedKey??graph.key(state);
      const key=graph.populationKey ? graph.populationKey(state,pending)
        : mask?snapshotKey+':'+pending:JSON.stringify([snapshotKey,pending]);
      if (seen.has(key)) return seen.get(key);
      if (depth>maxDepth || states>=maxStates) { truncated=true; return; }
      // Only novel, admissible successors need a waiting slot.
      if (maxFrontier!==undefined && queue.length-head>=maxFrontier) throw frontierLimit;
      states++;
      seen.set(key,queue.length);
      queue.push({state,depth,parent,op,pending,snapshotKey:reuse?snapshotKey:undefined,
        edges:collect ? [] : undefined});
      if (maxFrontier!==undefined) peakFrontier=Math.max(peakFrontier,queue.length-head);
      return queue.length-1;
    }
    enqueue(graph.start());
    let layerEnd=0;
    for (let index=0;index<queue.length;index++) {
      const node=queue[index];
      head=index+1;
      // The current layer is already fully enqueued. Deduplication and
      // subtree IDs are needed only among successors in the next layer.
      if (layered && index===layerEnd) {
        layerEnd=queue.length;
        seen.clear();
        // Snapshot IDs belong to a single key factory. Never retain a
        // mapping across a level change, even for equal numeric IDs.
        steps?.clear();
        if (!graph.populationKey) graph.key=require('./v6-key.cjs').keyFactory();
      }
      const {state}=node;
      if (!predicate(invariant,state)) {
        return report('FAILS','INVARIANT_VIOLATION',{trace:trace(node)});
      }
      const pending=mask?graph.pending.filter(i=>node.pending & (1<<i)):node.pending;
      const blocked=graph.blocked?.(state,pending);
      if (blocked?.length) return report('FAILS','UNDELIVERABLE',{trace:trace(node),blocked});
      if (graph.stuck?.(state,pending)) return report('FAILS','STUCK',{trace:trace(node)});
      const choices=graph.choices(state,pending);
      successors?.push([]);
      for (const op of order?order(choices):choices) {
        transitions++;
        const id=steps && node.snapshotKey+':'+op.delivery;
        const prior=steps?.get(id);
        const next=prior?prior.state:graph.apply(state,op);
        const to=enqueue(next,node,op,prior?.snapshotKey);
        // All successors are in the next layer, so a cached index points
        // to a live node. Bound retained entries even on wide frontiers.
        if (steps && !prior && to!==undefined && steps.size<512)
          steps.set(id,queue[to]);
        if (to!==undefined) successors?.[index].push(to);
        if (collect) node.edges.push({op,to});
      }
      // Safety traces follow parent/op only. Temporal queries retain the
      // entire graph, including snapshots and pending delivery identities.
      if (!collect) {
        node.state=undefined;
        node.snapshotKey=undefined;
        node.pending=undefined;
        queue[index]=undefined;
      }
    }
    if (truncated) return report('UNKNOWN','LIMIT');
    // A stuck child is recognised only when the system comes to rest. An
    // endless exchange among others could hide one.
    if (successors && hasCycle(successors)) return report('UNKNOWN','ENDLESS_EXCHANGE');
    if (collect) {
      if (graph.horizon!==undefined) return report("UNKNOWN","FINITE_TIME");
      queue.forEach((node,to)=>{ if (!node.edges.length) node.edges.push({op:{kind:"stutter"},to}); });
      return {...report("EXHAUSTED","INPUT_GRAPH"),...collect(queue)};
    }
    return graph.horizon !== undefined ? report('BOUNDED','TIME_GRID',{untilMs:graph.horizon})
      : report('EXHAUSTED','INPUT_GRAPH');
  } catch (err) {
    if (err===frontierLimit) return report('UNKNOWN','FRONTIER_LIMIT');
    return report('UNKNOWN','UNSUPPORTED',{reason:String(err?.message || err)});
  }
}

function singleGraph(runtime,machine,options,project) {
  if (['deliveries','responses','untilMs','tickMs','requireDelivery'].some(k=>options[k]!==undefined)) throw Error('USE_SYSTEM');
  const a=adapter(runtime);
  function check([s,effects]) {
    if (effects.length || s.timers.length || Object.keys(s.children).length ||
        Object.keys(s.historyValue).length || s.status==='error') throw Error('USE_SYSTEM');
    return s;
  }
  return {
    start:()=>check(a.initial(machine,options.input)),
    key:singleKey(project),
    choices:()=>options.events.map(event=>({kind:'event',event})),
    apply:(s,op)=>check(a.step(machine,s,op.event))
  };
}
function explore(runtime,machine,options) {
  const breadth=()=>search(options,()=>singleGraph(runtime,machine,options));
  if (options?.strategy!=='auto') return breadth();
  return require('./v6-auto.cjs').autoSearch(options,breadth);
}
module.exports.explore=explore;

const binding=require('./v6-binding.cjs');
function systemGraph(runtime,logic,options,allowSilence=false) {
  const a=adapter(runtime);
  const {untilMs:horizon,tickMs=1,deliveries=[]}=options;
  if (!Array.isArray(deliveries)) throw Error('INVALID_DELIVERIES');
  const deferred=deliveries.some(binding.deferred);
  const schedule=deferred?binding.schedule(deliveries,horizon,tickMs):deliveries;
  if (options.requireDelivery!==undefined && typeof options.requireDelivery!=='boolean')
    throw Error('INVALID_DELIVERY_POLICY');
  if (options.requireDelivery && !deliveries.length) throw Error('DELIVERIES_REQUIRED');
  for (const d of deliveries) {
    if (!binding.deferred(d) && (typeof d.address!=='string' || typeof d.incarnation!=='string')) throw Error('INVALID_RECIPIENT');
    validateEvent(d.event);
    if (d.notBeforeMs!==undefined && (horizon===undefined || !Number.isSafeInteger(d.notBeforeMs) ||
        d.notBeforeMs<0 || d.notBeforeMs>horizon || d.notBeforeMs%tickMs))
      throw Error('INVALID_DELIVERY_TIME');
    if (d.notAfterMs!==undefined && (horizon===undefined || !Number.isSafeInteger(d.notAfterMs) ||
        d.notAfterMs<(d.notBeforeMs??0) || d.notAfterMs>horizon || d.notAfterMs%tickMs))
      throw Error('INVALID_DELIVERY_DEADLINE');
  }
  if (horizon!==undefined && (!Number.isSafeInteger(horizon) || horizon<0 ||
      !Number.isSafeInteger(tickMs) || tickMs<=0 || horizon%tickMs)) throw Error('INVALID_GRID');
  const order=require('./v6-delivery.cjs').prerequisites(schedule);
  function checked([state]) {
    if (state.actors[state.root].snapshot.status==='error') throw Error('ACTOR_ERROR');
    for (const timer of state.timers) {
      if (horizon===undefined) throw Error('TIMERS_REQUIRE_MODEL');
      if (!Number.isSafeInteger(timer.dueAt) || timer.dueAt<=state.now || timer.dueAt%tickMs)
        throw Error('OFF_GRID_TIMER');
    }
    for (const effect of Object.values(state.externalEffects)) {
      if (typeof options.responses!=='function') throw Error('EFFECTS_REQUIRE_MODEL');
      if (effect.type!=='@xstate.effect') throw Error('UNSUPPORTED_EFFECT');
      if (!allowSilence && horizon===undefined) throw Error('EFFECTS_REQUIRE_HORIZON');
    }
    return state;
  }
  return {
    order,
    advancePending:deferred?(s,pending,op,prev)=>binding.bindRecipients(deliveries,s,pending,op,prev):undefined,
    pending:deliveries.map((_,i)=>i),
    // Observe the runtime snapshot only. Do not send a stale message to
    // a replacement actor, even if it is active at the same address.
    blocked:options.requireDelivery ? (s,pending)=>pending.flatMap(item=>{
      const delivery=binding.index(item);
      const {event,notAfterMs}=deliveries[delivery];
      if (typeof item==='number' && binding.deferred(deliveries[delivery])) return [];
      const {address,incarnation}=typeof item==='number'?deliveries[delivery]:item;
      if (s.now>notAfterMs)
        return [{delivery,address,incarnation,type:event.type,reason:'EXPIRED',notAfterMs,now:s.now}];
      const actor=s.actors[address];
      const reason=!actor?'ABSENT':actor.incarnation!==incarnation?'REPLACED':
        actor.snapshot.status!=='active'?'INACTIVE':null;
      return reason?[{delivery,address,incarnation,type:event.type,reason,status:actor?.snapshot.status}]:[];
    }):undefined,
    start() {
      const s=checked(a.system(logic,options.input));
      for (const d of deliveries) {
        if (binding.deferred(d)) continue;
        if (s.actors[d.address]?.incarnation!==d.incarnation) throw Error('UNKNOWN_RECIPIENT');
      }
      return s;
    },
    key:require('./v6-key.cjs').keyFactory(),
    horizon,
    choices(s,pending) {
      const ops=options.events.map(event=>({kind:'send',address:s.root,event}));
      if (allowSilence && Object.keys(s.externalEffects).length) ops.push({kind:"silence"});
      // A recipient is pinned at initialization or after its designated send.
      // XState itself drains all internal sends in FIFO order.
      const unsent=order && new Set(deferred?pending.map(binding.index):pending);
      for (const item of pending) {
        const delivery=binding.index(item);
        if (typeof item==='number' && binding.deferred(deliveries[delivery])) continue;
        if (order && order.before[delivery].some(i=>unsent.has(i))) continue;
        if (s.now < (deliveries[delivery].notBeforeMs??0) || s.now>deliveries[delivery].notAfterMs) continue;
        const {event}=deliveries[delivery];
        const {address,incarnation}=typeof item==='number'?deliveries[delivery]:item;
        const actor=s.actors[address];
        if (actor?.incarnation===incarnation && actor.snapshot.status==='active')
          ops.push({kind:'send',address,incarnation,event,delivery});
      }
      for (const effect of Object.values(s.externalEffects)) {
        const responses=options.responses(effect,s);
        if (!Array.isArray(responses)) throw Error('INVALID_RESPONSES');
        for (const response of responses) {
          requireData(response);
          if (!['resolve','reject'].includes(response?.kind)) throw Error('INVALID_RESPONSE');
          ops.push({kind:'respond',address:effect.source['@actor'],effectId:effect.id,response});
        }
      }
      if (s.now<horizon) ops.push({kind:'advance', time:s.now+tickMs});
      return ops;
    },
    apply(s,op) {
      if (allowSilence && op.kind==="silence") return s;
      if (op.kind==='advance') return checked(a.advance(logic,s,op.time));
      if (op.kind==='respond') {
        const event={type:'xstate.async.'+op.response.kind,data:op.response.data};
        return checked(a.send(logic,s,op.address,{type:'xstate.system.effect.result',effectId:op.effectId,event}));
      }
      return checked(a.send(logic,s,op.address,op.event));
    }
  };
}
function exploreSystem(runtime,logic,options) {
  const breadth=()=>search(options,()=>systemGraph(runtime,logic,options));
  if (options?.strategy!=='auto') return breadth();
  const {autoSearch}=require('./v6-auto.cjs');
  const reduced={...options,symmetry:true};
  const probe=()=>delivery.batch(()=>systemGraph(runtime,logic,options),options,
    (graph,start)=>delivery.probe(graph,start,reduced,predicate));
  function reduce(sample) {
    if (sample.result==='UNKNOWN') return sample;
    try {
      return delivery.reduce(sample.graph,sample.start,reduced,predicate,true,sample);
    } catch (error) {
      return {result:'UNKNOWN',reason:String(error?.message||error)};
    }
  }
  return autoSearch(options,breadth,reduce,
    steps=>replay(runtime,logic,options,steps,{system:true}).confirmed,probe);
}
module.exports.exploreSystem=exploreSystem;

// Only the closed, validated replica API can install the permutation key.
module.exports.exploreReplicas=function exploreReplicas(runtime,input) {
  try {
    const {model,options,actorInvariant,quotient,stuck}=require('./v6-replicas.cjs').prepare(runtime,input);
    const result=search(options,()=>quotient(systemGraph(runtime,model,options)));
    if (result.result==='FAILS') {
      result.confirmation=replay(runtime,model,options,result.trace,{system:true,actorInvariant,stuck});
      if (!result.confirmation.confirmed)
        return {...result,result:'UNKNOWN',code:'REPLAY_MISMATCH'};
    }
    return result;
  } catch (err) {
    return {result:'UNKNOWN',code:'UNSUPPORTED',reason:String(err?.message||err)};
  }
};

function singleKey(project) {
  const key=require('./v6-key.cjs').keyFactory();
  return s=>key([s.status,s.value,project?project(s.context):s.context,s.output,s._stateInputs,s._nextTimerId,
    s._nextTimerOccurrence,s._nextActorIds]);
}

// Recompute each choice before replay. Never execute live effects unless the
// caller explicitly supplies a live invariant on a trusted machine.
function replay(runtime, model, options, steps, {system=false,actorInvariant,stuck}={}) {
  let actor;
  try {
    if (!Array.isArray(steps) || steps.length>10000) throw Error('INVALID_TRACE');
    const graph=(system?systemGraph:singleGraph)(runtime,model,options);
    const key=require('./v6-key.cjs').keyFactory();
    let state=graph.start(), pending=graph.pending || [], error;
    const bindings=new Map();
    const clock=actorInvariant && new runtime.SimulatedClock();
    if (actorInvariant) {
      if (steps.some(op=>op.kind==='respond') || (system && Object.keys(state.externalEffects).length))
        throw Error('MODEL_REPLAY_ONLY');
      actor=runtime.createActor(system?model.root:model,{clock,input:options.input});
      actor.subscribe({error:e=>{error=e;}});
      actor.start();
    }
    for (let i=0;i<=steps.length;i++) {
      const holds=predicate(options.invariant,state);
      const blocked=holds && graph.blocked?.(state,pending);
      const halted=holds && !blocked?.length && Boolean(stuck?.(state,pending));
      const ok=holds && !blocked?.length && !halted;
      if (ok !== (i<steps.length)) throw Error('VERDICT_MISMATCH');
      if (actor) {
        const actual=actor.getSnapshot();
        const expected=system?state.actors[state.root].snapshot:state;
        const view=s=>[s.value,s.context,s.status];
        if (error || actual.status==='error' || key(view(actual))!==key(view(expected)) ||
            predicate(actorInvariant,actual)!==holds) throw Error('ACTOR_MISMATCH');
        if (system) require('./v6-live.cjs').matchTree(actor,state,bindings,key,blocked,clock);
      }
      if (!ok) return {confirmed:true,mode:actor?'ACTOR':'MODEL',step:i,
        ...(blocked?.length?{code:'UNDELIVERABLE',blocked}:halted?{code:'STUCK'}:{})};
      const op=graph.choices(state,pending).find(o=>key(o)===key(steps[i]));
      if (!op) throw Error('INVALID_STEP');
      const previous=state;
      state=graph.apply(state,op);
      pending=graph.advancePending?graph.advancePending(state,pending,op,previous):pending.filter(id=>id!==op.delivery);
      if (actor) {
        if (system && Object.keys(state.externalEffects).length) throw Error('MODEL_REPLAY_ONLY');
        if (op.kind==='advance') clock.set(op.time);
        else if (op.delivery!==undefined) {
          const target=bindings.get(op.address);
          if (!target || target.incarnation!==op.incarnation || target.ref.getSnapshot().status!=='active')
            throw Error('ACTOR_MISMATCH');
          target.ref.send(op.event);
        } else actor.send(op.event);
      }
    }
  } catch (e) {
    return {confirmed:false,reason:String(e?.message || e)};
  } finally {
    actor?.stop();
  }
}
module.exports.replay=replay;

function temporal(runtime,model,options,check) {
  return search({...options,invariant:()=>true},()=>{
    if (options.system!==undefined && typeof options.system!=='boolean') throw Error('INVALID_MODE');
    return (options.system?systemGraph:singleGraph)(runtime,model,options);
  },check);
}
module.exports.ctl=(runtime,model,options,formula)=>temporal(runtime,model,options,nodes=>{
  if (options.fairness!==undefined) throw Error("FAIRNESS_REQUIRES_LTL");
  const holds=require('./v6-ctl.cjs')(nodes,formula,predicate);
  return {result:holds?'HOLDS':'FAILS',code:'CTL'};
});
module.exports.ltl=(runtime,model,options,formula)=>temporal(runtime,model,options,nodes=>
  require('./v6-ltl.cjs')(nodes,formula,predicate,trace,options.fairness));

// Untimed environment: an outstanding external effect may wait indefinitely.
// Check each effect separately so alternating successful requests do not stall.
function waitGraph(runtime,logic,options,check) {
  return search({...options,invariant:()=>true},()=>{
    if (options.untilMs!==undefined || options.tickMs!==undefined) throw Error('UNTIMED_ONLY');
    if (options.responseFairness!==undefined && !['weak','strong'].includes(options.responseFairness))
      throw Error('INVALID_RESPONSE_FAIRNESS');
    if (options.fairness!==undefined && (!Array.isArray(options.fairness) ||
        options.fairness.some(rule=>!['weak','strong'].includes(rule?.kind)||typeof rule.action!=='function')))
      throw Error('INVALID_FAIRNESS');
    return systemGraph(runtime,logic,options,true);
  },nodes=>{
    const ids=new Set(nodes.flatMap(n=>Object.keys(n.state.externalEffects)));
    const fairness=[...(options.fairness??[])];
    // Fairness of one service must not stand in for another service.
    if (options.responseFairness) for (const id of ids) {
      fairness.push({kind:options.responseFairness,action:({op})=>op.kind==='respond' && op.effectId===id});
    }
    return check(nodes,ids,fairness);
  });
}
module.exports.stall=(runtime,logic,options)=>waitGraph(runtime,logic,options,(nodes,ids,fairness)=>{
  for (const effectId of ids) {
    const pending=s=>Object.hasOwn(s.externalEffects,effectId);
    const r=require('./v6-ltl.cjs')(nodes,['response',pending,s=>!pending(s)],predicate,trace,fairness);
    if (r.result==='FAILS') return {...r,code:'PERMANENT_WAIT',effectId};
  }
  return {result:'HOLDS',code:'NO_PERMANENT_WAIT'};
});

// Rebuild the finite graph with the same runtime, budgets and assumptions.
// Node identity includes pending deliveries, not just the visible snapshot.
module.exports.replayCycle=(runtime,model,options,report,formula)=>{
  const verify=require('./v6-cycle.cjs');
  const wait=report?.code==='PERMANENT_WAIT';
  const r=wait ? waitGraph(runtime,model,options,(nodes,ids,fairness)=>{
    if (!ids.has(report.effectId) || formula!==undefined) throw Error('INVALID_EFFECT');
    const pending=s=>Object.hasOwn(s.externalEffects,report.effectId);
    return {confirmation:verify(nodes,report,['response',pending,s=>!pending(s)],fairness,predicate)};
  }) : temporal(runtime,model,options,nodes=>({confirmation:verify(nodes,report,formula,options.fairness,predicate)}));
  return r.confirmation??{confirmed:false,reason:r.reason||r.code};
};

module.exports.diagnoseProgress=(runtime,model,options,goal)=>temporal(runtime,model,options,nodes=>{
  const formula=['F',goal];
  const r=require('./v6-ltl.cjs')(nodes,formula,predicate,trace,options.fairness);
  if (r.result!=='FAILS') return r;
  const confirmation=require('./v6-cycle.cjs')(nodes,r,formula,options.fairness,predicate);
  return {...r,diagnosis:confirmation.diagnosis,confirmation};
});

module.exports.analyzeAccess=require('./v6-access.cjs');
const delivery=require('./v6-delivery.cjs');
module.exports.dependencies=(runtime,logic,options,prefix=[]) =>
  delivery.batch(()=>systemGraph(runtime,logic,options),options,
    (graph,start)=>delivery.dependencies(graph,start,prefix,options));
module.exports.dporDeliveries=(runtime,logic,options)=>{
  const {exploreDpor}=require('./v6-dpor.cjs');
  return delivery.batch(()=>systemGraph(runtime,logic,options),options,
    (graph,start)=>exploreDpor(graph,start,options,predicate),true);
};
module.exports.reduceDeliveries=(runtime,logic,options)=>
  delivery.batch(()=>systemGraph(runtime,logic,options),options,
    (graph,start)=>delivery.reduce(graph,start,options,predicate),true);

// Find a 1-minimal subsequence under the same invariant and replay mode.
// Retain the last confirmed witness if the replay budget runs out.
module.exports.minimize=(runtime,model,options,steps,settings={})=>{
  const {maxChecks=1000}=settings;
  if (!Number.isSafeInteger(maxChecks) || maxChecks<1) return {result:'UNKNOWN',code:'INVALID_LIMIT'};
  let checks=0;
  function verify(trace) {
    checks++;
    return replay(runtime,model,options,trace,settings);
  }
  let confirmation=verify(steps);
  if (!confirmation.confirmed) return {result:'UNKNOWN',code:'INVALID_TRACE',checks};
  const required=confirmation.blocked;
  let trace=steps.slice();
  for (let i=0;i<trace.length;) {
    if (checks>=maxChecks) return {result:'FAILS',trace,confirmation,checks,minimal:false};
    const candidate=trace.slice(0,i).concat(trace.slice(i+1));
    const next=verify(candidate);
    // A shorter path must still expose the original violation. In
    // particular, deleting a successful send can strand a different input.
    if (next.confirmed && next.code===confirmation.code &&
        (!required || required.every(b=>
          next.blocked.some(c=>c.delivery===b.delivery && c.reason===b.reason)))) {
      trace=candidate;
      confirmation=next;
      i=0;
    } else i++;
  }
  return {result:'FAILS',trace,confirmation,checks,minimal:true};
};

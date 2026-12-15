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
function search(options, build, collect) {
  let states=0, transitions=0;
  const report=(result,code,extra={})=>({result,code,states,transitions,...extra});
  try {
    const {maxStates=1000,maxDepth=100,invariant,events}=options;
    if (!Number.isSafeInteger(maxStates) || maxStates<1 || !Number.isSafeInteger(maxDepth) ||
        maxDepth<0 || typeof invariant!=='function' || !Array.isArray(events)) throw Error('INVALID_OPTIONS');
    for (const event of events) validateEvent(event);
    const graph=build();
    const queue=[], seen=new Map();
    let truncated=false;
    function enqueue(state, parent, op) {
      const depth=parent ? parent.depth+1 : 0;
      const pending=parent ? parent.pending.filter(i=>i!==op.delivery) : graph.pending || [];
      const key=JSON.stringify([graph.key(state),pending]);
      if (seen.has(key)) return seen.get(key);
      if (depth>maxDepth || states>=maxStates) { truncated=true; return; }
      states++;
      seen.set(key,queue.length);
      queue.push({state,depth,parent,op,pending,edges:collect ? [] : undefined});
      return queue.length-1;
    }
    enqueue(graph.start());
    for (const node of queue) {
      const {state}=node;
      if (!predicate(invariant,state)) {
        return report('FAILS','INVARIANT_VIOLATION',{trace:trace(node)});
      }
      for (const op of graph.choices(state,node.pending)) {
        transitions++;
        const to=enqueue(graph.apply(state,op),node,op);
        if (collect) node.edges.push({op,to});
      }
    }
    if (truncated) return report('UNKNOWN','LIMIT');
    if (collect) {
      if (graph.horizon!==undefined) return report("UNKNOWN","FINITE_TIME");
      queue.forEach((node,to)=>{ if (!node.edges.length) node.edges.push({op:{kind:"stutter"},to}); });
      return {...report("EXHAUSTED","INPUT_GRAPH"),...collect(queue)};
    }
    return graph.horizon !== undefined ? report('BOUNDED','TIME_GRID',{untilMs:graph.horizon})
      : report('EXHAUSTED','INPUT_GRAPH');
  } catch (err) {
    return report('UNKNOWN','UNSUPPORTED',{reason:String(err?.message || err)});
  }
}

function singleGraph(runtime,machine,options) {
  if (['deliveries','responses','untilMs','tickMs'].some(k=>options[k]!==undefined)) throw Error('USE_SYSTEM');
  const a=adapter(runtime);
  function check([s,effects]) {
    if (effects.length || s.timers.length || Object.keys(s.children).length ||
        Object.keys(s.historyValue).length || s.status==='error') throw Error('USE_SYSTEM');
    return s;
  }
  return {
    start:()=>check(a.initial(machine,options.input)),
    key:singleKey(),
    choices:()=>options.events.map(event=>({kind:'event',event})),
    apply:(s,op)=>check(a.step(machine,s,op.event))
  };
}
function explore(runtime,machine,options) {
  return search(options,()=>singleGraph(runtime,machine,options));
}
module.exports.explore=explore;

function systemGraph(runtime,logic,options,allowSilence=false) {
  const a=adapter(runtime);
  const {untilMs:horizon,tickMs=1,deliveries=[]}=options;
  if (!Array.isArray(deliveries)) throw Error('INVALID_DELIVERIES');
  for (const d of deliveries) {
    if (typeof d.address!=='string' || typeof d.incarnation!=='string') throw Error('INVALID_RECIPIENT');
    validateEvent(d.event);
  }
  if (horizon!==undefined && (!Number.isSafeInteger(horizon) || horizon<0 ||
      !Number.isSafeInteger(tickMs) || tickMs<=0 || horizon%tickMs)) throw Error('INVALID_GRID');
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
    pending:deliveries.map((_,i)=>i),
    start() {
      const s=checked(a.system(logic,options.input));
      for (const d of deliveries) {
        if (s.actors[d.address]?.incarnation!==d.incarnation) throw Error('UNKNOWN_RECIPIENT');
      }
      return s;
    },
    key:require('./v6-key.cjs').keyFactory(),
    horizon,
    choices(s,pending) {
      const ops=options.events.map(event=>({kind:'send',address:s.root,event}));
      if (allowSilence && Object.keys(s.externalEffects).length) ops.push({kind:"silence"});
      // One-shot external inputs, bound to the initial actor incarnation.
      // XState itself drains all internal sends in FIFO order.
      for (const delivery of pending) {
        const {address,incarnation,event}=deliveries[delivery];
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
  return search(options,()=>systemGraph(runtime,logic,options));
}
module.exports.exploreSystem=exploreSystem;

function singleKey() {
  const key=require('./v6-key.cjs').keyFactory();
  return s=>key([s.status,s.value,s.context,s.output,s._stateInputs,s._nextTimerId,
    s._nextTimerOccurrence,s._nextActorIds]);
}

// Recompute each choice before replay. Never execute live effects unless the
// caller explicitly supplies a live invariant on a trusted machine.
function replay(runtime, model, options, steps, {system=false,actorInvariant}={}) {
  let actor;
  try {
    if (!Array.isArray(steps) || steps.length>10000) throw Error('INVALID_TRACE');
    const graph=(system?systemGraph:singleGraph)(runtime,model,options);
    const key=require('./v6-key.cjs').keyFactory();
    let state=graph.start(), pending=graph.pending || [], error;
    const clock=actorInvariant && new runtime.SimulatedClock();
    if (actorInvariant) {
      if (steps.some(op=>op.kind==='respond' || op.delivery!==undefined) ||
          (system && (Object.keys(state.actors).length!==1 || Object.keys(state.externalEffects).length)))
        throw Error('MODEL_REPLAY_ONLY');
      actor=runtime.createActor(system?model.root:model,{clock,input:options.input});
      actor.subscribe({error:e=>{error=e;}});
      actor.start();
    }
    for (let i=0;i<=steps.length;i++) {
      const ok=predicate(options.invariant,state);
      if (ok !== (i<steps.length)) throw Error('VERDICT_MISMATCH');
      if (actor) {
        const actual=actor.getSnapshot();
        const expected=system?state.actors[state.root].snapshot:state;
        const view=s=>[s.value,s.context,s.status];
        if (error || actual.status==='error' || key(view(actual))!==key(view(expected)) ||
            predicate(actorInvariant,actual)!==ok) throw Error('ACTOR_MISMATCH');
      }
      if (!ok) return {confirmed:true,mode:actor?'ACTOR':'MODEL',step:i};
      const op=graph.choices(state,pending).find(o=>key(o)===key(steps[i]));
      if (!op) throw Error('INVALID_STEP');
      pending=pending.filter(id=>id!==op.delivery);
      state=graph.apply(state,op);
      if (actor) {
        if (system && (Object.keys(state.actors).length!==1 || Object.keys(state.externalEffects).length))
          throw Error('MODEL_REPLAY_ONLY');
        if (op.kind==='advance') clock.set(op.time);
        else actor.send(op.event);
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
module.exports.stall=(runtime,logic,options)=>search({...options,invariant:()=>true},()=>{
  if (options.untilMs!==undefined || options.tickMs!==undefined) throw Error('UNTIMED_ONLY');
  return systemGraph(runtime,logic,options,true);
},nodes=>{
  const ids=new Set(nodes.flatMap(n=>Object.keys(n.state.externalEffects)));
  for (const effectId of ids) {
    const pending=s=>Object.hasOwn(s.externalEffects,effectId);
    const r=require('./v6-ltl.cjs')(nodes,['response',pending,s=>!pending(s)],predicate,trace,options.fairness);
    if (r.result==='FAILS') return {...r,code:'PERMANENT_WAIT',effectId};
  }
  return {result:'HOLDS',code:'NO_PERMANENT_WAIT'};
});

const delivery=require('./v6-delivery.cjs');
module.exports.dependencies=(runtime,logic,options)=>
  delivery.batch(()=>systemGraph(runtime,logic,options),options,delivery.dependencies);
module.exports.reduceDeliveries=(runtime,logic,options)=>
  delivery.batch(()=>systemGraph(runtime,logic,options),options,
    (graph,start)=>delivery.reduce(graph,start,options,predicate));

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
  let trace=steps.slice();
  for (let i=0;i<trace.length;) {
    if (checks>=maxChecks) return {result:'FAILS',trace,confirmation,checks,minimal:false};
    const candidate=trace.slice(0,i).concat(trace.slice(i+1));
    const next=verify(candidate);
    if (next.confirmed) {
      trace=candidate;
      confirmation=next;
      i=0;
    } else i++;
  }
  return {result:'FAILS',trace,confirmation,checks,minimal:true};
};

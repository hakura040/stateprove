'use strict';
const { proveParallelIC3, proveParallelAuto, proveParallel } = require('@stateprove/core');
const { search, replayExploration } = require('./explore.cjs');
const { exploreActorSystem } = require('./actor-system.cjs');
const { diagnostics, validReference } = require('./diagnostics.cjs');
const { historyOf } = require('./snapshot.cjs');
const { dataKey } = require('./data-key.cjs');

function label(id, action) {
  if (action.advanceMs !== undefined) return '$time';
  const e = action.event;
  // An invocation result belongs to one particular participant, even
  // when another machine uses the same local service ID.
  return JSON.stringify([e.type.startsWith('xstate.') ? id : null, dataKey(e)]);
}

function local(part, limit, timeoutMs, timeStepMs) {
  const {id,machine,events,input,actorSystem,invokeOutcomes,maxMessages,maxMicrosteps} = part;
  if (!Array.isArray(events) || (actorSystem && invokeOutcomes)) {
    throw new TypeError('Specify events and choose either actorSystem or modeled outcomes');
  }
  if ((part.invokeDelayMs || part.minEventDelayMs !== undefined) && (!timeStepMs || actorSystem)) {
    throw new TypeError('Timed inputs and invocation windows require a modeled clock');
  }
  const options = { events,input,maxStates:limit,timeoutMs,invariant:()=>true };
  const alphabet = new Set(events.map(event=>label(id,{event})));
  const keys = new Map(), snapshots = [], edges = [], initial = {};
  let run;
  function collect(key, s, parentKey, action, replay) {
    const to = String(keys.size);
    if (!keys.has(key)) {
      keys.set(key,to);
      snapshots.push(actorSystem ? s : {value:s.value,context:s.context,status:s.status,
        history:historyOf(s),output:s.output});
      edges.push(new Map());
    }
    if (parentKey === undefined) {
      run = replay;
      initial.action = action;
      return;
    }
    const event = label(id,action);
    alphabet.add(event);
    const row = edges[keys.get(parentKey)];
    const prev = row.get(event);
    if (prev && prev.to !== keys.get(key)) throw new Error('Inconsistent event outcomes');
    row.set(event,{action,to:keys.get(key)});
  }
  let result;
  if (actorSystem) result = exploreActorSystem(machine,{...options,maxMessages},collect);
  else {
    Object.assign(options,{invokeOutcomes,maxMicrosteps,timeStepMs,
      invokeDelayMs:part.invokeDelayMs,minEventDelayMs:part.minEventDelayMs,
      waitForInput:!!timeStepMs,skipIdleTime:false});
    result = search(machine,options,diagnostics(machine,options),collect);
  }
  if (result.result !== 'EXHAUSTED') return {error:result};
  if (timeStepMs && !actorSystem) {
    // Declare the shared tick even when this participant is currently
    // urgent. Finished machines stutter and cannot stop the other clocks.
    alphabet.add('$time');
    snapshots.forEach((s,i)=>{
      if (s.status==='done') edges[i].set('$time',{to:String(i),action:null});
    });
  }
  const transitions = edges.flatMap((row,i)=>Array.from(row,([event,{to}])=>({from:String(i),event,to})));
  const table = {id,initial:'0',states:[...keys.values()],events:[...alphabet],transitions};
  function replay(steps) {
    if (!actorSystem) return replayExploration(machine,steps,options).matched;
    const prefix = [];
    for (const step of steps) {
      if (step.event) prefix.push(step.event);
      const {state,messages} = run(prefix);
      const {event, messages:expected, ...snapshot} = step;
      if (JSON.stringify(dataKey(state)) !== JSON.stringify(dataKey(snapshot)) ||
          JSON.stringify(messages)!==JSON.stringify(expected)) return false;
    }
    return true;
  }
  return {table,edges,snapshots,initial:initial.action,replay};
}

function predicate(part, test) {
  if (typeof test==='function') return s=>{
    const ok=test(s);
    if (typeof ok!=='boolean') throw new TypeError('Expected boolean predicate');
    return ok;
  };
  if (!validReference(part.machine.root,test)) throw new TypeError('Unknown state in '+part.id);
  return s=>require('xstate').matchesState(test,s.value);
}

function patterns(parts, locals, forbidden, limit) {
  const rows=[], origins=[];
  for (const [k,pattern] of forbidden.entries()) {
    const entries=Object.entries(pattern);
    if (!entries.length) throw new TypeError('Empty network pattern');
    let products=[[]];
    for (const [id,test] of entries) {
      const i=parts.findIndex(p=>p.id===id);
      if (i<0) throw new TypeError('Unknown participant: '+id);
      const matches=predicate(parts[i],test);
      const states=locals[i].table.states.filter(s=>matches(locals[i].snapshots[s]));
      if (rows.length+products.length*states.length>limit) return null;
      products=products.flatMap(row=>states.map(s=>[...row,[id,s]]));
    }
    for (const row of products) { rows.push(Object.fromEntries(row)); origins.push(k); }
  }
  return {rows,origins};
}

function confirm(locals, trace) {
  const current=locals.map(()=> '0');
  const paths=locals.map(l=>[{...l.initial,...l.snapshots[0]}]);
  const replay=[];
  function record(actions) {
    replay.push(Object.fromEntries(locals.map((l,i)=>[l.table.id,
      { ...l.snapshots[current[i]], action:actions[i] ?? null }])));
  }
  record(locals.map(l=>l.initial));
  for (const event of trace) {
    const actions=locals.map((l,i)=>{
      if (!l.table.events.includes(event)) return null;
      const edge=l.edges[current[i]].get(event);
      if (!edge) throw new Error('Disabled network event');
      current[i]=edge.to;
      if (edge.action) paths[i].push({...edge.action,...l.snapshots[edge.to]});
      return edge.action;
    });
    record(actions);
  }
  if (!locals.every((l,i)=>l.replay(paths[i]))) throw new Error('Actor replay mismatch');
  return {current,replay};
}

function proveXStateNetwork(parts,options) {
  const {timeStepMs,forbidden,maxLocalStates=1000,timeoutMs=5000,engine='ic3',maxRules,maxStates}=options;
  const live=options.liveness!==undefined;
  if (live && (forbidden!==undefined || (options.engine!==undefined && engine!=='finite') ||
      !options.liveness || typeof options.liveness!=='object')) {
    throw new TypeError('Use liveness separately with finite exploration');
  }
  if (!Array.isArray(parts) || !parts.length || new Set(parts.map(p=>p.id)).size!==parts.length ||
      parts.some(p=>!p.id || typeof p.id!=='string') || (!live && (!Array.isArray(forbidden) || !forbidden.length)) ||
      !['ic3','auto','finite'].includes(engine) || ![maxLocalStates,timeoutMs].every(n=>Number.isSafeInteger(n)&&n>0)) {
    throw new TypeError('Expected distinct participants, safety patterns and positive limits');
  }
  if (timeStepMs!==undefined && (!Number.isSafeInteger(timeStepMs) || timeStepMs<=0)) {
    throw new TypeError('Expected a positive timeStepMs');
  }
  const locals=[];
  let localStates=0;
  const unknown=(code,message)=>({result:'UNKNOWN',code,localStates,message});
  // Silence is not a delivery edge. The fair-cycle graph currently
  // cannot distinguish waiting forever from an enabled completion.
  if (live && parts.some(p=>Object.values(p.invokeOutcomes || {}).some(
      choices=>choices.some(choice=>choice.never===true)))) return unknown('UNMODELED_STALL');
  const deadline=Date.now()+timeoutMs;
  for (const p of parts) {
    if (localStates>=maxLocalStates) return unknown('LOCAL_STATE_LIMIT');
    if (Date.now()>=deadline) return unknown('TIME_LIMIT');
    const l=local(p,maxLocalStates-localStates,Math.max(1,deadline-Date.now()),timeStepMs);
    if (l.error) return unknown(l.error.code==='STATE_LIMIT'?'LOCAL_STATE_LIMIT':l.error.code,l.error.message);
    locals.push(l);
    localStates+=l.table.states.length;
  }
  if (live) {
    const {networkLive}=require('./network-live.cjs');
    const result=networkLive(parts,locals,options,predicate,deadline);
    return checkedResult(result,locals,parts,options,localStates);
  }
  const expanded=patterns(parts,locals,forbidden,maxLocalStates);
  if (!expanded) return unknown('PATTERN_LIMIT');
  if (!expanded.rows.length) return {result:'PROVED',code:'LOCAL_EXCLUSION',localStates};
  const prove=engine==='ic3'?proveParallelIC3:engine==='auto'?proveParallelAuto:proveParallel;
  if (Date.now()>=deadline) return unknown('TIME_LIMIT');
  const result=prove(locals.map(l=>l.table),{forbidden:expanded.rows,maxRules,maxStates,
    optimized:true,timeoutMs:Math.max(1,deadline-Date.now())});
  return checkedResult(result,locals,parts,options,localStates,expanded);
}

function checkedResult(result,locals,parts,options,localStates,expanded) {
  const {forbidden,timeStepMs}=options;
  const unknown=(code,message)=>({result:'UNKNOWN',code,localStates,message});
  if (result.result!=='FAILS') return {...result,localStates};
  try {
    const {current,replay}=confirm(locals,result.trace);
    if (expanded) {
      result.index=expanded.origins[result.index];
      for (const [id,test] of Object.entries(forbidden[result.index])) {
        const i=parts.findIndex(p=>p.id===id);
        if (!predicate(parts[i],test)(locals[i].snapshots[current[i]])) throw new Error('Predicate mismatch');
      }
    } else if (result.cycleStart!==undefined) {
      // A second lap checks the actual Actors after the loop boundary.
      confirm(locals,result.trace.concat(result.trace.slice(result.cycleStart)));
    }
    const elapsedMs = [0];
    for (const event of result.trace) {
      const t = elapsedMs.at(-1) + (event==='$time' ? timeStepMs : 0);
      if (!Number.isSafeInteger(t)) return unknown('CLOCK_OVERFLOW');
      elapsedMs.push(t);
    }
    return {...result,localStates,replay,elapsedMs};
  } catch (e) { return unknown('REPLAY_MISMATCH',e.message); }
}
module.exports={proveXStateNetwork};

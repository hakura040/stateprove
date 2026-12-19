'use strict';
// Independence is local to this snapshot. Even different recipients can
// interact through their parent. Compare both orders after FIFO drainage.
// A successor is valid for this prefix only. Cache by the input index,
// not by event type: equal types may carry distinct payloads.
function successors(graph,state) {
  const cache=new Map();
  return op=>{
    if (!cache.has(op.delivery)) cache.set(op.delivery,graph.apply(state,op));
    return cache.get(op.delivery);
  };
}
// Only compare two inputs already enabled at this prefix. Sending one
// cannot invalidate the other's prerequisites, but can stop its recipient.
function compare(graph,a,b,after,explain=false) {
  function ordered(first,second) {
    const next=after(first);
    if (!graph.choices(next,[second.delivery]).some(o=>o.delivery===second.delivery)) return;
    return graph.apply(next,second);
  }
  const ab=ordered(a,b),ba=ordered(b,a);
  if (!ab || !ba) return explain?{independent:false,reason:'DISABLED'}:false;
  const independent=graph.key(ab)===graph.key(ba);
  if (!explain) return independent;
  if (independent) return {independent,reason:'COMMUTES'};
  const actors=new Set([...Object.keys(ab.actors),...Object.keys(ba.actors)]);
  const changedActors=[...actors].filter(id=>graph.key(ab.actors[id])!==graph.key(ba.actors[id])).sort();
  return {independent,reason:'DIFFERENT_STATE',changedActors};
}
function diamond(graph,state,a,b,after=successors(graph,state)) {
  return compare(graph,a,b,after);
}

function batch(build,options,run,allowClock=false) {
  try {
    const timed=allowClock && options.timedPor===true && options.untilMs!==undefined;
    if (timed && (options.responses!==undefined || options.maxFrontier!==undefined))
      throw Error('UNSUPPORTED_TIMED_BATCH');
    if (!Array.isArray(options.events) || options.events.length || !Array.isArray(options.deliveries) ||
        (!timed && (options.untilMs!==undefined || options.tickMs!==undefined)) || options.fairness!==undefined)
      throw Error('DELIVERY_BATCH_ONLY');
    const graph=build();
    graph.orderChoices=require('./v6-access.cjs').order(options);
    const result=run(graph,graph.start());
    if (timed && result.result==='EXHAUSTED')
      return {...result,result:'BOUNDED',code:'TIME_GRID',untilMs:graph.horizon};
    return result;
  } catch (err) {
    return {result:'UNKNOWN',reason:String(err?.message||err)};
  }
}

// Group only the transition computation. Pending indices and trace
// identities remain separate, including inputs unlocking different successors.
function duplicateClasses(graph,deliveries) {
  if (graph.advancePending) return null;
  const groups=new Map();
  const ids=deliveries.map(({address,incarnation,event})=>{
    const key=graph.key([address,incarnation,event]);
    if (!groups.has(key)) groups.set(key,groups.size);
    return groups.get(key);
  });
  return groups.size<ids.length ? ids : null;
}
function localPairs(graph,ids,after,explain) {
  if (!ids) return (a,b)=>compare(graph,a,b,after,explain);
  // The comparison is symmetric. Never reuse its result across snapshots.
  const cache=new Map();
  return (a,b)=>{
    const x=ids[a.delivery],y=ids[b.delivery];
    const key=Math.min(x,y)+':'+Math.max(x,y);
    if (!cache.has(key)) cache.set(key,compare(graph,a,b,after,explain));
    return cache.get(key);
  };
}
// A pair verdict depends on the complete runtime snapshot and the two
// fixed delivery indices. Both deliveries must already be enabled here.
// Never cache eligibility, sleeping sets, traces or invariant results.
// Only the ordered sends use singleton pending lists (see compare).
function remaining(graph,state,pending,op,next) {
  return graph.advancePending ? graph.advancePending(next,pending,op,state)
    : pending.filter(i=>i!==op.delivery);
}

// A newly enabled binding can distinguish orders even when the final
// snapshots coincide. Check both full scheduler states, without pair reuse.
function dynamicPairs(graph,state,pending,after,explain=false) {
  function ordered(first,second) {
    const mid=after(first);
    const rest=remaining(graph,state,pending,first,mid);
    const op=graph.choices(mid,rest).find(o=>o.delivery===second.delivery);
    if (!op || op.address!==second.address || op.incarnation!==second.incarnation) return;
    const end=graph.apply(mid,op);
    return graph.key([end,remaining(graph,mid,rest,op,end)]);
  }
  return (a,b)=>{
    const ab=ordered(a,b),ba=ordered(b,a);
    const disabled=ab===undefined || ba===undefined;
    const independent=!disabled && ab===ba;
    return explain?{independent,reason:disabled?'DISABLED':independent?'COMMUTES':'DIFFERENT_CONFIGURATION'}:independent;
  };
}
function pairTable(graph,cacheDynamic=true) {
  const results=new Map();
  let hits=0;
  return {
    get hits() { return hits; },
    at(stateKey,ids,after,state,pending) {
      const dynamic=!!graph.advancePending;
      const evaluate=dynamic?dynamicPairs(graph,state,pending,after):localPairs(graph,ids,after,false);
      // Pending includes every pinned generation. The prerequisite DAG is
      // immutable within this search. Never share a trigger's identity.
      const prefix=dynamic?stateKey+':'+graph.key(pending):stateKey;
      function identity(op) {
        if (!dynamic || graph.order?.referenced.has(op.delivery)) return 'i'+op.delivery;
        return 'e'+graph.key([op.address,op.incarnation,op.event]);
      }
      return (a,b)=>{
        // Time is a barrier. No sleep entry crosses a clock edge.
        if (a.kind==='advance' || b.kind==='advance') return false;
        if (dynamic && !cacheDynamic) return evaluate(a,b);
        const x=identity(a),y=identity(b);
        const key=prefix+':'+(x<y?x+':'+y:y+':'+x);
        if (results.has(key)) { hits++; return results.get(key); }
        const independent=evaluate(a,b);
        // Saturation only affects cost. Keep computing uncached pairs.
        if (results.size<4096) results.set(key,independent);
        return independent;
      };
    }
  };
}
function dependencies(graph,state,prefix,{invariant,deliveries}) {
  if (!Array.isArray(prefix) || prefix.length>graph.pending.length)
    throw Error('INVALID_DELIVERY_PREFIX');
  let pending=graph.pending;
  function violation(snapshot,remaining) {
    if (invariant!==undefined) {
      const ok=invariant(snapshot);
      if (typeof ok!=='boolean') throw Error('EXPECTED_BOOLEAN');
      if (!ok) return 'INVARIANT_VIOLATION';
    }
    if (graph.blocked?.(snapshot,remaining).length) return 'UNDELIVERABLE';
  }
  const violations=[];
  for (const id of prefix) {
    const op=graph.choices(state,pending).find(o=>o.delivery===id);
    if (!op) throw Error('INVALID_DELIVERY_PREFIX');
    const next=graph.apply(state,op);
    pending=remaining(graph,state,pending,op,next);
    state=next;
  }
  const ops=graph.choices(state,pending), pairs=[],after=successors(graph,state);
  const evaluate=graph.advancePending?dynamicPairs(graph,state,pending,after,true):localPairs(graph,duplicateClasses(graph,deliveries),after,true);
  const current=violation(state,pending);
  for (const [i,a] of ops.entries()) {
    const code=violation(after(a),remaining(graph,state,pending,a,after(a)));
    if (code) violations.push({delivery:a.delivery,code});
    for (const b of ops.slice(i+1))
      pairs.push({left:a.delivery,right:b.delivery,...evaluate(a,b)});
  }
  return {result:'ANALYZED',pairs,enabled:ops.map(op=>op.delivery),
    ...(current?{currentViolation:current}:{}),violations};
}
// An external delivery can depend on earlier sends. Validate the whole
// DAG before exploration so an impossible schedule cannot pass vacuously.
function prerequisites(deliveries) {
  if (!deliveries.some(d=>d?.afterDeliveries!==undefined)) return null;
  const referenced=new Set(),dependents=deliveries.map(()=>[]);
  const before=deliveries.map((d,i)=>{
    const list=d.afterDeliveries===undefined?[]:d.afterDeliveries;
    if (!Array.isArray(list) || new Set(list).size!==list.length) throw Error('INVALID_DELIVERY_ORDER');
    for (const j of list) {
      if (!Number.isSafeInteger(j) || j<0 || j>=deliveries.length || j===i)
        throw Error('INVALID_DELIVERY_ORDER');
      referenced.add(j);
      dependents[j].push(i);
    }
    return list.slice();
  });
  const count=before.map(list=>list.length);
  const ready=count.flatMap((n,i)=>n?[]:[i]);
  const earliest=deliveries.map(d=>d.notBeforeMs??0);
  for (const i of ready) {
    if (earliest[i]>deliveries[i].notAfterMs) throw Error('IMPOSSIBLE_DELIVERY_WINDOW');
    for (const j of dependents[i]) {
      earliest[j]=Math.max(earliest[i],earliest[j]);
      if (--count[j]===0) ready.push(j);
    }
  }
  if (ready.length!==deliveries.length) throw Error('CYCLIC_DELIVERY_ORDER');
  return {before,referenced};
}
module.exports={remaining,batch,dependencies,diamond,prerequisites,successors,localPairs,duplicateClasses,representatives,pairTable};

function representatives(graph,ops,options,onSkip) {
  if (graph.orderChoices) graph.orderChoices(ops);
  // Equal payloads with different expiry times cannot substitute each other.
  if (!options.symmetry || graph.horizon!==undefined) return ops;
  // Delivery indices are scheduler metadata inaccessible to the model.
  // Preserve recipient identity and event structure, including key order.
  const classes=new Set();
  return ops.filter(({address,incarnation,event,delivery})=>{
    // Sending a prerequisite can unlock another input even when the
    // recipient and payload are identical to a different delivery.
    if (graph.order?.referenced.has(delivery)) return true;
    const k=graph.key([address,incarnation,event]);
    if (classes.has(k)) { onSkip(); return false; }
    classes.add(k);
    return true;
  });
}

// Only called for untimed, optional one-shot deliveries. A miss is never
// a proof. Reuse this graph and its cached first steps during reduction.
module.exports.probe=function probe(graph,start,options,predicate) {
  const {maxStates=1000,maxDepth=100,invariant}=options;
  if (!Number.isSafeInteger(maxStates) || maxStates<1 ||
      !Number.isSafeInteger(maxDepth) || maxDepth<0) throw Error('INVALID_LIMIT');
  const after=successors(graph,start);
  let checked=0;
  const witness=trace=>({result:'FAILS',code:'INVARIANT_VIOLATION',
    states:checked+1,transitions:checked,trace});
  if (!predicate(invariant,start)) return {witness:witness([])};
  let symmetric=0;
  const ops=representatives(graph,graph.choices(start,graph.pending),options,()=>symmetric++);
  if (maxDepth>0 && maxStates>1) {
    for (const op of ops.slice(0,Math.min(8,maxStates-1))) {
      checked++;
      if (!predicate(invariant,after(op))) return {witness:witness([op])};
    }
  }
  return {graph,start,after,checked,ops,symmetric};
};

// Dynamic sleep-set POR on a finite acyclic batch. A sleeping delivery
// remains asleep only across diamonds checked at this exact prefix.
module.exports.reduce=function reduce(graph,start,options,predicate,monitor=false,sample) {
  const {maxStates=1000,maxDepth=100,invariant}=options;
  if (!Number.isSafeInteger(maxStates) || maxStates<1 || !Number.isSafeInteger(maxDepth) || maxDepth<0)
    throw Error('INVALID_LIMIT');
  if (options.symmetry!==undefined && typeof options.symmetry!=='boolean') throw Error('INVALID_SYMMETRY');
  const ids=!options.symmetry && options.deliveries.length>=4?
    duplicateClasses(graph,options.deliveries):null;
  const pairs=pairTable(graph,options.dynamicPairCache!==false);
  let symmetric=sample?.symmetric??0;
  const stack=[{state:start,pending:graph.pending,trace:[],sleep:[]}],seen=new Set();
  let transitions=0, skipped=0, diamonds=0, independent=0, limited=false;
  const report=(result,extra)=>({result,states:seen.size,transitions,skipped,symmetric,diamonds,pairCacheHits:pairs.hits,...(monitor?{independent}:{}),...extra});
  while (stack.length) {
    const {state,pending,trace,sleep}=stack.pop();
    const stateKey=graph.key(state);
    const key=JSON.stringify([stateKey,pending,sleep]);
    if (seen.has(key)) continue;
    if (seen.size>=maxStates) return report('UNKNOWN',{code:'LIMIT'});
    seen.add(key);
    const root=trace.length===0 && sample;
    if (!root && !predicate(invariant,state)) return report('FAILS',{trace});
    const blocked=graph.blocked?.(state,pending);
    if (blocked?.length) return report('FAILS',{code:'UNDELIVERABLE',trace,blocked});
    const ops=root?root.ops:representatives(graph,graph.choices(state,pending),options,()=>symmetric++);
    const earlier=ops.filter(op=>sleep.includes(op.delivery));
    const children=[],after=root?root.after:successors(graph,state);
    const evaluate=pairs.at(stateKey,ops.length>=4?ids:null,after,state,pending);
    for (const op of ops) {
      if (sleep.includes(op.delivery)) { skipped++; continue; }
      if (trace.length>=maxDepth) { limited=true; break; }
      const nextSleep=[];
      for (const other of earlier) {
        // Abort a speculative reduction when local diamond tests dominate
        // actual exploration. Never promote a partial search to success.
        if (monitor && diamonds>=32 && diamonds>2*transitions)
          return report('UNKNOWN',{code:'DIAMOND_COST'});
        diamonds++;
        if (evaluate(op,other)) { independent++; nextSleep.push(other.delivery); }
      }
      transitions++;
      children.push({state:after(op),pending:remaining(graph,state,pending,op,after(op)),
        sleep:nextSleep.sort((a,b)=>a-b),trace:trace.concat(op)});
      earlier.push(op);
    }
    for (const child of children.reverse()) stack.push(child);
  }
  return limited ? report('UNKNOWN',{code:'LIMIT'}) : report('EXHAUSTED',{code:'DELIVERY_BATCH'});
};

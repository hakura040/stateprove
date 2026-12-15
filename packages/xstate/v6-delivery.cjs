'use strict';
// Independence is local to this snapshot. Even different recipients can
// interact through their parent. Compare both orders after FIFO drainage.
function diamond(graph,state,a,b) {
  function ordered(first,second) {
    const next=graph.apply(state,first);
    if (!graph.choices(next,[second.delivery]).some(o=>o.delivery===second.delivery)) return;
    return graph.key(graph.apply(next,second));
  }
  const ab=ordered(a,b),ba=ordered(b,a);
  return ab!==undefined && ab===ba;
}

function batch(build,options,run) {
  try {
    if (!Array.isArray(options.events) || options.events.length || !Array.isArray(options.deliveries) ||
        options.untilMs!==undefined || options.tickMs!==undefined || options.fairness!==undefined)
      throw Error('DELIVERY_BATCH_ONLY');
    const graph=build();
    return run(graph,graph.start());
  } catch (err) {
    return {result:'UNKNOWN',reason:String(err?.message||err)};
  }
}

function dependencies(graph,state) {
  const ops=graph.choices(state,graph.pending), pairs=[];
  for (const [i,a] of ops.entries()) for (const b of ops.slice(i+1)) {
    pairs.push({left:a.delivery,right:b.delivery,independent:diamond(graph,state,a,b)});
  }
  return {result:'ANALYZED',pairs};
}
module.exports={batch,dependencies,diamond};

// Dynamic sleep-set POR on a finite acyclic batch. A sleeping delivery
// remains asleep only across diamonds checked at this exact prefix.
module.exports.reduce=function reduce(graph,start,options,predicate) {
  const {maxStates=1000,maxDepth=100,invariant}=options;
  if (!Number.isSafeInteger(maxStates) || maxStates<1 || !Number.isSafeInteger(maxDepth) || maxDepth<0)
    throw Error('INVALID_LIMIT');
  if (options.symmetry!==undefined && typeof options.symmetry!=='boolean') throw Error('INVALID_SYMMETRY');
  let symmetric=0;
  function representatives(ops) {
    if (!options.symmetry) return ops;
    // Delivery indices are scheduler metadata inaccessible to the model.
    // Preserve recipient identity and event structure, including key order.
    const classes=new Set();
    return ops.filter(({address,incarnation,event})=>{
      const k=graph.key([address,incarnation,event]);
      if (classes.has(k)) { symmetric++; return false; }
      classes.add(k);
      return true;
    });
  }
  const stack=[{state:start,pending:graph.pending,trace:[],sleep:[]}],seen=new Set();
  let transitions=0, skipped=0, diamonds=0, limited=false;
  const report=(result,extra)=>({result,states:seen.size,transitions,skipped,symmetric,diamonds,...extra});
  while (stack.length) {
    const {state,pending,trace,sleep}=stack.pop();
    const key=JSON.stringify([graph.key(state),pending,sleep]);
    if (seen.has(key)) continue;
    if (seen.size>=maxStates) return report('UNKNOWN',{code:'LIMIT'});
    seen.add(key);
    if (!predicate(invariant,state)) return report('FAILS',{trace});
    const ops=representatives(graph.choices(state,pending)), earlier=ops.filter(op=>sleep.includes(op.delivery));
    const children=[];
    for (const op of ops) {
      if (sleep.includes(op.delivery)) { skipped++; continue; }
      if (trace.length>=maxDepth) { limited=true; break; }
      const nextSleep=[];
      for (const other of earlier) {
        diamonds++;
        if (diamond(graph,state,op,other)) nextSleep.push(other.delivery);
      }
      transitions++;
      children.push({state:graph.apply(state,op),pending:pending.filter(i=>i!==op.delivery),
        sleep:nextSleep.sort((a,b)=>a-b),trace:trace.concat(op)});
      earlier.push(op);
    }
    for (const child of children.reverse()) stack.push(child);
  }
  return limited ? report('UNKNOWN',{code:'LIMIT'}) : report('EXHAUSTED',{code:'DELIVERY_BATCH'});
};

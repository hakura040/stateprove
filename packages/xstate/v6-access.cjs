'use strict';

// May-access analysis over the existing TypeScript SSA. A copy of a
// field into itself has no effect. Never use a disjoint result to prune
// scheduling, actor effects or observations of intermediate states.
module.exports=function analyzeAccess(source,options={}) {
  try {
    const plan=require('./typescript.cjs').ssa(source,options);
    const {operations,keys}=plan;
    // Both SSA encoders allocate input reads in context declaration order.
    const inputs=new Map();
    operations.forEach((op,id)=>{
      if (op.op==='read') inputs.set(id,keys[inputs.size]);
    });
    if (inputs.size!==keys.length) throw Error('INVALID_INPUTS');
    function reads(roots) {
      const stack=roots.slice(),seen=new Set(),fields=new Set();
      while (stack.length) {
        const id=stack.pop();
        if (seen.has(id)) continue;
        seen.add(id);
        if (inputs.has(id)) fields.add(inputs.get(id));
        stack.push(...operations[id].args);
      }
      return [...fields].sort();
    }
    const handlers=new Map();
    const conditions=path=>path.when.map(([id])=>id);
    for (const edge of plan.edges) {
      const id=JSON.stringify([edge.from,edge.event]);
      if (!handlers.has(id)) handlers.set(id,{state:edge.from,event:edge.event,
        roots:new Set(),guards:new Set(),writes:new Set(),control:false});
      const h=handlers.get(id);
      for (const ref of edge.eager) h.roots.add(ref);
      for (const ref of conditions(edge)) h.guards.add(ref);
      if (edge.target!==undefined) h.control=true;
      edge.writes.forEach((ref,i)=>{
        if (inputs.get(ref)===keys[i]) return;
        h.writes.add(keys[i]);
        h.roots.add(ref);
      });
    }
    const events=Array.from(handlers.values(),h=>({
      state:h.state,event:h.event,reads:reads([...h.guards,...h.roots]),
      guardReads:reads([...h.guards]),writes:[...h.writes].sort(),control:h.control
    }));
    const pairs=[];
    for (const [i,a] of events.entries()) for (const b of events.slice(i+1)) {
      if (a.state!==b.state) continue;
      if (pairs.length>=10000) throw Error('PAIR_LIMIT');
      const shared=a.writes.filter(k=>b.writes.includes(k));
      const left=a.writes.filter(k=>b.reads.includes(k));
      const right=b.writes.filter(k=>a.reads.includes(k));
      pairs.push({state:a.state,left:a.event,right:b.event,writeWrite:shared,
        leftWritesRightReads:left,rightWritesLeftReads:right,
        mayConflict:!!(a.control || b.control || shared.length || left.length || right.length)});
    }
    return {result:'ANALYZED',scope:'TYPESCRIPT_CONTEXT',events,pairs,
      invariantReads:reads(plan.properties.flatMap(p=>[p.assert,...conditions(p),...p.eager]))};
  } catch (err) {
    return {result:'UNKNOWN',reason:err.code||err.message};
  }
};

'use strict';
// Validate the supplied lasso on the original graph, without selecting a
// different failing path. The loop is traversed once and repeats forever.
module.exports=function verify(nodes,report,formula,fairness=[],predicate) {
  if (report?.result!=='FAILS' || !['LTL','PERMANENT_WAIT'].includes(report.code) ||
      !Array.isArray(report.trace) || !Array.isArray(report.loop) || !report.loop.length ||
      report.trace.length+report.loop.length>10000) throw Error('INVALID_CYCLE');
  if (!Array.isArray(formula)) throw Error('INVALID_LTL');
  const [op,p,q]=formula;
  if (!['G','F','GF','FG','response'].includes(op) || typeof p!=='function' ||
      (op==='response'?formula.length!==3 || typeof q!=='function':formula.length!==2))
    throw Error('INVALID_LTL');
  const key=require('./v6-key.cjs').keyFactory();
  let index=0;
  function follow(steps) {
    return Array.from(steps,step=>{
      const node=nodes[index],id=key(step);
      const edge=node.edges.find(e=>key(e.op)===id);
      if (!edge) throw Error('INVALID_STEP');
      index=edge.to;
      return {node,edge};
    });
  }
  const prefix=follow(report.trace),entry=index,loop=follow(report.loop);
  if (index!==entry) throw Error('OPEN_CYCLE');
  if (!Array.isArray(fairness)) throw Error('INVALID_FAIRNESS');
  for (const rule of fairness) {
    if (!['weak','strong'].includes(rule?.kind) || typeof rule.action!=='function') throw Error('INVALID_FAIRNESS');
    const matches=(node,e)=>predicate(rule.action,{state:node.state,op:e.op,next:nodes[e.to].state});
    if (loop.some(({node,edge})=>matches(node,edge))) continue;
    const enabled=({node})=>node.edges.some(e=>matches(node,e));
    if (rule.kind==='weak'?loop.every(enabled):loop.some(enabled)) throw Error('UNFAIR_CYCLE');
  }
  const path=prefix.concat(loop);
  const test=fn=>({node})=>predicate(fn,node.state);
  let fails;
  if (op==='response') {
    // A request is unanswered iff it occurs after the last response
    // and the repeating suffix contains no response.
    fails=false;
    if (!loop.some(test(q))) for (let i=path.length-1;i>=0;i--) {
      if (test(q)(path[i])) break;
      if (test(p)(path[i])) { fails=true; break; }
    }
  } else if (op==='F') fails=!path.some(test(p));
  else if (op==='G') fails=!path.every(test(p));
  else if (op==='GF') fails=!loop.some(test(p));
  else fails=!loop.every(test(p));
  if (!fails) throw Error('VERDICT_MISMATCH');
  const state=nodes[entry].state;
  const status=state.actors?.[state.root]?.snapshot?.status??state.status;
  const terminal=loop.every(({edge})=>edge.op.kind==='stutter');
  const diagnosis=report.code==='PERMANENT_WAIT'?'PERMANENT_WAIT':
    op!=='F'?undefined:terminal?(status==='done'?'TERMINATED_WITHOUT_GOAL':'DEADLOCK_CANDIDATE'):
      loop.every(({node,edge})=>nodes[edge.to]===node)?'NO_PROGRESS':'LIVELOCK_CANDIDATE';
  return {confirmed:true,mode:'MODEL',prefixSteps:prefix.length,cycleSteps:loop.length,diagnosis};
};

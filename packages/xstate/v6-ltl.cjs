'use strict';
// Iterative Kosaraju on an induced subgraph.
function components(nodes,allowed) {
  const rev=nodes.map(()=>[]), seen=new Set(), order=[];
  for (const i of allowed) for (const {to} of nodes[i].edges) if (allowed.has(to)) rev[to].push(i);
  for (const i of allowed) {
    const stack=[[i,false]];
    while (stack.length) {
      const [j,exit]=stack.pop();
      if (exit) { order.push(j); continue; }
      if (seen.has(j)) continue;
      seen.add(j);
      stack.push([j,true]);
      for (const {to} of nodes[j].edges) if (allowed.has(to)) stack.push([to,false]);
    }
  }
  seen.clear();
  const result=[];
  for (const i of order.reverse()) {
    if (seen.has(i)) continue;
    const stack=[i], group=new Set();
    while (stack.length) {
      const j=stack.pop();
      if (seen.has(j)) continue;
      seen.add(j);
      group.add(j);
      for (const k of rev[j]) stack.push(k);
    }
    if (group.size>1 || nodes[i].edges.some(e=>e.to===i)) result.push(group);
  }
  return result;
}

function path(nodes,starts,allowed,target) {
  const q=[...starts], parents=new Map(q.map(i=>[i,null]));
  for (const i of q) {
    if (i===target) {
      const steps=[];
      let j=i;
      while (parents.get(j)) {
        const [prev,op]=parents.get(j);
        steps.push(op);
        j=prev;
      }
      return {start:j,steps:steps.reverse()};
    }
    for (const {to,op} of nodes[i].edges) if (allowed.has(to) && !parents.has(to)) {
      parents.set(to,[i,op]);
      q.push(to);
    }
  }
}

module.exports=function ltl(nodes,formula,predicate,trace,fairness=[]) {
  if (!Array.isArray(formula)) throw Error('INVALID_LTL');
  const [op,p,q]=formula;
  if (typeof p!=='function' || (op==='response' && typeof q!=='function')) throw Error('INVALID_LTL');
  if (!['G','F','GF','FG','response'].includes(op) || formula.length!==(op==='response'?3:2))
    throw Error('INVALID_LTL');
  const all=new Set(nodes.keys());
  const select=fn=>new Set([...all].filter(i=>fn(i)));
  const bad=select(i=>!predicate(op==='response'?q:p,nodes[i].state));
  const allowed=['G','FG'].includes(op)?all:bad;
  // response = G(p -> F q). A violating suffix never visits q.
  const starts=op==='F' ? (bad.has(0)?[0]:[]) : op==='response'
    ? [...bad].filter(i=>predicate(p,nodes[i].state)) : op==='G' ? [...bad] : [...allowed];
  if (!Array.isArray(fairness)) throw Error('INVALID_FAIRNESS');
  const rules=Array.from(fairness,({kind,action})=>{
    if (!['weak','strong'].includes(kind)) throw Error('INVALID_FAIRNESS');
    const matches=nodes.map(n=>n.edges.filter(e=>predicate(action,{state:n.state,op:e.op,next:nodes[e.to].state})));
    return {kind,matches};
  });
  const groups=components(nodes,allowed);
  outer: while (groups.length) {
    const group=groups.pop(), visits=[];
    for (const {kind,matches} of rules) {
      const source=[...group].find(i=>matches[i].some(e=>group.has(e.to)));
      if (source!==undefined) {
        visits.push([source,matches[source].find(e=>group.has(e.to))]);
        continue;
      }
      const disabled=new Set([...group].filter(i=>!matches[i].length));
      if (disabled.size===group.size) continue;
      if (kind==='weak' && disabled.size) {
        visits.push([disabled.values().next().value]);
        continue;
      }
      // No matching internal edge. Strong fairness can still hold on
      // a smaller cycle that never enables this action.
      if (kind==='strong') {
        for (const sub of components(nodes,disabled)) groups.push(sub);
      }
      continue outer;
    }
    const entry=[...group].find(i=>op!=='FG'||bad.has(i));
    if (entry===undefined) continue;
    const prefix=path(nodes,starts,allowed,entry);
    if (!prefix) continue;
    const loop=[];
    let current=entry;
    function connect(to) {
      for (const step of path(nodes,[current],group,to).steps) loop.push(step);
      current=to;
    }
    for (const [source,edge] of visits) {
      connect(source);
      if (edge) { loop.push(edge.op); current=edge.to; }
    }
    if (!loop.length) {
      const edge=nodes[current].edges.find(e=>group.has(e.to));
      loop.push(edge.op);
      current=edge.to;
    }
    connect(entry);
    return {result:'FAILS',code:'LTL',trace:[...trace(nodes[prefix.start]),...prefix.steps],loop};
  }
  return {result:'HOLDS',code:'LTL'};
};

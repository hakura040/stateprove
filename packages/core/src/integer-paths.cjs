'use strict';
// Static slices and SMT propose inputs only. V53 selects every transition.
const MAX=9007199254740991n;
const numeral=n=>n<0n?'(- '+(-n)+')':String(n);
const unsafe=x=>'(or (> '+x+' '+MAX+') (< '+x+' (- '+MAX+')))';
function need(ok) { if (!ok) throw Error('unsupported path'); }
function read(e,set) {
  if (!e) return;
  if (e.kind==='NameExpression') set.add(e.parts[0]);
  read(e.left,set); read(e.right,set); read(e.operand,set);
}
function dependencies(t,after) {
  const before=new Set(after);
  for (const w of [...(t.action?.statements||[])].reverse()) {
    if (before.delete(w.target)) read(w.expression,before);
  }
  read(t.guard,before);
  return before;
}
function* paths(m,deadline) {
  const incoming=new Map(),queue=[];
  for (const t of m.transitions) {
    const target=t.target??t.source;
    if (!incoming.has(target)) incoming.set(target,[]);
    incoming.get(target).push(t);
    const targets=(t.action?.statements||[]).filter(w=>w.expression?.kind==='BinaryExpression').map(w=>w.target);
    if (targets.length) queue.push({edges:[t],reads:dependencies(t,targets)});
  }
  for (const {edges,reads} of queue) {
    if (Date.now()>=deadline) return;
    const first=edges[0];
    if (first.source===m.initial) yield edges;
    if (edges.length>=16) continue;
    for (const t of incoming.get(first.source)||[]) {
      if (queue.length>=192) break;
      if (t.source===first.source && !(t.action?.statements||[]).some(w=>reads.has(w.target))) continue;
      queue.push({edges:[t,...edges],reads:dependencies(t,reads)});
    }
  }
}

// Each argument occurrence has its own symbol. Assignments get fresh
// names to keep expression size linear, even for repeated counter updates.
function solve(m,edges,blocked,deadline) {
  const lines=[],bad=[],env=new Map(),params=[],inputs=[];
  let count=0;
  const assert=x=>lines.push('(assert '+x+')');
  function fresh(bounded) {
    need(++count<=256);
    const x='p'+count;
    lines.push('(declare-const '+x+' Int)');
    if (bounded) assert('(not '+unsafe(x)+')');
    return x;
  }
  for (const v of m.values) {
    need(Number.isSafeInteger(v.initial.value));
    if (v.storage==='input') {
      const symbol=fresh(true);
      inputs.push([v.name,symbol]);
      env.set(v.name,symbol);
    } else env.set(v.name,numeral(BigInt(v.initial.value)));
  }
  for (const [i,t] of edges.entries()) {
    const args=new Map();
    for (const p of m.events.find(e=>e.name===t.trigger).parameters) {
      need(p.type==='int' && !env.has(p.name));
      args.set(p.name,fresh(true));
    }
    params.push(args);
    let fuel=128;
    function term(e) {
      need(--fuel>0);
      if (e.kind==='Literal' && e.literalType==='int') return numeral(BigInt(e.value));
      if (e.kind==='NameExpression' && e.parts.length===1) {
        const x=args.get(e.parts[0])??env.get(e.parts[0]);
        need(x); return x;
      }
      need(e.kind==='BinaryExpression');
      const op=e.operator;
      need(['+','-','*','<','<=','>','>=','==','!=','AND','OR'].includes(op));
      if (op==='*') need(e.left.kind==='Literal' || e.right.kind==='Literal');
      const a=term(e.left),b=term(e.right);
      const expr='('+({'==':'=','!=':'distinct',AND:'and',OR:'or'}[op]||op)+' '+a+' '+b+')';
      if (['+','-','*'].includes(op)) bad.push(unsafe(expr));
      return expr;
    }
    for (const edge of blocked.get(i)||[]) assert('(not '+term(edge.guard)+')');
    if (t.guard) assert(term(t.guard));
    for (const w of t.action?.statements||[]) {
      need(w.kind==='AssignmentStatement');
      const x=fresh(false);
      assert('(= '+x+' '+term(w.expression)+')');
      env.set(w.target,x);
    }
  }
  if (!bad.length || Date.now()>=deadline) return null;
  assert(bad.length===1?bad[0]:'(or '+bad.join(' ')+')');
  lines.push('(check-sat)');
  const r=require('@stateprove/smt').runText(lines.join('\n'),{deadline,theoryProp:false,minimize:false});
  if (r.answers[0]!=='sat') return null;
  const model=r.solver.model();
  function values(entries) {
    return Object.fromEntries([...entries].map(([key,x])=>{
      const q=model.get(x);
      need(!q || (q.d===1n && q.n>=-MAX && q.n<=MAX));
      return [key,Number(q?.n??0n)];
    }));
  }
  return {inputs:values(inputs),steps:edges.map((t,i)=>({name:t.trigger,input:values(params[i])}))};
}

function trace(factory,steps,inputs,deadline) {
  const s=factory.createSession();
  if (!s.start(inputs).ok) return null;
  const fired=[];
  for (const [i,step] of steps.entries()) {
    if (Date.now()>=deadline) return null;
    const r=s.dispatch(step.name,step.input);
    if (r.code==='EVAL_OVERFLOW') return {length:i+1,fired};
    if (!r.ok || r.rejected || r.fired.length!==1) break;
    fired.push(r.fired[0]);
  }
  return {fired};
}
function shorten(factory,steps,inputs,deadline) {
  let best=steps;
  for (let i=steps.length-2;i>=0 && Date.now()<deadline;i--) {
    const candidate=best.filter((_,j)=>i!==j);
    if (trace(factory,candidate,inputs,deadline)?.length===candidate.length) best=candidate;
  }
  return best;
}
function guided(m,factory,deadline,induct) {
  let queries=0;
  for (const edges of paths(m,deadline)) {
    try {
      const last=edges.at(-1);
      const symbolic=edges.some(t=>m.events.find(e=>e.name===t.trigger).parameters.length);
      if (!symbolic && edges.some(t=>t.trigger!==last.trigger) && (last.target??last.source)===last.source) {
        const steps=edges.map(t=>({name:t.trigger,input:{}}));
        const w=induct(steps);
        if (w) return w;
      }
      if (!symbolic && !m.values.some(v=>v.storage==='input')) continue;
      const blocked=new Map();
      for (let attempt=0;attempt<3 && queries<12 && Date.now()<deadline;attempt++) {
        queries++;
        const candidate=solve(m,edges,blocked,deadline);
        if (!candidate) break;
        const {steps,inputs}=candidate;
        const actual=trace(factory,steps,inputs,deadline);
        if (!actual) break;
        if (actual.length) return {steps:shorten(factory,steps.slice(0,actual.length),inputs,deadline),inputs};
        // Concolic refinement: exclude the competing guard actually
        // selected by the concrete engine at the first divergent step.
        const i=actual.fired.findIndex((id,j)=>id!==edges[j].id);
        if (i<0) break;
        const t=m.transitions.find(t=>t.id===actual.fired[i]);
        if (!t?.guard || t.trigger!==edges[i].trigger) break;
        blocked.set(i,[...(blocked.get(i)||[]),t]);
      }
    } catch { /* No candidate on this slice. */ }
  }
  return null;
}
module.exports={guided,shorten,paths};

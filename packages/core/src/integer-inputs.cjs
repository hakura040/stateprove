'use strict';
// Static constraints only. No transition selection or state execution.
const M=9007199254740991n,full=[-M,M];
const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
const exact=n=>[n,n];
function need(ok) { if (!ok) throw Error('unsupported integer input constraint'); }
function atom(e,env) {
  if (e.kind==='Literal' && e.literalType==='int') {
    const n=BigInt(e.value);
    need(n>=-M && n<=M);
    return exact(n);
  }
  need(e.kind==='NameExpression' && e.parts.length===1 && env.has(e.parts[0]));
  return env.get(e.parts[0]);
}
function comparisons(e,out) {
  if (!e) return;
  need(e.kind==='BinaryExpression');
  if (e.operator==='AND') {
    comparisons(e.left,out);
    comparisons(e.right,out);
  } else {
    need(['<','<=','>','>=','==','!='].includes(e.operator));
    out.push(e);
  }
}
// Every relaxation is necessary for a satisfying valuation. Stopping
// before the fixed point only leaves wider intervals.
function narrow(guard,env,deadline) {
  const terms=[];
  comparisons(guard,terms);
  need(terms.length<=64);
  for (let i=0;i<=env.size;i++) {
    need(Date.now()<deadline);
    let changed=false;
    function intersect(e,l,h) {
      const [a,b]=atom(e,env);
      const lo=max(l,a),hi=min(h,b);
      if (lo>hi) return false;
      if (lo!==a || hi!==b) {
        env.set(e.parts[0],[lo,hi]);
        changed=true;
      }
      return true;
    }
    for (const e of terms) {
      let {left:x,right:y,operator:op}=e;
      if (op==='>' || op==='>=') [x,y]=[y,x];
      const [a,b]=atom(x,env),[c,d]=atom(y,env);
      if (op==='!=') continue;
      if (op==='==') {
        if (!intersect(x,c,d) || !intersect(y,a,b)) return false;
      } else {
        const gap=op==='<' || op==='>'?1n:0n;
        if (!intersect(x,-M,d-gap) || !intersect(y,a+gap,M)) return false;
      }
    }
    if (!changed) break;
  }
  return true;
}
function parameters(env,event) {
  need(event && event.parameters.length<=8);
  for (const p of event.parameters) {
    need(p.type==='int' && !env.has(p.name));
    env.set(p.name,full);
  }
}
function environment(m,point) {
  const env=new Map();
  for (const v of m.values) {
    if (point && v.type!=='int') continue;
    need(v.type==='int' && ['input','var','const'].includes(v.storage) &&
      Number.isSafeInteger(v.initial.value) && !env.has(v.name));
    const known=v.storage==='const' || (point && v.storage==='var');
    env.set(v.name,known?exact(BigInt((point && v.storage==='var' && Object.hasOwn(point,v.name))?point[v.name]:v.initial.value)):full);
  }
  return env;
}
function prove(m,deadline) {
  need(m.values.length<=32 && m.states.length<=32 && m.transitions.length<=64 &&
    !m.timers.length && m.states.every(s=>s.leaf && !s.parent && !s.entry && !s.exit) &&
    (m.values.some(v=>v.storage==='input') || m.events.some(e=>e.parameters.length)));
  const env=environment(m,false);
  const vars=new Map(m.values.filter(v=>v.storage==='var').map(v=>[v.name,exact(BigInt(v.initial.value))]));
  need(vars.size);
  // Arithmetic in a guard or invariant could overflow before narrowing.
  // Validate both operands of every comparison, even on unreachable paths.
  function validate(e,scope) {
    const terms=[];
    comparisons(e,terms);
    for (const t of terms) { atom(t.left,scope); atom(t.right,scope); }
  }
  for (const s of m.states) validate(s.invariant,env);
  const blocks=m.transitions.map(t=>{
    need(t.triggerKind==='event' && t.sourceKind==='state' && (!t.action || t.action.kind==='Block'));
    const domain=new Map(env);
    parameters(domain,m.events.find(e=>e.name===t.trigger));
    validate(t.guard,domain);
    return {t,domain};
  });
  function evalRange(e,scope) {
    if (e.kind!=='BinaryExpression') return atom(e,scope);
    const [a,b]=evalRange(e.left,scope),[c,d]=evalRange(e.right,scope);
    need(e.operator==='+' || e.operator==='-');
    const r=e.operator==='+'?[a+c,b+d]:[a-d,b-c];
    need(r[0]>=-M && r[1]<=M);
    return r;
  }
  // Start with the initial box. Re-evaluate every block until closed.
  // A growing endpoint is widened using its guard only as a proposal;
  // closure must hold for the entire enlarged box on a subsequent pass.
  for (let pass=0;pass<16;pass++) {
    need(Date.now()<deadline);
    let changed=false;
    for (const {t,domain} of blocks) {
      const scope=new Map([...domain,...vars]);
      if (!narrow(t.guard,scope,deadline)) continue;
      const guard=new Map(scope);
      if (pass===2) {
        const wide=new Map(domain);
        if (narrow(t.guard,wide,deadline)) for (const x of vars.keys()) guard.set(x,wide.get(x));
      }
      for (const w of t.action?.statements||[]) {
        need(w.kind==='AssignmentStatement' && vars.has(w.target));
        scope.set(w.target,evalRange(w.expression,scope));
      }
      for (const [x,[a,b]] of vars) {
        let [l,h]=scope.get(x);
        if (pass===2) {
          const [p,q]=guard.get(x);
          if (l<a && p>-M) l=min(l,p);
          if (h>b && q<M) h=max(h,q);
        }
        if (l<a || h>b) {
          vars.set(x,[min(l,a),max(h,b)]);
          changed=true;
        }
      }
    }
    if (!changed) return {kind:'INTEGER_INPUTS',bounds:[...vars].map(([variable,[l,h]])=>
      ({variable,min:String(l),max:String(h)}))};
  }
  return null;
}
function integerInputs(m,deadline) {
  try { return prove(m,deadline); } catch { return null; }
}

// Concrete candidates only. A guard may be false for a sampled neighbour.
// The generated engine decides whether the operation actually runs.
// Only for candidate generation. Unsupported conjuncts are omitted here;
// the proof path above always validates the entire expression.
function hint(e,env) {
  if (!e) return null;
  if (e.operator==='AND') {
    const left=hint(e.left,env),right=hint(e.right,env);
    return left && right?{...e,left,right}:left||right;
  }
  try {
    const terms=[];
    comparisons(e,terms);
    atom(e.left,env);
    atom(e.right,env);
    return e;
  } catch { return null; }
}
function boundarySamples(m,deadline,point={}) {
  const rows=[];
  if (m.values.length>32 || m.transitions.length>64) return rows;
  for (const t of m.transitions) {
    if (Date.now()>=deadline || rows.length>=128) break;
    if (t.triggerKind!=='event') continue;
    try {
      const e=m.events.find(e=>e.name===t.trigger);
      const inputs=m.values.filter(v=>v.storage==='input' && v.type==='int');
      if (!e || e.parameters.length>8 || !e.parameters.every(p=>['int','bool'].includes(p.type))) continue;
      const ints=e.parameters.filter(p=>p.type==='int');
      if (!inputs.length && !ints.length) continue;
      const scope=environment(m,point);
      parameters(scope,{parameters:ints});
      if (!narrow(hint(t.guard,scope),scope,deadline)) continue;
      const fields=[...inputs,...ints];
      for (const side of [0,1]) {
        const values=new Map(fields.map(p=>[p.name,scope.get(p.name)[side]]));
        function emit() {
          if (rows.length>=128) return;
          const object=ps=>Object.fromEntries(ps.map(p=>[p.name,p.type==='bool'?!!side:Number(values.get(p.name))]));
          rows.push({step:{name:e.name,input:object(e.parameters)},inputs:object(inputs)});
        }
        emit();
        if (fields.length>1) {
          const first=fields[0].name;
          values.set(first,scope.get(first)[1-side]);
          emit();
          values.set(first,scope.get(first)[side]);
        }
        for (const p of fields) {
          const v=values.get(p.name);
          for (const n of [v-1n,v+1n]) if (n>=-M && n<=M) {
            values.set(p.name,n);
            emit();
          }
          values.set(p.name,v);
        }
      }
    } catch { /* Unsupported guards add no candidates. */ }
  }
  return rows;
}
module.exports={integerInputs,boundarySamples};

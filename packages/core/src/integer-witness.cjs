'use strict';
// Evidence only. All paths and selected transitions come from the supplied
// step engine. Never promote an extrapolation to a replayed counterexample.
const MAX = BigInt(Number.MAX_SAFE_INTEGER);
const constant = x => [BigInt(x),0n,0n];
const value = ([a,b,c],n) => a + b*n + c*n*(n-1n)/2n;
const add = (x,y,k=1n) => x.map((a,i)=>a+k*y[i]);
const same = (x,y) => x.every((a,i)=>a===y[i]);
const fixed = p => p[1]===0n && p[2]===0n;
function requireProof(ok) { if (!ok) throw Error('inconclusive'); }

// Bounds over whole turns in the basis 1, n, n choose 2. Subtract
// polynomials before bounding to preserve correlated counters.
function range(p,n) {
  const a=p[0], b=p[1]*n, c=p[2]*n*(n-1n)/2n;
  return [a+(b<0n?b:0n)+(c<0n?c:0n),a+(b>0n?b:0n)+(c>0n?c:0n)];
}
function verifyTurn(m,turn,series,last,terminal=false) {
  const env = new Map(series);
  let failure, args;
  function arithmetic(e) {
    let p;
    if (e.kind==='NameExpression' && e.parts.length===1) p=args.get(e.parts[0]) ?? env.get(e.parts[0]);
    else if (e.kind==='Literal' && e.literalType==='int') p=constant(e.value);
    else if (e.kind==='BinaryExpression') {
      const x=arithmetic(e.left), y=arithmetic(e.right);
      if (e.operator==='+') p=add(x,y);
      if (e.operator==='-') p=add(x,y,-1n);
      if (e.operator==='*' && fixed(y)) p=x.map(a=>a*y[0]);
      if (e.operator==='*' && fixed(x)) p=y.map(a=>a*x[0]);
      if (e.operator==='%' && fixed(y) && y[0]>0n &&
          range(x,last)[0]>=0n && x[1]%y[0]===0n && x[2]%y[0]===0n)
        p=constant(x[0]%y[0]);
    }
    requireProof(p);
    const [lo,hi]=range(p,last);
    if (lo < -MAX || hi > MAX) {
      if (terminal && e.kind==='BinaryExpression') failure=String(p[0]);
      requireProof(false);
    }
    return p;
  }
  function condition(e) {
    if (!e) return true;
    requireProof(e.kind==='BinaryExpression');
    if (e.operator==='AND') return condition(e.left) && condition(e.right);
    // On a fixed cycle both differences are affine in the turn index.
    // Prove a != b OR c == d by checking the sole possible equality turn.
    if (e.operator==='OR') {
      requireProof(e.left.operator==='!=' && e.right.operator==='==');
      const [a,b,c]=add(arithmetic(e.left.left),arithmetic(e.left.right),-1n);
      const right=add(arithmetic(e.right.left),arithmetic(e.right.right),-1n);
      requireProof(c===0n);
      if (!b) return a!==0n || condition(e.right);
      const n=-a/b;
      requireProof(a%b!==0n || n<0n || n>last || value(right,n)===0n);
      return true;
    }
    const [l,h]=range(add(arithmetic(e.left),arithmetic(e.right),-1n),last);
    const eq=l===0n && h===0n ? true : l>0n || h<0n ? false : null;
    const pair = {
      '<':[h<0n,l>=0n],'<=':[h<=0n,l>0n],'>':[l>0n,h<=0n],'>=':[l>=0n,h<0n],
      '==':[eq===true,eq===false],'!=':[eq===false,eq===true]
    }[e.operator];
    requireProof(pair && (pair[0]||pair[1]));
    return pair[0];
  }
  for (const [index,{t,input}] of turn.entries()) {
    requireProof(Object.keys(input).every(k=>!env.has(k)));
    args=new Map(Object.entries(input).map(([k,v])=>[k,constant(v)]));
    for (const u of m.transitions) if (u.source===t.source && u.trigger===t.trigger)
      requireProof(condition(u.guard)===(u===t));
    for (const w of t.action?.statements || []) {
      requireProof(w.kind==='AssignmentStatement' && env.has(w.target));
      try { env.set(w.target,arithmetic(w.expression)); }
      catch (e) {
        if (!failure) throw e;
        return {offset:index+1,transition:t.id,variable:w.target,unsafeValue:failure};
      }
    }
    args.clear();
    requireProof(condition(m.states.find(s=>s.name===(t.target??t.source)).invariant));
  }
  for (const [k,[a,b,c]] of series) requireProof(same(env.get(k),[a+b,b+c,c]));
  return null;
}

function check(m,factory,event,prefix,period,deadline,fast=false,steps=null) {
  const session=factory.createSession({fast}), snaps=[], path=[];
  requireProof(session.start({}).ok);
  for (let i=0;i<=prefix+3*period;i++) {
    requireProof(Date.now()<deadline);
    const before=session.snapshot();
    snaps.push(before);
    if (i===prefix+3*period) break;
    const {name,input}=steps ? steps[i<prefix?i:prefix+(i-prefix)%period] : {name:event,input:{}};
    const r=session.dispatch(name,input);
    requireProof(r.ok && !r.rejected && r.fired.length===1);
    const t=m.transitions.find(t=>t.id===r.fired[0]);
    requireProof(t && t.source===before.leafState && t.trigger===name &&
      (t.target??t.source)===session.snapshot().leafState);
    path.push({t,input});
  }
  const turn=path.slice(prefix,prefix+period);
  requireProof(path.slice(prefix).every(({t},i)=>t===turn[i%period].t));
  const series=new Map();
  for (const v of m.values) {
    const [a,z,w,q]=[0,1,2,3].map(j=>{
      const s=snaps[prefix+j*period];
      const x=v.storage==='const'?v.initial.value:(v.storage==='input'?s.inputs:s.variables)[v.name];
      requireProof(Number.isSafeInteger(x));
      return BigInt(x);
    });
    const p=[a,z-a,w-2n*z+a];
    requireProof(value(p,3n)===q && (v.storage==='var'||fixed(p)));
    series.set(v.name,p);
  }
  // Find a candidate boundary from end-of-turn values only. Validate every
  // intermediate operation, including earlier turns, separately below.
  let boundary=null;
  for (const p of series.values()) {
    if (fixed(p)) continue;
    let lo=0n,hi=1n;
    const safe=n=>value(p,n)<=MAX && value(p,n)>=-MAX;
    while (safe(hi)) hi*=2n;
    while (hi-lo>1n) {
      const mid=(lo+hi)/2n;
      if (safe(mid)) lo=mid; else hi=mid;
    }
    if (boundary===null || hi<boundary) boundary=hi;
  }
  requireProof(boundary>3n);
  // For a mixed cycle an intermediate operation may fail before the
  // final counter does. Locate the first turn we cannot justify. A guard
  // change alone never counts as a failure.
  try { verifyTurn(m,turn,series,boundary-2n); }
  catch (error) {
    if (!steps) throw error;
    let lo=0n,hi=boundary-2n;
    while (lo<hi) {
      requireProof(Date.now()<deadline);
      const mid=(lo+hi)/2n;
      try { verifyTurn(m,turn,series,mid); lo=mid+1n; }
      catch { hi=mid; }
    }
    requireProof(lo>=3n);
    verifyTurn(m,turn,series,lo-1n);
    boundary=lo+1n;
  }
  const final=new Map([...series].map(([k,p])=>[k,constant(value(p,boundary-1n))]));
  const site=verifyTurn(m,turn,final,0n,true);
  requireProof(site);
  const offset=site.offset;
  return {kind:'INDUCTIVE_PATH',event,prefix,period,...(steps?{steps}:{}),turn:turn.map(({t})=>t.id),
    series:[...series].map(([name,p])=>[name,...p.map(String)]),...site,
    firstUnsafeDispatch:String(BigInt(prefix+offset)+(boundary-1n)*BigInt(period)),
    replayedDispatches:path.length};
}

function supported(m) {
  return !(m.states.length>32 || m.transitions.length>64 || m.timers.length ||
      m.values.length>32 || m.values.some(v=>v.type!=='int') ||
      m.states.some(s=>!s.leaf || s.parent!=null || s.entry || s.exit) ||
      m.transitions.some(t=>t.triggerKind!=='event'||t.sourceKind!=='state' ||
        (t.action && t.action.kind!=='Block')));
}

// Check a proposed path against a fresh engine. No discovery statistics,
// supplied coefficients or claimed operation count are trusted.
function verifyWitness(m,factory,w,deadline) {
  try {
    if (w.initialInputs!==undefined) {
      requireProof(w.kind==='REPLAYED_PATH' && Array.isArray(w.steps) &&
        w.steps.length>=1 && w.steps.length<=16);
      const matches=x=>JSON.stringify(x)===JSON.stringify(w.initialInputs);
      const ordinary=initialSamples(m).some(matches) && validSteps(m,w.steps);
      if (!ordinary) {
        // Check declared input types, then replay from scratch. Discovery
        // heuristics and fast-session snapshots are not evidence.
        const safe=Number.isSafeInteger;
        requireProof(Object.entries(w.initialInputs).every(([k,v])=>safe(v) &&
          m.values.some(x=>x.storage==='input' && x.type==='int' && x.name===k)));
        for (const s of w.steps) {
          const e=m.events.find(e=>e.name===s.name);
          requireProof(e && Object.keys(s.input).length===e.parameters.length &&
            e.parameters.every(p=>Object.hasOwn(s.input,p.name) &&
              (p.type==='bool'?typeof s.input[p.name]==='boolean':p.type==='int' && safe(s.input[p.name]))));
        }
      }
      const actual=replay(factory,w.steps,deadline,w.steps.length,false,w.initialInputs);
      return !!actual && JSON.stringify(actual)===JSON.stringify(w);
    }
    if (w.steps!==undefined && w.prefix>0) {
      requireProof(w.kind==='INDUCTIVE_PATH' && supported(m) && Array.isArray(w.steps) &&
        Number.isInteger(w.prefix) && w.prefix<=15 && w.period===1 && w.steps.length===w.prefix+1 &&
        w.steps.every(s=>m.events.some(e=>e.name===s.name && !e.parameters.length) &&
          !Object.keys(s.input).length));
      return JSON.stringify(check(m,factory,prefixLabel(w.steps),w.prefix,1,deadline,false,w.steps))===JSON.stringify(w);
    }
    if (w.steps!==undefined) {
      requireProof(validSteps(m,w.steps) && w.event===label(w.steps));
      if (w.kind==='REPLAYED_PATH') {
        const x=replay(factory,w.steps,deadline,Number(w.firstUnsafeDispatch));
        return !!x && JSON.stringify(x)===JSON.stringify(w);
      }
      requireProof(w.kind==='INDUCTIVE_PATH' && supported(m) &&
        w.prefix===0 && w.period===w.steps.length &&
        w.steps.every(s=>s.name && Object.values(s.input).every(Number.isSafeInteger)));
      return JSON.stringify(check(m,factory,w.event,0,w.period,deadline,false,w.steps))===JSON.stringify(w);
    }
    requireProof(supported(m) && m.events.some(e=>e.name===w.event && !e.parameters.length));
    if (w.kind==='REPLAYED_PATH') {
      const count=Number(w.firstUnsafeDispatch);
      requireProof(Number.isInteger(count) && count>=1 && count<=64 && w.replayedDispatches===count);
      const replay=factory.createSession();
      requireProof(replay.start({}).ok);
      for (let j=1;j<count;j++) {
        requireProof(Date.now()<deadline);
        const step=replay.dispatch(w.event,{});
        requireProof(step.ok && !step.rejected);
      }
      return replay.dispatch(w.event,{}).code==='EVAL_OVERFLOW';
    }
    requireProof(w.kind==='INDUCTIVE_PATH' && Number.isInteger(w.prefix) &&
      w.prefix>=0 && w.prefix<=8 && Number.isInteger(w.period) && w.period>=1 && w.period<=6);
    return JSON.stringify(check(m,factory,w.event,w.prefix,w.period,deadline))===JSON.stringify(w);
  } catch { return false; }
}

function discover(m,factory,deadline) {
  if (!supported(m)) return null;
  for (const {name,parameters} of m.events.slice(0,8)) {
    if (parameters.length || Date.now()>=deadline) continue;
    try {
      const s=factory.createSession({fast:true});
      if (!s.start({}).ok) continue;
      const ids=[];
      for (let i=1;i<=64 && Date.now()<deadline;i++) {
        const r=s.dispatch(name,{});
        if (!r.ok || r.rejected || r.fired.length!==1) {
          if (r.code==='EVAL_OVERFLOW') {
            const replay=factory.createSession();
            requireProof(replay.start({}).ok);
            for (let j=1;j<i;j++) {
              const step=replay.dispatch(name,{});
              requireProof(step.ok && !step.rejected);
            }
            if (replay.dispatch(name,{}).code==='EVAL_OVERFLOW')
              return {kind:'REPLAYED_PATH',event:name,firstUnsafeDispatch:String(i),replayedDispatches:i};
          }
          break;
        }
        ids.push(r.fired[0]);
      }
      for (let prefix=0;prefix<=8;prefix++) for (let period=1;period<=6;period++) {
        if (Date.now()>=deadline) return null;
        if (prefix+3*period>ids.length || !ids.slice(prefix).every((id,i)=>id===ids[prefix+i%period])) continue;
        try { return check(m,factory,name,prefix,period,deadline,true); } catch { break; }
      }
    } catch { /* An unavailable replay supplies no evidence. */ }
  }
  return null;
}
// Only the supplied engine selects transitions, resolves ancestors, runs
// automatic actions and advances timers. Search nodes hold its snapshots.
function label(steps) {
  return steps.map(s=>s.name ? s.name+(Object.keys(s.input).length?JSON.stringify(s.input):'') :
    'advance('+s.duration+')').join(' → ');
}
function samples(m) {
  const out=[];
  for (const e of m.events.slice(0,8)) {
    if (e.parameters.length>3) continue;
    let rows=[{}];
    for (const p of e.parameters) {
      const values=p.type==='int'?[1,0,10,-1]:p.type==='bool'?[false,true]:[];
      rows=rows.flatMap(r=>values.map(v=>({...r,[p.name]:v}))).slice(0,16);
    }
    for (const input of rows) out.push({name:e.name,input});
  }
  return out;
}
function validSteps(m,steps) {
  if (!Array.isArray(steps) || !steps.length || steps.length>6) return false;
  const allowed=new Set(samples(m).map(s=>JSON.stringify(s)));
  return steps.every(s=>allowed.has(JSON.stringify(s)) ||
    (Number.isSafeInteger(s.duration) && s.duration>0 && Object.keys(s).length===1));
}
function execute(session,step) {
  return step.name ? session.dispatch(step.name,step.input) : session.advance(step.duration);
}
function replay(factory,steps,deadline,limit=2048,fast=false,initialInputs) {
  requireProof(Number.isInteger(limit) && limit>0 && limit<=2048);
  const s=factory.createSession({fast});
  requireProof(s.start(initialInputs??{}).ok);
  for (let i=0;i<limit && Date.now()<deadline;i++) {
    const r=execute(s,steps[i%steps.length]);
    if (r.code==='EVAL_OVERFLOW')
      return {kind:'REPLAYED_PATH',event:label(steps),steps,...(initialInputs?{initialInputs}:{}),
        firstUnsafeDispatch:String(i+1),replayedDispatches:i+1};
    if (!r.ok || r.rejected || !r.fired.length) break;
  }
  return null;
}
function mixed(m,factory,deadline) {
  if (Date.now()>=deadline || m.states.length>64 || m.transitions.length>128) return null;
  const actions=samples(m),flat=supported(m);
  if (flat && actions.length<2 && !m.events.some(e=>e.parameters.length)) return null;
  try {
    const s=factory.createSession({fast:true});
    if (!s.start({}).ok) return null;
    const root=s.snapshot(),queue=[{snap:root,path:[]}],cycles=[];
    for (let i=0;i<queue.length && i<96;i++) {
      const {snap,path}=queue[i];
      const choices=actions.slice();
      for (const t of Object.values(snap.timers||{}))
        if (t.running && t.remaining>0) choices.unshift({duration:t.remaining});
      for (const step of choices) {
        if (Date.now()>=deadline) return null;
        s.restore(snap);
        const r=execute(s,step),steps=[...path,step];
        if (r.code==='EVAL_OVERFLOW') return replay(factory,steps,deadline,steps.length);
        if (!r.ok || r.rejected || !r.fired.length) continue;
        const next=s.snapshot();
        if (next.leafState===root.leafState) {
          if (flat && steps.every(a=>Object.values(a.input).every(Number.isSafeInteger))) {
            try { return check(m,factory,label(steps),0,steps.length,deadline,true,steps); }
            catch { /* No inductive trajectory for this sequence. */ }
          }
          // A repeated copy of a shorter cycle has the same infinite input stream.
          if (cycles.length<16 && !cycles.some(c=>steps.length%c.length===0 &&
              steps.every((a,j)=>JSON.stringify(a)===JSON.stringify(c[j%c.length]))))
            cycles.push(steps);
        }
        if (steps.length<6 && queue.length<96) queue.push({snap:next,path:steps});
      }
    }
    // Give every candidate a short replay before sharing one extended
    // replay budget across automatic chains. Exhaustion proves nothing.
    for (const steps of cycles) {
      if (Date.now()>=deadline) return null;
      const w=replay(factory,steps,deadline,64,true);
      if (w) return w;
    }
    if (cycles.length && m.transitions.some(t=>t.triggerKind==='auto')) {
      const limit=Math.floor(2048/cycles.length);
      for (const steps of cycles) {
        if (Date.now()>=deadline) break;
        const w=replay(factory,steps,deadline,limit,true);
        if (w) return w;
      }
    }
  } catch { /* Unsupported inputs or snapshots supply no evidence. */ }
  return null;
}

// Sample one integer input at a time. A miss never proves safety.
function initialSamples(m) {
  return m.values.filter(v=>v.storage==='input' && v.type==='int').slice(0,3)
    .flatMap(v=>[10,1,0,-1,Number.MAX_SAFE_INTEGER,Number.MIN_SAFE_INTEGER]
      .filter(n=>n!==v.initial.value).map(n=>({[v.name]:n})));
}
function initialWitness(m,factory,deadline) {
  let remaining=144;
  const inputs=initialSamples(m);
  if (!inputs.length || Date.now()>=deadline) return null;
  const events=samples(m).slice(0,6);
  const end=Math.min(deadline,Date.now()+30);
  for (const input of inputs) {
    try {
      const s=factory.createSession({fast:true});
      if (!s.start(input).ok) continue;
      const root=s.snapshot();
      for (const a of events) {
        if (--remaining<0 || Date.now()>=end) return null;
        s.restore(root);
        const first=execute(s,a);
        if (first.code==='EVAL_OVERFLOW') return replay(factory,[a],deadline,1,false,input);
        if (!first.ok || first.rejected) continue;
        const after=s.snapshot();
        for (const b of events) {
          if (--remaining<0 || Date.now()>=end) return null;
          s.restore(after);
          if (execute(s,b).code==='EVAL_OVERFLOW')
            return replay(factory,[a,b],deadline,2,false,input);
        }
      }
    } catch { /* The supplied engine must accept this input and replay. */ }
  }
  return null;
}
function boundaryWitness(m,factory,deadline) {
  if (Date.now()>=deadline) return null;
  let remaining=96;
  const end=Math.min(deadline,Date.now()+50);
  const {boundarySamples}=require('./integer-inputs.cjs');
  const rows=boundarySamples(m,end);
  if (!rows.length) return null;
  const other=samples(m).slice(0,6);
  function attempt(path,inputs) {
    remaining-=path.length;
    if (remaining<0) return null;
    try {
      const w=replay(factory,path,end,path.length,true,inputs);
      if (w && w.replayedDispatches===path.length) return w;
    } catch { /* Only a fresh replay can establish a witness. */ }
    return null;
  }
  // Budget each reachable first step together with its continuations.
  // Otherwise a large argument product can starve the second dispatch.
  const follow=samples(m).filter(s=>!Object.keys(s.input).length).slice(0,3);
  for (const {step,inputs} of rows) {
    if (remaining<=32 || Date.now()>=end) break;
    try {
      const s=factory.createSession({fast:true});
      if (!s.start(inputs).ok) continue;
      remaining--;
      const first=execute(s,step);
      if (first.code==='EVAL_OVERFLOW') return attempt([step],inputs);
      if (!first.ok || first.rejected || !first.fired.length) continue;
      const snap=s.snapshot();
      for (const b of follow) {
        if (remaining<=32 || Date.now()>=end) break;
        s.restore(snap);
        remaining--;
        if (execute(s,b).code==='EVAL_OVERFLOW') return attempt([step,b],inputs);
      }
    } catch { /* Rejected start or unsupported snapshot. */ }
  }
  for (const a of other) {
    if (remaining<=0 || Date.now()>=end) return null;
    try {
      const s=factory.createSession({fast:true});
      if (!s.start({}).ok) continue;
      remaining--;
      const r=execute(s,a);
      if (!r.ok || r.rejected) continue;
      for (const {step,inputs} of boundarySamples(m,end,s.snapshot().variables)) {
        if (remaining<=0 || Date.now()>=end) return null;
        const w=attempt([a,step],inputs);
        if (w) return w;
      }
    } catch { /* No prefix available. */ }
  }
  for (const {step,inputs} of rows) for (const b of other) {
    if (remaining<=0 || Date.now()>=end) return null;
    const w=attempt([step,b],inputs);
    if (w) return w;
  }
  return null;
}
function prefixLabel(steps) {
  return label(steps.slice(0,-1))+' → ('+label(steps.slice(-1))+')*';
}
function pathWitness(m,factory,deadline) {
  if (Date.now()>=deadline || !supported(m)) return null;
  const result=require('./integer-paths.cjs').guided(m,factory,deadline,steps=>{
    try { return check(m,factory,prefixLabel(steps),steps.length-1,1,deadline,true,steps); }
    catch { return null; }
  });
  if (!result || result.kind==='INDUCTIVE_PATH') return result;
  return replay(factory,result.steps,deadline,result.steps.length,false,result.inputs);
}
function integerWitness(m,factory,deadline) {
  const oldEnd=Math.min(deadline,Date.now()+150);
  const end=m.transitions.some(t=>t.triggerKind==='auto')?deadline:oldEnd;
  const w=discover(m,factory,end) || initialWitness(m,factory,end) ||
    boundaryWitness(m,factory,end) || mixed(m,factory,end) || pathWitness(m,factory,deadline);
  return w && verifyWitness(m,factory,w,deadline) ? w : null;
}
module.exports={integerWitness,verifyWitness};

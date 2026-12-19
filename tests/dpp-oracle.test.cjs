'use strict';
// What a verdict promises (docs/dpp-language.en.md 7, README): PROVED means no
// reachable failure on the V53 engine; FAILS comes with a replay that fails the
// same way on a fresh engine. Random small models (hierarchy, wildcards,
// priorities, entry/exit, timers, automatic steps, %, abs/min/max, event
// arguments) are checked against an explicit search on the engine itself.
const test=require('node:test');
const assert=require('node:assert/strict');
const dpp=require('@stateprove/dpp');
function rng(seed){let s=seed>>>0||1;return()=>{s^=s<<13;s>>>=0;s^=s>>>17;s^=s<<5;s>>>=0;return s/4294967296;};}
function model(seed){
  const r=rng(seed),pick=a=>a[Math.floor(r()*a.length)],int=(lo,hi)=>lo+Math.floor(r()*(hi-lo+1));
  const leaves=['A','B','P.P1','P.P2'],sources=['A','B','P','P.*','P.P1','P.P2','*'],targets=['A','B','P','P.P1','P.P2'];
  const ev=['E0','E1','E2'],withArg=r()<0.4;
  const atom=(arg)=>{const v=pick(['x','y','x + y','x - y'].concat(arg?['n','x + n']:[]));return v+' '+pick(['<','<=','>','>=','==','!='])+' '+int(-3,3);};
  const cond=(arg)=>{const k=int(1,2);const a=[];for(let i=0;i<k;i++)a.push(r()<0.2?(r()<0.5?'b':'NOT b'):atom(arg));return a.join(pick([' AND ',' OR ']));};
  const upd=(arg)=>pick(['x = x + '+int(1,2),'x = x - 1','y = y + x','y = '+int(-2,2),'x = y','b = NOT b','y = y - '+int(1,2),'x = 2 * y','x = x % '+pick([2,3,-3]),'y = (x - 4) % 3','y = x % y','x = abs(y) - 1','x = min(x, y) + 1','y = max(x, 0) - 2'].concat(arg?['x = x + n','y = n','x = n % 2']:[]));
  const blk=()=>{const k=int(0,2);return Array.from({length:k},()=>upd(false)+';').join(' ');};
  const timers=r()<0.5;
  const trans=[];const n=int(3,6);
  for(let i=0;i<n;i++){
    const e=pick(ev),external=r()<0.6;
    const trig=timers&&r()<0.2?'timeout(P.t)':r()<0.1?'auto':e,arg=withArg&&trig==='E0';
    const body=(r()<0.8?'guard '+cond(arg)+'; ':'')+'action { '+Array.from({length:int(0,2)},()=>upd(arg)+';').join(' ')+' }';
    const src=trig==='timeout(P.t)'?pick(['P','P.*','P.P1','P.P2']):pick(sources);
    const autoGuard=trig==='auto'?'guard '+cond(false)+' AND x < 3; ':'';
    trans.push('  transition T'+i+' from '+src+' on '+trig+(external?' external to '+pick(targets):' internal')+' priority '+pick(['high','normal','normal','low'])+' { '+(trig==='auto'?autoGuard+'action { x = x + 1; } }':body+' }'));
  }
  if(timers)trans.push('  transition TT from P on timeout(P.t) external to '+pick(targets)+' priority low { action { '+blk()+' } }');
  const inv=s=>r()<0.35?'invariant '+(r()<0.5?cond(false):pick(['x','y','x + y'])+' '+pick(['<=','>='])+' '+pick(['','-'])+int(3,8))+';':'';
  const src=['language dpp 1.0;','model R {','  var x: int = '+int(-1,1)+';','  var y: int = '+int(-1,1)+';','  var b: bool = false;',
    ...ev.map(e=>withArg&&e==='E0'?'  event E0(n: int);':'  event '+e+';'),
    '  initial A;','  state A { '+inv()+' }','  state B { '+inv()+' }','  state P { initial P1; '+(timers?'timer t; entry { start P.t for '+pick([5,10])+'ms; '+blk()+' } ':'entry { '+blk()+' } ')+'exit { '+blk()+' } '+inv()+' state P1 { entry { '+blk()+' } '+inv()+' } state P2 { exit { '+blk()+' } '+inv()+' } }',
    ...trans,'}',''].join('\n');
  return {src,events:ev.map(e=>({event:e,args:withArg&&e==='E0'?[-2,-1,0,1,2].map(n=>({n})):[{}]}))};
}
// BFS over V53 committed states up to depth; returns the first error trace.
function explore(m,{depth=7,limit=20000}={}){
  const f=dpp.createV53StepEngineFactory(m.src),s=f.createSession();
  const r0=s.start({});
  if(!r0.ok)return {error:r0.code,trace:[{op:'start'}],states:1};
  const key=x=>x.leafState+'|'+JSON.stringify(x.variables)+'|'+JSON.stringify(Object.entries(x.timers).map(([k,t])=>[k,t.running,t.remaining]));
  let frontier=[{snap:s.snapshot(),trace:[]}];const seen=new Set([key(frontier[0].snap)]);
  for(let d=0;d<depth&&frontier.length;d++){
    const next=[];
    for(const {snap,trace} of frontier)for(const op of [...m.events.flatMap(({event,args})=>args.map(a=>({event,args:a}))),...[...new Set(Object.values(snap.timers).filter(t=>t.running).map(t=>t.remaining))].map(d=>({advance:d}))]){
      s.restore(snap);const r=op.advance!==undefined?s.advance(op.advance):s.dispatch(op.event,op.args);const t=[...trace,op];
      if(!r.ok&&!r.rejected)return {error:r.code,trace:t,states:seen.size};
      if(!r.ok)continue;const sn=s.snapshot(),k=key(sn);
      if(!seen.has(k)){seen.add(k);if(seen.size>limit)return {error:null,truncated:true,states:seen.size};next.push({snap:sn,trace:t});}
    }
    frontier=next;
  }
  return {error:null,states:seen.size,exhausted:frontier.length===0};
}
// Replays a FAILS trace from prove on a fresh engine.
function replay(m,steps){
  const f=dpp.createV53StepEngineFactory(m.src),s=f.createSession();let last;
  for(const st of steps){
    if(st.op==='start')last=s.start(st.inputs||{});
    else if(st.op==='dispatch')last=s.dispatch(st.event,st.args||{});
    else if(st.op==='advance')last=s.advance(st.duration??st.by??st.d);
    else if(st.op==='setInputs')last=s.setInputs(st.inputs||{});
    else throw Error('unknown op '+JSON.stringify(st));
    if(!last.ok&&!last.rejected)return last.code;
  }
  return null;
}

function check(seed,opts) {
  const m=model(seed);
  const p=dpp.proveDpp(m.src,opts);
  const o=explore(m);
  const where='seed '+seed+'\n'+m.src;
  if (/^PROVED/.test(p.result)) assert.equal(o.error,null,'PROVED, but the engine fails after '+JSON.stringify(o.trace)+'\n'+where);
  if (p.result==='FAILS') {
    assert.ok(Array.isArray(p.replay)&&p.replay.length,where);
    assert.equal(replay(m,p.replay),p.code,'the replay does not fail as reported\n'+where);
  }
  return {result:p.result,engine:o.error?'fails':'safe'};
}
test('verdicts agree with an explicit search on the engine across random models',()=>{
  const tally={};
  for (let seed=1;seed<=120;seed++) {
    const r=check(seed,{skipOverflow:true,timeoutMs:2000});
    tally[r.result+'/'+r.engine]=(tally[r.result+'/'+r.engine]||0)+1;
  }
  // Not vacuous: both verdicts occur, and failures found by search are not missed as PROVED.
  assert.ok((tally['PROVED/safe']||0)>=30,JSON.stringify(tally));
  assert.ok((tally['FAILS/fails']||0)>=20,JSON.stringify(tally));
  assert.equal(tally['PROVED/fails']||0,0);
});
test('the full proof with the overflow check keeps the same verdicts',()=>{
  for (const seed of [3,7,12]) {
    const quick=check(seed,{skipOverflow:true,timeoutMs:2000}),full=check(seed,{timeoutMs:6000});
    if (full.result!=='UNKNOWN') assert.equal(full.result.replace(/_.*/,''),quick.result.replace(/_.*/,''),'seed '+seed);
  }
});
// The generic IR step engine (core ir-stepper, the runtime of XState and TypeScript models and of their replays) promises the
// semantics of the IR: on DPP IR it must run every operation as V53 does. Only the names of the failure codes differ, and an
// automatic loop is a microstep limit there where V53 names the repeated configuration (NON_PROGRESS_LOOP), and an integer
// remainder keeps the -0 of JavaScript (-2 % 2), which no comparison of the IR tells from 0.
test('the generic IR step engine runs random DPP models as V53 does',()=>{
  const core=require('@stateprove/core');
  const same={INVARIANT_VIOLATION:'INVARIANT_FALSE',NONDETERMINISTIC_TRANSITION:'TRANSITION_AMBIGUOUS',DIV_BY_ZERO:'EVAL_DIV_ZERO',
    INTEGER_OVERFLOW:'EVAL_OVERFLOW',MICROSTEP_LIMIT:'RESOURCE_MICROSTEPS',TIMEOUT_UNHANDLED:'EVENT_UNHANDLED',
    NEGATIVE_DURATION:'EVAL_NEGATIVE_DURATION',NON_PROGRESS_LOOP:'RESOURCE_MICROSTEPS'};
  const view=r=>({ok:r.ok,rejected:!!r.rejected,code:same[r.code]||r.code});
  const state=s=>{const x=s.snapshot();return {leaf:x.leafState,variables:Object.fromEntries(Object.entries(x.variables).map(([k,v])=>[k,Object.is(v,-0)?0:v])),time:x.logicalTime,
    timers:Object.fromEntries(Object.entries(x.timers).map(([k,t])=>[k,t.running?t.remaining:null]))};};
  let operations=0,failures=0;
  for (let seed=1;seed<=200;seed++) {
    const m=model(seed),M=dpp.modelOf(m.src);
    for (let run=0;run<4;run++) {
      const r=rng(seed*31+run+1),kept=[];
      let ir,v53;
      // V53 locks a session after a failure (ENGINE_ERROR_LOCK); both runs restart from the operations that succeeded
      const fresh=()=>{
        ir=core.createIRStepEngineFactory(M).createSession(); v53=dpp.createV53StepEngineFactory(m.src).createSession();
        const a=view(ir.start({})),b=view(v53.start({}));
        for (const op of kept) { op(ir); op(v53); }
        return [a,b];
      };
      let [a,b]=fresh();
      assert.deepEqual(a,b,'seed '+seed+' start\n'+m.src);
      if (!a.ok) { failures++; continue; }
      const names=[];
      for (let i=0;i<12;i++) {
        operations++;
        let op,label;
        if (r()<0.75) {
          const e=m.events[Math.floor(r()*m.events.length)],arg=e.args[Math.floor(r()*e.args.length)];
          op=s=>s.dispatch(e.event,arg); label=e.event+JSON.stringify(arg);
        } else {
          const d=[1,3,5,10,20][Math.floor(r()*5)];
          op=s=>s.advance(d); label='+'+d+'ms';
        }
        a=view(op(ir)); b=view(op(v53));
        const where='seed '+seed+' after '+[...names,label].join(' ')+'\n'+m.src;
        assert.deepEqual(a,b,where);
        if (a.ok || a.rejected) { kept.push(op); names.push(label); assert.deepEqual(state(ir),state(v53),where); }
        else { failures++; fresh(); assert.deepEqual(state(ir),state(v53),where); }
      }
    }
  }
  // Not vacuous: long runs and every kind of ending occur.
  assert.ok(operations>=5000 && failures>=200,operations+' operations, '+failures+' failures');
});

// AT-LEAN-05 (lean-gen.cjs): the Lean model a certificate is about takes every step V53 takes, to the same state and values. A proof in
// Lean is about that model, so a step that differs would make a PROVED of Lean say nothing about the engine. Random models, every
// sequence of up to 3 operations of their events (and of advance for a model with timers), Lean's #eval against V53.
const leanBin=process.env.STATEPROVE_LEAN||process.env.SML_LEAN||'lean';
const hasLean=require('node:child_process').spawnSync(leanBin,['--version']).status===0;
test('the generated Lean step agrees with V53 on random models (AT-LEAN-05)',{skip:!hasLean&&'Lean is not installed'},()=>{
  const LG=require('../packages/dpp/src/lean/lean-gen.cjs');
  let sequences=0;
  for(const seed of [3,17,40,58]){
    const m=model(seed);
    const events=m.events.map((e)=>{const args={};for(const a of e.args)for(const [k,v] of Object.entries(a))if(!(args[k]||(args[k]=[])).includes(v))args[k].push(v);return {event:e.event,arguments:args};});
    if(/\btimer /.test(m.src))events.push({advance:[3,10]});
    const r=LG.crossCheck(m.src,{name:'M',events,depth:3,max:120,lean:leanBin});
    assert.equal(r.ok,true,'seed '+seed+' '+JSON.stringify(r)+'\n'+m.src);
    sequences+=r.sequences;
  }
  assert.ok(sequences>=300,String(sequences));
});

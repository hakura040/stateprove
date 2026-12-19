'use strict';
const core=require('@stateprove/core');

// Only expand paths we can replay, never send a compressed loop to an actor.
function concreteSteps(model,w,end) {
  const n=Number(w.firstUnsafeDispatch);
  if (!Number.isSafeInteger(n) || n<1 || n>=10000) return null;
  const session=core.createIRStepEngineFactory(model).createSession();
  const start=session.start({});
  if (!start.ok) return null;
  const steps=[{op:'start',inputs:{},code:start.code}];
  const cycle=w.steps??[{name:w.event,input:{}}],prefix=w.steps?(w.prefix??0):0;
  for (let i=0;i<n;i++) {
    if (Date.now()>=end) return null;
    const a=cycle[i<prefix?i:prefix+(i-prefix)%(cycle.length-prefix)];
    const r=session.dispatch(a.name,a.input);
    if (i===n-1?r.code!=='EVAL_OVERFLOW':!r.ok || r.rejected) return null;
    steps.push({op:'dispatch',event:a.name,args:a.input,code:r.code});
  }
  return steps;
}
function integerReport(model,report,opts,end) {
  if (report.result!=='PROVED' || !['NONE','NOT_EXCLUDED'].includes(report.overflow?.result) ||
      opts.proofEngine || opts.abstractEffects || opts.skipOverflow || opts.useRealActor ||
      report.reals || Date.now()>=end) return report;
  const search=report.overflow.result==='NOT_EXCLUDED' && opts.integerWitness!==false;
  const evidence=core.integerEvidenceIR(model,{deadline:Math.min(end,Date.now()+250),search});
  if (!evidence) return report;
  if (evidence.result==='NONE') return {...report,overflow:evidence};
  const replay=concreteSteps(model,evidence.witness,end);
  if (!replay && Number(evidence.witness.firstUnsafeDispatch)<10000) return report;
  return {...report,overflow:evidence,mathematicalResult:'PROVED',result:'FAILS',code:'EVAL_OVERFLOW',
    ...(replay?{replay}:{replay:undefined,confirmation:{confirmed:false,mode:'MODEL',reason:'REPLAY_LIMIT'}})};
}
module.exports={integerReport};

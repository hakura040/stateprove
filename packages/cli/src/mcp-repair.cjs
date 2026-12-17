'use strict';
const {isDeepStrictEqual}=require('node:util');
const core=require('@stateprove/core');
const v5=require('@stateprove/xstate');

const eventParameters={type:'object',additionalProperties:{type:'array',items:{type:'string'},uniqueItems:true,minItems:1,maxItems:16},
  description:'Required safe integer fields per event'};
const model={oneOf:[{type:'string'},{type:'object'}]};
const tool={name:'review_xstate_repair',
  description:'Compare a proposed fix with a failing v5 JSON config or v6 TypeScript source. Replay the original trace on the candidate IR and recheck its invariant. No code execution or edits.',
  inputSchema:{type:'object',additionalProperties:false,required:['original','candidate'],properties:{
    original:{...model,description:'Original v5 config or v6 source'},
    candidate:{...model,description:'Proposed replacement of the same kind'},
    eventParameters,timeoutMs:{type:'integer',minimum:1,maximum:30000,description:'Budget per proof in ms'}
  }}};

function scope(m) {
  return {name:m.name,initial:m.initial,values:m.values,events:m.events,timers:m.timers,
    states:m.states.map(({name,parent,initialChild,invariant})=>({name,parent,initialChild,invariant})),
    edges:m.transitions.map(t=>[t.source,t.triggerKind,t.trigger,t.target])};
}
function review(args) {
  const {original,candidate,eventParameters,timeoutMs=5000}=args;
  const ts=typeof original==='string';
  if(Object.keys(args).some(k=>!Object.hasOwn(tool.inputSchema.properties,k)) ||
    !Number.isSafeInteger(timeoutMs)||timeoutMs<1||timeoutMs>30000 ||
    ![original,candidate].every(m=>ts?typeof m==='string' && m.trim():
      m && typeof m==='object' && !Array.isArray(m) && !m.config))
    throw Error('Expected two static models of the same kind and timeoutMs in 1..30000');
  const api=ts?require('@stateprove/xstate/typescript.cjs'):v5;
  const compile=ts?api.compile:api.xstateToIR;
  const prove=ts?api.prove:api.proveXState;
  const opts={eventParameters,timeoutMs};
  const a=compile(original,opts),b=compile(candidate,opts);
  if(!isDeepStrictEqual(scope(a),scope(b))) return {result:'UNKNOWN',code:'SCOPE_CHANGED',next:'REVIEW_ASSUMPTIONS'};
  const prior=prove(original,opts);
  if(prior.result!=='FAILS'||prior.code!=='INVARIANT_VIOLATION'||!prior.replay?.length)
    return {result:'UNKNOWN',code:'NO_INVARIANT_WITNESS',original:prior.result,next:'INVESTIGATE'};
  const steps=prior.replay;
  const evidence={original:prior.result,replay:steps,analysis:'static-ir'};
  const session=core.createIRStepEngineFactory(b).createSession();
  let outcome='ACCEPTED';
  for(const [index,step] of steps.entries()) {
    const r=index===0 && step.op==='start'?session.start(step.inputs||{}):
      step.op==='dispatch'?session.dispatch(step.event,step.args||{}):
      step.op==='advance'?session.advance(step.d):null;
    if(!r || r.rejected && index!==steps.length-1)
      return {...evidence,result:'UNKNOWN',code:'PREFIX_CHANGED',index,next:'REVIEW_TRACE'};
    if(!r.ok) {
      outcome=r.rejected && step.op==='dispatch'?'FINAL_REJECTED':'STILL_FAILS';
      break;
    }
  }
  const proof=prove(candidate,opts);
  const verified=outcome!=='STILL_FAILS' && proof.result==='PROVED' && proof.overflow?.result==='NONE';
  return {...evidence,traceOutcome:outcome,candidate:proof.result,
    result:verified?'VERIFIED':proof.result==='FAILS'?'FAILS':'UNKNOWN',
    ...(proof.replay?{candidateReplay:proof.replay}:{}),
    next:verified?'REVIEW_ASSUMPTIONS':proof.result==='FAILS'?'REVIEW_TRACE':'INVESTIGATE'};
}
module.exports={review,tool,eventParameters};

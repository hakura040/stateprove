'use strict';
const {xstateToIR} = require('./xstate-adapter.cjs');

function invariants(model) {
  return model.states.filter(s=>s.invariant).map(s=>[s.name,s.invariant]);
}

function validate(model,steps) {
  if (!Array.isArray(steps) || !steps.length || steps.length>10000) throw Error('INVALID_TRACE');
  for (const [i,s] of steps.entries()) {
    if (!s || (s.times??1)!==1 || Object.keys(s.inputs??{}).length) throw Error('INVALID_TRACE');
    if (!i && s.op==='start') continue;
    if (i && s.op==='advance' && Number.isSafeInteger(s.d) && s.d>=0) continue;
    if (i && s.op==='dispatch') {
      const event=model.events.find(e=>e.name===s.event);
      if (!event) throw Error('UNKNOWN_EVENT');
      require('./event-parameters.cjs').checkedArgs(s.args??{},new Set(event.parameters.map(p=>p.name)));
      continue;
    }
    throw Error('INVALID_TRACE');
  }
}

// Replay the original IR as well as the actor. A safe final context can
// conceal an unsafe intermediate expression such as (n + 1) - 1.
function checkArithmetic(model,steps,original) {
  const session=require('@stateprove/core').createIRStepEngineFactory(model).createSession();
  for (const [i,step] of steps.entries()) {
    if (step.op==='advance') throw Error('UNSUPPORTED_TIMER_TRACE');
    const r=i ? session.dispatch(step.event,step.args??{}) : session.start({});
    if (i===steps.length-1) {
      if (original && r.code==='EVAL_OVERFLOW') return;
      if (!original && i && r.rejected && ['EVENT_UNHANDLED','EVENT_GUARD_REJECTED'].includes(r.code)) return;
    }
    if (!r.ok || r.rejected) throw Error(r.code+' at step '+i);
  }
  if (original) throw Error('OVERFLOW_NOT_REPRODUCED');
}

// This runs trusted application code. Only a final guard rejection is an
// acceptable repair; losing a prefix would silently disable the regression.
function runActorRegression(machine,fixture) {
  const {eventParameters,steps,expected}=fixture;
  const model=xstateToIR(machine,{eventParameters});
  validate(model,steps);
  const current=invariants(model);
  if (!current.length || (expected && JSON.stringify(current)!==JSON.stringify(expected)))
    throw Error('INVARIANT_CHANGED');
  if (fixture.checkArithmetic) checkArithmetic(model,steps,false);
  const result=require('./index.cjs').replayOnXStateActor(machine,steps,undefined,{eventParameters});
  if (result.failed) throw Error(result.code+' at step '+(result.trace.length-1));
  if (result.trace.length!==steps.length) throw Error('INCOMPLETE_TRACE');
  for (const [i,t] of result.trace.entries()) {
    if (!t.result.ok && !(i===steps.length-1 && t.step.op==='dispatch' &&
        t.result.rejected && t.result.code==='EVENT_UNHANDLED')) throw Error('REJECTED_STEP '+i);
  }
}

// Generation is data-only. The test loads the subject only at test time.
function generateActorRegression(model,report,{runner='node'}={}) {
  const overflow=report.code==='EVAL_OVERFLOW';
  if (!['node','vitest'].includes(runner) || report.result!=='FAILS' ||
      (!overflow && report.code!=='INVARIANT_VIOLATION') || report.model!==model.name) throw Error('INVARIANT_COUNTEREXAMPLE_REQUIRED');
  if (overflow && report.confirmation?.reason==='REPLAY_LIMIT') throw Error('REPLAY_LIMIT');
  validate(model,report.replay);
  if (overflow) checkArithmetic(model,report.replay,true);
  const expected=invariants(model);
  if (!expected.length) throw Error('INVARIANT_REQUIRED');
  const eventParameters=Object.fromEntries(model.events.filter(e=>e.parameters.length)
    .map(e=>[e.name,e.parameters.map(p=>p.name)]));
  const fixture=JSON.stringify({expected,checkArithmetic:overflow,steps:report.replay,eventParameters});
  const imports=runner==='node'
    ? "const {test} = require('node:test');"
    : "import {test} from 'vitest';\nimport {createRequire} from 'node:module';\nconst require = createRequire(import.meta.url);";
  return imports+`
const {runActorRegression} = require('@stateprove/xstate');
const subject = require(process.env.STATEPROVE_MACHINE || './machine.cjs');
const machine = subject.machine ?? subject.default ?? subject;
const fixture = JSON.parse(${JSON.stringify(fixture)});
test('Stateprove actor preserves its invariants', () => runActorRegression(machine,fixture));
`;
}
module.exports={generateActorRegression,runActorRegression};

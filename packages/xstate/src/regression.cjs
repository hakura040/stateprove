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

// This runs trusted application code. Only a final guard rejection is an
// acceptable repair; losing a prefix would silently disable the regression.
function runActorRegression(machine,fixture) {
  const {eventParameters,steps,expected}=fixture;
  const model=xstateToIR(machine,{eventParameters});
  validate(model,steps);
  const current=invariants(model);
  if (!current.length || (expected && JSON.stringify(current)!==JSON.stringify(expected)))
    throw Error('INVARIANT_CHANGED');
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
  if (!['node','vitest'].includes(runner) || report.result!=='FAILS' ||
      report.code!=='INVARIANT_VIOLATION' || report.model!==model.name) throw Error('INVARIANT_COUNTEREXAMPLE_REQUIRED');
  validate(model,report.replay);
  const expected=invariants(model);
  if (!expected.length) throw Error('INVARIANT_REQUIRED');
  const eventParameters=Object.fromEntries(model.events.filter(e=>e.parameters.length)
    .map(e=>[e.name,e.parameters.map(p=>p.name)]));
  const fixture=JSON.stringify({expected,steps:report.replay,eventParameters});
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

'use strict';

// No model source or user paths interpolated into JavaScript. Replay data
// stays JSON, including keys such as __proto__.
function nodeRegression(result) {
  const replay = result.replay;
  if (result.result !== 'FAILS' || !Array.isArray(replay) || replay[0]?.op !== 'start' ||
      replay.some(s => !['start','dispatch','setInputs','advance'].includes(s.op))) return null;
  return `'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const {createV53StepEngineFactory} = require('@stateprove/dpp');
const steps = JSON.parse(${JSON.stringify(JSON.stringify(replay))});
test('Stateprove DPP counterexample no longer violates the model', () => {
  const source = fs.readFileSync(process.env.STATEPROVE_MODEL || 'model.dpp','utf8');
  const session = createV53StepEngineFactory(source).createSession();
  function check(r, index) {
    assert.ok(r.ok && !r.rejected, 'Step ' + index + ': ' + r.code);
  }
  for (const [index,s] of steps.entries()) {
    if (s.op === 'start') check(session.start(s.inputs || {}), index);
    if (s.op === 'dispatch') {
      if (s.inputs) check(session.setInputs(s.inputs),index);
      for (let i=0; i<(s.times ?? 1); i++) check(session.dispatch(s.event,s.args || {}),index);
    }
    if (s.op === 'setInputs') check(session.setInputs(s.inputs || {}),index);
    if (s.op === 'advance') check(session.advance(s.d),index);
  }
});
`;
}
module.exports = {nodeRegression};

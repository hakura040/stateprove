'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const { createV53StepEngineFactory } = require('@stateprove/dpp');
const { exploreXState } = require('@stateprove/xstate');
const { session } = require('./session.cjs');
const machine = require('./machine.cjs');
const options = require('./machine.json');
const factory = createV53StepEngineFactory(fs.readFileSync(path.join(__dirname, '../payment-checkout.dpp'), 'utf8'));

// Re-run both implementations from the beginning for every input prefix.
// Merge only equal DPP states, including the remaining time on the gateway.
function compare(cardValid) {
  const commands = [...options.events.map(e => e.type), options.timeStepMs];
  const queue = [[]];
  const seen = new Set();
  for (const steps of queue) {
    const v53 = factory.createSession();
    const app = session(cardValid);
    try {
      assert.ok(v53.start({ cardValid }).ok);
      for (const cmd of steps) {
        if (typeof cmd === 'number') v53.advance(cmd * 1000); // V53 counts microseconds.
        else v53.dispatch(cmd, {});
        app.apply(cmd);
      }
      const { state, variables, timers } = v53.snapshot();
      const { value, context } = app.snapshot();
      assert.equal('Checkout.' + value, state, JSON.stringify(steps));
      assert.deepEqual(context, { cardValid, ...variables }, JSON.stringify(steps));
      const key = JSON.stringify([state, variables, Object.values(timers).map(t => t.remaining)]);
      if (seen.has(key)) continue;
      seen.add(key);
      assert.ok(seen.size <= 100, 'Unexpected checkout state growth');
      for (const cmd of commands) queue.push([...steps, cmd]);
    } finally { app.stop(); }
  }
  const r = exploreXState(machine, { ...options, input: { cardValid },
    invariant: ({ context: c, value }) => c.chargeCount <= 1 && c.attempts <= 3 && c.charged === (value === 'Paid'),
  });
  assert.equal(r.result, 'EXHAUSTED', r.message || r.code);
  assert.equal(r.states, seen.size);
  assert.equal(!!r.witness, cardValid);
  if (cardValid) assert.ok(r.replays.witness.matched);
  return { cardValid, states: seen.size, comparedPrefixes: queue.length, verdict: r.code };
}
module.exports = { compare };
if (require.main === module) console.log(JSON.stringify([compare(true), compare(false)], null, 2));

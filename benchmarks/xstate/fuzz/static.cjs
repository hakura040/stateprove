'use strict';
const assert = require('node:assert/strict');
const { createMachine, createActor, assign } = require('xstate');
const { proveXState } = require('@stateprove/xstate');

// Each enabled input goes directly to Done. Disabled inputs are self-loops,
// so one fresh actor per input covers the entire reachable graph.
function checkStatic(count = 100, seed = 12345) {
  if (!Number.isSafeInteger(count) || count < 1 || !Number.isSafeInteger(seed)) throw Error('Expected count and seed');
  let state = seed;
  const next = () => {
    state = (Math.imul(1664525, state) + 1013904223) >>> 0;
    return state % 17 - 8;
  };
  const totals = { PROVED: 0, FAILS: 0 };
  for (let i = 0; i < count; i++) {
    const context = { a: next(), b: next(), limit: next() };
    const machine = createMachine({ id: 'Differential', initial: 'Ready', context, states: {
      Ready: { on: {
        ADD: { target: 'Done', guard: ({context: c}) => c.a >= c.b,
          actions: assign(({context: c}) => ({ ...c, a: c.a + c.b, b: c.a })) },
        SUB: { target: 'Done', actions: assign({
          a({context}) { return context.a < 0 ? -context.a : context.a - context.b; }
        }) }
      } },
      Done: { meta: { invariant: 'a <= limit' } }
    } });
    let expected = 'PROVED';
    for (const type of ['ADD', 'SUB']) {
      const actor = createActor(machine).start();
      actor.send({type});
      const snapshot = actor.getSnapshot();
      actor.stop();
      if (snapshot.matches('Done') && snapshot.context.a > context.limit) expected = 'FAILS';
    }
    const report = proveXState(machine, {replayOnActor: true});
    assert.equal(report.result, expected, JSON.stringify({seed, i, context, expected, actual:report.result, code:report.code}));
    totals[expected]++;
  }
  return totals;
}
if (require.main === module) console.log(checkStatic(...process.argv.slice(2).map(Number)));
module.exports = { checkStatic };

'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { createMachine, assign } = require('xstate');
const { exploreXState, minimizeCounterexample } = require('@stateprove/xstate');

test('bounded graph search finds the shorter cycle and verifies its closure', () => {
  const m = createMachine({ initial: 'a', states: {
    a: { on: { LONG: 'b', SHORT: 'a' } }, b: { on: { LONG: 'c' } }, c: { on: { LONG: 'a' } },
  } });
  const opts = { events: [{ type: 'LONG' }, { type: 'SHORT' }], checkTermination: true };
  const r = exploreXState(m, { ...opts, minimize: true });
  assert.equal(r.code, 'NON_TERMINATING_CYCLE', r.message);
  assert.equal(r.reduction.before, 3);
  assert.equal(r.reduction.after, 1);
  assert.equal(r.analysis.lastTransition.trigger, 'SHORT');
  assert.equal(r.cycleStart, 0);
  assert.ok(r.replays.trace.matched);
});
test('saved trace loses a redundant detour but retains the same nested violation', () => {
  const m = createMachine({ context: { cart: { count: 0 } }, initial: 'a', states: {
    a: { on: { WAIT: 'a', BUY: { actions: assign({ cart: { count: 1 } }) } } },
  } });
  const opts = { events: [{ type: 'WAIT' }, { type: 'BUY' }], invariant: s => !s.context.cart.count };
  const original = exploreXState(m, opts);
  original.trace.splice(1, 0, { ...original.trace[0], event: { type: 'WAIT' } });
  const r = minimizeCounterexample(m, original, opts);
  assert.equal(r.trace.length, 2);
  assert.equal(original.trace.length, 3);
  assert.deepEqual(r.analysis.lastTransition.changes, [{ path: ['cart','count'], before: 0, after: 1 }]);
  assert.throws(() => minimizeCounterexample(m, original, { ...opts, invariant: () => true }));
});

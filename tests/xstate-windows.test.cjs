'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { createMachine, assign } = require('xstate');
const { exploreXState, replayExploration } = require('@stateprove/xstate');
const request = require('../examples/xstate-request.cjs');
const opts = require('../examples/xstate-window.json');

test('response window straddles timeout and includes both endpoints', () => {
  for (const target of ['success', 'failed', 'timeout']) {
    const r = exploreXState(request, { ...opts, target });
    assert.equal(r.code, 'TARGET_REACHED', r.message);
    assert.ok(r.replays.witness.matched);
    assert.deepEqual(r.coverage.invocations[0].delayMs, { min: 180, max: 210 });
  }
  for (const [min, max, target] of [[180, 190, 'timeout'], [200, 210, 'success']]) {
    const r = exploreXState(request, { ...opts, target, invokeDelayMs: { request: { min, max } } });
    assert.equal(r.code, 'TARGET_UNREACHABLE');
  }
});

test('a response can arrive strictly inside the window and at the last tick', () => {
  const model = createMachine({ initial: 'loading', context: { n: 0 }, states: {
    loading: {
      after: { 190: { actions: assign({ n: 1 }) }, 200: { actions: assign({ n: 2 }) } },
      invoke: { id: 'request', src: 'fetch', onError: 'failed', onDone: [
        { guard: ({ context }) => context.n === 1, target: 'middle' },
        { guard: ({ context }) => context.n === 2, target: 'late' },
        { target: 'early' },
      ] },
    },
    early: {}, middle: {}, late: {}, failed: {},
  } });
  for (const [target, ms] of [['early', 180], ['middle', 190], ['late', 200]]) {
    const r = exploreXState(model, { ...opts, target,
      invokeDelayMs: { request: { min: 180, max: 200 } } });
    assert.equal(r.code, 'TARGET_REACHED', r.message);
    assert.equal(r.replays.witness.observed.at(-1).elapsedMs, ms);
    if (target === 'early') for (const advanceMs of [170, 185, 220]) {
      const [initial, tick, done] = r.witness;
      assert.equal(replayExploration(model, [initial, { ...tick, advanceMs }, done], opts).matched, false);
    }
  }
});

test('invalid intervals and interrupted searches are inconclusive', () => {
  for (const delay of [{ min: 210, max: 180 }, { min: 0, max: 10 }, { min: 10 },
    { min: 11, max: 30 }, { min: 10, max: 20, extra: 1 }]) {
    assert.equal(exploreXState(request, { ...opts, invokeDelayMs: { request: delay } }).result, 'UNKNOWN');
  }
  assert.equal(exploreXState(request, { ...opts, maxStates: 2 }).code, 'STATE_LIMIT');
});

test('nested context remains distinct and replays after JSON serialization', () => {
  const model = createMachine({ context: { cart: { items: [], coupon: null } },
    on: { SET: { actions: assign({ cart: ({ event }) => ({
      items: [{ id: event.id }], coupon: null,
    }) }) } },
  });
  const r = exploreXState(model, { events: [1, 2].map(id => ({ type: 'SET', id })),
    invariant: s => s.context.cart.items[0]?.id !== 2, replayOnActor: true });
  assert.equal(r.code, 'INVARIANT_VIOLATION');
  assert.ok(r.replays.trace.matched);
  const copy = JSON.parse(JSON.stringify(r.trace));
  assert.ok(replayExploration(model, copy).matched);
  copy.at(-1).context.cart.items[0].id = 1;
  assert.equal(replayExploration(model, copy).matched, false);
});

test('unsupported context trees cannot yield a safety claim', () => {
  const cycle = {};
  cycle.self = cycle;
  for (const value of [cycle, new Date(), Array(2), { x: undefined }, [NaN], new Map()]) {
    const m = createMachine({ context: { value } });
    assert.equal(exploreXState(m, { events: [{ type: 'GO' }], invariant: () => true }).result, 'UNKNOWN');
  }
});

'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { createMachine, assign } = require('xstate');
const { exploreXState } = require('@stateprove/xstate');
function run(states, liveness, types = ['GO','WAIT'], extra = {}) {
  return exploreXState(createMachine({ initial: 'a', states }), {
    events: types.map(type => ({ type })), replayOnActor: true, liveness, ...extra,
  });
}
const done = { type: 'final' };
test('weak fairness excludes a loop that starves a continuously enabled exit', () => {
  const states = { a: { on: { GO: 'done', WAIT: 'a' } }, done };
  const r = run(states, { to: 'done' });
  assert.equal(r.code, 'RESPONSE_CYCLE');
  assert.ok(r.replays.trace.matched);
  assert.equal(run(states, { to: 'done', weakFairness: ['GO'] }).result, 'EXHAUSTED');
});
test('a fair walk can visit disabling states and take multiple required edges', () => {
  const states = { a: { on: { GO: 'done', WAIT: 'b', X: 'a' } },
    b: { on: { WAIT: 'a', X: 'b' } }, done };
  const r = run(states, { to: 'done', weakFairness: ['GO','WAIT','X'] }, ['GO','WAIT','X']);
  assert.equal(r.code, 'RESPONSE_CYCLE');
  assert.ok(r.replays.trace.matched);
  assert.ok(r.trace.some(s => s.event?.type === 'X'));
  assert.equal(r.trace.at(-1).value, r.trace[r.cycleStart].value);
});
test('recovery is triggered again after reaching the goal', () => {
  const states = { a: { on: { GO: 'error' } }, error: { on: { GO: 'a', WAIT: 'done' } }, done };
  assert.equal(run(states, { to: 'a' }).result, 'EXHAUSTED');
  assert.equal(run(states, { from: 'error', to: 'a' }).code, 'RESPONSE_MISSING');
  assert.equal(run(states, { from: 'error', to: 'a' }, ['GO']).result, 'EXHAUSTED');
});
test('deadline includes the last tick and time fairness prevents starvation', () => {
  const states = { a: { after: { 20: 'done' }, on: { WAIT: { actions: assign({}) } } }, done };
  const check = (withinMs, weakFairness) => run(states, { to: 'done', withinMs, weakFairness },
    ['WAIT'], { timeStepMs: 10 });
  assert.equal(check(20, ['$time']).result, 'EXHAUSTED');
  assert.equal(check(10, ['$time']).code, 'RESPONSE_TIMEOUT');
  assert.equal(check(20, []).code, 'RESPONSE_CYCLE');
});
test('a dead end is not a successful eventuality', () => {
  assert.equal(run({ a: {}, done }, { to: 'done' }).code, 'RESPONSE_MISSING');
  assert.throws(() => run({ a: {} }, { to: 'a', weakFairness: ['typo'] }));
});

'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { createMachine, setup, assign } = require('xstate');
const { exploreXState, replayExploration } = require('@stateprove/xstate');
const request = require('../examples/xstate-timeout.cjs');
const options = require('../examples/xstate-timeout.json');

test('deadline and retry cycle replay on SimulatedClock', () => {
  const result = exploreXState(request, options);
  assert.equal(result.code, 'NON_TERMINATING_CYCLE');
  assert.equal(result.witness.length, 4);
  assert.ok(result.replays.witness.matched && result.replays.trace.matched);
  assert.equal(result.replays.trace.observed.at(-1).elapsedMs, 200);
  const replay = replayExploration(request, result.witness);
  assert.ok(replay.matched);
  assert.equal(replay.observed.at(-1).elapsedMs, 300);
  assert.ok(replayExploration(request, result.trace).matched);
  const changed = structuredClone(result.witness);
  changed.at(-1).advanceMs = 50;
  assert.equal(replayExploration(request, changed).mismatchAt, 3);
});

test('leaving a state cancels the earlier timeout', () => {
  const machine = createMachine({
    initial: 'A', states: {
      A: { after: { 10: 'bad' }, on: { GO: 'B' } },
      B: { after: { 20: 'done' } },
      bad: { type: 'final' }, done: { type: 'final' },
    },
  });
  const result = exploreXState(machine, { events: [{ type: 'GO' }], timeStepMs: 5, target: 'done', checkTermination: true });
  assert.equal(result.result, 'EXHAUSTED');
  const replay = replayExploration(machine, result.witness);
  assert.ok(replay.matched);
  assert.equal(replay.observed.at(-1).elapsedMs, 20);
});

test('simultaneous parallel timers follow insertion order and evaluate named delays', () => {
  const region = digit => ({ initial: 'a', states: {
    a: { after: { soon: { target: 'b', actions: assign({ n: ({ context }) => 10 * context.n + digit }) } } },
    b: { type: 'final' },
  } });
  const machine = setup({ delays: { soon: 50000 } }).createMachine({
    context: { n: 0 }, type: 'parallel', states: { left: region(1), right: region(2) },
  });
  const result = exploreXState(machine, { timeStepMs: 1, events: [], invariant: s => s.context.n === 0 });
  assert.equal(result.code, 'INVARIANT_VIOLATION');
  assert.equal(result.trace[1].context.n, 12);
  assert.equal(result.trace[1].fired.length, 2);
  assert.equal(result.transitions, 1);
  assert.ok(replayExploration(machine, result.trace).matched);
});

test('a disabled timeout is consumed and may expose deadlock', () => {
  const machine = createMachine({ initial: 'A', states: {
    A: { after: { 10: { target: 'B', guard: () => false } } }, B: {},
  } });
  const result = exploreXState(machine, { events: [], timeStepMs: 1, checkDeadlock: true });
  assert.equal(result.code, 'DEADLOCK');
  assert.equal(result.trace.length, 2);
  assert.ok(replayExploration(machine, result.trace).matched);
});

test('unsupported delay grids and budgets stay inconclusive', () => {
  for (const timeStepMs of [7, 400]) {
    assert.equal(exploreXState(request, { ...options, timeStepMs }).result, 'UNKNOWN');
  }
  assert.equal(exploreXState(request, { ...options, maxStates: 2 }).code, 'STATE_LIMIT');
  assert.throws(() => exploreXState(request, { ...options, timeStepMs: 0 }), RangeError);
});

test('replay disagreement cannot confirm an exploration result', () => {
  const xstate = require('xstate');
  const other = createMachine({ initial: 'waiting', states: { waiting: {} } });
  const result = exploreXState(request, {
    ...options, checkTermination: false,
    xstate: { ...xstate, createActor: (_, opts) => xstate.createActor(other, opts) },
  });
  assert.equal(result.result, 'UNKNOWN');
  assert.equal(result.code, 'REPLAY_MISMATCH');
  // The first tick is already illegal on an actor without timers.
  assert.equal(result.replays.witness.mismatchAt, 1);
});

test('same-time parent transition cancels pending child timeout', () => {
  const machine = createMachine({
    initial: 'outer',
    states: {
      outer: {
        initial: 'inner',
        after: { 10: 'done' },
        states: { inner: { after: { 10: '#unexpected' } } },
      },
      done: { type: 'final' },
      unexpected: { id: 'unexpected', type: 'final' },
    },
  });
  const result = exploreXState(machine, {
    timeStepMs: 10, events: [], target: 'done', replayOnActor: true,
  });
  assert.equal(result.result, 'REACHED');
  assert.equal(result.witness[1].fired.length, 1);
  assert.ok(result.replays.witness.matched);
});

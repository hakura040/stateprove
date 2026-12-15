'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { createMachine } = require('xstate');
const { exploreXState, replayExploration } = require('@stateprove/xstate');

test('distinct final outputs survive deduplication in either order and replay', () => {
  const machine = createMachine({ initial: 'a', output: ({ event }) => event.output, states: {
    a: { on: { GOOD: 'end', BAD: 'end' } },
    end: { type: 'final', output: ({ event }) => ({ result: event.type }) },
  } });
  for (const order of [['GOOD', 'BAD'], ['BAD', 'GOOD']]) {
    const events = order.map(type => ({ type }));
    const r = exploreXState(machine, { events, replayOnActor: true,
      invariant: s => s.output?.result !== 'BAD' });
    assert.equal(r.code, 'INVARIANT_VIOLATION');
    assert.ok(r.replays.trace.matched);
    assert.equal(r.trace.at(-1).output.result, 'BAD');
    r.trace.at(-1).output.result = 'GOOD';
    assert.equal(replayExploration(machine, r.trace).matched, false);
    assert.equal(exploreXState(machine, { events, checkTermination: true }).states, 3);
  }
});

test('reserved state completion and lifecycle events cannot enter as external input', () => {
  const machine = createMachine({ id: 'root', initial: 'work', states: {
    work: { initial: 'busy', states: { busy: {} }, onDone: 'success' },
    success: { type: 'final' },
  } });
  const [start] = exploreXState(machine, { events: [{ type: 'GO' }], target: 'work' }).witness;
  for (const type of ['xstate.done.state.root.work', 'xstate.stop', 'xstate.init', 'xstate.snapshot.a']) {
    assert.throws(() => exploreXState(machine, { events: [{ type }], target: 'success' }));
    assert.equal(replayExploration(machine, [start, { ...start, event: { type } }]).matched, false);
  }
});

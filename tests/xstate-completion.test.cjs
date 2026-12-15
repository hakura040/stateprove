'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { createMachine, assign } = require('xstate');
const { exploreXState, replayExploration } = require('@stateprove/xstate');

test('guarded always stabilizes before observing a child final and onDone', () => {
  const machine = createMachine({
    context: { n: 0 }, initial: 'working',
    states: {
      working: {
        initial: 'idle', onDone: 'complete',
        states: {
          idle: { on: { GO: 'adding' } },
          adding: { always: [
            { guard: ({ context }) => context.n < 3, actions: assign({ n: ({ context }) => context.n + 1 }) },
            { target: 'done' },
          ] },
          done: { type: 'final' },
        },
      },
      complete: { type: 'final' },
    },
  });
  const result = exploreXState(machine, {
    events: [{ type: 'GO' }], target: 'complete', checkTermination: true, replayOnActor: true,
  });
  assert.equal(result.result, 'EXHAUSTED');
  assert.equal(result.witness.length, 2);
  assert.equal(result.witness[1].context.n, 3);
  assert.equal(result.witness[1].status, 'done');
  assert.ok(result.replays.witness.matched);
});

test('automatic cycles at startup and after dispatch stop without changing caller options', () => {
  for (const initial of ['A', 'idle']) {
    const machine = createMachine({ initial, states: {
      idle: { on: { GO: 'A' } }, A: { always: 'B' }, B: { always: 'A' },
    } });
    const before = machine.options.maxIterations;
    const result = exploreXState(machine, { events: [{ type: 'GO' }], target: 'B', maxMicrosteps: 12 });
    assert.equal(result.code, 'MICROSTEP_LIMIT');
    assert.equal(result.result, 'UNKNOWN');
    assert.equal(machine.options.maxIterations, before);
  }
});

test('history distinguishes identical visible snapshots reached via different children', () => {
  const machine = createMachine({
    id: 'Editor', initial: 'editing',
    states: {
      editing: {
        initial: 'one', on: { CLOSE: 'closed' },
        states: {
          one: { on: { NEXT: 'two' } }, two: {}, remembered: { type: 'history' },
        },
      },
      closed: { on: { OPEN: 'editing.remembered' } },
    },
  });
  const result = exploreXState(machine, {
    events: ['CLOSE', 'NEXT', 'OPEN'].map(type => ({ type })),
    invariant: s => !(s.matches('editing.two') && s.historyValue['Editor.editing.remembered']?.[0].key === 'two'),
    replayOnActor: true,
  });
  assert.equal(result.result, 'FAILS');
  assert.deepEqual(result.trace.slice(1).map(step => step.event.type), ['NEXT', 'CLOSE', 'OPEN']);
  assert.ok(result.replays.trace.matched);
  const changed = structuredClone(result.trace);
  changed[2].history = {};
  assert.equal(replayExploration(machine, changed).mismatchAt, 2);
});

test('parallel onDone requires both final children, for either timer/event order', () => {
  const machine = require('../examples/xstate-completion.cjs');
  const options = require('../examples/xstate-completion.json');
  const result = exploreXState(machine, options);
  assert.equal(result.result, 'EXHAUSTED');
  assert.equal(result.witness.length, 4);
  assert.equal(result.witness.at(-1).status, 'done');
  assert.equal(result.replays.witness.observed.at(-1).elapsedMs, 100);
  const waiting = exploreXState(machine, { ...options, events: [] });
  assert.equal(waiting.code, 'DEADLOCK');
  assert.ok(waiting.replays.trace.matched);
  assert.deepEqual(waiting.trace.at(-1).value, { checks: { consent: 'waiting', review: 'reviewed' } });
  const early = exploreXState(machine, { ...options, invariant: s =>
    !s.matches({ checks: { consent: 'accepted', review: 'waiting' } }) });
  assert.equal(early.trace[1].event.type, 'ACCEPT');
  assert.ok(early.replays.trace.matched);
  const transient = exploreXState(machine, { ...options, target: 'approved' });
  assert.equal(transient.code, 'TARGET_UNREACHABLE');
});

test('deep history restores the nested leaf, shallow history restores its initial sibling', () => {
  for (const history of ['deep', 'shallow']) {
    const machine = createMachine({
      initial: 'active', context: { resumed: false },
      states: {
        active: {
          initial: 'group', on: { PAUSE: 'paused' },
          states: {
            group: { initial: 'first', states: { first: { on: { NEXT: 'last' } }, last: {} } },
            resume: { type: 'history', history },
          },
        },
        paused: { on: { RESUME: { target: 'active.resume', actions: assign({ resumed: true }) } } },
      },
    });
    const result = exploreXState(machine, {
      events: ['NEXT', 'PAUSE', 'RESUME'].map(type => ({ type })),
      invariant: s => !s.context.resumed || !s.matches('active.group.last'),
      replayOnActor: true,
    });
    assert.ok(result.replays.trace.matched);
    const sequence = result.trace.slice(1).map(step => step.event.type);
    assert.deepEqual(sequence, history === 'deep' ? ['NEXT', 'PAUSE', 'RESUME'] : ['PAUSE', 'RESUME', 'NEXT']);
  }
});

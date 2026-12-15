'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { createMachine, createActor, assign } = require('xstate');
const { proveXState, exploreXState, createXStateStepEngineFactory } = require('@stateprove/xstate');

function counter(state, context = { n: 0 }, invariant = 'n <= 1') {
  return createMachine({ id: 'Counter', initial: 'A', context,
    meta: { invariant }, states: { A: state } });
}

test('reject closures even if a field has the same name', () => {
  const limit = 5;
  const guard = ({ context }) => context.n < limit;
  const machine = counter({ on: { GO: { guard, actions: assign({ n: 2 }) } } }, { n: 0, limit: 0 });
  assert.equal(proveXState(machine).result, 'NOT_SUPPORTED');
  assert.equal(exploreXState(machine, { events: [{ type: 'GO' }], invariant: s => s.context.n <= 1 }).result, 'FAILS');
});

test('XState assign preserves literal strings, including context references', () => {
  const machine = counter({ on: { GO: { actions: assign({ s: 'context.other' }) } } },
    { s: 'ok', other: 'ok' }, "s == 'ok'");
  const result = proveXState(machine, { replayOnActor: true });
  assert.equal(result.result, 'FAILS');
  assert.equal(result.actorReplay.trace.at(-1).snapshot.variables.s, 'context.other');
});

test('abstract models and unsupported completion semantics do not yield definitive answers', () => {
  const machine = counter({ on: { GO: { actions: assign({ n: ({ event }) => event.amount }) } } });
  const result = proveXState(machine, { abstractEffects: true });
  assert.equal(result.result, 'UNKNOWN');
  assert.equal(result.abstractResult.result, 'PROVED');
  const final = createMachine({ initial: 'A', states: { A: { type: 'final' } }, on: { GO: '.A' } });
  assert.equal(proveXState(final).result, 'NOT_SUPPORTED');
  assert.equal(exploreXState(final, { events: [{ type: 'GO' }], checkDeadlock: true }).result, 'EXHAUSTED');
});

test('seeded self transitions and sequential assign match actor after every event', () => {
  let seed = 20261212;
  function random(n) {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
    return (seed >>> 8) % n;
  }
  for (let i = 0; i < 32; i++) {
    const add = assign({ n: ({ context }) => context.n + 1 });
    const machine = counter({ entry: add, on: {
      GO: { target: 'A', reenter: !!random(2), actions: random(2) ? [add, add] : add },
      CLEAR: { actions: assign({ n: 0 }) },
    } }, { n: random(10) }, 'n >= 0');
    const ir = createXStateStepEngineFactory(machine).createSession();
    const actor = createActor(machine).start();
    try {
      assert.ok(ir.start({}).ok);
      for (let j = 0; j < 32; j++) {
        const type = random(4) ? 'GO' : 'CLEAR';
        actor.send({ type });
        assert.ok(ir.dispatch(type, {}).ok);
        assert.equal(ir.snapshot().variables.n, actor.getSnapshot().context.n);
      }
    } finally { actor.stop(); }
  }
});

test('finite payloads, shortest trace, unreachable target, deadlock and budget', () => {
  const machine = counter({ on: { ADD: { actions: assign({ n: ({ context, event }) => context.n + event.amount }) } } });
  const events = [1, 2].map(amount => ({ type: 'ADD', amount }));
  const result = exploreXState(machine, { events, invariant: s => s.context.n <= 3 });
  assert.equal(result.trace.length, 3);
  assert.equal(result.trace.at(-1).context.n, 4);
  assert.equal(exploreXState(machine, { events, maxStates: 2, target: 'B' }).code, 'STATE_LIMIT');
  assert.equal(exploreXState(counter({}), { events, checkDeadlock: true }).code, 'DEADLOCK');
  assert.equal(exploreXState(counter({}), { events, target: 'B' }).code, 'TARGET_UNREACHABLE');
});

test('finite exploration follows parallel regions and reports a witness', () => {
  const region = event => ({ initial: 'off', states: { off: { on: { [event]: 'on' } }, on: {} } });
  const machine = createMachine({ type: 'parallel', states: { left: region('L'), right: region('R') } });
  const result = exploreXState(machine, { events: [{ type: 'L' }, { type: 'R' }],
    target: { left: 'on', right: 'on' } });
  assert.equal(result.result, 'REACHED');
  assert.equal(result.witness.length, 3);
});

test('termination returns a closed cycle of enabled events and accepts a final sink', () => {
  const options = { events: [{ type: 'GO' }, { type: 'EXIT' }], checkTermination: true };
  const machine = createMachine({ initial: 'A', states: {
    A: { on: { GO: 'B' } }, B: { on: { GO: 'A', EXIT: 'C' } }, C: { type: 'final' },
  } });
  const result = exploreXState(machine, options);
  assert.equal(result.code, 'NON_TERMINATING_CYCLE');
  assert.deepEqual(result.trace.map(s => s.value), ['A', 'B', 'A']);
  assert.equal(result.cycleStart, 0);
  assert.equal(exploreXState(machine, { ...options, invariant: () => false }).code, 'INVARIANT_VIOLATION');
  const terminating = createMachine({ initial: 'A', states: {
    A: { on: { GO: 'B' } }, B: { type: 'final' },
  } });
  assert.equal(exploreXState(terminating, options).result, 'EXHAUSTED');
});

test('actor disagreement downgrades a model failure to UNKNOWN', () => {
  const machine = counter({ on: { GO: { actions: assign({ n: 2 }) } } });
  const runtime = { ...require('xstate'), createActor: () => createActor(counter({})) };
  const result = proveXState(machine, { xstate: runtime, replayOnActor: true });
  assert.equal(result.result, 'UNKNOWN');
  assert.equal(result.code, 'REPLAY_MISMATCH');
});

test('exploration rejects asynchronous predicates and timed states', () => {
  const options = { events: [{ type: 'GO' }], invariant: async () => false };
  assert.equal(exploreXState(counter({}), options).result, 'UNKNOWN');
  assert.equal(exploreXState(counter({ after: { 1: 'A' } }), options).result, 'UNKNOWN');
});

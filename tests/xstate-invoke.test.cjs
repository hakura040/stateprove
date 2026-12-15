'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { createActor, createMachine, fromPromise, SimulatedClock, assign } = require('xstate');
const { exploreXState, replayExploration } = require('@stateprove/xstate');
const request = require('../examples/xstate-request.cjs');
const options = require('../examples/xstate-request.json');

test('success, rejection, cancellation and timeout are reachable without running the service', () => {
  let calls = 0;
  const model = request.provide({ actors: { fetchData: fromPromise(async () => ++calls) } });
  for (const target of ['success', 'failed', 'cancelled', 'timeout']) {
    const r = exploreXState(model, { ...options, target, checkTermination: false });
    assert.equal(r.result, 'REACHED', r.message);
    assert.ok(r.replays.witness.matched);
    assert.deepEqual(r.modeledInvocations, ['request']);
    if (target === 'success') assert.equal(r.witness.at(-1).context.value, 42);
  }
  assert.equal(calls, 0);
});

test('retry creates a new pending request and a repeatable timeout cycle', () => {
  const r = exploreXState(request, options);
  assert.equal(r.code, 'NON_TERMINATING_CYCLE');
  assert.ok(r.replays.trace.matched);
  assert.equal(r.trace.at(-1).event.type, 'RETRY');
});

test('late result of a timed-out real Promise cannot complete a retried invocation', async () => {
  const calls = [];
  const clock = new SimulatedClock();
  const machine = request.provide({ actors: {
    fetchData: fromPromise(({ signal }) => new Promise(resolve => calls.push({ resolve, signal }))),
  } });
  const actor = createActor(machine, { clock }).start();
  try {
    clock.increment(200);
    assert.ok(calls[0].signal.aborted);
    actor.send({ type: 'RETRY' });
    calls[0].resolve(999);
    await new Promise(resolve => setImmediate(resolve));
    assert.equal(actor.getSnapshot().value, 'loading');
    calls[1].resolve(42);
    await new Promise(resolve => setImmediate(resolve));
    assert.equal(actor.getSnapshot().value, 'success');
    assert.equal(actor.getSnapshot().context.value, 42);
  } finally { actor.stop(); }
});

test('an internal onDone action consumes the completion exactly once', () => {
  const machine = createMachine({ initial: 'active', context: { n: 0 }, states: {
    active: { invoke: { id: 'task', src: 'run', onDone: {
      actions: assign({ n: ({ context }) => context.n + 1 }),
    } } },
  } });
  const result = exploreXState(machine, { events: [], invokeOutcomes: { task: [{ output: true }] },
    invariant: s => s.context.n <= 1, checkDeadlock: true, replayOnActor: true });
  assert.equal(result.code, 'DEADLOCK');
  assert.equal(result.trace.at(-1).context.n, 1);
  assert.ok(result.replays.trace.matched);
});

test('parallel requests can resolve in either order', () => {
  const region = id => ({ initial: 'pending', states: {
    pending: { invoke: { id, src: 'run', onDone: 'done' } },
    done: { type: 'final' },
  } });
  const machine = createMachine({ type: 'parallel', states: { a: region('a'), b: region('b') } });
  for (const first of ['a', 'b']) {
    const result = exploreXState(machine, { events: [], replayOnActor: true,
      invokeOutcomes: { a: [{ output: 1 }], b: [{ output: 2 }] },
      target: { [first]: 'done', [first === 'a' ? 'b' : 'a']: 'pending' } });
    assert.equal(result.result, 'REACHED', result.message);
    assert.equal(result.witness[1].event.actorId, first);
  }
});

test('missing outcomes and forged internal events cannot yield an exhaustive result', () => {
  assert.equal(exploreXState(request, { ...options, invokeOutcomes: {} }).result, 'UNKNOWN');
  assert.throws(() => exploreXState(request, { ...options, events: [{ type: 'xstate.done.actor.request' }] }));
});

test('replay rejects undeclared outcomes and completions after cancellation', () => {
  const witness = target => exploreXState(request, { ...options, target, checkTermination: false }).witness;
  const success = JSON.parse(JSON.stringify(witness('success')));
  assert.equal(replayExploration(request, success, options).matched, true);
  const cancelled = witness('cancelled');
  const late = { ...cancelled.at(-1), event: success.at(-1).event };
  assert.equal(replayExploration(request, [...cancelled, late], options).matched, false);
  success.at(-1).event.output = success.at(-1).context.value = 99;
  assert.equal(replayExploration(request, success, options).matched, false);
});

const waiting = createMachine({
  initial: 'loading',
  states: {
    loading: {
      invoke: { id: 'request', src: 'fetch', onDone: 'finished' },
      on: { CANCEL: 'finished' },
    },
    finished: { type: 'final' },
  },
});
const silent = {
  events: [], checkTermination: true, replayOnActor: true,
  invokeOutcomes: { request: [{ output: 42 }, { never: true }] },
};

test('silence is opt-in and replay reaches the waiting state without a fake event', () => {
  const r = exploreXState(waiting, silent);
  assert.equal(r.code, 'INVOCATION_STALLED');
  assert.deepEqual(r.stalledInvocations, ['request']);
  assert.equal(r.trace.length, 1);
  assert.ok(r.replays.trace.matched);
  assert.equal(exploreXState(waiting, { ...silent, invokeOutcomes: {
    request: [{ output: 42 }],
  } }).result, 'EXHAUSTED');
});

test('optional cancellation prevents deadlock but cannot guarantee termination', () => {
  const opts = { ...silent, events: [{ type: 'CANCEL' }] };
  assert.equal(exploreXState(waiting, opts).code, 'INVOCATION_STALLED');
  assert.equal(exploreXState(waiting, { ...opts, checkTermination: false,
    checkDeadlock: true }).result, 'EXHAUSTED');
  assert.equal(exploreXState(waiting, { ...silent, checkTermination: false,
    checkDeadlock: true }).code, 'INVOCATION_STALLED');
});

test('a silent request times out without a spurious wait or completion', () => {
  const opts = { ...silent, invokeOutcomes: { request: [{ never: true }] },
    timeStepMs: 1, maxStates: 2, checkTermination: false };
  const r = exploreXState(request, { ...opts, target: 'timeout' });
  assert.equal(r.code, 'TARGET_REACHED');
  assert.equal(r.witness[1].advanceMs, 200);
  assert.ok(r.replays.witness.matched);
  assert.equal(exploreXState(request, { ...opts, target: 'success' }).code, 'TARGET_UNREACHABLE');
  assert.equal(exploreXState(request, { ...opts, checkTermination: true }).code, 'DEADLOCK');
});

test('a guaranteed sibling completion can cancel a silent invocation', () => {
  const model = createMachine({ initial: 'busy', states: {
    busy: { invoke: [{ id: 'a', src: 'fetch' }, { id: 'b', src: 'fetch', onDone: 'done' }] },
    done: { type: 'final' },
  } });
  const invokeOutcomes = { a: [{ never: true }], b: [{ output: 1 }] };
  assert.equal(exploreXState(model, { ...silent, invokeOutcomes }).result, 'EXHAUSTED');
  invokeOutcomes.b.push({ never: true });
  assert.deepEqual(exploreXState(model, { ...silent, invokeOutcomes }).stalledInvocations, ['a', 'b']);
});

test('malformed silence cannot suppress completions', () => {
  for (const choice of [{ never: false }, { never: true, output: 1 }]) {
    assert.equal(exploreXState(waiting, { ...silent, invokeOutcomes: {
      request: [choice],
    } }).result, 'UNKNOWN');
  }
});

function timed(ms, target = 'success') {
  return { events: [], timeStepMs: 10, invokeDelayMs: { request: ms },
    invokeOutcomes: { request: [{ output: 42 }] }, target, replayOnActor: true };
}

test('fixed response before timeout wins, equal or later loses to after', () => {
  const fast = exploreXState(request, timed(190));
  assert.equal(fast.code, 'TARGET_REACHED');
  assert.equal(fast.witness[1].advanceMs, 190);
  assert.ok(fast.replays.witness.matched);
  assert.equal(exploreXState(request, timed(190, 'timeout')).code, 'TARGET_UNREACHABLE');
  for (const ms of [200, 210]) {
    assert.equal(exploreXState(request, timed(ms)).code, 'TARGET_UNREACHABLE');
    assert.ok(exploreXState(request, timed(ms, 'timeout')).replays.witness.matched);
  }
});

test('replay rejects early or late fixed responses even without an after timer', () => {
  const opts = timed(100, 'finished');
  const r = exploreXState(waiting, opts);
  assert.ok(r.replays.witness.matched);
  for (const advanceMs of [90, 110]) {
    const trace = structuredClone(r.witness);
    trace[1].advanceMs = advanceMs;
    assert.equal(replayExploration(waiting, trace, opts).matched, false);
  }
});

test('retry resets the response clock even for the same invoke id', () => {
  const machine = createMachine({ initial: 'loading', states: {
    loading: {
      invoke: { id: 'request', src: 'fetch', onDone: 'success' },
      on: { RETRY: { target: 'loading', reenter: true } },
    },
    success: { type: 'final' },
  } });
  const opts = { ...timed(20), events: [{ type: 'RETRY' }] };
  const r = exploreXState(machine, opts);
  const [start, tick, due, done] = r.witness;
  const retry = { ...start, event: { type: 'RETRY' } };
  assert.ok(replayExploration(machine, [start, tick, retry, tick, due, done], opts).matched);
  assert.equal(replayExploration(machine, [start, tick, retry, tick, done], opts).matched, false);
});

test('simultaneous responses explore both orders', () => {
  const model = createMachine({ initial: 'waiting', states: {
    waiting: { invoke: ['a', 'b'].map(id => ({ id, src: 'fetch', onDone: id })) },
    a: { type: 'final' }, b: { type: 'final' },
  } });
  for (const target of ['a', 'b']) {
    const opts = { ...timed(10, target), invokeDelayMs: { a: 10, b: 10 },
      invokeOutcomes: { a: [{ output: 1 }], b: [{ output: 2 }] } };
    assert.ok(exploreXState(model, opts).replays.witness.matched);
    opts.invokeDelayMs[target] = 20;
    assert.equal(exploreXState(model, opts).code, 'TARGET_UNREACHABLE');
  }
});

test('invalid fixed delays fail closed', () => {
  for (const opts of [timed(0), timed(15), { ...timed(10), timeStepMs: undefined },
    { ...timed(10), invokeDelayMs: { missing: 10 } }, { ...timed(10), ...silent }]) {
    assert.equal(exploreXState(waiting, opts).result, 'UNKNOWN');
  }
});

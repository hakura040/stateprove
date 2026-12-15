'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { createActor, createMachine, assign, SimulatedClock, fromPromise } = require('xstate');
const { exploreXState } = require('@stateprove/xstate');

function key(s) {
  const history = Object.entries(s.historyValue || {}).map(([id, nodes]) => [id, nodes.map(n => n.id)]);
  return JSON.stringify([s.value, s.context, s.output, s.status, history]);
}

// Independent oracle for timer-free machines. Start a new actor per prefix,
// including the final event, without using the explorer's transition or key.
function compare(machine, events, label) {
  const paths = new Map();
  const queue = [[]];
  for (const path of queue) {
    const actor = createActor(machine).start();
    try {
      for (const event of path) actor.send(event);
      const s = actor.getSnapshot();
      if (paths.has(key(s))) continue;
      paths.set(key(s), path);
      assert.ok(paths.size <= 100, label);
      if (s.status === 'active') for (const e of events) queue.push([...path, e]);
    } finally { actor.stop(); }
  }
  for (const order of [events, [...events].reverse()]) {
    const seen = new Set();
    const result = exploreXState(machine, { events: order,
      invariant(s) { seen.add(key(s)); return true; } });
    assert.equal(result.result, 'EXHAUSTED', label + ' ' + result.code);
    for (const [state, path] of paths) {
      assert.ok(seen.has(state), JSON.stringify({ label, path, state }));
    }
    assert.deepEqual(seen, new Set(paths.keys()), label);
  }
}

test('generated guard priority and final output agree with real actors', () => {
  for (let seed = 1; seed <= 32; seed++) {
    let x = seed;
    const pick = n => ((x = (Math.imul(1664525, x) + 1013904223) >>> 0) >>> 8) % n;
    const states = {};
    const names = ['a', 'b', 'c', 'end'];
    const events = ['X', 'Y', 'Z'].map(type => ({ type }));
    for (const name of names.slice(0, 3)) {
      const on = {};
      for (const { type } of events) {
        const threshold = pick(4);
        on[type] = [
          { guard: ({ context }) => context.n < threshold, target: names[pick(4)],
            actions: assign({ n: ({ context }) => (context.n + 1) % 4 }) },
          { target: names[pick(4)] },
        ];
      }
      states[name] = { on };
    }
    states.end = { type: 'final', output: ({ event }) => event.type };
    compare(createMachine({ initial: 'a', states, context: { n: 0 },
      output: ({ event }) => event.output }), events, 'seed=' + seed);
  }
});

test('parallel regions and history agree with real actors', () => {
  const region = type => ({ initial: 'off', states: {
    off: { on: { [type]: 'on' } }, on: { on: { [type]: 'off' } },
  } });
  compare(createMachine({ initial: 'active', states: {
    active: { type: 'parallel', states: { left: region('L'), right: region('R'),
      hist: { type: 'history', history: 'deep' } }, on: { EXIT: 'paused' } },
    paused: { on: { BACK: 'active.hist' } },
  } }), ['L', 'R', 'EXIT', 'BACK'].map(type => ({ type })), 'parallel-history');
});

test('real promise and clock agree on timeout, rejection and cancellation', async () => {
  const request = require('../examples/xstate-request.cjs');
  for (const delay of [190, 200, 210]) for (const kind of ['output', 'error', 'cancel']) {
    let finish;
    const clock = new SimulatedClock();
    const model = request.provide({ actors: {
      fetchData: fromPromise(() => new Promise((resolve, reject) => {
        finish = () => kind === 'error' ? reject('offline') : resolve(42);
      })),
    } });
    const actor = createActor(model, { clock }).start();
    try {
      const events = kind === 'cancel' ? [{ type: 'CANCEL' }] : [];
      if (events.length) actor.send(events[0]);
      clock.increment(delay);
      finish();
      await new Promise(resolve => setImmediate(resolve));
      const actual = actor.getSnapshot();
      const opts = { events, timeStepMs: 10, invokeDelayMs: { request: delay },
        invokeOutcomes: { request: [kind === 'error' ? { error: 'offline' } : { output: 42 }] } };
      const r = exploreXState(request, { ...opts, target: actual.value });
      assert.equal(r.code, 'TARGET_REACHED', kind + delay);
      const last = r.witness.at(-1);
      assert.deepEqual(last.context, actual.context);
      assert.equal(last.status, actual.status);
      if (!events.length) {
        const other = delay < 200 ? 'timeout' : kind === 'error' ? 'failed' : 'success';
        assert.equal(exploreXState(request, { ...opts, target: other }).code, 'TARGET_UNREACHABLE');
      }
    } finally { actor.stop(); }
  }
});

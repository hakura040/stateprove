'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { proveXState, assign } = require('@stateprove/xstate');

test('@stateprove/xstate proves a bounded counter machine with meta.invariant', () => {
  const machine = {
    id: 'SafeCounter',
    initial: 'Idle',
    context: { count: 0 },
    meta: { invariant: 'count >= 0 && count <= 5' },
    states: {
      Idle: {
        on: {
          INC: {
            target: 'Idle',
            guard: ({ context }) => context.count < 5,
            actions: assign({ count: ({ context }) => context.count + 1 }),
          },
          RESET: {
            target: 'Idle',
            actions: assign({ count: 0 }),
          },
        },
      },
    },
  };
  const r = proveXState(machine, { timeoutMs: 15000 });
  assert.equal(r.result, 'PROVED');
  assert.equal(r.overflow.result, 'NONE');
});

test('@stateprove/xstate detects invariant violation and confirms replay', () => {
  const buggy = {
    id: 'BuggyCounter',
    initial: 'Active',
    context: { count: 0 },
    meta: { invariant: 'count <= 2' },
    states: {
      Active: {
        on: {
          INC: {
            target: 'Active',
            actions: assign({ count: ({ context }) => context.count + 1 }),
          },
        },
      },
    },
  };
  const r = proveXState(buggy, { timeoutMs: 15000 });
  assert.equal(r.result, 'FAILS');
  assert.ok(Array.isArray(r.replay) && r.replay.length >= 2);
});

test('@stateprove/xstate proves machine with after timer', () => {
  const timed = {
    id: 'TrafficLight',
    initial: 'Red',
    context: { cycles: 0 },
    states: {
      Red: {
        after: { 100: 'Green' },
      },
      Green: {
        after: {
          200: {
            target: 'Red',
            guard: ({ context }) => context.cycles < 3,
            actions: assign({ cycles: ({ context }) => context.cycles + 1 }),
          },
        },
        on: {
          RESET: {
            target: 'Red',
            actions: assign({ cycles: 0 }),
          },
        },
      },
    },
  };
  const r = proveXState(timed, { timeoutMs: 15000 });
  assert.equal(r.result, 'FAILS'); // timeout unhandled once cycles == 3!
  assert.equal(r.code, 'TIMEOUT_UNHANDLED');
});

test('@stateprove/xstate returns NOT_SUPPORTED for parallel states and invoke', () => {
  const par = proveXState({ id: 'P', type: 'parallel', states: { A: {}, B: {} } });
  assert.equal(par.result, 'NOT_SUPPORTED');
  assert.match(par.message, /Parallel/i);

  const inv = proveXState({ id: 'I', initial: 'Load', states: { Load: { invoke: { src: 'fetch' } } } });
  assert.equal(inv.result, 'NOT_SUPPORTED');
  assert.match(inv.message, /invoke/i);
});

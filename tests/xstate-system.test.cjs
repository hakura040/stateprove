'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { createMachine, fromPromise, sendTo, sendParent, spawnChild, stopChild } = require('xstate');
const { exploreActorSystem } = require('@stateprove/xstate');
const model = require('../examples/xstate-actors.cjs');
const events = ['START', 'STOP'].map(type => ({ type }));

test('invoke, child reply and onDone produce a stable actor witness', () => {
  const r = exploreActorSystem(model, { events, target: 'finished' });
  assert.equal(r.code, 'TARGET_REACHED', r.message);
  assert.equal(r.witness[1].children.job.value, 'busy');
  assert.deepEqual(r.witness[1].messages.map(m => m.type), ['START', 'PING', 'ACK']);
  assert.equal(r.witness.at(-1).status, 'done');
  const violation = exploreActorSystem(model, { events, invariant: s => s.children.job?.value !== 'busy' });
  assert.equal(violation.code, 'INVARIANT_VIOLATION');
});

test('child-only progress, spawn and stop affect the reachable state set', () => {
  const worker = createMachine({ initial: 'a', states: { a: { on: { PING: 'b' } }, b: {} } });
  const parent = createMachine({ entry: spawnChild(worker, { id: 'job' }), initial: 'active', states: {
    active: { on: { START: { actions: sendTo('job', { type: 'PING' }) },
      STOP: { target: 'stopped', actions: stopChild('job') } } }, stopped: {},
  } });
  const r = exploreActorSystem(parent, { events, target: 'missing' });
  assert.equal(r.states, 3, r.message);
  assert.equal(r.code, 'TARGET_UNREACHABLE');
  const dead = exploreActorSystem(parent, { events, checkDeadlock: true });
  assert.equal(dead.code, 'DEADLOCK');
  assert.deepEqual(dead.trace.at(-1).children, {});
});

test('onSnapshot notifications can change the parent', () => {
  const worker = createMachine({ initial: 'a', states: { a: { on: { PING: 'b' } }, b: {} } });
  const parent = createMachine({ initial: 'waiting', states: { waiting: {
    invoke: { id: 'job', src: worker, onSnapshot: {
      guard: ({ event }) => event.snapshot.matches('b'), target: 'ready',
    } }, on: { START: { actions: sendTo('job', { type: 'PING' }) } },
  }, ready: {} } });
  assert.equal(exploreActorSystem(parent, { events, target: 'ready' }).code, 'TARGET_REACHED');
});

test('limits and unsupported actors cannot report exhaustion', () => {
  const opts = { events, target: 'missing' };
  assert.equal(exploreActorSystem(model, { ...opts, maxStates: 1 }).code, 'STATE_LIMIT');
  let calls = 0;
  const service = createMachine({ invoke: { src: fromPromise(async () => ++calls) } });
  assert.equal(exploreActorSystem(service, opts).result, 'UNKNOWN');
  assert.equal(calls, 0);
  assert.equal(exploreActorSystem(createMachine({ after: { 1: {} } }), opts).result, 'UNKNOWN');
  const worker = createMachine({ on: { RUN: { actions: sendParent({ type: 'START' }) } } });
  const loop = createMachine({ invoke: { id: 'c', src: worker },
    on: { START: { actions: sendTo('c', { type: 'RUN' }) } } });
  assert.equal(exploreActorSystem(loop, { ...opts, maxMessages: 20 }).code, 'MESSAGE_LIMIT');
});

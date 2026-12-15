'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { createMachine, emit, assign } = require('xstate');
const { exploreMailboxes } = require('@stateprove/xstate');
const send = type => emit({ type: 'message', to: 'b', event: { type } });
const a = createMachine({ initial: 'send', states: { send: { entry: [send('A'),send('B')], type: 'final' } } });
const b = createMachine({ context: { text: '' }, on: {
  '*': { actions: assign({ text: ({ context, event }) => context.text + event.type }) },
} });
const target = text => s => s.actors.b.context.text === text;
test('transport order, delay and finite faults', () => {
  const check = (text, opts) => exploreMailboxes({ a,b }, { target: target(text), ...opts });
  assert.equal(check('BA').code, 'TARGET_UNREACHABLE');
  const r = check('BA', { order: 'any', delaySteps: 2 });
  assert.equal(r.code, 'TARGET_REACHED', r.message);
  assert.deepEqual(r.witness.slice(1).map(s => s.event.type), ['tick','tick','deliver','deliver']);
  assert.equal(check('B', { loss: true }).code, 'TARGET_REACHED');
  assert.equal(check('AAB', { duplicate: true }).code, 'TARGET_REACHED');
  assert.equal(check('B', { capacity: 1 }).code, 'MAILBOX_LIMIT');
});
test('delivery, deadlock, loss, starvation and stopped recipients', () => {
  const run = opts => exploreMailboxes({ a,b }, opts);
  assert.equal(run({ eventually: target('AB') }).result, 'EXHAUSTED');
  assert.equal(run({ eventually: target('AB'), loss: true }).code, 'RESPONSE_MISSING');
  assert.equal(run({ checkDeadlock: true }).code, 'DEADLOCK');
  const stopped = createMachine({ initial: 'end', states: { end: { type: 'final' } } });
  const r = exploreMailboxes({ a, b: stopped }, { target: s => !s.messages.length });
  assert.equal(r.witness.at(-1).event.type, 'discard');
  const busy = createMachine({ initial: 'a', states: { a: { on: { LOOP: 'a' } } } });
  const cycle = exploreMailboxes({ a,b,busy }, { inputs: [{ to: 'busy', event: { type: 'LOOP' } }],
    eventually: target('AB') });
  assert.equal(cycle.code, 'RESPONSE_CYCLE');
});

'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { generate } = require('../benchmarks/xstate/fuzz/models.cjs');
const { compare, shrink } = require('../benchmarks/xstate/fuzz/check.cjs');

test('generated reachable sets agree across stateprove and both XState actors', () => {
  const families = new Set();
  for (let seed = 0; seed < 32; seed++) {
    const spec = generate(seed);
    assert.deepEqual(spec, generate(seed));
    families.add(spec.family);
    assert.equal(compare(spec), null, 'seed=' + seed);
  }
  assert.equal(families.size, 4);
});

test('a simulated discrepancy reduces to a serializable single-event reproducer', () => {
  const spec = generate(5);
  const original = structuredClone(spec);
  const trigger = s => s.events.some(e => e.type === 'E1') && s.edges[0][0].threshold !== 0;
  assert.ok(trigger(spec));
  const reduced = shrink(spec, trigger);
  assert.deepEqual(spec, original);
  assert.equal(reduced.events.length, 1);
  assert.ok(trigger(JSON.parse(JSON.stringify(reduced))));
  assert.equal(compare(reduced), null);
});

test('independent path and recurrent-set enumeration agrees on temporal formulas', () => {
  const { check } = require('../benchmarks/xstate/fuzz/temporal.cjs');
  for (let i = 0; i < 40; i++) assert.equal(check(i), 16);
});

test('unordered transport reaches exactly the permutations of three messages', () => {
  const { createMachine, assign, emit } = require('xstate');
  const { exploreMailboxes } = require('@stateprove/xstate');
  const symbols = ['A','B','C'];
  const sender = createMachine({ entry: symbols.map(type => emit({
    type: 'message', to: 'receiver', event: { type },
  })) });
  const receiver = createMachine({ context: { text: '' }, on: {
    '*': { actions: assign({ text: ({ context, event }) => context.text + event.type }) },
  } });
  const seen = new Set();
  const r = exploreMailboxes({ sender, receiver }, { order: 'any', invariant(s) {
    if (!s.messages.length) seen.add(s.actors.receiver.context.text);
    return true;
  } });
  assert.equal(r.result, 'EXHAUSTED');
  assert.deepEqual([...seen].sort(), ['ABC','ACB','BAC','BCA','CAB','CBA']);
});

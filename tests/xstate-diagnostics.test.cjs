'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { createMachine } = require('xstate');
const { exploreXState, exploreActorSystem } = require('@stateprove/xstate');
const machine = createMachine({ initial: 'wait', states: {
  wait: { on: { GO: 'done' } }, error: {}, done: { type: 'final' },
} });
const events = [{ type: 'GO' }, { type: 'NOOP' }];
test('mistyped liveness state references are not successful checks', () => {
  const r = exploreXState(machine, { events, liveness: { from: 'wiat', to: 'missing' } });
  assert.equal(r.result, 'UNKNOWN');
  assert.equal(r.code, 'UNKNOWN_STATE_REFERENCE');
  assert.deepEqual(r.warnings.map(w => w.field), ['liveness.from','liveness.to']);
  assert.ok(!r.coverage.exhaustive);
});
test('unreachable triggers and unused events are reported only on complete searches', () => {
  const opts = { events, liveness: { from: 'error', to: 'done' } };
  assert.deepEqual(exploreXState(machine, opts).warnings.map(w => w.code),
    ['UNREACHABLE_TRIGGER','VACUOUS_PROPERTY','UNUSED_EVENT']);
  assert.deepEqual(exploreXState(machine, { ...opts, maxStates: 1 }).warnings, []);
  assert.deepEqual(exploreXState(machine, { events, target: 'done' }).warnings, []);
});
test('target warnings are backward compatible in both APIs', () => {
  for (const run of [exploreXState, exploreActorSystem]) {
    const r = run(machine, { events, target: 'unknown' });
    assert.equal(r.code, 'TARGET_UNREACHABLE');
    assert.equal(r.warnings[0].code, 'UNKNOWN_STATE_REFERENCE');
    assert.equal(r.warnings[1].value, 'NOOP');
  }
});
test('parallel object targets and nested paths are validated', () => {
  const region = { initial: 'a', states: { a: {}, b: {} } };
  const m = createMachine({ type: 'parallel', states: { left: region, right: region } });
  for (const target of ['left.a', { left: 'a', right: 'a' }]) {
    assert.deepEqual(exploreXState(m, { events, target }).warnings, []);
  }
  assert.equal(exploreXState(m, { events, target: { left: 'z' } }).warnings[0].field, 'target');
});

test('batch checks report unreachable triggers and unchecked expressions by name', () => {
  const properties = { recovery: { response: ['error','done'] }, typo: { F: 'missing' } };
  const r = exploreXState(machine, { events, properties });
  assert.equal(r.checks.recovery.result, 'HOLDS');
  assert.deepEqual(r.warnings.map(w => [w.code,w.field]), [
    ['UNREACHABLE_TRIGGER','recovery'], ['VACUOUS_PROPERTY','recovery'], ['UNCHECKED_PROPERTY','typo'],
  ]);
  const partial = exploreXState(machine, { events, properties, maxStates: 1 });
  assert.deepEqual(partial.warnings.map(w => w.code), ['UNCHECKED_PROPERTY','UNCHECKED_PROPERTY']);
});

test('diagnose failed, preempted and unsupplied transitions without changing the machine', () => {
  const m = createMachine({ initial: 'a', states: { a: { on: {
    GO: [{ guard: () => false, target: 'b' }, { target: 'b' }, { target: 'a' }],
    CANCEL: 'b',
  } }, b: {} } });
  const before = m.root.states.a.next;
  const run = extra => exploreXState(m, { events: [{ type: 'GO' }], invariant: () => true, ...extra });
  assert.deepEqual(run({}).warnings.map(w => w.code), ['NEVER_ENABLED_GUARD','SHADOWED_TRANSITION',
    'UNREACHABLE_BRANCH','INCOMPLETE_EVENT_DOMAIN']);
  assert.deepEqual(run({ maxStates: 1 }).warnings, []);
  assert.equal(m.root.states.a.next, before);
});

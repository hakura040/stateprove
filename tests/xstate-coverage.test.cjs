'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { exploreXState } = require('@stateprove/xstate');
const model = require('../examples/xstate-request.cjs');
const opts = require('../examples/xstate-delay.json');

test('coverage reports assumptions and replay without exposing payloads', () => {
  const { coverage: c } = exploreXState(model, { ...opts,
    events: [1, 2].map(id => ({ type: 'TEST', id, data: 'private' })) });
  assert.equal(c.exhaustive, false);
  assert.equal(c.eventCount, 2);
  assert.deepEqual(c.eventTypes, ['TEST']);
  assert.deepEqual(c.properties, ['target']);
  assert.equal(c.timeResolutionMs, 10);
  assert.equal(c.asyncBehavior, 'modeled');
  assert.deepEqual(c.invocations, [{ id: 'request', outcomes: 2, mayStall: false, delayMs: 190 }]);
  assert.equal(c.replay, 'matched');
  assert.ok(!JSON.stringify(c).includes('private'));
});

test('only complete exploration reports exhaustion', () => {
  const exhaustive = exploreXState(model, { ...opts, target: 'timeout' });
  assert.equal(exhaustive.coverage.exhaustive, true);
  for (const extra of [{ maxStates: 1 }, { invokeOutcomes: {} }]) {
    const r = exploreXState(model, { ...opts, ...extra });
    assert.equal(r.result, 'UNKNOWN');
    assert.equal(r.coverage.exhaustive, false);
    assert.equal(r.coverage.inconclusiveReason, r.code);
    assert.equal(r.coverage.replay, 'not-run');
  }
});

test('coverage distinguishes observed violations, incomplete states and untested branches', () => {
  const { createMachine } = require('xstate');
  const m = createMachine({ id: 'flow', initial: 'a', states: {
    a: { on: { GO: [{ guard: () => false, target: 'c' }, { target: 'b' }] } },
    b: {}, c: {},
  } });
  const opts = { events: [{ type: 'GO' }] };
  const r = exploreXState(m, { ...opts, invariant: s => !s.matches('b') });
  const { metrics, nodes } = r.coverage.report;
  assert.deepEqual(metrics.states, { hit: 2, total: 3, percent: 66.7 });
  assert.equal(metrics.transitions.percent, 50);
  assert.equal(metrics.guards.percent, 100);
  assert.deepEqual(nodes.map(n => n.status), ['reached','violation','unobserved']);
  const full = exploreXState(m, { ...opts, properties: { ok: { EF: 'b' }, typo: { F: 'missing' } } });
  assert.equal(full.coverage.report.nodes[2].status, 'unreached');
  assert.equal(full.coverage.report.metrics.properties.percent, 50);
  const { renderTrace } = require('../packages/cli/src/trace-html.cjs');
  assert.match(renderTrace(r), /node violation/);
});

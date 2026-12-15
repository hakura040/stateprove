'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { createMachine } = require('xstate');
const { exploreXState } = require('@stateprove/xstate');
const model = extra => createMachine({ initial: 'a', states: {
  a: { on: { GO: 'done', STEP: 'b' } },
  b: { on: { STEP: 'a', ...extra } }, done: { type: 'final' },
} });
const events = ['STEP','GO','LOOP'].map(type => ({ type }));
test('CTL, universal LTL fragment and predicates share one graph', () => {
  const r = exploreXState(model(), { events, properties: {
    possible: { EF: 'done' }, inevitable: { F: 'done' }, escape: { AG: { EF: 'done' } },
    loop: { EG: { not: 'done' } }, first: { EX: 'b' }, all: { AX: 'b' },
    stays: { GF: 'done' }, until: { EU: ['a','done'] }, every: { U: ['a','done'] },
    response: { response: ['b','a'] }, terminal: { EF: { and: ['done', { AX: 'done' }] } },
    never: { G: s => s.status === 'active' },
  } });
  assert.equal(r.states, 3);
  assert.equal(r.code, 'PROPERTY_VIOLATION');
  for (const [id, check] of Object.entries(r.checks)) {
    assert.equal(check.result, ['possible','escape','loop','first','until','response','terminal'].includes(id)
      ? 'HOLDS' : 'FAILS', id);
  }
});
test('unsupported syntax and truncated graphs cannot prove properties', () => {
  const properties = { ok: { EF: 'b' }, wrong: { F: 'typo' }, unsupported: { G: { F: 'done' } } };
  const r = exploreXState(model(), { events, properties });
  assert.equal(r.checks.ok.result, 'HOLDS');
  assert.equal(r.checks.wrong.result, 'UNKNOWN');
  assert.equal(r.checks.unsupported.result, 'UNKNOWN');
  assert.equal(exploreXState(model(), { events, properties, maxStates: 1 }).code, 'STATE_LIMIT');
});
test('strong fairness removes intermittent starvation but keeps fair subcycles', () => {
  const run = (machine, opts) => exploreXState(machine, { events, replayOnActor: true,
    liveness: { to: 'done', ...opts } });
  assert.equal(run(model(), { weakFairness: ['GO'] }).code, 'RESPONSE_CYCLE');
  assert.equal(run(model(), { strongFairness: ['GO'] }).result, 'EXHAUSTED');
  const r = run(model({ LOOP: 'b' }), { strongFairness: ['GO'] });
  assert.equal(r.code, 'RESPONSE_CYCLE');
  assert.equal(r.trace.at(-1).value, 'b');
  assert.ok(r.replays.trace.matched);
});

test('next-state operators observe every grid point even without input', () => {
  const m = createMachine({ initial: 'wait', states: {
    wait: { after: { 20: 'done' } }, done: { type: 'final' },
  } });
  for (const events of [[], [{ type: 'UNUSED' }]]) for (const skipIdleTime of [true,false]) {
    const r = exploreXState(m, { events, skipIdleTime, timeStepMs: 10, properties: {
      first: { AX: 'done' }, exists: { EX: 'done' }, linear: { X: 'done' },
      second: { AX: { EX: 'done' } }, later: { AF: 'done' },
    } });
    assert.equal(r.states, 3);
    assert.deepEqual(Object.values(r.checks).map(x => x.result), ['FAILS','FAILS','FAILS','HOLDS','HOLDS']);
  }
});

test('timed properties do not jump across an invocation delay', () => {
  const m = require('../examples/xstate-request.cjs');
  const opts = require('../examples/xstate-delay.json');
  const r = exploreXState(m, { ...opts, target: undefined, properties: { next: { AX: { AX: 'loading' } } } });
  assert.equal(r.checks.next.result, 'HOLDS');
  assert.equal(exploreXState(m, { ...opts, skipIdleTime: false }).witness[1].advanceMs, 10);
});

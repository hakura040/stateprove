'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const { createMachine, fromPromise } = require('xstate');
const { inferAsyncModel, exploreAsync } = require('@stateprove/xstate');
const request = require('../examples/xstate-request.cjs');

test('inferred branches replay under assumptions only', () => {
  for (const target of ['timeout', 'cancelled', 'success', 'failed']) {
    const r = exploreAsync(request, { target, replayOnActor: true });
    assert.equal(r.code, 'REVIEW_ASYNC_MODEL');
    assert.equal(r.coverage.exhaustive, false);
    assert.equal(r.modeledVerdict.result, 'REACHED');
    assert.equal(r.replays.witness.matched, true);
  }
  assert.equal(exploreAsync(request, { checkTermination: true }).modeledVerdict.code, 'NON_TERMINATING_CYCLE');
});

test('implicit actor id, never and explicit reviewed finite model', () => {
  let calls = 0;
  const machine = createMachine({ id: 'req', initial: 'waiting', states: {
    waiting: { invoke: { src: 'load', onDone: 'done', onError: 'done' } },
    done: { type: 'final' },
  } }, { actors: { load: fromPromise(async () => ++calls) } });
  const inferred = exploreAsync(machine, { replayOnActor: true });
  assert.deepEqual(inferred.stalledInvocations, ['0.req.waiting']);
  assert.equal(inferred.result, 'UNKNOWN');
  const reviewed = exploreAsync(machine, { events: [], invokeOutcomes: { '0.req.waiting': [{ output: 1 }] },
    target: 'done', replayOnActor: true });
  assert.equal(reviewed.result, 'REACHED');
  assert.equal(reviewed.replays.witness.matched, true);
  assert.equal(calls, 0);
});

test('deadline grid includes response windows and excludes never', () => {
  const model = inferAsyncModel(request, { invokeDelayMs: { request: { min: 25, max: 150 } } });
  assert.equal(model.options.timeStepMs, 25);
  assert.equal(model.options.invokeOutcomes.request.length, 2);
});

test('CLI emits editable options and diagnostics separately', () => {
  const text = require('node:child_process').execFileSync(process.execPath,
    ['packages/cli/bin/stateprove.cjs', 'infer-async', 'examples/xstate-request.cjs']);
  const model = JSON.parse(text);
  assert.deepEqual(model.generated, ['request']);
  assert.deepEqual(model.options.events, [{ type: 'CANCEL' }, { type: 'RETRY' }]);
  assert.equal(exploreAsync(request, model.options).result, 'EXHAUSTED');
});

test('typed verification retains the review requirement', () => {
  const { verifyTyped } = require('../packages/cli/src/verify-typed.cjs');
  const r = verifyTyped(require.resolve('../examples/request-auto.ts'), {});
  assert.equal(r.code, 'REVIEW_ASYNC_MODEL');
  assert.deepEqual(r.asyncModel.generated, ['0.request.loading']);
  assert.equal(r.modeledVerdict.result, 'EXHAUSTED');
});

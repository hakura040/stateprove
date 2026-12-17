'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { flags, parallel } = require('../benchmarks/capacity/explosion.cjs');
const { proveParallelAuto } = require('@stateprove/core');

test('private machines combine local results within the state budget', () => {
  for (const bug of [false,true]) {
    const result = proveParallelAuto(...parallel(16,bug));
    assert.equal(result.result, bug ? 'FAILS' : 'PROVED');
    assert.deepEqual(result.attempts.map(a=>a.method), ['finite']);
    assert.ok(result.states <= 32);
  }
});

test('shared labels and invalid limits retain portfolio semantics', () => {
  const [machines, opts] = parallel(16,false);
  assert.throws(()=>proveParallelAuto(machines,{...opts,timeoutMs:0}),TypeError);
  machines[0].events.push('set1');
  const result = proveParallelAuto(machines,opts);
  assert.equal(result.attempts[0].method,'ic3');
  assert.equal(result.result,'PROVED');
});

test('branching data models keep a short replay probe and respect explicit selection', t => {
  const orch = require('../packages/core/src/orchestrator.cjs');
  const original = orch.quickConcrete;
  const probe = t.mock.method(orch,'quickConcrete',original);
  for (const [format,prove] of [['v5',require('@stateprove/xstate').proveXState],
                                ['dpp',require('@stateprove/dpp').proveDpp]]) {
    for (const [options,ms] of [[{},37],[{quickConcrete:true},200]]) {
      const r = prove(flags(format,8,true),options);
      assert.equal(probe.mock.calls.at(-1).arguments[2].budgetMs,ms);
      assert.equal(r.result,'FAILS');
      assert.equal(r.replay.length,4);
    }
  }
});

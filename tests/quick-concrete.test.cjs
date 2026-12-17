'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { ring } = require('../benchmarks/capacity/models.cjs');
const x = require('@stateprove/xstate');
const d = require('@stateprove/dpp');

for (const [format, prove, asyncProve, code] of [
  ['v5', x.proveXState, x.proveXStateAsync, 'INVARIANT_VIOLATION'],
  ['dpp', d.proveDpp, d.proveDppAsync, 'INVARIANT_FALSE'],
]) {
  function model(bug, n = 32) {
    const source = ring(format, n, bug);
    return format === 'v5' ? JSON.parse(source) : source;
  }
  test(format + ' confirms deep failures with replay (sync and async)', async () => {
    for (const check of [prove, asyncProve]) {
      const result = await check(model(true));
      assert.equal(result.result, 'FAILS');
      assert.equal(result.method, 'concrete');
      assert.equal(result.code, code);
      assert.equal(result.replay.length, 33);
    }
  });
  test(format + ' uses normal proof after a miss and respects opt-out', async () => {
    const safe = await asyncProve(model(false, 4), { quickConcrete: true });
    assert.equal(safe.result, 'PROVED');
    assert.notEqual(safe.method, 'concrete');
    for (const options of [{ quickConcrete: false }, { skipOverflow: true }, { ablation: {} }]) {
      const result = prove(model(true), options);
      assert.equal(result.result, 'FAILS');
      assert.notEqual(result.method, 'concrete');
    }
  });
}

const { branch } = require('../benchmarks/capacity/branching.cjs');
for (const [format, prove, asyncProve] of [
  ['v5', x.proveXState, x.proveXStateAsync],
  ['dpp', d.proveDpp, d.proveDppAsync],
]) {
  test(format + ' selects dense small models and preserves overrides', async () => {
    const dense = branch(format, 16, 4, true);
    for (const check of [prove, asyncProve]) {
      const hit = await check(dense);
      assert.equal(hit.method, 'concrete');
      assert.equal(hit.result, 'FAILS');
      assert.equal(hit.replay.length, 6);
    }
    const sparse = branch(format, 16, 2, true);
    assert.notEqual(prove(sparse).method, 'concrete');
    assert.equal(prove(sparse, { quickConcrete: true }).method, 'concrete');
    assert.notEqual(prove(dense, { quickConcrete: false }).method, 'concrete');
    assert.equal(prove(branch(format, 16, 4, false)).result, 'PROVED');
  });
}

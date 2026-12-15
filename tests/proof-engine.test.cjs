'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { builtinProofEngine } = require('@stateprove/core');
const dpp = require('@stateprove/dpp');
const xs = require('@stateprove/xstate');

const config = { id: 'Demo', initial: 'A', states: { A: {} } };
const source = xs.xstateToDpp(config);
const incompatible = { code: 'INCOMPATIBLE_PROOF_ENGINE' };

test('DPP and XState pass IR, factory and options to a per-call engine', async () => {
  const calls = [];
  const proofEngine = {
    id: 'fixture', apiVersion: 1, irVersion: 1,
    prove(model, factory, options) {
      assert.equal(typeof factory.createSession, 'function');
      assert.equal(options.timeoutMs, 1234);
      assert.ok(!('proofEngine' in options));
      calls.push(model.name);
      return { result: 'UNKNOWN', model: model.name, message: this.id };
    },
    async proveAsync(...args) { return this.prove(...args); },
    proveProperty(model, factory, property) {
      return { result: 'UNKNOWN', property: property.id, message: this.id };
    },
  };
  const opts = Object.freeze({ proofEngine, timeoutMs: 1234 });
  assert.equal(dpp.proveDpp(source, opts).message, 'fixture');
  assert.equal(xs.proveXState(config, opts).message, 'fixture');
  const [one, two, original] = await Promise.all([
    xs.proveXStateAsync(config, opts), dpp.proveDppAsync(source, opts), xs.proveXStateAsync(config),
  ]);
  assert.equal(one.message, 'fixture');
  assert.equal(two.message, 'fixture');
  assert.equal(original.result, 'PROVED');
  assert.deepEqual(calls, Array(4).fill('Demo'));
  assert.equal(dpp.proveDppProperty(source, { id: 'p' }, opts).message, 'fixture');
});

test('wrong versions, missing capabilities and malformed results never fall back', async () => {
  const opts = patch => ({ proofEngine: { ...builtinProofEngine, id: 'custom', ...patch } });
  for (const patch of [{ apiVersion: 2 }, { irVersion: 0 }, { prove: null },
    { prove: () => ({ result: 'PROVED', model: 'other' }) },
    { prove: () => ({ result: 'FAILS', model: 'Demo' }) },
    { prove: () => ({ result: 'INVALID', model: 'Demo' }) }]) {
    assert.throws(() => xs.proveXState(config, opts(patch)), incompatible);
  }
  await assert.rejects(dpp.proveDppAsync(source, opts({ proveAsync: null })), incompatible);
  assert.throws(() => dpp.proveDppProperty(source, { id: 'p' }, opts({ proveProperty: null })), incompatible);
});

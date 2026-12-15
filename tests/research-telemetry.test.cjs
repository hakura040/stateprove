'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const { proveDpp, proveDppAsync } = require('@stateprove/dpp');
const { runCli } = require('@stateprove/cli');
const file = 'examples/payment-checkout.dpp';
test('built-in DPP stats preserve actual counts and distinguish unavailable fields', async () => {
  for (const prove of [proveDpp, proveDppAsync]) {
    const r = await prove(require('node:fs').readFileSync(file,'utf8'));
    assert.ok(r.queries > 0);
    assert.equal(r.telemetry.queries,r.queries);
    assert.equal(r.telemetry.preds,r.predicates);
    assert.equal(r.telemetry.frames,null);
  }
});
test('CLI JSON and JSONL expose the same payment counters', async () => {
  async function read(flag) {
    let text = '';
    assert.equal(await runCli([file,flag],{stdout:{write:s=>text+=s},stderr:process.stderr}),0);
    return JSON.parse(text);
  }
  const json = await read('--json'), trace = await read('--json-trace');
  assert.equal(json.telemetry.queries,json.queries);
  assert.deepEqual(trace.telemetry,json.telemetry);
});

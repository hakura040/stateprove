'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const {createHash} = require('node:crypto');
const {modelOf} = require('@stateprove/dpp');
const {cases} = require('../benchmarks/prove/manifest.json');

test('standalone proof inputs match the reviewed inventory and parse', () => {
  const root = path.resolve(__dirname, '..');
  const files = new Set(), hashes = new Set();
  const dir = 'benchmarks/prove/models';
  assert.equal(cases.length, 326);
  for (const row of cases) {
    assert.match(row.path, /^(?:benchmarks\/(?:prove|numeric|smt-unsat)\/models|examples)\/[\w.-]+\.dpp$/);
    const text = fs.readFileSync(path.join(root, row.path), 'utf8').replace(/\r\n/g,'\n');
    const hash = createHash('sha256').update(text).digest('hex');
    assert.equal(hash, row.sha256, row.path);
    assert.ok(!hashes.has(hash),row.path);
    hashes.add(hash);
    files.add(row.path);
    assert.doesNotThrow(() => modelOf(text),row.path);
  }
  const inputs = fs.readdirSync(path.join(root,dir));
  assert.equal(inputs.length,314);
  for (const file of inputs) assert.ok(files.has(dir+'/'+file),file);
});

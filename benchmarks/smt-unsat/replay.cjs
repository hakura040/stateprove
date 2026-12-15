'use strict';

const assert = require('node:assert/strict');
const index = require('./index.json');
const { checkProof } = require('../../packages/smt/src/check-unsat.cjs');

let total = 0;
for (const entry of index) {
  const fixture = require(`./records/${entry.file}`);
  assert.equal(fixture.schema, 'sml-unsat-records/1');
  assert.equal(fixture.model, entry.model);
  assert.equal(fixture.result, entry.result);
  assert.equal(fixture.records.length, entry.records);
  let accepted = 0;
  for (const [number, { record, assumptions, checkUnsat }] of fixture.records.entries()) {
    const label = `${entry.file} #${number + 1}`;
    const actual = checkProof(record, { assumptions });
    for (const [key, expected] of Object.entries(checkUnsat)) {
      assert.deepEqual(actual[key], expected, `${label}: ${key}`);
    }
    accepted += Number(actual.ok);
  }
  assert.equal(accepted, entry.ok, entry.file);
  total += fixture.records.length;
}
console.log(`Replayed ${total} SMT proof records from ${index.length} models.`);

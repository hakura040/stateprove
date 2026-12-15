'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const {run}=require('../benchmarks/parallel/run.cjs');
test('paired parallel scenarios match independently checked results across search modes',()=>{
  const {rows}=run(1);
  assert.equal(rows.length,64);
  for (const row of rows) {
    assert.equal(row.result,row.name.endsWith('-bug')?'FAILS':'PROVED');
    assert.ok(Number.isFinite(row.medianMs));
  }
  assert.throws(()=>run(0));
});

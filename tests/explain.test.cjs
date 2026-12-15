'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const {explain}=require('../packages/cli/src/explain.cjs');
test('explain locates last verified step and rejects a changed code',()=>{
  const src=require('node:fs').readFileSync('benchmarks/consumer/payment.dpp','utf8');
  const r=require('@stateprove/dpp').proveDpp(src);
  const e=explain(src,r);
  assert.deepEqual(e.before,{state:'Paid',variables:{charges:1}});
  assert.equal(e.step,3);
  assert.match(e.suggestion,/再送/);
  assert.equal(explain(src,{...r,code:'other'}),null);
});

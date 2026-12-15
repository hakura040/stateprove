'use strict';
const fs=require('node:fs');
const test=require('node:test');
const assert=require('node:assert/strict');
const dpp=require('@stateprove/dpp');

test('both complete DPP examples in the English reference are safe',()=>{
  const examples=[...fs.readFileSync('docs/dpp-language.en.md','utf8').matchAll(/```dpp\r?\n([\s\S]*?)```/g)];
  assert.equal(examples.length,2);
  for (const [,source] of examples) {
    const result=dpp.proveDpp(source);
    assert.equal(result.result,'PROVED');
    assert.equal(result.overflow.result,'NONE');
  }
});

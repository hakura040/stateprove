'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const {check}=require('../benchmarks/parallel/regression.cjs');
const row={name:'a',mode:'auto',result:'PROVED',states:3,transitions:5,medianMs:1};
const base={rows:[row]};
const changed=diff=>({rows:[{...row,...diff}]});

test('parallel regression guards schema, coverage, verdict and work',()=>{
  for(const diff of [{mode:'full'},{states:4},{transitions:6},{result:'FAILS'}])
    assert.ok(check(base,changed(diff)).failures.length);
  assert.throws(()=>check(base,changed({medianMs:NaN})));
  assert.throws(()=>check(base,{rows:[row,row]}));
  assert.throws(()=>check({rows:[]},base));
  assert.deepEqual(check(base,changed({states:2,medianMs:1.5})),{warnings:[],failures:[]});
});
test('time regressions can be enforced on a stable runner',()=>{
  const slow=changed({medianMs:3});
  assert.equal(check(base,slow).warnings.length,1);
  assert.equal(check(base,slow).failures.length,0);
  assert.equal(check(base,slow,true).failures.length,1);
});

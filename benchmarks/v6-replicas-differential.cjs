'use strict';
const assert=require('node:assert/strict');
const runtime=require('xstate-v6');
const {exploreReplicas}=require('@stateprove/xstate/v6.cjs');
// Enumerate all total deterministic transition tables on two states and
// two inputs. Compare every reachable count and shortest witness length.
let checked=0,failures=0;
for (let mask=0;mask<16;mask++) {
  const edge=bit=>({target:mask&(1<<bit)?'b':'a'});
  const child={initial:'a',states:{
    a:{on:{X:edge(0),Y:edge(1)}},b:{on:{X:edge(2),Y:edge(3)}}
  }};
  for (const count of [1,2,3]) for (let goal=0;goal<=count+1;goal++) {
    const input={child,count,events:['X','Y'],invariant:c=>c.b!==goal};
    const full=exploreReplicas(runtime,{...input,symmetry:false});
    const reduced=exploreReplicas(runtime,input);
    assert.ok(['FAILS','EXHAUSTED'].includes(full.result));
    assert.equal(reduced.result,full.result);
    assert.equal(reduced.trace?.length,full.trace?.length);
    if (reduced.result==='FAILS') {
      assert.ok(reduced.confirmation.confirmed && full.confirmation.confirmed);
      failures++;
    }
    checked++;
  }
}
console.log({checked,failures});

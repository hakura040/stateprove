'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const {handleRequest}=require('@stateprove/cli/src/mcp.cjs');
const {subject,options}=require('../benchmarks/capacity/payload.cjs');
function review(args) {
  const reply=handleRequest({id:1,method:'tools/call',params:{name:'review_xstate_repair',arguments:args}});
  assert.ok(!reply.result.isError,reply.result.content[0].text);
  return JSON.parse(reply.result.content[0].text);
}
test('repair review requires fresh proof even if a replacement blocks the old input',()=>{
  const original=subject('v6',113,true);
  const candidate=subject('v6',113,false);
  const safe=review({...options,original,candidate});
  assert.equal(safe.result,'VERIFIED');
  assert.equal(safe.replay.at(-1).args.amount,131);
  const still=review({...options,original,candidate:original.replace('+ 17','+ 18')});
  assert.equal(still.result,'FAILS');
  assert.equal(still.candidateReplay.at(-1).args.amount,132);
  assert.equal(review({...options,original,candidate:candidate.replace('>=0','>=1')}).code,'SCOPE_CHANGED');
});
test('v5 JSON fix rechecks the original requirement',()=>{
  const config=guard=>({initial:'open',context:{x:2},meta:{invariant:'x >= 0'},
    states:{open:{on:{PAY:{guard,actions:{type:'assign',assignment:{x:'x - event.amount'}}}}}}});
  const r=review({...options,original:config('event.amount > x'),candidate:config('event.amount > 0 && event.amount <= x')});
  assert.equal(r.result,'VERIFIED');
  assert.equal(r.traceOutcome,'FINAL_REJECTED');
});

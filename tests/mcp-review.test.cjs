'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const {handleRequest} = require('@stateprove/cli/src/mcp.cjs');
function review(source) {
  const r=handleRequest({id:1,method:'tools/call',params:{name:'review_dpp',arguments:{source}}});
  return JSON.parse(r.result.content[0].text);
}
test('MCP review returns draft, preview, explained failure and proof separately',()=>{
  const src=review().source;
  const typo=review(src.replace('charges == 1','chargse == 1'));
  assert.equal(typo.next,'REVIEW_EDITS');
  assert.ok(!typo.proof);
  const bad=review(require('node:fs').readFileSync('benchmarks/consumer/payment.dpp','utf8'));
  assert.equal(bad.next,'REVIEW_TRACE');
  assert.equal(bad.explanation.before.state,'Paid');
  assert.match(bad.nodeTest,/node:test/);
  assert.equal(review(src).next,'REVIEW_ASSUMPTIONS');
});

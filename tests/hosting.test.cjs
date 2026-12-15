'use strict';
const {test} = require('node:test');
const assert = require('node:assert/strict');
const {check} = require('../scripts/check-hosting.cjs');

const data = {protected:true,commit:{sha:'current'},enabled:true,
  default_workflow_permissions:'read',can_approve_pull_request_reviews:false,
  workflow_runs:[{head_sha:'current',conclusion:'success'}]};
test('hosting check requires a successful push run for the current commit',()=>{
  const run = overrides=>check('team/project',()=>({...data,...overrides})).map(row=>row[1]);
  assert.deepEqual(run({}),['PASS','PASS','PASS','PASS']);
  assert.deepEqual(run({protected:false,enabled:false,can_approve_pull_request_reviews:true,
    workflow_runs:[{head_sha:'old',conclusion:'success'}]}),Array(4).fill('REVIEW'));
  assert.equal(run({workflow_runs:[]})[3],'REVIEW');
  assert.equal(run({workflow_runs:[{head_sha:'current',conclusion:'failure'}]})[3],'REVIEW');
});
test('unavailable settings cannot pass the preflight',()=>{
  assert.ok(check('team/project',()=>{throw Error()}).every(([,s])=>s==='UNKNOWN'));
  assert.throws(()=>check('team/project/path',()=>data));
});

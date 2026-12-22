'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs');
const {spawnSync}=require('node:child_process');
const {POLICIES,CASES,payment,check,step}=require('../examples/v6/expired-key.cjs');
const {reference}=require('./population-reference.cjs');
const expired='PAY > EXPIRE > TIMEOUT';
const stale='LOST > TIMEOUT > UNPAID arrives (first of two) > TIMEOUT > EXPIRE > UNPAID arrives again';
// One column per entry of CASES. null means no violation.
const table={
  resend:[null,expired,expired,expired],
  checkKeys:[null,null,'PAY > PAID is lost > EXPIRE > TIMEOUT > UNPAID arrives',stale],
  checkLedger:[null,null,null,stale],
  unique:[null,null,null,null]
};

test('each policy fails exactly under the documented conditions, as in the independent reference',()=>{
  assert.deepEqual(Object.keys(table),Object.keys(POLICIES));
  for (const [policy,cells] of Object.entries(table)) Object.entries(CASES).forEach(([name,options],i)=>{
    const r=check(policy,options),want=reference(payment(policy,options)),where=[policy,name,JSON.stringify(r)].join(' ');
    assert.equal(r.result,cells[i]?'FAILS':'EXHAUSTED',where);
    assert.equal(want.result,r.result,where);
    if (!cells[i]) { assert.equal(r.states,want.orbits,where); return; }
    assert.equal(r.code,'INVARIANT_VIOLATION',where);
    assert.equal(r.trace.map(step).join(' > '),cells[i],where);
    assert.equal(want.depth,r.trace.length,where);
    assert.deepEqual(r.confirmation,{confirmed:true,mode:'ACTOR',step:r.trace.length},where);
  });
});

test('a second charge needs an expired key, and the passing policies do charge',()=>{
  for (const policy of Object.keys(POLICIES)) {
    assert.equal(check(policy,{expiry:false,duplicateReplies:1}).result,'EXHAUSTED',policy);
    // EXHAUSTED is not empty: orders do get paid and do reach a person
    for (const state of ['paid','manual']) assert.equal(check(policy,{invariant:counts=>counts[state]===0}).result,'FAILS',policy+state);
    assert.equal(check(policy,{expiry:false,invariant:(k,c)=>!c.charged.A1}).trace.length,1);
  }
});

test('too small a limit on tries hides the stale answer',()=>{
  assert.equal(check('checkLedger',{duplicateReplies:1,tries:2}).result,'EXHAUSTED');
  assert.equal(check('checkLedger',{duplicateReplies:1,tries:3}).result,'FAILS');
});

test('two orders give the same verdicts',()=>{
  assert.equal(check('resend',{orders:2}).trace.length,3);
  for (const policy of ['checkLedger','unique']) assert.equal(check(policy,{orders:2,tries:2}).result,'EXHAUSTED');
});

test('the command and both guides show these results',()=>{
  const run=(...args)=>spawnSync(process.execPath,['examples/v6/expired-key.cjs',...args],{encoding:'utf8'});
  const all=run();
  assert.equal(all.status,0,all.stderr);
  for (const text of [expired,stale]) assert.ok(all.stdout.includes(text));
  assert.equal(run('resend').status,1);
  assert.equal(run('unique').status,0);
  assert.match(run('other').stderr,/Expected resend, checkKeys, checkLedger, unique/);
  for (const file of ['docs/xstate-v6.md','docs/xstate-v6.en.md']) {
    const text=fs.readFileSync(file,'utf8');
    for (const [policy,cells] of Object.entries(table)) {
      const line=text.split('\n').find(l=>l.startsWith('| `'+policy+'`'));
      assert.deepEqual(line.split('|').slice(3,-1).map(c=>c.trim()),cells.map(c=>c?'FAILS':'EXHAUSTED'),file);
    }
    for (const trace of new Set(Object.values(table).flat().filter(Boolean)))
      assert.ok(text.includes(trace),file+' '+trace);
  }
});

'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const {spawnSync} = require('node:child_process');
const root = path.resolve(__dirname,'..');
function run(status,...args) {
  const res = spawnSync(process.execPath,['packages/cli/bin/stateprove.cjs',...args],{cwd:root,encoding:'utf8'});
  assert.equal(res.status,status,res.stderr+res.stdout.slice(0,600));
  return JSON.parse(res.stdout);
}
test('xstate confirms repeat payments on real v5/v6 actors and separates proof from exploration', t => {
  const dir=fs.mkdtempSync(path.join(root,'.payment-test-'));
  t.after(()=>fs.rmSync(dir,{recursive:true,force:true}));
  for (const [file,from,to] of [
    ['examples/check/payment-v5.cjs','paid:{on:{CONFIRM:{actions:runtime.assign({charges:1','paid:{on:{CONFIRM:{actions:runtime.assign({charges:2'],
    ['examples/v6/payment.cjs','paid:{on:{CONFIRM:{context:{charges:1','paid:{on:{CONFIRM:{context:{charges:2'],
    ['examples/check/payment.ts','return { context: { charges: 1','return { context: { charges: 2']
  ]) {
    const symbolic=file.endsWith('.ts');
    const flags=symbolic?['--prove']:[];
    const ok=run(0,'xstate',file,...flags);
    assert.equal(ok.analysis,symbolic?'symbolic':'finite');
    assert.equal(ok.result,symbolic?'PROVED':'EXHAUSTED');
    if (symbolic) assert.equal(ok.overflow.result,'NONE');
    const bad=path.join(dir,path.basename(file));
    fs.writeFileSync(bad,fs.readFileSync(path.join(root,file),'utf8').replace(from,to));
    const fail=run(1,'xstate',bad,...flags,'--actor');
    assert.equal(fail.confirmation.mode,'ACTOR');
    assert.equal(fail.confirmation.step,2);
    assert.equal(fail.confirmation.confirmed,true);
    if (file.includes('/v6/')) {
      assert.equal(run(1,'v6',bad).confirmation.mode,'MODEL');
      assert.equal(run(1,'v6',bad,'--actor').confirmation.mode,'ACTOR');
      fs.appendFileSync(bad,'\nmodule.exports.actorInvariant=()=>true;');
      assert.equal(run(2,'xstate',bad,'--actor').code,'REPLAY_MISMATCH');
    }
  }
});
test('v5 JSON proof checks an explicit invariant and never loads code', t => {
  const dir=fs.mkdtempSync(path.join(root,'.proof-test-'));
  t.after(()=>fs.rmSync(dir,{recursive:true,force:true}));
  const file=path.join(dir,'model.json');
  const model=JSON.parse(fs.readFileSync(path.join(root,'examples/check/payment-v5.json'),'utf8'));
  const prove=status=>{
    fs.writeFileSync(file,JSON.stringify(model));
    return run(status,'xstate',file,'--prove');
  };
  assert.equal(prove(0).result,'PROVED');
  model.states.paid.on.CONFIRM.actions.assignment.charges=2;
  assert.equal(prove(1).result,'FAILS');
  delete model.meta;
  assert.equal(prove(2).result,'UNKNOWN');
});

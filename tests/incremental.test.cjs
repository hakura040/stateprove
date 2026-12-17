'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const {runCli}=require('@stateprove/cli');
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
function run(dir,base) {
  let text='',err='';
  const code=runCli(['ci-diff',dir,...(base?[base]:[])],{stdout:{write:s=>text+=s},stderr:{write:s=>err+=s}});
  return {code,err,data:text?JSON.parse(text):null};
}
test('incremental DPP CI reuses strict passes only and detects deletion, changes and engine drift',t=>{
  const dir=fs.mkdtempSync(path.join(os.tmpdir(),'stateprove-ci-'));
  t.after(()=>fs.rmSync(dir,{recursive:true,force:true}));
  const base=path.join(dir,'trusted.json');
  const a=path.join(dir,'a.dpp'),b=path.join(dir,'b.dpp');
  assert.equal(run(dir).code,2);
  for(const file of [a,b]) fs.copyFileSync('examples/payment-checkout.dpp',file);
  const cold=run(dir);
  assert.equal(cold.code,0,cold.err);
  fs.writeFileSync(base,JSON.stringify(cold.data));
  assert.deepEqual(run(dir,base).data.models.map(m=>m.reused),[true,true]);
  fs.copyFileSync('benchmarks/consumer/payment.dpp',b);
  const failure=run(dir,base);
  assert.equal(failure.code,1);
  assert.deepEqual(failure.data.models.map(m=>m.reused),[true,false]);
  assert.ok(failure.data.models[1].replay.length);
  fs.unlinkSync(b);
  const removed=run(dir,base);
  assert.equal(removed.code,2);
  assert.deepEqual(removed.data.removed,['b.dpp']);
  fs.writeFileSync(base,JSON.stringify({...cold.data,engine:'old'}));
  assert.equal(run(dir,base).data.models[0].reused,false);
  fs.writeFileSync(base,JSON.stringify(failure.data));
  assert.equal(run(dir,base).code,2);
});

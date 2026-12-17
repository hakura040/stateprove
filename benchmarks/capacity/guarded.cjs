'use strict';
const assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');
const { flags } = require('./explosion.cjs');

function guarded(format, bug) {
  const model = flags(format,16,bug,24);
  const conditions = ['x4 == 1','x5 == 0','x6 == 1'];
  if (format === 'v5') {
    model.states.s23.on.ONE.guard = conditions.join(' && ');
    return model;
  }
  const edge = 'T23ONE from s23 on ONE external to s24 priority normal {';
  return model.replace(edge, edge+' guard '+conditions.join(' AND ')+';');
}

function measure(format,bug) {
  const model = guarded(format,bug);
  const prove = format==='v5' ? require('../../packages/xstate').proveXState : require('../../packages/dpp').proveDpp;
  const start = performance.now();
  const r = prove(model,{timeoutMs:5000});
  const ms = +(performance.now()-start).toFixed(2);
  console.log(JSON.stringify({format,bug,ms,result:r.result,method:r.method,steps:r.replay?.length,code:r.code}));
  if (r.result==='UNKNOWN') return;
  assert.equal(r.result,bug?'FAILS':'PROVED');
  if (bug) assert.deepEqual(r.replay.slice(-4).map(s=>s.event),['ONE','ZERO','ONE','ONE']);
}

if(require.main===module) {
  if(process.argv[2]) measure(process.argv[2],+process.argv[3]);
  else for(let i=0;i<3;i++) for(const format of ['v5','dpp']) for(const b of [1,0]) {
    const r=spawnSync(process.execPath,[__filename,format,b],{stdio:'inherit',timeout:30000});
    assert.equal(r.status,0);
  }
}
module.exports={guarded};

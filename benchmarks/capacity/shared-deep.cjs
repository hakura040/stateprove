'use strict';
const { flags } = require('./explosion.cjs');
const assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');

function barrier(n, bug) {
  const machines = Array.from({length:n}, (_,i) => ({
    id:'m'+i, initial:'idle', states:['idle','ready','done'], events:['prepare'+i,'commit'],
    transitions:[
      ...((bug || i) ? [{from:'idle',event:'prepare'+i,to:'ready'}] : []),
      {from:'ready',event:'commit',to:'done'}
    ]
  }));
  return [machines,{forbidden:[{m1:'done'}],maxStates:4096,timeoutMs:5000}];
}

function measure(format,bug) {
  const sync = format==='barrier';
  const args = sync ? barrier(12,bug) : [flags(format, 16, bug, 24), {timeoutMs:5000}];
  const prove = sync ? require('../../packages/core').proveParallelAuto :
    format==='v5' ? require('../../packages/xstate').proveXState : require('../../packages/dpp').proveDpp;
  const start = performance.now();
  const r = prove(...args);
  const ms = +(performance.now()-start).toFixed(2);
  console.log(JSON.stringify({format,bug,ms,result:r.result,method:r.attempts?.map(a=>a.method)??r.method,
    steps:r.trace?.length??r.replay?.length,code:r.code}));
  if (r.result==='UNKNOWN') return;
  assert.equal(r.result,bug?'FAILS':'PROVED');
  if (bug && sync) {
    assert.equal(r.trace.at(-1),'commit');
    assert.deepEqual(r.trace.slice(0,-1).sort(),args[0].map(m=>m.events[0]).sort());
  } else if (bug) {
    assert.equal(r.replay.length,25);
    assert.equal(r.replay.at(-1).event,'ONE');
  }
}
if (require.main===module) {
  if (process.argv[2]) measure(process.argv[2],+process.argv[3]);
  else for (let i=0;i<3;i++) for (const f of ['barrier','v5','dpp']) for(const b of [1,0]) {
    const r=spawnSync(process.execPath,[__filename,f,b],{stdio:'inherit',timeout:30000});
    assert.equal(r.status,0);
  }
}
module.exports={barrier};

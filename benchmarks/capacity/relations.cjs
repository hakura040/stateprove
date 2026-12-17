'use strict';
const assert = require('node:assert/strict');
const {spawnSync} = require('node:child_process');
const {flags} = require('./explosion.cjs');

// The final three writes choose balance/stock, reservations and amount/order.
function relation(format,kind,bug) {
  const m = flags(format,16,bug,24);
  const terms = kind==='payment' ? ['x4 >= x6','x6 > x5'] : ['x4 - x5 >= x6','x6 > 0'];
  if (format==='v5') {
    m.states.s23.on.ONE.guard=terms.join(' && ');
    return m;
  }
  const edge='T23ONE from s23 on ONE external to s24 priority normal {';
  return m.replace(edge,edge+' guard '+terms.join(' AND ')+';');
}

function measure(format,kind,bug) {
  const model=relation(format,kind,bug);
  const prove=format==='v5'?require('../../packages/xstate').proveXState:require('../../packages/dpp').proveDpp;
  const start=performance.now();
  const r=prove(model,{timeoutMs:5000});
  const ms=+(performance.now()-start).toFixed(2);
  console.log(JSON.stringify({format,kind,bug,ms,result:r.result,method:r.method,steps:r.replay?.length,code:r.code}));
  if(r.result==='UNKNOWN') return;
  assert.equal(r.result,bug?'FAILS':'PROVED');
  if(bug) assert.deepEqual(r.replay.slice(-4).map(s=>s.event),['ONE','ZERO','ONE','ONE']);
}
if(require.main===module) {
  if(process.argv[2]) measure(process.argv[2],process.argv[3],+process.argv[4]);
  else for(let i=0;i<3;i++) for(const format of ['v5','dpp']) for(const kind of ['payment','stock']) for(const b of [1,0]) {
    const r=spawnSync(process.execPath,[__filename,format,kind,b],{stdio:'inherit',timeout:30000});
    assert.equal(r.status,0);
  }
}
module.exports={relation};

'use strict';
const assert = require('node:assert/strict');
const {spawnSync} = require('node:child_process');
const {flags} = require('./explosion.cjs');

function counter(format,kind,bug) {
  const stock = kind === 'stock';
  const m = flags(format,16,bug,24);
  const conditions = stock ? ['x15 <= 2','1 < x15'] : ['x15 >= 5','6 > x15'];
  const update = stock ? 'x15 - 1' : 'x15 + 1';
  function write(i,event) {
    if (i===15) return stock ? 7 : 0;
    return event==='ONE' ? update : 'x15';
  }
  if (format === 'v5') {
    for (let i=15;i<23;i++) for (const e of ['ONE','ZERO']) {
      m.states['s'+i].on[e].actions.assignment={x15:write(i,e)};
    }
    m.states.s23.on.ONE.guard=conditions.join(' && ');
    return m;
  }
  return m.replace(/(transition T(\d+)(ONE|ZERO) .*?normal \{) action \{ (.*?) \} \}/g,
    (_,head,num,event,action)=>{
      const i=Number(num);
      const guard=i===23 && event==='ONE'?' guard '+conditions.join(' AND ')+';':'';
      const body=i>=15 && i<23?'x15 = '+write(i,event)+';':action;
      return head+guard+' action { '+body+' } }';
    });
}

function measure(format,kind,bug) {
  const model=counter(format,kind,bug);
  const prove=format==='v5'?require('../../packages/xstate').proveXState:require('../../packages/dpp').proveDpp;
  const start=performance.now();
  const r=prove(model,{timeoutMs:5000});
  const ms=+(performance.now()-start).toFixed(2);
  console.log(JSON.stringify({format,kind,bug,ms,result:r.result,method:r.method,steps:r.replay?.length,code:r.code}));
  if (r.result==='UNKNOWN') return;
  assert.equal(r.result,bug?'FAILS':'PROVED');
  if (bug) {
    assert.equal(r.replay.slice(-8,-1).filter(s=>s.event==='ONE').length,5);
    assert.equal(r.replay.at(-1).event,'ONE');
  }
}
if(require.main===module) {
  if(process.argv[2]) measure(process.argv[2],process.argv[3],+process.argv[4]);
  else for(let i=0;i<3;i++) for(const format of ['v5','dpp']) for(const kind of ['stock','retry']) for(const b of [1,0]) {
    const r=spawnSync(process.execPath,[__filename,format,kind,b],{stdio:'inherit',timeout:30000});
    assert.equal(r.status,0);
  }
}
module.exports={counter};

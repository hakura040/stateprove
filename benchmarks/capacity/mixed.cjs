'use strict';
const assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');
const { flags } = require('./explosion.cjs');
const { barrier } = require('./shared-deep.cjs');

function mixed(format, bug) {
  const m = flags(format,16,true,24);
  const expr = bug ? 'x6 - 1' : 'x6 + 1';
  if (format === 'dpp') return m.replace('x0 = -1;', 'x0 = '+expr+';');
  m.states.s23.on.ONE.actions.assignment.x0 = expr;
  return m;
}

function partial(bug) {
  const [machines, options] = barrier(10,bug);
  machines.push({id:'log',initial:'empty',states:['empty','saved'],events:['save'],
    transitions:[{from:'empty',event:'save',to:'saved'}]});
  options.forbidden[0].log='saved';
  return [machines,options];
}

function measure(format,bug) {
  const sync = format==='partial';
  const args = sync ? partial(bug) : [mixed(format,bug),{timeoutMs:5000}];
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
    assert.deepEqual(r.trace.filter(e=>e!=='commit').sort(),args[0].map(m=>m.events[0]).sort());
    assert.equal(r.trace.filter(e=>e!=='save').at(-1),'commit');
  } else if (bug) {
    assert.equal(r.replay.at(-2).event,'ZERO');
    assert.equal(r.replay.at(-1).event,'ONE');
  }
}
if(require.main===module) {
  if(process.argv[2]) measure(process.argv[2],+process.argv[3]);
  else for(let i=0;i<3;i++) for(const format of ['partial','v5','dpp']) for(const b of [1,0]) {
    const r=spawnSync(process.execPath,[__filename,format,b],{stdio:'inherit',timeout:30000});
    assert.equal(r.status,0);
  }
}
module.exports={mixed,partial};

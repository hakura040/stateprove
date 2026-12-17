'use strict';
const assert = require('node:assert/strict');
const {spawnSync} = require('node:child_process');
const core = require('../../packages/core');

function flags(format, bits, bug, depth = 3) {
  const context = {}, states = {};
  const lines = ['language dpp 1.0;', 'model Flags {'];
  for (let i=0;i<bits;i++) {
    context['x'+i]=0;
    lines.push(`var x${i}: int = 0;`);
  }
  lines.push('event ZERO;', 'event ONE;', 'initial s0;');
  for (let i=0;i<32;i++) lines.push(`state s${i} { invariant x0 >= 0; }`);
  for (let i=0;i<32;i++) {
    const on = {};
    states['s'+i]={on};
    for (const event of ['ZERO','ONE']) {
      const target='s'+((i+1)%32);
      const fail=bug && i===depth-1 && event==='ONE';
      const key=fail?'x0':'x'+(i%bits), value=fail?-1:Number(event==='ONE');
      on[event]={target,actions:{type:'assign',assignment:{[key]:value}}};
      lines.push(`transition T${i}${event} from s${i} on ${event} external to ${target} priority normal { action { ${key} = ${value}; } }`);
    }
  }
  return format==='v5'?{id:'flags',initial:'s0',context,meta:{invariant:'x0 >= 0'},states}:lines.concat('}').join('\n');
}

function parallel(bits,bug) {
  const machines=Array.from({length:bits},(_,i)=>({
    id:'m'+i,initial:'off',states:['off','on'],events:['set'+i],
    transitions: !bug && !i ? [] : [{from:'off',event:'set'+i,to:'on'}]
  }));
  const forbidden=[Object.fromEntries(machines.map(m=>[m.id,'on']))];
  return [machines,{forbidden,maxStates:4096,timeoutMs:5000}];
}

function measure(format,bits,bug) {
  const args=format==='parallel'?parallel(bits,bug):[flags(format,bits,bug),{timeoutMs:5000}];
  const prove=format==='parallel'?core.proveParallelAuto:format==='v5'?require('../../packages/xstate').proveXState:require('../../packages/dpp').proveDpp;
  const start=performance.now();
  const r=prove(...args);
  const ms=+(performance.now()-start).toFixed(2);
  console.log(JSON.stringify({format,bits,bug,ms,result:r.result,method:r.attempts?.map(a=>a.method)??r.method,steps:r.replay?.length,code:r.code}));
  assert.equal(r.result,bug?'FAILS':'PROVED');
}
if(require.main===module) {
  if(process.argv[2]) measure(process.argv[2],+process.argv[3],+process.argv[4]);
  else for(let i=0;i<3;i++) for(const format of ['parallel','v5','dpp']) for(const bits of [16,8]) for(const bug of [0,1]) {
    const run=spawnSync(process.execPath,[__filename,format,bits,bug],{stdio:'inherit',timeout:30000});
    assert.equal(run.status,0);
  }
}
module.exports={flags,parallel};

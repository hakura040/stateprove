'use strict';
const {corpus}=require('./models.cjs');
const {proveParallel,proveParallelAuto,certifyParallel,checkParallelCertificate}=require('@stateprove/core');
const assert=require('node:assert/strict');
const {performance}=require('node:perf_hooks');
const modes={
  full:(m,o)=>proveParallel(m,{...o,decompose:false}),
  auto:proveParallelAuto,
  stubborn:(m,o)=>proveParallel(m,{...o,por:'stubborn'}),
  sleep:(m,o)=>proveParallel(m,{...o,por:'dpor'})
};
function run(rounds=5) {
  if (!Number.isSafeInteger(rounds)||rounds<1||rounds%2===0) throw new Error('Expected positive odd rounds');
  const rows=[];
  for (const {name,machines,expected,forbidden} of corpus()) {
    const opts={forbidden};
    for (const [mode,prove] of Object.entries(modes)) {
      const result=prove(machines,opts);
      const id=name+'/'+mode;
      assert.equal(result.result,expected,id);
      const cert=certifyParallel(machines,opts,result);
      assert.equal(cert.code,'CERTIFIED',id);
      const check=checkParallelCertificate(machines,opts,JSON.parse(JSON.stringify(cert.certificate)));
      assert.equal(check.result,expected,id);
      const times=[];
      for (let j=0;j<rounds;j++) {
        const start=performance.now();
        const r=prove(machines,opts);
        times.push(performance.now()-start);
        assert.equal(r.result,expected,id);
        assert.equal(r.states,result.states,id);
        assert.equal(r.transitions,result.transitions,id);
      }
      rows.push({name,mode,result:expected,states:result.states,transitions:result.transitions,
        medianMs:+times.sort((a,b)=>a-b)[(rounds-1)/2].toFixed(4)});
    }
  }
  return {node:process.version,platform:process.platform,arch:process.arch,rounds,rows};
}
if (require.main===module) console.log(JSON.stringify(run(Number(process.argv[2]??5)),null,2));
module.exports={run};

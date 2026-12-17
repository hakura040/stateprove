'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs');
const path=require('node:path');
const {spawnSync}=require('node:child_process');
const {cases,make}=require('./models.cjs');
const api=require('@stateprove/xstate');

function check(runner='node', names=Object.keys(cases)) {
  const dir=fs.mkdtempSync(path.join(__dirname,'generated-'));
  try {
    for(const name of names) {
      const {machine,options}=make(name);
      const report=api.proveXState(machine,{...options,replayOnActor:true});
      assert.equal(report.actorReplay?.failed,true);
      const code=api.generateActorRegression(api.xstateToIR(machine,options),report,{runner});
      const file=path.join(dir,name+'.test.'+(runner==='node'?'cjs':'mjs'));
      fs.writeFileSync(file,code);
      const subject=path.join(dir,name+'.cjs');
      fs.writeFileSync(subject,`module.exports=require('../models.cjs').make(${JSON.stringify(name)},process.env.FIXED==='1');`);
      for (const fixed of [false,true]) {
        const [cmd,...args]=runner==='node'?[process.execPath,'--test',file]:
          [process.env.VITEST || 'vitest','run',file,'--maxWorkers=1'];
        const run=spawnSync(cmd,args,{cwd:__dirname,timeout:30000,encoding:'utf8',
          env:{...process.env,NODE_TEST_CONTEXT:undefined,STATEPROVE_MACHINE:subject,FIXED:fixed?'1':'0'}});
        const log=run.stdout+' '+run.stderr;
        assert.equal(run.status,fixed?0:1,log);
        if (!fixed) assert.match(log,/INVARIANT_VIOLATION at step/,log);
      }
      console.log(runner,name,'FAIL -> PASS');
    }
  } finally {
    fs.rmSync(dir,{recursive:true,force:true});
  }
}
if(require.main===module) check(process.argv[2]);
module.exports={check};

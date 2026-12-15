'use strict';
const fs=require('node:fs'), path=require('node:path'), os=require('node:os');
const {spawnSync}=require('node:child_process');
const {encode,horn,btor,tla}=require('./encode.cjs');
const {corpus}=require('./models.cjs');
const {proveParallelAuto}=require('@stateprove/core');

const commands={
  z3:['Model.smt2'],
  golem:['-l','QF_LIA','-e','spacer','--validate','Model.smt2'],
  pono:['-e','ic3ia','-k','250','Model.btor2'],
  ric3:['-e','ic3','Model.btor2'],
  'apalache-mc':['check','--length=8','--inv=Inv','Model.tla']
};
function verdict(tool,{status,stdout='',error}) {
  if(error) return ({ENOENT:'MISSING',ETIMEDOUT:'TIMEOUT'})[error.code]||'ERROR';
  if(tool==='apalache-mc') {
    if(status===12 && /state invariant 0 violated/i.test(stdout)) return 'FAILS';
    if(status===0 && /EXITCODE: OK/.test(stdout)) return 'BOUND';
    return 'ERROR';
  }
  const answers=stdout.match(/^(?:sat|unsat|unknown)\s*$/gim)||[];
  if(answers.length!==1) return 'ERROR';
  const answer=answers[0].trim().toLowerCase();
  if(answer==='unknown' && [0,2].includes(status)) return 'UNKNOWN';
  const sat=answer==='sat';
  if(tool==='pono' && status===(sat?0:1) || tool==='ric3' && status===(sat?10:20))
    return sat?'FAILS':'PROVED';
  if(['z3','golem'].includes(tool)&&status===0 && !/\(error/i.test(stdout))
    return sat?'PROVED':'FAILS';
  return 'ERROR';
}
function compare() {
  const rows=[];
  for(const item of corpus()) {
    const {name,machines,forbidden,expected}=item;
    const model=encode(item);
    const cwd=fs.mkdtempSync(path.join(os.tmpdir(),'stateprove-'));
    try {
      for(const [file,format] of Object.entries({'Model.smt2':horn,'Model.btor2':btor,'Model.tla':tla}))
        fs.writeFileSync(path.join(cwd,file),format(model));
      const start=performance.now();
      const result=proveParallelAuto(machines,{forbidden}).result;
      rows.push({name,expected,tool:'stateprove',result,ms:+(performance.now()-start).toFixed(3)});
      for(const [tool,args] of Object.entries(commands)) {
        const t=performance.now();
        const p=spawnSync(tool,args,{cwd,encoding:'utf8',timeout:30000,killSignal:'SIGKILL'});
        const result=verdict(tool,p);
        if(result==='ERROR') console.error(name,tool,p.status,p.stdout?.slice(-500),p.stderr?.slice(-300));
        rows.push({name,expected,tool,result,status:p.status,ms:Math.round(performance.now()-t)});
      }
    } finally { fs.rmSync(cwd,{recursive:true,force:true}); }
  }
  const failures=rows.filter(r=>r.result!==r.expected && !['BOUND','TIMEOUT','UNKNOWN'].includes(r.result));
  console.log(JSON.stringify({commands,timeoutMs:30000,failures:failures.length,rows},null,2));
  if(failures.length) process.exitCode=1;
}
if(require.main===module) compare();
module.exports={verdict};

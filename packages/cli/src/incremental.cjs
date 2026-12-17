'use strict';
const fs=require('node:fs');
const path=require('node:path');
const {createHash}=require('node:crypto');
const {createRequire}=require('node:module');
const {createCliBatchTracker}=require('./cli-batch.cjs');

function files(root,accept) {
  const list=[];
  function visit(dir) {
    for(const entry of fs.readdirSync(dir,{withFileTypes:true})) {
      const file=path.join(dir,entry.name);
      if(entry.isSymbolicLink()) throw Error('SYMLINK_IN_SCOPE');
      if(entry.isDirectory()) visit(file);
      else if(entry.isFile() && accept(file)) list.push(file);
    }
  }
  visit(root);
  return list.sort();
}
const hash=bytes=>createHash('sha256').update(bytes).digest('hex');
function fingerprint() {
  const dpp=require.resolve('@stateprove/dpp');
  const core=createRequire(dpp).resolve('@stateprove/core');
  const smt=createRequire(core).resolve('@stateprove/smt');
  const inputs=[process.version,process.platform,process.arch,process.execArgv,
    Object.keys(process.env).filter(k=>/^(SML_|STATEPROVE_|NODE_OPTIONS$)/.test(k)).sort()
      .map(k=>[k,hash(process.env[k])])];
  for(const entry of [__filename,dpp,core,smt,require.resolve('@stateprove/core')]) {
    const dir=path.dirname(entry);
    for(const f of files(dir,f=>/\.(c?js|json)$/.test(f))) inputs.push([path.relative(dir,f),hash(fs.readFileSync(f))]);
  }
  return hash(JSON.stringify(inputs));
}

// The caller supplies a trusted artifact from a successful protected job.
// No local cache is discovered implicitly, and no model code is executed.
function incremental(args,io,runCli) {
  try {
    if(![1,2].includes(args.length)) throw Error('ci-diff <directory> [trusted-baseline.json]');
    const root=path.resolve(args[0]);
    if(!fs.lstatSync(root).isDirectory()) throw Error('EXPECTED_DIRECTORY');
    const paths=files(root,f=>f.endsWith('.dpp'));
    if(!paths.length) throw Error('NO_DPP_MODELS');
    const engine=fingerprint(), tracker=createCliBatchTracker({strictCi:true});
    const baseline=args[1]?JSON.parse(fs.readFileSync(args[1],'utf8')):null;
    if(args[1] && (baseline?.format!==1 || baseline.exitCode!==0 || !Array.isArray(baseline.models) ||
        !baseline.models.length || baseline.models.some(m=>m.result!=='PROVED'||m.passed!==true||
          typeof m.path!=='string'||!/^[a-f0-9]{64}$/.test(m.sha256)))) throw Error('INVALID_BASELINE');
    const prior=new Map(baseline?.models.map(m=>[m.path,m.sha256]));
    const models=[];
    for(const file of paths) {
      const name=path.relative(root,file).split(path.sep).join('/');
      const sha256=hash(fs.readFileSync(file));
      const reused=baseline?.engine===engine && prior.get(name)===sha256;
      prior.delete(name);
      if(reused) {
        models.push({path:name,sha256,result:'PROVED',passed:true,reused});
        tracker.recordExitCode(0);
        continue;
      }
      let output='';
      const code=runCli([file,'--strict-ci','--json'],{...io,stdout:{write:s=>output+=s}});
      const report=output?JSON.parse(output):{};
      if(hash(fs.readFileSync(file))!==sha256) throw Error('MODEL_CHANGED_DURING_CHECK');
      const passed=code===0 && report.ci?.passed===true && report.result==='PROVED';
      models.push({path:name,sha256,result:report.result??'ERROR',passed,reused:false,
        code:report.code,replay:report.replay,reasons:report.ci?.reasons});
      tracker.recordExitCode(passed?0:code===1?1:2);
    }
    const removed=[...prior.keys()];
    if(removed.length) tracker.recordExitCode(2);
    const exitCode=tracker.finish();
    io.stdout.write(JSON.stringify({format:1,engine,exitCode,removed,models},null,2)+'\n');
    return exitCode;
  } catch(error) {
    io.stderr.write(error.message+'\n');
    return 2;
  }
}
module.exports={incremental};

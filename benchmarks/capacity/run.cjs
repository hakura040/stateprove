'use strict';
const fs=require('node:fs');
const path=require('node:path');
const {spawnSync}=require('node:child_process');
const {ring,flags}=require('./models.cjs');
const cli=path.join(__dirname,'node_modules/@stateprove/cli/bin/stateprove.cjs');
const temp=fs.mkdtempSync(path.join(__dirname,'case-'));
const smoke=process.argv.includes('--smoke');
function run(family,n,format,trial) {
  const finite=family==='flags';
  const file=path.join(temp,'model.'+(finite?'cjs':{v5:'json',v6:'ts',dpp:'dpp'}[format]));
  fs.writeFileSync(file,finite?flags(format,n):ring(format,n,family==='bug'));
  const args=finite?['xstate',file]:format==='dpp'?[file,'--json']:['xstate',file,'--prove'];
  const start=performance.now();
  const p=spawnSync(process.execPath,['--require',path.join(__dirname,'rss.cjs'),cli,...args],
    {timeout:10000,killSignal:'SIGKILL',encoding:'utf8',maxBuffer:32*1024*1024});
  const ms=Math.round(performance.now()-start);
  let report={};
  if (p.error?.code==='ETIMEDOUT') report.result='TIMEOUT';
  else if (p.error) throw p.error;
  else if (!p.signal) {
    try {report=JSON.parse(p.stdout);} catch {throw Error(p.stderr.slice(0,200)+p.stdout.slice(0,150));}
  }
  const {result,code,states,transitions}=report;
  const steps=report.replay?.filter(e=>e.event==="NEXT").length;
  const expected=finite?"EXHAUSTED":family==="bug"?"FAILS":"PROVED";
  if (["PROVED","FAILS","EXHAUSTED"].includes(result) && (result!==expected ||
    (finite && (states!==2**n || transitions!==n*2**n)) || (result==="FAILS" && steps!==n)))
    throw Error(JSON.stringify({family,n,format,result,states,transitions,steps}));
  if (smoke) console.error(format,family,result,code,report.reason,states,transitions,report.replay?.length,p.status,p.stderr.slice(-60));
  const peakKiB=Number(p.stderr.match(/peakKiB=(\d+)/)?.[1])||null;
  console.log(JSON.stringify({family,n,format,trial,ms,peakKiB,result:result||'ERROR',code,states,transitions,steps,exit:p.status,signal:p.signal}));
}
try {
  for (const family of ['ring','bug','flags']) {
    const finite=family==='flags';
    const formats=finite?['v5','v6']:['v5','v6','dpp'];
    const sizes=smoke?[4]:finite?[6,8,10,12,14,16]:[4,16,64,128,256,512];
    for (const n of sizes) for (let t=0;t<(smoke?1:3);t++)
      for(let i=0;i<formats.length;i++) run(family,n,formats[(i+t)%formats.length],t+1);
  }
} finally {fs.rmSync(temp,{recursive:true,force:true});}

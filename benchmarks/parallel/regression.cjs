'use strict';
const {run}=require('./run.cjs');
const reference=require('./reference.json');
function index(rows) {
  const byId=new Map();
  for(const r of rows) {
    const id=r.name+'/'+r.mode;
    if(!r.name || !r.mode || byId.has(id) || !['PROVED','FAILS'].includes(r.result) ||
       ![r.states,r.transitions].every(n=>Number.isSafeInteger(n)&&n>=0) ||
       !Number.isFinite(r.medianMs) || r.medianMs<0) throw Error('Invalid regression row '+id);
    byId.set(id,r);
  }
  if(!byId.size) throw Error('Empty benchmark');
  return byId;
}
function check(baseline,current,strict=false) {
  const remaining=index(current.rows), failures=[], warnings=[];
  for(const [id,b] of index(baseline.rows)) {
    const r=remaining.get(id);
    if(!r) { failures.push(id+' missing'); continue; }
    remaining.delete(id);
    if(r.result!==b.result) failures.push(id+' verdict changed');
    for(const k of ['states','transitions']) {
      if(r[k]>b[k]) failures.push(id+' '+k+' '+b[k]+' -> '+r[k]);
    }
    if(r.medianMs>Math.max(b.medianMs*2,b.medianMs+1))
      (strict?failures:warnings).push(id+' ms '+b.medianMs+' -> '+r.medianMs);
  }
  for(const id of remaining.keys()) failures.push(id+' missing baseline');
  return {failures,warnings};
}
if(require.main===module) {
  const current=run(reference.rounds);
  const report=check(reference,current,process.argv.includes('--strict-time'));
  console.log(JSON.stringify({...current,...report},null,2));
  for(const line of report.warnings) console.error('Timing warning',line);
  for(const line of report.failures) console.error('Regression',line);
  if(report.failures.length) process.exitCode=1;
}
module.exports={check};

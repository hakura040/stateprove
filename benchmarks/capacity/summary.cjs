'use strict';
const fs = require('node:fs');
const assert = require('node:assert/strict');
function summarize(text) {
  const groups = new Map();
  for (const line of text.trim().split(/\r?\n/)) {
    const sample=JSON.parse(line);
    const {family,n,format,trial,result,steps,states,transitions,ms,peakKiB,exit}=sample;
    const finite=family==='flags';
    assert.ok(['ring','bug','flags'].includes(family));
    assert.ok((finite?[6,8,10,12,14,16]:[4,16,64,128,256,512]).includes(n));
    assert.ok((finite?['v5','v6']:['v5','v6','dpp']).includes(format));
    assert.ok([1,2,3].includes(trial) && Number.isFinite(ms) && ms>0);
    if (result==='TIMEOUT') assert.equal(sample.signal,'SIGKILL');
    else assert.ok(Number.isFinite(peakKiB) && peakKiB>0);
    const expected=finite?'EXHAUSTED':family==='bug'?'FAILS':'PROVED';
    if (result===expected) {
      assert.equal(exit,result==='FAILS'?1:0);
      if (finite) {
        assert.equal(states,2**n);
        assert.equal(transitions,n*2**n);
      }
      if (result==='FAILS') assert.equal(steps,n);
    } else assert.ok(['UNKNOWN','TIMEOUT','NOT_SUPPORTED'].includes(result),line);
    const key=[family,n,format].join('/');
    if (!groups.has(key)) groups.set(key,[]);
    const group=groups.get(key);
    assert.ok(!group.some(x=>x.trial===trial));
    group.push(sample);
  }
  assert.equal(groups.size,48);
  return [...groups.values()].map(samples=>{
    assert.equal(samples.length,3);
    const {family,n,format}=samples[0];
    const times=samples.map(x=>x.ms).sort((a,b)=>a-b);
    const peak=samples.every(x=>x.peakKiB)?Math.ceil(Math.max(...samples.map(x=>x.peakKiB))/1024):null;
    const outcomes=samples.map(x=>x.result);
    const ok=samples.every(x=>['PROVED','FAILS','EXHAUSTED'].includes(x.result));
    return {family,n,format,ok,outcome:[...new Set(outcomes)].map(x=>x+' ×'+outcomes.filter(y=>x===y).length).join(' / '),median:times[1],max:times[2],peak};
  });
}
module.exports=summarize;
if(require.main===module) console.table(summarize(fs.readFileSync(process.argv[2]||__dirname+'/samples.jsonl','utf8')));

'use strict';
const assert=require('node:assert/strict');
const x=require('xstate-v6');
const {exploreReplicas}=require('@stateprove/xstate/v6.cjs');
const child={initial:'waiting',states:{waiting:{on:{ACK:{target:'done'}}},done:{}}};
console.log('# XState v6 replica comparison\n');
console.log('Node '+process.version+' '+process.platform+' '+process.arch+'. Median ms of three runs after warmup, including model construction.\n');
console.log('| Children | Full states | Reduced states | Full edges | Reduced edges | Full ms | Reduced ms |');
console.log('|---:|---:|---:|---:|---:|---:|---:|');
for (const count of [6,8,10,16,32,64]) {
  const times=[[],[]],results=[];
  for (let i=0;i<4;i++) for (const mode of i%2?[1,0]:[0,1]) {
    if (!mode && count>10) continue;
    const options={count,child,events:['ACK'],maxStates:2048,symmetry:!!mode,
      invariant:c=>c.waiting+c.done===count};
    const start=performance.now();
    const result=exploreReplicas(x,options);
    if (i) times[mode].push(performance.now()-start);
    assert.equal(result.result,'EXHAUSTED');
    assert.equal(result.states,mode?count+1:2**count);
    assert.equal(result.transitions,mode?count:count*2**(count-1));
    results[mode]=result;
  }
  const [full,reduced]=results;
  const median=a=>a.length?a.sort((a,b)=>a-b)[1].toFixed(2):'—';
  console.log('| '+[count,full?.states??'—',reduced.states,full?.transitions??'—',
    reduced.transitions,...times.map(median)].join(' | ')+' |');
}

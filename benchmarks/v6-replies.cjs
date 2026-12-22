'use strict';
// N buyers request two units and the parent answers each sender.
// Fresh process per cell: node benchmarks/v6-replies.cjs <full|replicas> <n>
const x=require('xstate-v6'),{exploreReplicas}=require('@stateprove/xstate/v6.cjs');
const [mode,size]=process.argv.slice(2),n=Number(size);
if (!['full','replicas'].includes(mode) || !Number.isInteger(n) || n<1 || n>32 || (mode==='full' && n>9))
  throw Error('Expected full 1..9 or replicas 1..32');
const start=performance.now();
const r=exploreReplicas(x,{count:n,events:['ASK'],symmetry:mode==='replicas',maxStates:100000,maxFrontier:100000,
  child:{initial:'idle',states:{idle:{on:{ASK:{target:'waiting',send:'TAKE'}}},
    waiting:{on:{GRANT:{target:'held'},DENY:{target:'refused'}}},held:{},refused:{}}},
  parent:{context:{units:2},replies:['GRANT','DENY'],on:{TAKE:{
    update:c=>({units:Math.max(0,c.units-1)}),reply:c=>c.units>0?'GRANT':'DENY'}}},
  invariant:(counts,c)=>counts.held+c.units===2});
const ms=performance.now()-start;
if (r.result!=='EXHAUSTED') throw Error(JSON.stringify(r));
console.log(JSON.stringify({mode,n,states:r.states,edges:r.transitions,frontier:r.peakFrontier,ms:+ms.toFixed(2),
  peakRssMiB:+(process.resourceUsage().maxRSS/1024).toFixed(1)}));

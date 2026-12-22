'use strict';
// N buyers ask for two units, may cancel, and give a late GRANT back once.
// Fresh process per cell:
// node benchmarks/v6-reply-faults.cjs <n> <duplicates> <losses> [full]
const x=require('xstate-v6'),{exploreReplicas}=require('@stateprove/xstate/v6.cjs');
const [size,dup,lose,search]=process.argv.slice(2),[n,duplicateReplies,lostReplies]=[size,dup,lose].map(Number);
if (!Number.isInteger(n) || n<1 || n>8 || ![duplicateReplies,lostReplies].every(k=>Number.isInteger(k) && k>=0 && k<=4) ||
  (search!==undefined && (search!=='full' || n>3))) throw Error('Expected 1..8, two budgets 0..4 and optionally full (up to 3)');
const start=performance.now();
const r=exploreReplicas(x,{count:n,replyDelivery:'unordered',duplicateReplies,lostReplies,awaiting:['waiting'],events:['ASK','CANCEL'],
  symmetry:!search,maxStates:200000,maxFrontier:200000,
  child:{initial:'idle',states:{idle:{on:{ASK:{target:'waiting',send:'TAKE'}}},
    waiting:{on:{GRANT:{target:'held'},DENY:{target:'refused'},CANCEL:{target:'cancelled'}}},held:{},refused:{},returned:{},
    cancelled:{on:{GRANT:{target:'returned',send:'RETURN'}}}}},
  parent:{context:{units:2},replies:['GRANT','DENY'],on:{RETURN:c=>({units:c.units+1}),
    TAKE:{update:c=>({units:Math.max(0,c.units-1)}),reply:c=>c.units>0?'GRANT':'DENY'}}},
  invariant:(counts,c,f)=>counts.held+c.units+f.GRANT<=2});
const ms=performance.now()-start;
if (r.result!=='EXHAUSTED') throw Error(JSON.stringify(r));
console.log(JSON.stringify({n,duplicateReplies,lostReplies,search:search?'full':'reduced',states:r.states,edges:r.transitions,
  ms:+ms.toFixed(2),peakRssMiB:+(process.resourceUsage().maxRSS/1024).toFixed(1)}));

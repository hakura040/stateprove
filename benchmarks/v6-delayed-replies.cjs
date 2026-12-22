'use strict';
// N buyers ask for two units and may cancel before the answer arrives.
// Fresh process per cell:
// node benchmarks/v6-delayed-replies.cjs <immediate|ordered|unordered> <n> [full]
const x=require('xstate-v6'),{exploreReplicas}=require('@stateprove/xstate/v6.cjs');
const [mode,size,search]=process.argv.slice(2),n=Number(size);
if (!['immediate','ordered','unordered'].includes(mode) || !Number.isInteger(n) || n<1 || n>12 ||
  (search!==undefined && (search!=='full' || n>4))) throw Error('Expected a mode, 1..12 and optionally full (up to 4)');
const start=performance.now();
const r=exploreReplicas(x,{count:n,replyDelivery:mode,events:['ASK','CANCEL'],symmetry:!search,maxStates:200000,maxFrontier:200000,
  child:{initial:'idle',states:{idle:{on:{ASK:{target:'waiting',send:'TAKE'}}},
    waiting:{on:{GRANT:{target:'held'},DENY:{target:'refused'},CANCEL:{target:'cancelled'}}},held:{},refused:{},
    // An immediate answer never meets a cancelled child, and may not send.
    cancelled:mode==='immediate'?{}:{on:{GRANT:{target:'cancelled',send:'RETURN'}}}}},
  parent:{context:{units:2},replies:['GRANT','DENY'],on:{RETURN:c=>({units:c.units+1}),
    TAKE:{update:c=>({units:Math.max(0,c.units-1)}),reply:c=>c.units>0?'GRANT':'DENY'}}},
  invariant:(counts,c,f)=>counts.held+c.units+(f?f.GRANT:0)===2});
const ms=performance.now()-start;
if (r.result!=='EXHAUSTED') throw Error(JSON.stringify(r));
console.log(JSON.stringify({mode,n,search:search?'full':'reduced',states:r.states,edges:r.transitions,frontier:r.peakFrontier,
  ms:+ms.toFixed(2),peakRssMiB:+(process.resourceUsage().maxRSS/1024).toFixed(1)}));

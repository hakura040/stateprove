'use strict';
// Clients notify a ledger. Each child has its own state, so step
// reuse never hits (benchmarks/v6-safe-frontier.cjs clients). Compare that
// exploreSystem search with exploreReplicas and a parent. Run each cell in a
// fresh process: node benchmarks/v6-population.cjs <system|replicas|full> <n>
const x=require('xstate-v6'),v=require('@stateprove/xstate/v6.cjs');
const {fixture}=require('./v6-safe-frontier.cjs');
function measure(mode,n) {
  if (!['system','replicas','full'].includes(mode) || !Number.isInteger(n) || n<1 || n>18) throw Error('Expected <system|replicas|full> 1..18');
  let calls=0;
  const runtime={...x,systemTransition(...a){calls++;return x.systemTransition(...a);}};
  const start=performance.now();
  let r;
  if (mode==='system') { const {model,options}=fixture('clients',n); r=v.exploreSystem(runtime,model,options); }
  else r=v.exploreReplicas(runtime,{count:n,events:['SEND'],symmetry:mode==='replicas',maxStates:2**n+1,maxFrontier:2**n,
    child:{initial:'ready',states:{ready:{on:{SEND:{target:'sent',send:'TAKE'}}},sent:{}}},
    parent:{context:{units:n,refunded:false},on:{TAKE:c=>({...c,units:c.units-1})}},
    invariant:(counts,c)=>c.units===counts.ready});
  const ms=performance.now()-start;
  const states=mode==='replicas'?n+1:2**n, edges=mode==='replicas'?n:n*2**(n-1);
  if (r.result!=='EXHAUSTED' || r.states!==states || r.transitions!==edges) throw Error(JSON.stringify(r));
  return {mode,n,states:r.states,edges:r.transitions,frontier:r.peakFrontier,calls,ms:+ms.toFixed(2),peakRssMiB:+(process.resourceUsage().maxRSS/1024).toFixed(1)};
}
module.exports={measure};
if (require.main===module) console.log(JSON.stringify(measure(process.argv[2],Number(process.argv[3]))));

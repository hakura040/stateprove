'use strict';
const {DeliveryPlanMachine}=require('./v6-plan-machine.cjs');
const {keyFactory}=require('./v6-key.cjs');
const {prerequisites}=require('./v6-delivery.cjs');

// Compare scheduler subsets only. These estimates exclude actor state,
// ordering constraints and sleep sets. No user transitions run here.
function estimate(options) {
  if (options.maxFrontier!==undefined) return {reason:'FRONTIER_BUDGET'};
  const {deliveries:d,events}=options;
  if (!Array.isArray(events) || events.length || !Array.isArray(d) ||
      options.untilMs!==undefined || options.tickMs!==undefined ||
      options.fairness!==undefined || options.responses!==undefined ||
      options.requireDelivery || options.symmetry===false)
    return {reason:'GENERAL_INPUT'};
  const binding=require('./v6-binding.cjs');
  const dynamic=d.some(binding.deferred);
  if (dynamic && d.length<5) return {reason:'DYNAMIC_BINDING'};
  if (d.length<5) return {reason:'SMALL_BATCH',deliveries:d.length};
  if (d.length>52) return {reason:'ESTIMATE_LIMIT',deliveries:d.length};
  const key=keyFactory(), groups=new Map(), enabled=new Set(), order=prerequisites(dynamic?binding.schedule(d):d);
  for (const [i,item] of d.entries()) {
    const id=order?.referenced.has(i)?i:key([item.address,item.incarnation,item.event,item.bindAfter,item.bindOn,item.childPath]);
    if (!order?.before[i].length) enabled.add(id);
    groups.set(id,(groups.get(id)??0)+1);
  }
  const subsets=2**d.length;
  const grouped=[...groups.values()].reduce((n,count)=>n*(count+1),1);
  // k initial representatives require k(k-1)/2 pairs, each checked
  // in both orders. Discount reduction when BFS fits the subset budget.
  const width=enabled.size;
  const pairs=width*(width-1)/2;
  const costFactor=1+2*pairs/Math.max(1,width);
  const reason=grouped*2>subsets?'LOW_SAVINGS':
    subsets<=(options.maxStates??1000) && grouped*costFactor>subsets?
      'HIGH_PAIR_COST':'DUPLICATE_BATCH';
  return {deliveries:d.length,classes:groups.size,subsets,grouped,width,pairs,reason};
}

function autoSearch(options,breadth,reduce,confirm,probe) {
  let estimateInfo;
  try { estimateInfo=reduce?estimate(options):{reason:'SINGLE_MACHINE'}; }
  catch { estimateInfo={reason:'INVALID_BATCH'}; }
  const machine=new DeliveryPlanMachine();
  machine.start();
  machine.dispatch('PLAN',{reduce:estimateInfo.reason==='DUPLICATE_BATCH'});
  const attempts=[];
  let result;
  let sample;
  if (machine.state==='Probe') {
    sample=probe?.();
    const hit=!!sample?.witness && confirm(sample.witness.trace);
    machine.dispatch('PROBED',{hit});
    if (machine.state==='Done') {
      result=sample.witness;
      attempts.push({method:'shallow',states:result.states,transitions:result.transitions});
    }
  }
  if (machine.state==='Reduced') {
    result=sample?.witness ? {result:'UNKNOWN',reason:'REPLAY_MISMATCH'} : reduce(sample);
    let retryReason;
    if (result.result==='UNKNOWN') retryReason=result.code??result.reason;
    else if (result.result==='FAILS' && !confirm(result.trace)) retryReason='REPLAY_MISMATCH';
    attempts.push({method:'por-symmetry',probed:sample?.checked??0,states:result.states,transitions:result.transitions,
      diamonds:result.diamonds,independent:result.independent,symmetric:result.symmetric,retryReason});
    machine.dispatch('RESULT',{retry:result.result==='UNKNOWN' || !!retryReason});
    if (result.result==='FAILS' && !result.code) result.code='INVARIANT_VIOLATION';
  }
  if (machine.state==='Breadth') {
    result=breadth();
    attempts.push({method:'bfs',states:result.states,transitions:result.transitions});
    machine.dispatch('RESULT',{retry:false});
  }
  if (machine.state!=='Done') throw Error('INVALID_DELIVERY_PLAN');
  return {...result,selection:{...estimateInfo,method:attempts.at(-1).method,
    restarted:machine.v.retried,attempts}};
}
module.exports={autoSearch};

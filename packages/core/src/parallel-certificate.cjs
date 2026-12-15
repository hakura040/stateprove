'use strict';
const { proveParallel } = require('./parallel-proof.cjs');
const { checkParallelCertificate } = require('./check-parallel.cjs');

// Reconstruct an explicit inductive set even when the producer used POR,
// IC3 or a quotient. Never infer closure from a reduced visited set.
function certifyParallel(machines,options,claim=proveParallel(machines,options)) {
  const unknown=code=>({result:'UNKNOWN',code});
  const limit=options.maxCertificateStates ?? 100000;
  if (!Number.isSafeInteger(limit) || limit<1) throw new TypeError('Invalid certificate limit');
  let certificate;
  if (claim.result==='FAILS') {
    const {code,index,trace}=claim;
    certificate={version:1,result:'FAILS',code,index,trace};
  } else if (claim.result==='PROVED') {
    const {labels,models}=require('./parallel-proof.cjs').validate(machines,options);
    const invariant=[machines.map(m=>m.initial)];
    const seen=new Set([JSON.stringify(invariant[0])]);
    for (const state of invariant) {
      for (const [event,users] of labels) {
        if (!users.every(i=>models[i].edges.get(event).has(state[i]))) continue;
        const next=state.slice();
        for (const i of users) next[i]=models[i].edges.get(event).get(state[i]);
        const key=JSON.stringify(next);
        if (seen.has(key)) continue;
        if (seen.size>=limit) return unknown('CERTIFICATE_LIMIT');
        seen.add(key);
        invariant.push(next);
      }
    }
    certificate={version:1,result:'PROVED',invariant};
  } else return unknown('INCONCLUSIVE_CLAIM');
  const check=checkParallelCertificate(machines,options,certificate);
  return check.valid ? {result:check.result,code:'CERTIFIED',certificate} : unknown('CERTIFICATE_REJECTED');
}
module.exports={certifyParallel,checkParallelCertificate};

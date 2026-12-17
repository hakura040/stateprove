'use strict';
const {createMachine} = require('xstate');
const {proveParallelXState} = require('@stateprove/xstate');
function workers(n) {
  return Array.from({length:n},(_,i)=>createMachine({id:'w'+i,initial:'idle',states:{
    idle:{on:{['prepare'+i]:'ready'}},ready:{on:Object.fromEntries(Array.from({length:n},(_,j)=>j).filter(j=>i!==j).map(j=>['pair'+Math.min(i,j)+'_'+Math.max(i,j),'done']))},done:{}
  }}));
}
module.exports = workers;
if(require.main===module) for(const n of [6,8,10]) {
  const ms=workers(n);
  for(const checkDeadlock of [true,false]) {
    const forbidden=[Object.fromEntries(ms.map((m,i)=>[m.id, 'done']))];
    const opts=checkDeadlock?{checkDeadlock}:{forbidden};
    const start=performance.now();
    const r=proveParallelXState(ms,{...opts,portfolio:true,maxStates:128});
    console.log(JSON.stringify({n,checkDeadlock,result:r.result,code:r.code,states:r.states,steps:r.replay?.length,
      reason:r.attempts[0].reason,ms:+(performance.now()-start).toFixed(2)}));
  }
}

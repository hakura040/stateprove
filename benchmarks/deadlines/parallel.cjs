'use strict';
const core=require('../../packages/core');
const assert=require('node:assert/strict');
function protocol(n,bug,partial=false) {
  const machines=Array.from({length:n},(_,i)=>{
    const events=['prepare'+i,'commit','finish'];
    const transitions=[{from:'ready',event:'commit',to:'committed'},
      {from:'committed',event:'finish',to:'done'}];
    if(bug||i!==0) transitions.push({from:'idle',event:'prepare'+i,to:'ready'});
    if(partial && i===0) {events.pop();transitions.splice(1,1);}
    return {id:'m'+i,initial:'idle',states:['idle','ready','committed','done'],events,transitions};
  });
  return [machines,{forbidden:[{m1:'done'}],maxStates:4096,timeoutMs:3000}];
}
function replay(machines,trace) {
  const states=machines.map(m=>m.initial);
  for(const event of trace) {
    assert.ok(machines.some(m=>m.events.includes(event)));
    machines.forEach((m,i)=>{
      if(!m.events.includes(event)) return;
      const edge=m.transitions.find(t=>t.from===states[i]&&t.event===event);
      assert.ok(edge);
      states[i]=edge.to;
    });
  }
  assert.equal(states[1],'done');
}
if(require.main===module) {
  const baseline=require('../../packages/core/src/parallel-search.cjs').portfolio(core.proveParallelIC3);
  for(let i=0;i<3;i++) for(const partial of [false,true]) for(const bug of [true,false]) {
    for(const mode of i%2?['auto','baseline']:['baseline','auto']) {
      const args=protocol(10,bug,partial);
      const start=performance.now();
      const r=(mode==='auto'?core.proveParallelAuto:baseline)(...args);
      const ms=+(performance.now()-start).toFixed(2);
      console.log(JSON.stringify({partial,bug,mode,ms,result:r.result,attempts:r.attempts.map(a=>a.method),steps:r.trace?.length}));
      if(r.result==='FAILS') replay(args[0],r.trace);
      if(mode==='auto'||r.result!=='UNKNOWN') assert.equal(r.result,bug?'FAILS':'PROVED');
    }
  }
}
module.exports={protocol,replay};

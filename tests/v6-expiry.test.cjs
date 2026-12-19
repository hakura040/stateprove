'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const v=require('@stateprove/xstate/v6.cjs');
const {reservation}=require('../examples/v6/expiry.cjs');

function witness({runtime,model,options,actorInvariant}) {
  const r=v.exploreSystem(runtime,model,options);
  assert.equal(r.result,'FAILS',r.reason);
  assert.deepEqual(v.replay(runtime,model,options,r.trace,{system:true,actorInvariant}),
    {confirmed:true,mode:'ACTOR',step:r.trace.length});
  return r.trace;
}
for (const [fault,ids] of Object.entries({
  missingRefund:[0],lateShip:[0],doubleRefund:[0,1],doubleRelease:[2]
})) test('reservation deadline reproduces '+fault,()=>{
  const trace=witness(reservation({fault}));
  assert.deepEqual(trace.slice(0,2),[{kind:'advance',time:5},{kind:'advance',time:10}]);
  assert.deepEqual(trace.slice(2).map(op=>op.delivery),ids);
});

for (const paymentAt of [5,10,15]) test('correct compensation at '+paymentAt+'ms',()=>{
  const fixture=reservation({fault:null,paymentAt});
  const {runtime,model,options}=fixture;
  const r=v.exploreSystem(runtime,model,options);
  assert.equal(r.result,'BOUNDED',r.reason);
  assert.equal(r.untilMs,15);
  // Exercise a schedule including duplicate callbacks from both children, even
  // though the normal safety check also permits missing callbacks.
  const order=paymentAt===15?[2,3,0,1]:[0,1,2,3];
  const [s]=runtime.initialSystemTransition(model);
  const steps=[];
  for (const time of [5,10,15]) {
    steps.push({kind:'advance',time});
    for (const delivery of order) {
      const {address,incarnation,event,notBeforeMs}=options.deliveries[delivery];
      if (notBeforeMs===time) steps.push({kind:'send',address,incarnation,event,delivery});
    }
  }
  const expired=paymentAt>=10;
  const expected={paid:true,shipped:!expired,releases:Number(expired),refunds:Number(expired)};
  const clock=new runtime.SimulatedClock();
  const probe=runtime.createActor(model.root,{clock});
  probe.start();
  try {
    for (const op of steps) {
      if (op.kind==='advance') clock.set(op.time);
      else {
        const name=Object.keys(s.actors[s.root].snapshot.children).find(k=>
          s.actors[s.root].snapshot.children[k]['@actor']===op.address);
        probe.getSnapshot().children[name].send(op.event);
      }
    }
    assert.deepEqual(probe.getSnapshot().context,expected);
  } finally { probe.stop(); }
});

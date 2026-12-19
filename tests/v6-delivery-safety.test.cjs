'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const v=require('@stateprove/xstate/v6.cjs');
const {runtime:x,model,options:o}=require('../examples/v6/delivery-race.cjs');
const {runV6}=require('../packages/cli/src/v6.cjs');
const runs=[v.exploreSystem,v.reduceDeliveries];
test('closing the parent strands two acknowledgements, optional inputs remain optional',()=>{
  const r=v.exploreSystem(x,model,o);
  assert.equal(r.code,'UNDELIVERABLE');
  assert.deepEqual(r.trace.map(op=>op.event.type),['CLOSE']);
  assert.deepEqual(r.blocked.map(b=>[b.address,b.status]),[['checkout/payment','stopped'],['checkout/stock','stopped']]);
  for (const run of runs) {
    assert.equal(run(x,model,{...o,requireDelivery:false}).result,'EXHAUSTED');
    assert.equal(run(x,model,{...o,requireDelivery:undefined}).result,'EXHAUSTED');
    assert.equal(run(x,model,{...o,maxDepth:0}).result,'UNKNOWN');
    assert.equal(run(x,model,{...o,deliveries:[]}).reason,'DELIVERIES_REQUIRED');
    assert.equal(run(x,model,{...o,requireDelivery:1}).reason,'INVALID_DELIVERY_POLICY');
  }
  assert.equal(v.ctl(x,model,{...o,system:true},true).reason,'DELIVERY_SAFETY_ONLY');
});
test('full and reduced searches replay every ordering including duplicate acknowledgements',()=>{
  const [a,b,c]=o.deliveries;
  for(const deliveries of [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,b,a],[c,a,b],[a,a,b,c],[a,b]]) {
    for(const symmetry of [false,true]) for(const run of runs) {
      const opts={...o,deliveries,symmetry};
      const r=run(x,model,opts);
      assert.equal(r.result,deliveries.includes(c)?'FAILS':'EXHAUSTED');
      if(!r.trace) continue;
      const replay=v.replay(x,model,opts,JSON.parse(JSON.stringify(r.trace)),{system:true});
      assert.equal(replay.confirmed,true);
      assert.equal(replay.mode,'MODEL');
      assert.equal(replay.code,'UNDELIVERABLE');
      assert.deepEqual(replay.blocked,r.blocked);
      const short=v.minimize(x,model,opts,r.trace,{system:true});
      assert.equal(short.trace.length,1);
      assert.equal(short.trace[0].event.type,'CLOSE');
      assert.equal(short.confirmation.blocked.length,deliveries.length-1);
    }
  }
});
test('a replacement at the same address does not receive the old input',()=>{
  const child=x.createMachine({id:'c',initial:'idle',states:{idle:{}}});
  const invoke=[{id:'child',src:child}];
  for (const stable of [true,false]) {
    const root=x.createMachine({id:'parent',initial:'a',...(stable?{invoke}:{}),
      states:{a:{...(!stable?{invoke}:{}),on:{NEXT:{target:'b'}}},b:stable?{}:{invoke}}});
    const [s]=x.initialSystemTransition({root});
    const deliveries=Object.entries(s.actors).map(([address,a])=>({
      address,incarnation:a.incarnation,event:{type:'NEXT'}
    }));
    for (const run of runs) {
      const r=run(x,{root},{...o,deliveries});
      assert.equal(r.result,stable?'EXHAUSTED':'FAILS');
      if(!stable) {
        assert.equal(r.blocked[0].reason,'REPLACED');
        assert.equal(r.blocked[0].status,'active');
      }
    }
  }
});
test('CLI scopes include the delivery policy and payload and verify the violation after serialization',()=>{
  function check(options) {
    let output='';
    const config={runtime:x,model,system:true,options};
    const status=runV6(['example.cjs'],{stdout:{write:s=>{output+=s;}}},{config});
    const r=JSON.parse(output);
    assert.equal(status,options.requireDelivery?1:0);
    return r;
  }
  const r=check(o);
  assert.equal(r.confirmation.confirmed,true);
  assert.deepEqual(r.confirmation.blocked,r.blocked);
  assert.notEqual(r.scope.assumptions,check({...o,requireDelivery:false}).scope.assumptions);
  const deliveries=o.deliveries.map(d=>({...d,event:{...d.event,amount:42}}));
  assert.notEqual(r.scope.assumptions,check({...o,deliveries}).scope.assumptions);
});
test('minimization cannot trade an invariant violation for an undeliverable input',()=>{
  const opts={...o,invariant:s=>s.actors.checkout.snapshot.value!=='closed' ||
    s.actors['checkout/payment'].snapshot.value!=='received'};
  const steps=[0,2].map(delivery=>({kind:'send',...o.deliveries[delivery],delivery}));
  const r=v.minimize(x,model,opts,steps,{system:true});
  assert.equal(r.result,'FAILS');
  assert.deepEqual(r.trace,steps);
  assert.equal(r.confirmation.blocked,undefined);
});

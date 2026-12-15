'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const {createMachine,fromPromise}=require('xstate');
const {proveXStateNetwork:prove}=require('@stateprove/xstate');
const events=[{type:'START'},{type:'STOP'}];
const job={id:'job',machine:require('../examples/xstate-actors.cjs'),actorSystem:true,events};
const gate={id:'gate',events,machine:createMachine({initial:'idle',states:{
  idle:{on:{START:'running'}},running:{on:{STOP:'idle'}}
}})};
test('symbolic composition of invoked child, message reply and shared gate',()=>{
  const safe=prove([job,gate],{forbidden:[{job:'active.accepted',gate:'idle'}]});
  assert.equal(safe.code,'IC3_INDUCTIVE',safe.message);
  const bad=prove([job,gate],{forbidden:[{job:s=>s.children.job?.value==='busy',gate:'running'}]});
  assert.equal(bad.result,'FAILS',bad.message);
  assert.deepEqual(bad.replay[1].job.action.messages.map(m=>m.type),['START','PING','ACK']);
  assert.equal(prove([job,gate],{maxLocalStates:1,forbidden:[{gate:'idle'}]}).result,'UNKNOWN');
});
test('promise responses stay private and no real service is invoked',()=>{
  let calls=0;
  const machine=createMachine({initial:'waiting',states:{
    waiting:{invoke:{id:'req',src:'remote',onDone:'ok',onError:'failed'}},ok:{},failed:{}
  }}).provide({actors:{remote:fromPromise(async()=>{calls++;})}});
  const make=id=>({id,machine,events:[],invokeOutcomes:{req:[{output:true},{error:'oops'}]}});
  const options={forbidden:[{a:'ok',b:'waiting'}]};
  const r=prove([make('a'),make('b')],options);
  assert.equal(r.result,'FAILS',r.message);
  assert.equal(r.replay[1].a.action.event.actorId,'req');
  assert.equal(r.replay[1].b.action,null);
  assert.equal(prove([{...make('a'),invokeOutcomes:{}}],{forbidden:[{a:'ok'}]}).result,'UNKNOWN');
  assert.equal(calls,0);
});

const timer=(id,delay)=>({id,events:[],machine:createMachine({initial:'waiting',states:{
  waiting:{after:{[delay]:'done'}},done:{type:'final'}
}})});
test('one shared tick fires all simultaneous after timers and completed participants stutter',()=>{
  const opts={timeStepMs:5,forbidden:[{a:'done',b:'waiting'}]};
  const safe=prove([timer('a',10),timer('b',10)],opts);
  assert.equal(safe.result,'PROVED',safe.message);
  const r=prove([timer('a',5),timer('b',15)],{...opts,forbidden:[{a:'done',b:'done'}]});
  assert.equal(r.result,'FAILS',r.message);
  assert.deepEqual(r.elapsedMs,[0,5,10,15]);
  assert.equal(r.replay[2].a.action,null);
  assert.equal(r.replay[3].b.action.fired.length,1);
  assert.equal(prove([timer('a',7)],{timeStepMs:5,forbidden:[{a:'done'}]}).result,'UNKNOWN');
});
test('an urgent completion blocks the global tick until the outcome arrives',()=>{
  const task={id:'req',machine:createMachine({initial:'wait',states:{
    wait:{invoke:{id:'work',src:'worker',onDone:'ready'}},ready:{}
  }}),events:[],invokeOutcomes:{work:[{output:1}]},invokeDelayMs:{work:{min:5,max:10}}};
  const parts=[task,timer('clock',15)];
  const r=prove(parts,{timeStepMs:5,forbidden:[{req:'wait',clock:'done'}]});
  assert.equal(r.result,'PROVED',r.message);
  const bad=prove(parts,{timeStepMs:5,engine:'finite',forbidden:[{req:'ready',clock:'waiting'}]});
  assert.equal(bad.result,'FAILS',bad.message);
  assert.equal(bad.elapsedMs.at(-1),5);
});

test('network starvation depends on enabledness in all participants',()=>{
  const client={id:'client',events:[{type:'serve'}],machine:createMachine({
    initial:'wait',states:{wait:{on:{serve:'served'}},served:{}}
  })};
  function server(toggle) {
    return {id:'server',events:[{type:'serve'},{type:'skip'}],machine:createMachine({
      initial:'up',states:{up:{on:{serve:'up',skip:toggle?'down':'up'}},down:{on:{skip:'up'}}}
    })};
  }
  const response={from:{client:'wait'},to:{client:'served'}};
  const run=(toggle,extra={})=>prove([client,server(toggle)],{liveness:{...response,...extra}});
  const bad=run(false);
  assert.equal(bad.code,'RESPONSE_CYCLE',bad.message);
  assert.equal(bad.replay.at(-1).server.action.event.type,'skip');
  assert.equal(bad.cycleStart,0);
  assert.equal(run(false,{weakFairness:['serve']}).result,'PROVED');
  assert.equal(run(true,{weakFairness:['serve']}).result,'FAILS');
  assert.equal(run(true,{strongFairness:['serve']}).result,'PROVED');
  assert.equal(prove([client,server(true)],{maxStates:1,liveness:response}).result,'UNKNOWN');
  assert.throws(()=>run(true,{weakFairness:['unknown']}));
});
test('missing responses, vacuous triggers and fair time progression',()=>{
  const p={id:'p',events:[{type:'stop'}],machine:createMachine({
    initial:'a',states:{a:{on:{stop:'b'}},b:{},c:{}}
  })};
  assert.equal(prove([p],{liveness:{to:{p:'c'}}}).code,'RESPONSE_MISSING');
  assert.equal(prove([p],{liveness:{from:{p:'c'},to:{p:'a'}}}).code,'UNREACHABLE_TRIGGER');
  const loop={id:'loop',events:[{type:'spin'}],machine:createMachine({
    initial:'on',states:{on:{on:{spin:'on'}}}
  })};
  const parts=[loop,timer('t',10)];
  const property={to:{t:'done'}};
  assert.equal(prove(parts,{timeStepMs:5,liveness:property}).code,'RESPONSE_CYCLE');
  assert.equal(prove(parts,{timeStepMs:5,liveness:{...property,weakFairness:['$time']}}).result,'PROVED');
});
test('silent invocation cannot be promoted to a guaranteed response',()=>{
  const task={id:'p',events:[],invokeOutcomes:{service:[{never:true},{output:1}]},
    machine:createMachine({initial:'a',states:{a:{invoke:{id:'service',src:'api',onDone:'b'}},b:{}}})};
  assert.equal(prove([task],{liveness:{to:{p:'b'}}}).code,'UNMODELED_STALL');
});

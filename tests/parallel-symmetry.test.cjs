'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const {proveParallelXState} = require('@stateprove/xstate');
const workers = require('../benchmarks/parallel-symmetry/run.cjs');
const auto = {portfolio:true,maxStates:128};
const allDone = ms => [Object.fromEntries(ms.map(m=>[m.id,'done']))];

for (const n of [5,6,7,8,10]) {
  test('checked permutation matches the explicit paired product for '+n+' workers',()=>{
    const ms=workers(n);
    for (const opts of [{checkDeadlock:true},{forbidden:allDone(ms)}]) {
      const ref=proveParallelXState(ms,{...opts,decompose:false,maxStates:100000});
      const r=proveParallelXState(ms,{...opts,...auto});
      assert.equal(r.attempts[0].reason,'checked-permutation');
      assert.notEqual(ref.result,'UNKNOWN');
      assert.equal(r.result,ref.result);
      assert.equal(r.code,ref.code);
      assert.ok(r.states < ref.states);
      if(r.result==='FAILS') {
        assert.equal(r.replay.length,r.trace.length+1);
        assert.equal(r.trace.length,ref.trace.length);
        const values=Object.values(r.replay.at(-1).states);
        assert.equal(values.filter(s=>s==='done').length,n-n%2);
        assert.equal(values.filter(s=>s==='ready').length,n%2);
      }
    }
  });
}

test('asymmetric properties, explicit choices and small limits keep their semantics',()=>{
  const ms=workers(6);
  const asymmetric=proveParallelXState(ms,{...auto,forbidden:[{w0:'ready'}]});
  assert.notEqual(asymmetric.attempts[0].reason,'checked-permutation');
  assert.equal(asymmetric.replay.at(-1).states.w0,'ready');
  const forced=proveParallelXState(ms,{...auto,checkDeadlock:true,por:false});
  assert.equal(forced.attempts[0].reason,'finite-options');
  const tiny=proveParallelXState(ms,{...auto,checkDeadlock:true,maxStates:1});
  assert.equal(tiny.result,'UNKNOWN');
  assert.equal(tiny.code,'STATE_LIMIT');
});

test('an asymmetric pair rule falls back even for a symmetric property',()=>{
  const {createMachine}=require('xstate');
  const ms=workers(6);
  const config=ms[0].config;
  const ready=config.states.ready;
  ms[0]=createMachine({...config,states:{...config.states,ready:{
    ...ready,on:{...ready.on,pair0_1:'idle'}
  }}});
  const opts={checkDeadlock:true};
  const r=proveParallelXState(ms,{...auto,...opts});
  const ref=proveParallelXState(ms,{...opts,decompose:false});
  assert.notEqual(r.attempts[0].reason,'checked-permutation');
  assert.equal(r.result,ref.result);
  assert.equal(r.code,ref.code);
});

'use strict';
const {test} = require('node:test');
const assert = require('node:assert/strict');
const {mixed,partial} = require('../benchmarks/capacity/mixed.cjs');
const {proveParallelAuto,concreteSearch} = require('@stateprove/core');

test('partial synchronization respects blockers and independent observations', () => {
  for (const bug of [false,true]) {
    const [machines,options] = partial(bug);
    const r = proveParallelAuto(machines,options);
    assert.equal(r.attempts[0].method,'finite');
    assert.equal(r.result,bug?'FAILS':'PROVED');
    if (bug) {
      const state = machines.map(m=>m.initial);
      for (const event of r.trace) {
        machines.forEach((m,i)=>{
          if (!m.events.includes(event)) return;
          const edge = m.transitions.find(e=>e.from===state[i] && e.event===event);
          assert.ok(edge);
          state[i]=edge.to;
        });
      }
      assert.equal(state[1],'done');
      assert.equal(state.at(-1),'saved');
      machines.at(-1).transitions=[];
      assert.equal(proveParallelAuto(machines,options).result,'PROVED');
    }
  }
});

test('alternation is replayed after a fast trial in both event orders',async t=>{
  t.mock.method(Date,'now',()=>1000);
  t.mock.method(require('../packages/core/src/orchestrator.cjs'),'quickConcrete',()=>({result:'UNKNOWN'}));
  const replay = t.mock.method(concreteSearch,'replayPath');
  for(const [format,prove] of [['v5',require('@stateprove/xstate').proveXState],
                              ['dpp',require('@stateprove/dpp').proveDppAsync]]) {
    const r=await prove(mixed(format,true));
    assert.equal(r.result,'FAILS');
    assert.equal(r.replay.length,25);
    assert.deepEqual(r.replay.slice(1).map(s=>s.event),Array(12).fill(['ZERO','ONE']).flat());
    const [trial,check]=replay.mock.calls.slice(-2);
    assert.notEqual(trial.arguments[0],check.arguments[0]);
    assert.equal(check.result.failed,true);
    assert.deepEqual(check.result.steps,r.replay);
  }
});

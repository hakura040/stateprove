'use strict';
const {test} = require('node:test');
const assert = require('node:assert/strict');
const {barrier} = require('../benchmarks/capacity/shared-deep.cjs');
const {flags} = require('../benchmarks/capacity/explosion.cjs');
const {proveParallelAuto} = require('@stateprove/core');

test('a full barrier waits for every participant, including an unobserved blocker', () => {
  for (const bug of [false,true]) {
    const [machines,opts] = barrier(12,bug);
    const result = proveParallelAuto(machines,opts);
    assert.equal(result.result,bug?'FAILS':'PROVED');
    assert.equal(result.attempts[0].method,'finite');
    if (bug) {
      assert.equal(result.trace.at(-1),'commit');
      assert.deepEqual(result.trace.slice(0,-1).sort(),machines.map(m=>m.events[0]).sort());
    }
  }
});

test('multiple shared labels retain the shared portfolio', () => {
  const [machines,opts] = barrier(12,false);
  machines[0].events.push('prepare1');
  machines.pop();
  machines.push({id:'other',initial:'a',states:['a'],events:[],transitions:[]});
  assert.equal(proveParallelAuto(machines,opts).attempts[0].method,'ic3');
});

test('a breadth-first miss can yield a confirmed deep invariant violation', async t => {
  const orch = require('../packages/core/src/orchestrator.cjs');
  t.mock.method(orch,'quickConcrete',()=>({result:'UNKNOWN'}));
  t.mock.method(Date,'now',()=>1000);
  for (const [format,prove] of [['v5',require('@stateprove/xstate').proveXState],
                                ['dpp',require('@stateprove/dpp').proveDppAsync]]) {
    const r = await prove(flags(format,16,true,24));
    assert.equal(r.result,'FAILS');
    assert.equal(r.concrete.operations,24);
    assert.equal(r.replay.length,25);
    assert.ok(r.replay.slice(1).every(s=>s.event==='ONE'));
    assert.equal(r.replay.at(-1).code,r.code);
  }
});

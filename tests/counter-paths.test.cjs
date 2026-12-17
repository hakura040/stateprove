'use strict';
const {test} = require('node:test');
const assert = require('node:assert/strict');
const {counter} = require('../benchmarks/capacity/counters.cjs');
const {guardPaths} = require('../packages/core/src/guard-paths.cjs');
const x = require('@stateprove/xstate');
const d = require('@stateprove/dpp');

for (const [format,prove] of [['v5',x.proveXState],['dpp',d.proveDppAsync]]) {
  for (const kind of ['stock','retry']) {
    test(format+' replays the exact update count for '+kind, async t=>{
      t.mock.method(Date,'now',()=>1000);
      t.mock.method(require('../packages/core/src/orchestrator.cjs'),'quickConcrete',()=>({result:'UNKNOWN'}));
      const r=await prove(counter(format,kind,true));
      assert.equal(r.result,'FAILS');
      assert.match(r.concrete.meaning,/Guard-directed/);
      assert.equal(r.replay.length,25);
      assert.equal(r.replay.slice(-8,-1).filter(s=>s.event==='ONE').length,5);
      assert.equal(r.replay.at(-1).ok,false);
      assert.equal(r.code,format==='v5'?'INVARIANT_VIOLATION':'INVARIANT_FALSE');
    });
  }
}

function paths(condition,expression='1 + x15') {
  const m=counter('v5','retry',true);
  m.states.s23.on.ONE.guard=condition;
  for(let i=16;i<23;i++) m.states['s'+i].on.ONE.actions.assignment.x15=expression;
  return [...guardPaths(x.xstateToIR(m),Infinity)];
}

test('closed, strict and reversed comparisons guide exact counter boundaries',()=>{
  for (const condition of ['7 <= x15','x15 > 6','7 == x15','x15 >= 7 && x15 < 8']) {
    const [p]=paths(condition);
    assert.deepEqual(p.slice(-8),Array(8).fill('ONE'));
  }
  assert.deepEqual(paths('x15 < 0'),[]);
  assert.deepEqual(paths('x15 > 7'),[]);
  assert.deepEqual(paths('x15 >= 1 && x15 < 1'),[]);
  assert.deepEqual(paths('x15 > 9007199254740991'),[]);
  assert.deepEqual(paths('x15 >= 1','x15 * 2'),[]);
});

test('returning to the initial state can still require more increments',()=>{
  const config={id:'retry',initial:'open',context:{count:0},states:{
    open:{on:{RETRY:{target:'open',actions:{type:'assign',assignment:{count:'count + 1'}}},
      CHECK:{target:'done',guard:'count >= 3'}}},done:{}
  }};
  const [p]=guardPaths(x.xstateToIR(config),Infinity);
  assert.deepEqual(p,['RETRY','RETRY','RETRY','CHECK']);
});

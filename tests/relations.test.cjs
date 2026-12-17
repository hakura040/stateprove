'use strict';
const {test} = require('node:test');
const assert = require('node:assert/strict');
const {relation} = require('../benchmarks/capacity/relations.cjs');
const {guardPaths} = require('../packages/core/src/guard-paths.cjs');
const x = require('@stateprove/xstate');
const d = require('@stateprove/dpp');

for (const [format,prove] of [['v5',x.proveXState],['dpp',d.proveDppAsync]]) {
  for (const kind of ['payment','stock']) {
    test(format+' confirms a guarded '+kind+' violation',async t=>{
      t.mock.method(Date,'now',()=>1000);
      t.mock.method(require('../packages/core/src/orchestrator.cjs'),'quickConcrete',()=>({result:'UNKNOWN'}));
      const r = await prove(relation(format,kind,true));
      assert.equal(r.result,'FAILS');
      assert.match(r.concrete.meaning,/Guard-directed/);
      assert.equal(r.replay.length,25);
      assert.deepEqual(r.replay.slice(-4).map(s=>s.event),['ONE','ZERO','ONE','ONE']);
      assert.equal(r.replay.at(-1).ok,false);
      assert.equal(r.code,format==='v5'?'INVARIANT_VIOLATION':'INVARIANT_FALSE');
    });
  }
}

function paths(guard,expression='stock - reserved') {
  const context={stock:7,reserved:3,order:4,available:0};
  const model=x.xstateToIR({id:'shop',initial:'open',context,states:{
    open:{on:{COMPUTE:{target:'review',actions:{type:'assign',assignment:{available:expression}}}}},
    review:{on:{BUY:{target:'done',guard}}},done:{}
  }});
  return [...guardPaths(model,Infinity)];
}

test('substitutes cross-variable assignments on either side of comparisons',()=>{
  for (const guard of ['order <= available','available == order','available + reserved >= stock',
    'available + available > stock','stock - available == reserved']) {
    assert.deepEqual(paths(guard),[['COMPUTE','BUY']]);
  }
  assert.deepEqual(paths('available > order'),[]);
  assert.deepEqual(paths('available >= order && order > available'),[]);
  assert.deepEqual(paths('available == order','stock * reserved'),[]);
  assert.deepEqual(paths('stock - stock > 0'),[]);
});

test('large constants do not lose a unit during backwards substitution',()=>{
  assert.deepEqual(paths('available + 9007199254740991 > order + 9007199254740991'),[]);
  assert.deepEqual(paths('available + 9007199254740991 >= order + 9007199254740991'),[['COMPUTE','BUY']]);
});

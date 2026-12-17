'use strict';
const {test} = require('node:test');
const assert = require('node:assert/strict');
const {guarded} = require('../benchmarks/capacity/guarded.cjs');
const {guardPaths} = require('../packages/core/src/guard-paths.cjs');
const x = require('@stateprove/xstate');
const d = require('@stateprove/dpp');

for (const [format,ir,prove] of [['v5',x.xstateToIR,x.proveXState],['dpp',d.modelOf,d.proveDppAsync]]) {
  test(format+' guides a nonperiodic suffix and confirms the failure', async t=>{
    const source = guarded(format,true);
    const model = ir(source);
    assert.deepEqual([...guardPaths(model,0)],[]);
    const [path] = [...guardPaths(model,Infinity)];
    assert.equal(path.length,24);
    assert.deepEqual(path.slice(-4),['ONE','ZERO','ONE','ONE']);
    t.mock.method(Date,'now',()=>1000);
    t.mock.method(require('../packages/core/src/orchestrator.cjs'),'quickConcrete',()=>({result:'UNKNOWN'}));
    const result = await prove(source);
    assert.equal(result.result,'FAILS');
    assert.match(result.concrete.meaning,/Guard-directed/);
    assert.deepEqual(result.replay.slice(1).map(step=>step.event),path);
    assert.equal(result.replay.at(-1).ok,false);
  });
  test(format+' falls through to normal proof when a guard is reachable but safe',async()=>{
    const result = await prove(guarded(format,false));
    assert.equal(result.result,'PROVED');
  });
}

test('unsupported and inconsistent constraints produce no guided path',()=>{
  for (const condition of ['x4 > 1','x4 == 0 && x4 == 1','x4 == 2']) {
    const model = guarded('v5',true);
    model.states.s23.on.ONE.guard = condition;
    assert.deepEqual([...guardPaths(x.xstateToIR(model),Infinity)],[]);
  }
});

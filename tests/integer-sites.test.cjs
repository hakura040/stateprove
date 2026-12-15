'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const {integerSites} = require('../packages/core/src/integer-sites.cjs');
const {modelOf} = require('@stateprove/dpp');
test('EtherCAT exposes exact local boundaries without claiming reachable overflow',()=>{
  const m = structuredClone(modelOf(require('node:fs').readFileSync('examples/ethercat-master.dpp','utf8')));
  const pending = {notShownInTime:{integers:['cycleCount','recoveryCount']}};
  assert.deepEqual(integerSites(m,{}),[]);
  const sites = integerSites(m,pending);
  assert.ok(sites.some(s=>s.phase==='entry' && s.variable==='recoveryCount' && s.delta==='1'));
  const cycle = sites.find(s=>s.owner==='GoodCycle');
  assert.equal(cycle.firstUnsafeOperand,'9007199254740991');
  const x=m.transitions.find(t=>t.id===cycle.owner).action.statements[0].expression;
  x.operator='-'; x.right.value='2';
  assert.equal(integerSites(m,pending).find(s=>s.owner===cycle.owner).firstUnsafeOperand,'-9007199254740990');
});

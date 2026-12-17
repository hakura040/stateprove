'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const {Solver} = require('@stateprove/smt');
const {IC3ia,timeBounds} = require('../packages/core/src/ic3ia.cjs');
const {encoder} = require('../packages/core/src/smt-encoder.cjs');
const {modelOf} = require('@stateprove/dpp');

test('time-bound Houdini respects the stage deadline and discards inconclusive candidates', t => {
  const M = modelOf(require('node:fs').readFileSync(require('node:path').join(__dirname,
    '../benchmarks/prove/models/246-Backoff.dpp'),'utf8'));
  const deadline = Date.now()+10000;
  const seen = [];
  const fresh = IC3ia.prototype.fresh;
  t.mock.method(IC3ia.prototype,'fresh',function(...args) {
    const solver = fresh.apply(this,args);
    solver.check = () => {
      seen.push(solver.deadline);
      return 'unknown';
    };
    return solver;
  });
  const bounds = timeBounds(encoder(M,{math:true}),M,['delay'],Number.MAX_SAFE_INTEGER,{deadline});
  assert.deepEqual(seen,[deadline]);
  assert.deepEqual(bounds,{});
  assert.equal(bounds.lemmas,undefined);
});

test('unit propagation records each reason once, including after backtracking',()=>{
  const s = new Solver();
  const [a,b,c,d]=Array.from({length:4},()=>s.newVar());
  s.addClause([-a,-b]);
  s.addClause([b,-c,d]);
  s.addClause([-a,d]);
  for(let i=0;i<3;i++) {
    s.newLevel();
    s.enqueue(c,null);
    s.enqueue(a,null);
    assert.equal(s.propagate(),null);
    assert.deepEqual(s.trail,[c,a,-b,d]);
    assert.equal(s.reason[b],s.clauses[0]);
    assert.equal(s.level[b],1);
    assert.equal(s.enqueue(b,null),false);
    assert.equal(s.enqueue(-b,null),true);
    assert.equal(s.trail.length,4);
    s.cancelUntil(0);
    assert.equal(s.val(b),0);
    assert.equal(s.reason[b],null);
  }
});

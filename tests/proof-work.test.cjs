'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const { IC3ia, IC3lemma } = require('../packages/core/src/ic3ia.cjs');
const { Solver } = require('../packages/smt/src/smt.cjs');
const { probeConcrete } = require('../packages/core/src/proof-engine.cjs');
const { modelOf, createV53StepEngineFactory } = require('../packages/dpp');
const { branch } = require('../benchmarks/capacity/branching.cjs');

test('both generalizers reuse primed literals and recheck the reduced cube at Init', () => {
  for (const engine of [IC3ia,IC3lemma]) for (const intersects of [false,true]) {
    let primes = 0;
    const queries = [];
    const ctx = {
      aInit:0, prime(l) { primes++; return 10+l; },
      stepFor:()=>[4,null], coreIds:()=>new Set([13]), isKeep:l=>l===1,
      ask(q) { queries.push(q); return intersects && queries.length===3 ? 'sat' : 'unsat'; }
    };
    assert.deepEqual(engine.prototype.down.call(ctx,[1,2,3],1),intersects?[1,2,3]:[1,3]);
    assert.equal(primes,3);
    assert.deepEqual(queries,[[0,1,2,3],[0,4,11,12,13],[0,1,3]]);
  }
});

test('short and hashed clauses preserve order, level-zero filtering and complements', () => {
  for (let n=3;n<=10;n++) {
    const s = new Solver();
    const [a,b,c] = Array.from({length:3},()=>s.newVar());
    assert.ok(s.addClause([a]));
    const prefix = Array(n-2).fill(b);
    assert.ok(s.addClause([...prefix,c,-b]));
    assert.ok(s.addClause([...prefix,-a,a]));
    assert.equal(s.clauses.length,0);
    assert.ok(s.addClause([...prefix,-a,c]));
    assert.deepEqual(s.clauses.map(x=>x.lits),[[b,c]]);
  }
});

test('complete BFS skips redundant trials but never certifies safety', () => {
  for (const bug of [false,true]) {
    const source = branch('dpp',8,4,bug);
    const factory = createV53StepEngineFactory(source);
    let sessions = 0;
    const hit = probeConcrete(modelOf(source),{
      createSession(opts) { sessions++; return factory.createSession(opts); }
    },{budgetMs:5000});
    assert.equal(hit.result,bug?'FAILS':'UNKNOWN');
    if (bug) assert.ok(hit.replay.length>1);
    else {
      assert.equal(hit.concrete.complete,true);
      assert.equal(sessions,1);
    }
  }
});

test('representative integer inputs retain guided replay after queue exhaustion', () => {
  const source = branch('dpp',4,2,false).replace('var x:', 'input limit: int = 0; var x:');
  const factory = createV53StepEngineFactory(source);
  let sessions = 0;
  const hit = probeConcrete(modelOf(source),{
    createSession(opts) { sessions++; return factory.createSession(opts); }
  },{budgetMs:5000});
  assert.equal(hit.result,'UNKNOWN');
  assert.equal(hit.concrete.complete,true);
  assert.ok(sessions>1);
});

test('A timerless hold_after deadline cannot be certified by event-only exploration', () => {
  const { proveDppProperty } = require('../packages/dpp');
  const source = `language dpp 1.0;
model Deadline {
  var ringing: bool = false;
  event RING;
  initial Idle;
  state Idle {}
  state Active {}
  transition Start from Idle on RING external to Active priority normal {
    action { ringing = true; }
  }
}`;
  // NOT ringing stays false even at 3 us. A future implementation must
  // replay that wait before replacing the unsupported verdict with FAILS.
  for (const hold of ['NOT ringing','ringing']) {
    const property = {kind:'hold_after',event:'RING',hold,after:'3us'};
    for (const input of [property,{id:'deadline',property}]) {
      const result = proveDppProperty(source,input);
      assert.equal(result.result,'NOT_SUPPORTED');
      assert.match(result.why,/hold_after/);
    }
  }
});

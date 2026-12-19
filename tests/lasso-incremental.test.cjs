'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const {readFileSync} = require('node:fs');
const {modelOf,createV53StepEngineFactory} = require('@stateprove/dpp');
const {Solver} = require('@stateprove/smt');
const {encoder} = require('../packages/core/src/smt-encoder.cjs');
const {unroll,unrollPrefix} = require('../packages/core/src/bmc-and-runners.cjs');
const {atMost,search} = require('../packages/core/src/overflow-lasso.cjs');
const source = id => readFileSync(__dirname+'/../benchmarks/prove/models/'+id+'.dpp','utf8');

for (const [id,names] of [['096-InputToggleCycle',['recoveries']],['090-BoundedCounter',['x','y']]]) {
  test('incremental filter and fresh depth agree: '+id,()=>{
    const src = source(id), m = modelOf(src);
    const run = runners => atMost(createV53StepEngineFactory(src),m,encoder(m,{math:true}),
      runners,names,{deadline:Date.now()+20000,maxPrefix:3,maxTurn:names.length===1 ? 10 : 5});
    const fresh = run({unroll});
    assert.deepEqual(run({unroll,unrollPrefix}),fresh);
    if (names.length===2) assert.equal(fresh.operations,undefined);
    else assert.ok(fresh.example?.turn.length);
  });
}

test('filter lifetime is local and an incomplete check invalidates the next depth',t=>{
  const m = modelOf(source('090-BoundedCounter'));
  const seen = [];
  const original = Solver.prototype.check;
  t.mock.method(Solver.prototype,'check',function(...args) {
    seen.push(this);
    return seen.length===1 ? 'unknown' : original.apply(this,args);
  });
  const run = () => search({unroll,unrollPrefix},encoder(m,{math:true}),[],
    {deadline:Date.now()+5000,maxPrefix:2,maxTurn:1});
  assert.equal(run().tried,3);
  assert.notEqual(seen[0],seen[1]);
  assert.notEqual(seen[1],seen[2]);
  assert.equal(run().tried,3);
  assert.notEqual(seen[2],seen[3]);
  assert.equal(seen[3],seen[4]);
  assert.notEqual(seen[3],seen[5]);
  for (const s of seen) assert.equal(s.lvls.length,0);
});

test('explicit opt-out uses fresh depth filters',t=>{
  const m = modelOf(source('090-BoundedCounter'));
  const original = Solver.prototype.check, seen = new Set();
  t.mock.method(Solver.prototype,'check',function(...args) {
    seen.add(this);
    return original.apply(this,args);
  });
  const previous = process.env.SML_LASSO_REUSE;
  try {
    process.env.SML_LASSO_REUSE = '0';
    search({unroll,unrollPrefix},encoder(m,{math:true}),[],
      {deadline:Date.now()+5000,maxPrefix:3,maxTurn:1});
    assert.equal(seen.size,4);
  } finally {
    if (previous === undefined) delete process.env.SML_LASSO_REUSE;
    else process.env.SML_LASSO_REUSE = previous;
  }
});

test('single variable Z3 bound is asked once and unknown requires separate evidence',t=>{
  const {proveDpp} = require('@stateprove/dpp');
  const {branch} = require('../benchmarks/capacity/branching.cjs');
  const queries = [];
  t.mock.method(require('node:child_process'),'spawnSync',(_bin,args,opts)=>{
    if (args[0]==='--version') return {stdout:'test'};
    if (!opts.input.includes('HORN')) return {stdout:'unsat'};
    queries.push(opts.input);
    return {stdout:queries.length===1?'sat':'unknown'};
  });
  const source=branch('dpp',3,1,false);
  const bounded=proveDpp(source,{solver:'z3'});
  assert.equal(queries.length,2);
  assert.equal(bounded.overflow.result,'NONE');
  assert.equal(bounded.overflow.lemma.kind,'INTEGER_BOX');
  assert.deepEqual(bounded.overflow.lemma.bounds,[{variable:'x',min:'0',max:'2'}]);

  // A multiplication cannot be certified by the reset/translation lemma.
  // Z3's unknown must still remain inconclusive without a separate proof.
  queries.length=0;
  const result=proveDpp(source.replace('x = 1;', 'x = x * 1;'),{solver:'z3'});
  assert.equal(queries.length,2);
  assert.deepEqual(result.overflow,{result:'NOT_EXCLUDED',unbounded:['x']});
});

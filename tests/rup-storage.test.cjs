'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const {checkProof}=require('@stateprove/smt/check-unsat');
const input=lits=>({k:'input',lits});
const final=lits=>({k:'final',lits});
const check=(log,recordRup=true)=>checkProof({atoms:{},ints:{},log},{recordRup});

for(const id of [1,2**32+1,Number.MAX_SAFE_INTEGER]) {
  test('RUP retains trailing watches after moving a watch and closing a conflict '+id,()=>{
    // -id is watched by all three clauses. The first moves, the second
    // conflicts, and the third must still be present in the next query.
    const base=[input([-id,2,3]),input([-id,4]),input([-id,5])];
    const log=[...base,final([-id,2,4]),final([-id,5]),final([-id,2,3])];
    const copy=structuredClone(log);
    const result=check(log);
    assert.equal(result.ok,true);
    assert.equal(result.finals,3);
    assert.deepEqual(result.rupTraces.map(t=>t.closing.reason.index),[1,2,0]);
    assert.deepEqual(log,copy);
    assert.ok(check(log,false).ok);
    // No query-local assumptions survive, including after a conflict.
    assert.equal(check([...log,final([-id])]).ok,false);
  });
}

test('distinct high literal IDs cannot alias dense assignments',()=>{
  const high=2**32+1;
  const log=[input([1]),input([-high]),final([])];
  assert.equal(check(log).ok,false);
  assert.equal(check([input([1]),input([-1,high]),input([-high]),final([])]).ok,true);
});

test('a damaged learned clause is rejected even if the last query closes',()=>{
  const log=[input([1]),input([-1,2]),{k:'learned',lits:[-2]},final([])];
  const r=check(log);
  assert.equal(r.ok,false);
  assert.equal(r.unverified[0].at,2);
  assert.equal(r.unverified[0].k,'learned');
});

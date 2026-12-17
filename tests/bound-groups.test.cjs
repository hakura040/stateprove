'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const {readFileSync} = require('node:fs');
const {modelOf} = require('@stateprove/dpp');
const checker = require('@stateprove/smt/check-unsat');
const {invRanges} = require('../packages/core/src/ic3ia.cjs');
const {encoder} = require('../packages/core/src/smt-encoder.cjs');
const m = modelOf(readFileSync(__dirname+'/../benchmarks/prove/models/163-TwoPhase.dpp','utf8'));
const e = encoder(m,{math:true,safeIn:true,bigStep:false});
const {x,y} = e.conf('a');
const inv = '(and (= '+x+' 0) (= '+y+' 1))';
const ranges = (text=inv,deadline=Date.now()+5000) =>
  invRanges(e,m,['x','y'],Number.MAX_SAFE_INTEGER,text,{deadline});
const expected = {x:[0n,0n], y:[1n,1n]};

test('one checked disjunction certifies both sides of two integer ranges',t=>{
  const spy = t.mock.method(checker,'checkProof');
  assert.deepEqual(ranges(),expected);
  assert.equal(spy.mock.callCount(),1);
});

test('individual checks salvage bounds when the joint proof is rejected',t=>{
  const verify = checker.checkProof;
  let n = 0;
  t.mock.method(checker,'checkProof',(...args)=>++n<=2 ? {ok:false} : verify(...args));
  assert.deepEqual(ranges(),{x:[0n,null],y:[1n,1n]});
  assert.equal(n,5);
});

test('neither failed certificates nor exhausted budgets publish candidates',t=>{
  const spy = t.mock.method(checker,'checkProof',()=>{throw new Error('invalid proof');});
  assert.deepEqual(ranges(inv,0),{});
  assert.equal(spy.mock.callCount(),0);
  assert.deepEqual(ranges(),{});
  assert.equal(spy.mock.callCount(),5);
});

test('one-sided bounds leave the other side open',()=>{
  assert.deepEqual(ranges('(and (>= '+x+' 0) (<= '+y+' 1))'),{x:[0n,null],y:[null,1n]});
  assert.deepEqual(ranges('true'),{});
});

test('full groups and a final partial group are checked independently',t=>{
  const model = modelOf(readFileSync(__dirname+'/../benchmarks/prove/models/046-Het6.dpp','utf8'));
  const E = encoder(model,{math:true,safeIn:true,bigStep:false});
  const names = E.vars.filter(v=>v.type==='int').map(v=>v.name);
  assert.equal(names.length,6);
  const s = E.conf('a');
  const text = '(and '+names.map(n=>'(= '+s[n]+' 0)').join(' ')+')';
  const spy = t.mock.method(checker,'checkProof');
  assert.deepEqual(invRanges(E,model,names,Number.MAX_SAFE_INTEGER,text),
    Object.fromEntries(names.map(n=>[n,[0n,0n]])));
  assert.equal(spy.mock.callCount(),2);
});

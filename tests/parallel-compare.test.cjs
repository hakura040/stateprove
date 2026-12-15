'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const {verdict}=require('../benchmarks/parallel/compare.cjs');
const {encode,horn,tla,btor}=require('../benchmarks/parallel/encode.cjs');
const {corpus}=require('../benchmarks/parallel/models.cjs');

test('solver polarity, bounded safety and invalid outputs',()=>{
  for(const tool of ['z3','golem']) {
    assert.equal(verdict(tool,{status:0,stdout:'sat'}),'PROVED');
    assert.equal(verdict(tool,{status:0,stdout:'unsat'}),'FAILS');
    assert.equal(verdict(tool,{status:1,stdout:'sat'}),'ERROR');
    assert.equal(verdict(tool,{status:0,stdout:'sat\nunsat'}),'ERROR');
  }
  for(const [tool,a,b] of [['pono',0,1],['ric3',10,20]]) {
    assert.equal(verdict(tool,{status:a,stdout:'sat\nb0'}),'FAILS');
    assert.equal(verdict(tool,{status:b,stdout:'UNSAT'}),'PROVED');
    assert.equal(verdict(tool,{status:a,stdout:'unsat'}),'ERROR');
  }
  assert.equal(verdict('apalache-mc',{status:0,stdout:'EXITCODE: OK'}),'BOUND');
  assert.equal(verdict('apalache-mc',{status:12,stdout:'state invariant 0 violated'}),'FAILS');
  assert.equal(verdict('z3',{error:{code:'ETIMEDOUT'}}),'TIMEOUT');
});

test('explicit search of compiled synchronous rules agrees with all benchmark labels',()=>{
  for(const item of corpus()) {
    const model=encode(item);
    for(const fmt of [horn,tla,btor]) assert.doesNotMatch(fmt(model),/undefined|NaN/);
    const queue=[model.initial], seen=new Set([model.initial.join()]);
    let unsafe=false;
    for(const state of queue) {
      const matches=([i,a])=>state[i]===a;
      if(model.bad.some(p=>p.every(matches))) { unsafe=true; break; }
      for(const rule of model.rules) {
        if(!rule.every(matches)) continue;
        const next=state.slice();
        for(const [i,,b] of rule) next[i]=b;
        if(!seen.has(next.join())) { seen.add(next.join()); queue.push(next); }
      }
    }
    assert.equal(unsafe?'FAILS':'PROVED',item.expected,item.name);
  }
});

'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const {modelOf} = require('@stateprove/dpp');
const {IC3ia} = require('../packages/core/src/ic3ia.cjs');
const {encoder} = require('../packages/core/src/smt-encoder.cjs');
const {Solver} = require('@stateprove/smt');
const source = require('node:fs').readFileSync(require('node:path').join(__dirname,
  '../benchmarks/prove/models/014-Guard2.dpp'),'utf8');

function make(text=source) {
  const m = modelOf(text);
  return new IC3ia(encoder(m,{math:true}),m);
}

test('only syntax is shared within one discovery run',()=>{
  const p=make(), a=p.fresh(), b=p.fresh(), proof=p.fresh(true);
  assert.ok(a.transitionSyntax?.tree);
  assert.equal(a.transitionSyntax,b.transitionSyntax);
  assert.notEqual(make().transitionSyntax,a.transitionSyntax);
  const changed=make(source.replace("x + 1","x + 2"));
  assert.notEqual(changed.text.T,p.text.T);
  assert.notEqual(changed.transitionSyntax,a.transitionSyntax);
  assert.equal(proof.constructor,Solver);
  assert.equal(proof.transitionSyntax,undefined);
  assert.notEqual(a.names,b.names);
  assert.notEqual(a.terms,b.terms);
  assert.notEqual(a.clauses,b.clauses);
  assert.equal(a.names.has('|act#T|'),false);
  assert.notEqual(a.names.get(p.s.x),a.names.get(p.s2.x));
  a.declare('|query-only|','Int');
  b.declare('|query-only|','Real');
  assert.equal(a.sortOf(a.parse('|query-only|')),'Int');
  assert.equal(b.sortOf(b.parse('|query-only|')),'Real');
  assert.equal(proof.names.has('|query-only|'),false);
  for (const solver of [a,b,proof]) {
    solver.assert(solver.parse(p.text.T));
    assert.equal(solver.check(),'sat');
  }
});

test('reordered assertions, assumptions, push/pop and failed queries stay isolated',()=>{
  const p=make();
  const x=p.s.x, zero='(= '+x+' 0)', positive='(> '+x+' 0)';
  for(const [claim,opposite] of [[zero,positive],[positive,zero],[zero,positive]]) {
    const s=p.fresh();
    s.assert(s.parse(p.text.T));
    s.assert(s.parse(claim));
    assert.equal(s.check([s.parse(opposite)]),'unsat');
    assert.equal(s.check(),'sat');
    s.push();
    s.assert(s.parse(opposite));
    assert.equal(s.check(),'unsat');
    s.pop();
    assert.equal(s.check(),'sat');
    assert.throws(()=>s.parse('(not'));
    const expired=p.fresh();
    expired.assert(expired.parse(p.text.T));
    expired.deadline=0;
    assert.equal(expired.check(),'unknown');
    const retry=p.fresh();
    retry.assert(retry.parse(p.text.T));
    assert.equal(retry.check([retry.parse(opposite)]),'sat');
  }
});

test('oversized transition syntax is not retained',()=>{
  const m=modelOf(source), e=encoder(m,{math:true});
  const micro=e.micro;
  const p=new IC3ia({...e,micro(...args){
    const step=micro(...args);
    return {...step,ok:'(and '+step.ok+' '+ ' '.repeat(1024*1024)+'true)'};
  }},m);
  assert.ok(p.text.T.length>1024*1024);
  assert.equal(p.fresh().transitionSyntax,undefined);
});

test('interrupted query does not publish assertions or affect a proof retry',()=>{
  const p=make();
  const fresh=p.fresh.bind(p);
  const interrupted=fresh();
  const stop=new Error('cancelled');
  interrupted.check=()=>{throw stop;};
  p.fresh=()=>interrupted;
  try {
    assert.throws(()=>p.valid([p.text.T,'false'],'false'),error=>error===stop);
  } finally {
    p.fresh=fresh;
  }
  assert.equal(p.valid([p.text.T],'false'),false);
  const cert=p.fresh(true);
  cert.assert(cert.parse(p.text.T));
  assert.equal(cert.check(),'sat');
});

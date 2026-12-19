'use strict';
const assert = require('node:assert/strict');
const test = require('node:test');
const {proveDpp} = require('@stateprove/dpp');
const symbolic = require('../packages/core/src/overflow-lasso.cjs');
const concrete = require('../packages/core/src/concrete-lasso.cjs');
const ic = require('../packages/core/src/ic3ia.cjs');

// Use independent counters to control how many variables remain after replay.
function run(t,{count=2,witness=true,timeoutMs=120000,disabled=false,individual=false}={}) {
  const vars = ['x','y','z'].slice(0,count);
  const src = 'language dpp 1.0; model Counters { '+
    vars.map(x=>'var '+x+': int = 0; event INC'+x+';').join(' ')+
    ' initial S; state S {} '+
    vars.map(x=>'transition T'+x+' from S on INC'+x+' internal priority normal { action { '+x+' = '+x+' + 1; } }').join(' ')+' }';
  const calls = [], checks = [];
  const prove = ic.ic3prove;
  t.mock.method(ic,'ic3prove',(e,m,opts)=>{
    if (!opts.bad) return prove(e,m,opts);
    checks.push(opts.bad(e.conf('a')));
    return {result:'UNKNOWN'};
  });
  t.mock.method(symbolic,'atMost',(_f,_m,_e,_p,names,opts)=>{
    calls.push({names,ms:opts.deadline-Date.now()});
    if (individual && names.length===1) return {operations:'9007199254740992',steps:{y:'1'}};
    return {why:'the time limit'};
  });
  const search=concrete.atMost;
  t.mock.method(concrete,'atMost',(f,m,names,opts)=>{
    if (!witness) return {byName:new Map()};
    return search(f,m,['x'],opts);
  });
  const prev = process.env.SML_LASSO_BUDGET;
  try {
    if (disabled) process.env.SML_LASSO_BUDGET='0';
    const r=proveDpp(src,{timeoutMs,quickConcrete:false,integerWitness:false});
    return {calls,checks,r};
  } finally {
    if (prev===undefined) delete process.env.SML_LASSO_BUDGET;
    else process.env.SML_LASSO_BUDGET=prev;
  }
}

test('one remaining counter retains the short retry and independent bound query',t=>{
  const {calls,checks,r}=run(t);
  assert.deepEqual(calls.map(c=>c.names),[['x','y'],['y']]);
  assert.ok(calls[1].ms>0 && calls[1].ms<=3000);
  assert.match(checks.at(-1),/y#a/);
  assert.doesNotMatch(checks.at(-1),/x#a/);
  assert.equal(r.overflowQuick.concreteLasso.deferredToIndividual,'y');
  assert.equal(r.overflow.result,'NOT_EXCLUDED');
  assert.equal(r.overflow.atMostOperations.integer,'x');
  assert.deepEqual(r.overflow.notShownInTime.integers,['y']);
});

test('individual witness is used without losing the first concrete example',t=>{
  const {checks,r}=run(t,{individual:true});
  assert.equal(checks.length,1);
  assert.equal(r.overflow.atMostOperations.integer,'x');
  assert.deepEqual(r.overflow.unbounded,['x','y']);
  assert.equal(r.overflow.notShownInTime,undefined);
});

for (const opts of [{witness:false},{count:3},{timeoutMs:240000},{disabled:true}]) {
  test('long retry retained '+JSON.stringify(opts),t=>{
    const {calls,r}=run(t,opts);
    assert.ok(calls[1].ms>20000);
    assert.equal(r.overflowQuick.concreteLasso.deferredToIndividual,undefined);
    assert.equal(r.overflow.result,'NOT_EXCLUDED');
  });
}

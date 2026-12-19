'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const d=require('@stateprove/dpp');
const read=p=>require('node:fs').readFileSync(__dirname+'/../benchmarks/'+p+'.dpp','utf8');
const source=read('integers/transfer');
const {integerWitness,verifyWitness}=require('../packages/core/src/integer-witness.cjs');
const {guided,shorten,paths}=require('../packages/core/src/integer-paths.cjs');
function setup(src) {
  const m=d.modelOf(src),f=d.createV53StepEngineFactory(src);
  const find=()=>integerWitness(m,f,Date.now()+4000);
  const verify=w=>verifyWitness(m,f,w,Date.now()+4000);
  return {m,f,find,verify};
}
test('SMT binds distinct payloads across an event sequence and replay rejects edits',()=>{
  const {f,find,verify}=setup(source),w=find();
  assert.equal(w.kind,'REPLAYED_PATH');
  assert.equal(w.firstUnsafeDispatch,'3');
  assert.ok(verify(JSON.parse(JSON.stringify(w))));
  const [a,b,c]=w.steps;
  assert.ok(a.input.amount>=992 && a.input.amount<=1200);
  assert.equal(b.input.code,a.input.amount+37);
  const s=f.createSession();
  assert.ok(s.start({}).ok);
  for(const step of [a,b]) assert.ok(s.dispatch(step.name,step.input).ok);
  assert.equal(s.dispatch(c.name,c.input).code,'EVAL_OVERFLOW');
  const bad=structuredClone(w);
  bad.steps[1].input.code++;
  assert.equal(verify(bad),false);
  assert.equal(verify({...w,steps:[a,c]}),false);
});

test('a competing higher priority guard is excluded after actual dispatch',()=>{
  const alternative=source.replace('  transition Hold',`  transition Ignore from Idle on HOLD internal priority high {
    guard amount <= 1100;
  }
  transition Hold`);
  const {m,f,verify,find}=setup(alternative);
  const w=find();
  assert.ok(verify(w));
  assert.ok(w.steps[0].input.amount>1100);
  assert.equal(guided(m,f,0,()=>null),null);
  assert.equal(setup(alternative.replace('amount <= 1100','amount <= 1200')).find(),null);
});

test('a control prefix is executed once and only the last event repeats',()=>{
  const {find,verify}=setup(read('prove/models/093-DeepUnbounded'));
  const w=find();
  assert.equal(w.kind,'INDUCTIVE_PATH');
  assert.equal(w.prefix,10);
  assert.equal(w.period,1);
  assert.equal(w.steps.length,11);
  assert.equal(w.firstUnsafeDispatch,'9007199254741002');
  assert.equal(w.unsafeValue,'9007199254740992');
  assert.equal(w.replayedDispatches,13);
  assert.ok(verify(JSON.parse(JSON.stringify(w))));
  for (const edit of [{prefix:9},{period:2},{series:[]},{firstUnsafeDispatch:'11'},
    {steps:w.steps.slice(1)},{steps:w.steps.toReversed()}])
    assert.equal(verify({...w,...edit}),false);
});

test('replay-based minimization removes an unrelated write without bypassing prerequisites',()=>{
  const text=source.replace('  event POST;', '  var noise: int = 0;\n  event POST;\n  event LOG;')
    .replace('  transition Hold','  transition Log from Idle on LOG internal priority normal { action { noise = 1; } }\n  transition Hold');
  const {m,f}=setup(text);
  const deadline=Date.now()+3000;
  for(const edges of paths(m,deadline)) assert.ok(!edges.some(e=>e.trigger==='LOG'));
  const steps=[{name:'HOLD',input:{amount:1000}},{name:'CONFIRM',input:{code:1037}},{name:'POST',input:{}}];
  const extra=[{name:'LOG',input:{}},...steps];
  assert.deepEqual(shorten(f,extra,{},deadline),steps);
  assert.deepEqual(shorten(f,extra,{},0),extra);
});

test('unsafe target is not inferred from an infeasible path or a late guard change',()=>{
  assert.equal(setup(source.replace('amount <= 1200','amount <= 991')).find(),null);
  const text=read('prove/models/093-DeepUnbounded')
    .replace('action { cnt','guard cnt < 500; action { cnt');
  assert.equal(setup(text).find(),null);
});

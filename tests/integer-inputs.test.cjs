'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const d=require('@stateprove/dpp');
const {integerInputs,boundarySamples}=require('../packages/core/src/integer-inputs.cjs');
const {integerWitness,verifyWitness}=require('../packages/core/src/integer-witness.cjs');
const source=require('node:fs').readFileSync(__dirname+'/../benchmarks/integers/payment.dpp','utf8');
const infer=s=>integerInputs(d.modelOf(s),Date.now()+5000);
const sample=s=>boundarySamples(d.modelOf(s),Date.now()+5000);
function fixture(s) {
  const m=d.modelOf(s),f=d.createV53StepEngineFactory(s);
  const w=integerWitness(m,f,Date.now()+5000);
  const verify=x=>verifyWitness(m,f,x,Date.now()+5000);
  return {w,verify,f};
}

test('input constraints propagate through two parameters independently of order',()=>{
  for (const text of [source,source.replace('0 <= amount AND amount <= approved AND approved <= limit AND limit <= 50000',
    '50000 >= limit AND limit >= approved AND approved >= amount AND amount >= 0')]) {
    assert.deepEqual(infer(text),{kind:'INTEGER_INPUTS',bounds:[{variable:'paid',min:'0',max:'50000'}]});
  }
  const r=d.proveDpp(source,{timeoutMs:15000});
  assert.equal(r.result,'PROVED');
  assert.equal(r.overflow.result,'NONE');
  assert.deepEqual(r.overflow.lemma,infer(source));
});

test('strict ordering, equality and both neighbours use exact integer boundaries',()=>{
  const text=source.replace('amount <= approved','amount < approved').replace('approved <= limit','approved == limit');
  assert.equal(infer(text).bounds[0].max,'49999');
  const rows=sample(text);
  for (const n of [49998,49999,50000])
    assert.ok(rows.some(x=>x.step.input.amount===n && x.inputs.limit===50000));
});

test('unguarded external values, intermediate overflow and unsupported predicates fail closed',()=>{
  for(const text of [
    source.replace('paid = amount;', 'paid = limit + 9007199254740991; paid = 0;'),
    source.replace('paid = amount;', 'paid = (amount + 9007199254740991) - amount;'),
    source.replace('paid = amount;', 'paid = paid + amount;'),
    source.replace('paid = amount;', 'paid = amount * approved;'),
    source.replace('limit <= 50000','limit + 1 <= 50000'),
    source.replace('amount <= approved','amount <= approved OR limit == 0'),
    source.replace('paid >= 0','paid + 1 >= 0'),
    source.replace('paid = amount;', 'paid = amount; paid = paid + 9007199254740991;')
  ]) assert.equal(infer(text),null);
  assert.equal(integerInputs(d.modelOf(source),0),null);
  assert.deepEqual(boundarySamples(d.modelOf(source),0),[]);
});

test('candidate rows are never used as proof of the full domain',()=>{
  const text=source.replace('limit <= 50000','limit <= 12347')
    .replace('paid = amount;', 'paid = amount + 9007199254728645; paid = 0;');
  assert.equal(infer(text),null);
  const {w,verify,f}=fixture(text);
  assert.equal(w.kind,'REPLAYED_PATH');
  assert.ok(verify(JSON.parse(JSON.stringify(w))));
  assert.equal(w.initialInputs.limit,12347);
  assert.equal(w.steps[0].input.amount,12347);
  const session=f.createSession();
  assert.ok(session.start(w.initialInputs).ok);
  assert.equal(session.dispatch('PAY',w.steps[0].input).code,'EVAL_OVERFLOW');
  assert.equal(verify({...w,initialInputs:{limit:12346}}),false);
  assert.equal(verify({...w,initialInputs:{other:12347}}),false);
});

test('a guard depending on a preceding update uses the generated snapshot',()=>{
  const text=`language dpp 1.0;
model Dynamic {
 var key: int = 0;
 var result: int = 0;
 event ARM;
 event APPLY(n: int);
 initial Idle;
 state Idle {}
 state Armed {}
 transition Arm from Idle on ARM external to Armed priority normal {
   action { key = 723; }
 }
 transition Take from Armed on APPLY internal priority normal {
   guard n == key;
   action { result = n + 9007199254740990; }
 }
}`;
  const {w,verify}=fixture(text);
  assert.deepEqual(w.steps.map(s=>s.name),['ARM','APPLY']);
  assert.equal(w.steps[1].input.n,723);
  assert.ok(verify(w));
  const changed=structuredClone(w);
  changed.steps[1].input.n=722;
  assert.equal(verify(changed),false);
});

test('sequential assignments, a bounded recurrence and negative inputs',()=>{
  const text=source.replace('0 <= amount','0 <= amount').replace('limit <= 50000','limit <= 2 AND paid < 100')
    .replace('paid = amount;','paid = paid + amount;');
  assert.equal(infer(text).bounds[0].max,'101');
  assert.equal(infer(source.replace('paid = amount;', 'paid = 0 - amount;')).bounds[0].min,'-50000');
  const lower=source.replace('0 <= amount AND amount <= approved AND approved <= limit AND limit <= 50000','amount < 0')
    .replace('paid = amount;', 'paid = amount - 1;');
  assert.equal(infer(lower),null);
});

test('a parameter product cannot starve the commit after a guarded reservation',()=>{
  const text=require('node:fs').readFileSync(__dirname+'/../benchmarks/integers/settlement.dpp','utf8');
  const {w,verify}=fixture(text);
  assert.deepEqual(w.steps.map(s=>s.name),['RESERVE','COMMIT']);
  assert.equal(w.initialInputs.credit,12347);
  assert.equal(w.steps[0].input.amount,12347);
  assert.ok(verify(w));
});

'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs');
const dpp=require('@stateprove/dpp');
const {integerWitness,verifyWitness}=require('../packages/core/src/integer-witness.cjs');
const {assessProof}=require('../packages/core/src/verdict.cjs');
const {toSarif,toJunitXml}=require('../packages/cli/src/reports.cjs');
const sample=id=>fs.readFileSync(__dirname+'/../benchmarks/prove/models/'+id+'.dpp','utf8');
const analyze=src=>integerWitness(dpp.modelOf(src),dpp.createV53StepEngineFactory(src),Date.now()+3000);
function counter(action,guard='') {
  return `language dpp 1.0;
model Boundary {
  var x: int = 0;
  var y: int = 0;
  event TICK;
  initial A;
  state A {}
  transition Grow from A on TICK internal priority normal {
    ${guard?'guard '+guard+';':''}
    action { ${action} }
  }
}`;
}

test('translated counters retain differences and fixed residues',()=>{
  const w=analyze(counter('x = x + 1000; y = y + 1000;', 'x == y AND x % 10 == 0'));
  assert.equal(w.firstUnsafeDispatch,'9007199254741');
  assert.equal(w.unsafeValue,'9007199254741000');
  assert.equal(w.variable,'x');
  assert.equal(analyze(counter('x = x - 2;')).unsafeValue,'-9007199254740992');
});

test('an extrapolation must cover every guard and intermediate expression',()=>{
  assert.equal(analyze(counter('x = x + 1;','x < 500')),null);
  assert.equal(analyze(counter('x = x + 1;','x != 111')),null);
  assert.equal(analyze(counter('x = x + 1;','x % 2 == 0')),null);
  assert.equal(analyze(counter('x = x + 1; y = (x + x) - x;')),null);
  assert.equal(analyze(counter('x = x + 1;').replace('state A {}','state A { invariant x < 100; }')),null);
});

for (const [id,n,prefix,period] of [
  ['163-TwoPhase','4503599627370498',3,1],
  ['151-UnboundedCycle','9007199254740992',0,2],
  ['224-UnboundedQuad','134217728',0,1]
]) test('checked trajectory and tamper rejection '+id,()=>{
  const src=sample(id),m=dpp.modelOf(src),factory=dpp.createV53StepEngineFactory(src);
  const w=analyze(src);
  assert.deepEqual([w.firstUnsafeDispatch,w.prefix,w.period],[n,prefix,period]);
  const verify=x=>verifyWitness(m,factory,x,Date.now()+3000);
  assert.ok(verify(JSON.parse(JSON.stringify(w))));
  for(const edit of [{period:0},{firstUnsafeDispatch:'5'},{series:[]},{unsafeValue:'0'},{transition:'Bad'}])
    assert.equal(verify({...w,...edit}),false);
  assert.equal(verifyWitness(m,factory,w,0),false);
});

test('doubling has a concrete witness and cannot pass CI',()=>{
  const w=analyze(counter('x = x * 2;').replace('x: int = 0','x: int = 1'));
  assert.equal(w.kind,'REPLAYED_PATH');
  assert.equal(w.replayedDispatches,53);
  const report={result:'PROVED',overflow:{result:'FOUND',witness:w}};
  assert.equal(assessProof(report).exitCode,1);
  assert.equal(assessProof(report,{strictCi:true}).exitCode,1);
  assert.equal(toSarif('test',report).runs[0].results[0].level,'error');
  assert.match(toJunitXml('test',report),/failures="1"/);
});

test('small distances agree with the engine across the boundary',()=>{
  for(const delta of [1,2,3,11,31,101]){
    const src=counter('x = x + '+delta+';').replace('x: int = 0','x: int = '+(Number.MAX_SAFE_INTEGER-100));
    const w=analyze(src);
    assert.equal(w.firstUnsafeDispatch,String(Math.floor(100/delta)+1));
    const e=dpp.createV53StepEngineFactory(src).createSession();
    assert.ok(e.start({}).ok);
    for(let i=1;i<Number(w.firstUnsafeDispatch);i++) assert.ok(e.dispatch('TICK',{}).ok);
    assert.equal(e.dispatch('TICK',{}).code,'EVAL_OVERFLOW');
  }
});

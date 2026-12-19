'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const d=require('@stateprove/dpp');
const {integerBox}=require('../packages/core/src/integer-box.cjs');
const src=require('node:fs').readFileSync(__dirname+'/../benchmarks/integers/retry.dpp','utf8');
const infer=text=>integerBox(d.modelOf(text),Date.now()+5000);

test('all reachable states of independent reset counters fit the API bounds',()=>{
  const report=d.proveDpp(src,{timeoutMs:15000});
  assert.equal(report.result,'PROVED');
  assert.equal(report.overflow.result,'NONE');
  const lemma=report.overflow.lemma;
  assert.equal(lemma.kind,'INTEGER_BOX');
  assert.deepEqual(lemma.bounds,[
    {variable:'attempts',min:'0',max:'3'},
    {variable:'queued',min:'0',max:'20'}
  ]);
  const session=d.createV53StepEngineFactory(src).createSession();
  assert.ok(session.start({}).ok);
  const queue=[session.snapshot()],seen=new Set(),events=d.modelOf(src).events;
  while(queue.length) {
    const before=queue.shift(),key=JSON.stringify(before.variables);
    if (seen.has(key)) continue;
    seen.add(key);
    for (const b of lemma.bounds) {
      const n=BigInt(before.variables[b.variable]);
      assert.ok(BigInt(b.min)<=n && n<=BigInt(b.max));
    }
    for (const {name} of events) {
      session.restore(before);
      const result=session.dispatch(name,{});
      if (result.code==='EVENT_GUARD_REJECTED') continue;
      assert.ok(result.ok && !result.rejected);
      queue.push(session.snapshot());
    }
  }
  assert.equal(seen.size,44);
});

test('reset and subsequent increments are checked in program order',()=>{
  const after=src.replace('attempts = 0;', 'attempts = 5; attempts = attempts + 2;');
  assert.equal(infer(after).bounds[0].max,'7');
  const before=src.replace('attempts = 0;', 'attempts = attempts + 9007199254740991; attempts = 0;');
  assert.equal(infer(before),null);
  const s=d.createV53StepEngineFactory(before).createSession();
  assert.ok(s.start({}).ok);
  assert.ok(s.dispatch('RETRY',{}).ok);
  assert.equal(s.dispatch('RESET',{}).code,'EVAL_OVERFLOW');
});

test('descending updates and strict reversed guards bound lower endpoints',()=>{
  const down=src.replace('18 >= queued','0 < queued').replace('queued + 2','queued - 2')
    .replace('queued = 0;', 'queued = 9;');
  assert.deepEqual(infer(down).bounds[1],{variable:'queued',min:'-1',max:'9'});
  assert.equal(infer(down.replace('0 < queued','queued <= 9')),null);
});

test('unbounded, conditional and unsupported operations supply no certificate',()=>{
  for (const text of [
    src.replace('guard attempts < Limit;',''),
    src.replace('attempts < Limit','attempts != Limit'),
    src.replace('attempts < Limit','attempts < Limit OR queued == 0'),
    src.replace('attempts < Limit','attempts + 1 <= Limit'),
    src.replace('attempts + 1','queued + 1'),
    src.replace('attempts = 0;','attempts = queued;'),
    src.replace('event ADD;', 'event ADD(n: int);'),
    src.replace('invariant','entry { attempts = 0; } invariant')
  ]) assert.equal(infer(text),null);
  assert.equal(integerBox(d.modelOf(src),0),null);
});

test('signed safe integer boundaries are inclusive and checked before a reset',()=>{
  for(const sign of [1,-1]) for(const gap of [0,1,2,3,4]) for(const step of [1,2,3,4,5]) {
    const text=src.replace('var queued: int = 0;', 'var queued: int = '+sign*(Number.MAX_SAFE_INTEGER-gap)+';')
      .replace(' AND queued <= 20','').replace('guard 18 >= queued;', '')
      .replace('queued = queued + 2;', 'queued = queued '+(sign>0?'+':'-')+' '+step+'; queued = 0;');
    const s=d.createV53StepEngineFactory(text).createSession();
    assert.ok(s.start({}).ok);
    const r=s.dispatch('ADD',{});
    assert.equal(r.ok,gap>=step);
    if (!r.ok) assert.equal(r.code,'EVAL_OVERFLOW');
    assert.equal(!!infer(text),r.ok);
  }
});

test('non-default initial inputs must survive fresh replay and tamper checks',()=>{
  const {integerWitness,verifyWitness}=require('../packages/core/src/integer-witness.cjs');
  const source=require('node:fs').readFileSync(__dirname+'/../benchmarks/prove/models/198-SeqOv.dpp','utf8');
  const m=d.modelOf(source),f=d.createV53StepEngineFactory(source);
  const w=integerWitness(m,f,Date.now()+2000);
  assert.deepEqual(w.initialInputs,{x:10});
  assert.deepEqual(w.steps.map(a=>a.name),['SET','GO']);
  assert.equal(w.firstUnsafeDispatch,'2');
  assert.ok(verifyWitness(m,f,JSON.parse(JSON.stringify(w)),Date.now()+2000));
  for(const initialInputs of [{x:0},{x:-1},{x:10,bogus:1},undefined])
    assert.equal(verifyWitness(m,f,{...w,initialInputs},Date.now()+2000),false);
});

test('exit actions are replayed by V53 and the report retains initial inputs',()=>{
  const {toSarif}=require('../packages/cli/src/reports.cjs');
  const {integerWitness}=require('../packages/core/src/integer-witness.cjs');
  const source=require('node:fs').readFileSync(__dirname+'/../benchmarks/prove/models/196-ExitOv.dpp','utf8');
  const f=d.createV53StepEngineFactory(source);
  const witness=integerWitness(d.modelOf(source),f,Date.now()+2000);
  const sarif=toSarif('exit',{result:'PROVED',overflow:{result:'FOUND',witness}});
  assert.match(sarif.runs[0].results[0].message.text,/"x":10/);
  const s=f.createSession();
  assert.ok(s.start(witness.initialInputs).ok);
  assert.ok(s.dispatch('SET',{}).ok);
  assert.equal(s.dispatch('GO',{}).code,'EVAL_OVERFLOW');
});

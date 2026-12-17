'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const dpp = require('@stateprove/dpp');

function model(id) {
  return fs.readFileSync(path.join(__dirname,'../benchmarks/prove/models',id+'.dpp'),'utf8');
}

for (const id of ['110-Descend','238-PairSplit2001','210-AutoLoop500',
                   '272-Steps','148-Pipeline12']) {
  test('checked invariant and safe integer bounds for '+id,()=>{
    const r=dpp.proveDpp(model(id),{timeoutMs:15000});
    assert.equal(r.result,'PROVED');
    assert.equal(r.overflow.result,'NONE');
    for(const obligation of ['init','step','safe']) assert.equal(r.certificate[obligation],true);
    if(id.includes('Pipeline')) assert.ok(r.modelLemmas.some(l=>l.kind==='O4'));
  });
}

test('a changed increment invalidates the parity argument',()=>{
  const source=model('238-PairSplit2001').replaceAll('2001','5').replace('x + 3','x + 4');
  const r=dpp.proveDpp(source,{timeoutMs:5000});
  assert.equal(r.result,'FAILS');
  assert.equal(r.code,'INVARIANT_FALSE');
});

test('an explicit parent outranks descendants, while a higher priority wildcard wins',()=>{
  const source=model('110-Descend').replace('to Bad priority normal','to Bad priority high');
  const r=dpp.proveDpp(source,{timeoutMs:5000});
  assert.equal(r.result,'FAILS');
  assert.equal(r.replay.at(-1).event,'HIT');
});

test('a timed control path is replayed with the actual counters and deadlines',()=>{
  const source=model('039-Mut82B');
  const r=dpp.proveDpp(source,{timeoutMs:15000});
  assert.equal(r.result,'FAILS');
  const e=dpp.createV53StepEngineFactory(source).createSession();
  assert.ok(r.replay.some(op=>op.op==='advance'));
  for (const [i,op] of r.replay.entries()) {
    const step=op.op==='start'?e.start(op.inputs):op.op==='advance'?e.advance(op.d):e.dispatch(op.event,op.args);
    if (i+1===r.replay.length) assert.equal(step.code,'INVARIANT_FALSE');
    else assert.ok(step.ok);
  }
});

test('periodic functions retain exact-real scope',()=>{
  const r=dpp.proveDpp(model('234-SinRange'),{timeoutMs:5000});
  assert.equal(r.result,'PROVED_EXACT_REALS');
  assert.equal(r.realInterval.status,'NOT_SUPPORTED');
});

test('a missed binary64 witness cannot be certified via rational arithmetic',()=>{
  const r=dpp.proveDpp(model('228-Numeric'),{quickConcrete:false,timeoutMs:5000});
  assert.notEqual(r.result,'PROVED');
  assert.notEqual(r.realInterval?.status,'CERTIFIED_BINARY64');
});

test('a coupled integer sum can put the accumulator on the right',()=>{
  const swapped = id => {
    const source = model(id);
    const reversed = source.replace('y = y + x;', 'y = x + y;');
    assert.notEqual(reversed, source);
    return dpp.proveDpp(reversed,{timeoutMs:10000,skipOverflow:true});
  };
  const safe = swapped('224-UnboundedQuad');
  assert.equal(safe.result,'PROVED');
  for(const obligation of ['init','step','safe']) assert.equal(safe.certificate[obligation],true);
  const bug = swapped('225-UnboundedQuadBug');
  assert.equal(bug.result,'FAILS');
  assert.equal(bug.code,'INVARIANT_FALSE');
  assert.equal(bug.replay.at(-1).code,bug.code);
});

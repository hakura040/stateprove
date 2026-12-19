'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const d=require('@stateprove/dpp');
const {integerWitness,verifyWitness}=require('../packages/core/src/integer-witness.cjs');
function run(src) {
  const m=d.modelOf(src),factory=d.createV53StepEngineFactory(src);
  const w=integerWitness(m,factory,Date.now()+5000);
  const verify=x=>verifyWitness(m,factory,x,Date.now()+5000);
  if (w) assert.ok(verify(JSON.parse(JSON.stringify(w))));
  return {w,verify,factory};
}

const cycle=`language dpp 1.0;
model Cycle {
  var x: int = 0;
  event ADD;
  event COMMIT;
  initial A;
  state A {}
  state B {}
  transition Raise from A on ADD external to B priority normal { action { x = x + 3; } }
  transition Reduce from B on COMMIT external to A priority normal { action { x = x - 2; } }
}`;
test('intermediate overflow precedes cycle-end overflow',()=>{
  const {w,verify}=run(cycle);
  assert.equal(w.kind,'INDUCTIVE_PATH');
  assert.deepEqual(w.steps.map(s=>s.name),['ADD','COMMIT']);
  assert.equal(w.firstUnsafeDispatch,String(2n*(BigInt(Number.MAX_SAFE_INTEGER)-2n)+1n));
  assert.equal(w.transition,'Raise');
  assert.equal(w.unsafeValue,'9007199254740992');
  assert.equal(verify({...w,steps:w.steps.slice().reverse()}),false);
  assert.equal(verify({...w,period:1}),false);
  assert.equal(verify({...w,firstUnsafeDispatch:'1'}),false);
});

test('a changing guard blocks extrapolation even when early turns agree',()=>{
  for (const cond of ['x < 500','x != 700','x <= 9007199254740988'])
    assert.equal(run(cycle.replace('action', 'guard '+cond+'; action')).w,null);
});

test('integer arguments are fixed per step and rechecked',()=>{
  const src=cycle.replace('event ADD;', 'event ADD(n: int);')
    .replace('action { x = x + 3;', 'guard n == 10; action { x = x + n;');
  const {w,verify}=run(src);
  assert.equal(w.steps[0].input.n,10);
  assert.equal(w.series.find(a=>a[0]==='x')[2],'8');
  const changed=structuredClone(w);
  changed.steps[0].input.n=1;
  changed.event=changed.event.replace('10','1');
  assert.equal(verify(changed),false);
});

test('timer advance and hierarchical timeout replay from start',()=>{
  const src=`language dpp 1.0;
model Nested {
  const Gap: duration = 1s;
  var x: int = 9007199254740989;
  event GO;
  initial Root;
  state Root {
    initial Idle;
    state Idle {}
    state Busy { timer t; entry { start Root.Busy.t for Gap; } }
  }
  transition Start from Root.Idle on GO external to Root.Busy priority normal {}
  transition Done from Root.Busy on timeout(Root.Busy.t) external to Root.Idle priority normal {
    action { x = x + 1; }
  }
}`;
  const {w,verify}=run(src);
  assert.equal(w.kind,'REPLAYED_PATH');
  assert.equal(w.firstUnsafeDispatch,'6');
  assert.equal(w.steps[1].duration,1000000);
  const bad=structuredClone(w);
  bad.steps[1].duration=1;
  bad.event=bad.event.replace('1000000','1');
  assert.equal(verify(bad),false);
});

test('ordinary replay agrees with the induction over short two-event cycles',()=>{
  for(const n of [17,50,121]) {
    const {w,factory}=run(cycle.replace('int = 0','int = '+(Number.MAX_SAFE_INTEGER-n)));
    const s=factory.createSession();
    assert.ok(s.start({}).ok);
    for(let i=0;i<=2*(n-2);i++){
      const r=s.dispatch(i%2?'COMMIT':'ADD',{});
      if(i===2*(n-2)) {
        assert.equal(r.code,'EVAL_OVERFLOW');
        assert.equal(w.firstUnsafeDispatch,String(i+1));
      } else assert.ok(r.ok && !r.rejected);
    }
  }
});

test('retry cycle resets one variable and preserves the other across turns',()=>{
  const src=require('node:fs').readFileSync(__dirname+
    '/../benchmarks/prove/models/157-MixedBoundedUnbounded.dpp','utf8');
  const {w}=run(src);
  assert.equal(w.kind,'INDUCTIVE_PATH');
  assert.deepEqual(w.steps.map(s=>s.name),['FAIL','FAIL','FAIL','RECOVER']);
  assert.equal(w.firstUnsafeDispatch,'9007199254740992');
  assert.equal(w.variable,'totalOps');
});

test('Boolean event arguments require concrete replay and respect the deadline',()=>{
  const src=cycle.replace('int = 0','int = 9007199254740989')
    .replace('event ADD;', 'event ADD(enabled: bool);')
    .replace('action', 'guard enabled; action');
  const {w,factory,verify}=run(src);
  assert.equal(w.kind,'REPLAYED_PATH');
  assert.equal(w.firstUnsafeDispatch,'1');
  assert.deepEqual(w.steps,[{name:'ADD',input:{enabled:true}}]);
  assert.equal(verify({...w,replayedDispatches:2}),false);
  assert.equal(verify({...w,steps:[]}),false);
  assert.equal(integerWitness(d.modelOf(src),factory,0),null);
});

test('an unreachable timer and a rejected event do not count as evidence',()=>{
  const src=cycle.replace('int = 0','int = 9007199254740990')
    .replace('state B {}','state B { timer t; }')
    .replace('action', 'guard x < 0; action');
  assert.equal(run(src).w,null);
});

'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const {readFileSync} = require('node:fs');
const dpp = require('@stateprove/dpp');
const {quadraticGrowth} = require('../packages/core/src/quadratic-growth.cjs');
const src = readFileSync(__dirname+'/../benchmarks/prove/models/224-UnboundedQuad.dpp','utf8');
const factory = text => dpp.createV53StepEngineFactory(text);
const analyze = text => quadraticGrowth(dpp.modelOf(text),factory(text),['y','x']);

test('quadratic estimate does not assert an executed failure or safe arithmetic',()=>{
  const r = dpp.proveDpp(src,{timeoutMs:20000});
  assert.equal(r.result,'PROVED');
  assert.equal(r.overflow.result,'NOT_EXCLUDED');
  assert.deepEqual(r.overflow.unbounded,['x','y']);
  const q = r.overflow.quadraticGrowth;
  assert.equal(q.firstUnsafeDispatch,'134217728');
  assert.equal(q.replayedDispatches,2);
  assert.equal(q.event,'STEP');
  assert.equal(r.overflow.atMostOperations,undefined);
  assert.equal(r.overflow.notShownInTime,undefined);
});

test('nonzero initial values and increments agree with integer recurrence',()=>{
  for (const step of [1,3,17,200000000000000]) {
    const text = src.replace('x: int = 0','x: int = 7').replace('y: int = 0','y: int = 5')
      .replace('x = x + 1;', 'x = x + '+step+';');
    const q = analyze(text);
    const n = BigInt(q.firstUnsafeDispatch);
    const total = i=>5n+7n*i+BigInt(step)*i*(i+1n)/2n;
    assert.ok(total(n-1n)<=9007199254740991n && total(n)>9007199254740991n);
    if (step>1000) {
      const session=factory(text).createSession();
      assert.ok(session.start({}).ok);
      for (let i=1n;i<n;i++) assert.ok(session.dispatch('STEP',{}).ok);
      assert.equal(session.dispatch('STEP',{}).code,'EVAL_OVERFLOW');
    }
  }
});

test('guarded, reordered, competing and interrupted paths are excluded',()=>{
  const model=dpp.modelOf(src);
  const reject = change=>{
    const m=structuredClone(model);
    const t=m.transitions.find(t=>t.trigger==='STEP');
    change(m,t,t.action.statements);
    assert.equal(quadraticGrowth(m,factory(src),['x','y']),null);
  };
  reject((m,t)=>{t.guard=m.transitions.find(u=>u.trigger==='CHECK').guard;});
  reject((m,t,statements)=>statements.reverse());
  reject((m,t)=>m.transitions.push({...t,id:'other'}));
  reject((m,t)=>{t.triggerKind='automatic';});
  reject(m=>m.timers.push({}));
  reject(m=>{m.states.find(s=>s.name===m.initial).invariant.operator='OR';});
  reject((m,t,statements)=>{statements[0].expression.right.value='0';});
  reject((m,t,statements)=>{statements[0].expression.right.value='9007199254740991';});
  reject(m=>{m.events.find(e=>e.name==='STEP').parameters.push({});});
  reject(m=>{m.values[0].type='real';});
});

test('a disagreeing execution engine cannot enable the shortcut',()=>{
  const m=dpp.modelOf(src);
  const other=factory(src.replace('x = x + 1;', 'x = x + 2;'));
  assert.equal(quadraticGrowth(m,other,['x','y']),null);
  assert.equal(quadraticGrowth(m,{createSession(){throw Error('unavailable');}},['x','y']),null);
});

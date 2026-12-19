'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const dpp = require('@stateprove/dpp');
const { certifyBox } = require('../packages/core/src/binary64-box.cjs');
const { evaluationBound } = require('../packages/core/src/bounds-analysis.cjs');
const calc = (expr, guard = 'x >= 0.0 AND x <= 1.0', upper = '1.0') => `language dpp 1.0;
model Calc {
  var x: real = 0.0;
  event GO;
  initial S;
  state S { invariant x >= 0.0 AND x <= ${upper}; }
  transition Update from S on GO internal priority normal {
    guard ${guard}; action { x = ${expr}; }
  }
}`;
const certify = src => certifyBox(dpp.modelOf(src), Infinity);

test('round at each operation, including the last ulp and subnormal results', () => {
  assert.equal(certify(calc('0.1 + 0.2', undefined, '0.3')), null);
  assert.equal(certify(calc('1.0 / x')), null);
  assert.equal(certify(calc('1.0 / (0.1 + 0.2 - 0.3)')), null);
  assert.equal(certify(calc('1.0 / (1.0 / 2.0 - 0.5)')), null);
  assert.equal(certify(calc('x * x * x')).writes[0].range[1], 1);
  const m = structuredClone(dpp.modelOf(calc('x / 2.0')));
  m.states[0].invariant.right.right.value = '5e-324';
  assert.equal(certifyBox(m, Infinity).writes[0].range[1], 0);
  m.transitions[0].action.statements[0].expression.operator = '*';
  assert.equal(certifyBox(m, Infinity), null);
});

test('only closed boxes with all writes and initial values checked can pass', () => {
  const good = calc('x * 0.5 + 0.5');
  assert.equal(certify(good).status, 'CERTIFIED_BINARY64');
  assert.equal(certify(good.replace('= 0.0;', '= 2.0;')), null);
  assert.equal(certify(good.replace('x * 0.5', 'x * 0.51')), null);
  assert.equal(certify(good.replace('x * 0.5', 'sin(x)')), null);
  assert.equal(certify(good.replace('x * 0.5', 'pow(x, 2.0)')), null);
  assert.equal(certify(good.replace('x = x *', 'x = 0.0; x = x *')), null);
  assert.equal(certifyBox(dpp.modelOf(good), 0), null);
  const m = structuredClone(dpp.modelOf(good));
  m.transitions.push(m.transitions[0]);
  assert.equal(certifyBox(m, Infinity), null);
});

test('signed products cover all four corners and agree with runtime samples', () => {
  const src = `language dpp 1.0;
model Product {
  var x: real = 0.0;
  event GO(a: real, b: real);
  initial S;
  state S { invariant x <= 12.0; }
  transition T from S on GO internal priority normal {
    guard a >= 0.0 AND a <= 3.0 AND b >= 0.0 AND b <= 4.0;
    action { x = (a - 2.0) * (b - 3.0); }
  }
}`;
  const [lo, hi] = certify(src).writes[0].range;
  assert.deepEqual([lo, hi], [-3,6]);
  const engine = dpp.createV53StepEngineFactory(src).createSession();
  assert.ok(engine.start().ok);
  for (const a of [0, 1.1, 2, 3]) for (const b of [0, 2.2, 3, 4]) {
    assert.ok(engine.dispatch('GO', {a,b}).ok);
    const x = engine.snapshot().variables.x;
    assert.ok(lo <= x && x <= hi);
  }
});

test('safe integer inputs are exact only up to the runtime limit', () => {
  const src = calc('to_real(k)', 'k >= 0 AND k <= 9007199254740991', '9007199254740991.0')
    .replace('event GO;', 'event GO(k: int);');
  assert.equal(certify(src).writes[0].range[1], Number.MAX_SAFE_INTEGER);
  const m = structuredClone(dpp.modelOf(src));
  m.transitions[0].guard.right.right.value = '9007199254740992';
  assert.equal(certifyBox(m, Infinity), null);
  const e = dpp.createV53StepEngineFactory(src).createSession();
  assert.ok(e.start().ok);
  assert.ok(e.dispatch('GO', {k:Number.MAX_SAFE_INTEGER}).ok);
  assert.equal(e.dispatch('GO', {k:2**53}).ok, false);
});

test('opt-in rounded proof uses the same evidence in synchronous and asynchronous calls', async () => {
  const src = calc('x * 0.5 + 0.5');
  const opts = { binary64Box:true, timeoutMs:10000 };
  const a = dpp.proveDpp(src,opts), b = await dpp.proveDppAsync(src,opts);
  for (const r of [a,b]) {
    assert.equal(r.result, 'PROVED');
    assert.equal(r.realInterval.method, 'inductive-box');
    assert.deepEqual(r.realInterval.writes[0].range, [0.5,1]);
  }
  for (const flag of ['realInterval','binary64'])
    assert.equal(dpp.proveDpp(src,{...opts,[flag]:false}).result,'PROVED_EXACT_REALS');
});

test('timer-free resource bound keeps the final auto probe and reverts for timers', () => {
  const m = structuredClone(dpp.modelOf(calc('x + 0.1')));
  m.limits.evaluations = 100;
  assert.equal(evaluationBound(m).firings, 1);
  m.transitions[0].triggerKind = 'auto';
  const auto = evaluationBound(m);
  assert.equal(auto.autoProbes, m.limits.microsteps+1);
  assert.ok(auto.bound > auto.limit);
  m.timers.push({name:'t'});
  assert.ok(evaluationBound(m).bound > auto.bound);
});

test('timer-free bound rejects an expensive auto loop that actually exhausts evaluations', () => {
  const guard = Array.from({length:60}, (_,i) => 'n >= ' + i + ' - 1000').join(' AND ');
  const src = `language dpp 1.0;
model Cost {
  var n: int = 0;
  event GO;
  initial A;
  state A {}
  state B {}
  transition Go from A on GO external to B priority normal { action { n = 0; } }
  transition Loop from B on auto internal priority normal {
    guard n < 900 AND ${guard}; action { n = n + 1; }
  }
}`;
  const r = dpp.proveDpp(src);
  assert.equal(r.result,'NOT_SUPPORTED');
  assert.ok(r.evaluations.bound > r.evaluations.limit);
  const engine = dpp.createV53StepEngineFactory(src).createSession();
  assert.ok(engine.start().ok);
  assert.equal(engine.dispatch('GO').diagnostic.related[0].code,'RESOURCE_EVALUATIONS');
});

test('unbounded inputs, nonfinite intermediates and invalid denominators cannot certify', () => {
  const src = calc('x / y','y >= 0.0').replace('event GO;', 'event GO(y: real);');
  assert.equal(certify(src), null);
  assert.equal(certify(src.replace('x / y','y * y - y * y')), null);
  assert.equal(certify(src.replace('x / y','y / y')), null);
  const safe = src.replace('y >= 0.0', 'y >= 1.0');
  assert.deepEqual(certify(safe).writes[0].range, [0,1]);
});

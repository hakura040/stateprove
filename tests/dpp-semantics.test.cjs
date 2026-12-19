'use strict';
// The V53 semantics promised by docs/dpp-language.en.md, checked on the engine
// and, where a property follows, on the prover (both must tell the same story).
const test=require('node:test');
const assert=require('node:assert/strict');
const dpp=require('@stateprove/dpp');

const model=(body,vars='var log: int = 0;')=>`language dpp 1.0;\nmodel M {\n  ${vars}\n${body}\n}\n`;
function session(src) {
  const s=dpp.createV53StepEngineFactory(src).createSession();
  const start=s.start({});
  return {s,start,vars:()=>s.snapshot().variables,state:()=>s.snapshot().state};
}
const prove=src=>dpp.proveDpp(src,{skipOverflow:true});

test('priority ranks interrupt > high > normal > low, regardless of declaration order',()=>{
  const levels=['low','normal','high','interrupt'];
  for (let top=1;top<levels.length;top++) {
    const body=['  event GO;','  initial A;','  state A {}',
      ...levels.slice(0,top+1).reverse().map((p,i)=>`  transition T${i} from A on GO internal priority ${p} { action { log = ${levels.indexOf(p)+1}; } }`)].join('\n');
    const m=session(model(body));
    assert.equal(m.s.dispatch('GO').ok,true);
    assert.equal(m.vars().log,top+1,levels[top]);
  }
});
test('at equal priority the deeper source wins, then a named path beats the same path with .*',()=>{
  const body=`  event GO;\n  initial P;\n  state P { initial C; state C { initial L; state L {} } }
  transition Any from * on GO internal priority normal { action { log = 1; } }
  transition Wide from P.* on GO internal priority normal { action { log = 2; } }
  transition Named from P on GO internal priority normal { action { log = 3; } }
  transition Deep from P.C.* on GO internal priority normal { action { log = 4; } }`;
  const m=session(model(body));
  m.s.dispatch('GO');
  assert.equal(m.vars().log,4);
  // Without the deepest one, P beats P.* at the same depth, and both beat *.
  const m2=session(model(body.replace(/\n  transition Deep[^\n]*/,'')));
  m2.s.dispatch('GO');
  assert.equal(m2.vars().log,3);
  const m3=session(model(body.replace(/\n  transition (Deep|Named)[^\n]*/g,'')));
  m3.s.dispatch('GO');
  assert.equal(m3.vars().log,2);
});
test('a tie at the top is TRANSITION_AMBIGUOUS and the prover reports it as a failure',()=>{
  const src=model(`  event GO;\n  initial A;\n  state A {}
  transition T1 from A on GO internal priority normal { action { log = 1; } }
  transition T2 from A on GO internal priority normal { action { log = 2; } }`);
  const m=session(src);
  const r=m.s.dispatch('GO');
  assert.equal(r.ok,false);
  assert.equal(r.rejected,false);
  assert.equal(r.code,'TRANSITION_AMBIGUOUS');
  const p=prove(src);
  assert.equal(p.result,'FAILS');
  assert.equal(p.code,'TRANSITION_AMBIGUOUS');
  // A guard that keeps the two apart removes the failure.
  const fixed=src.replace('priority normal { action { log = 2; } }','priority normal { guard log > 5; action { log = 2; } }');
  assert.match(prove(fixed).result,/^PROVED/);
});
test('an external transition runs exits from the leaf up, then the action, then entries down',()=>{
  // log records the order as decimal digits: exit L=1, exit P=2, action=3, entry Q=4, entry R=5.
  const src=model(`  event GO;\n  initial P;
  state P { initial L; exit { log = log * 10 + 2; } state L { exit { log = log * 10 + 1; } } }
  state Q { initial R; entry { log = log * 10 + 4; } state R { entry { log = log * 10 + 5; } } }
  transition T from P.L on GO external to Q priority normal { action { log = log * 10 + 3; } }`);
  const m=session(src);
  assert.equal(m.s.dispatch('GO').ok,true);
  assert.equal(m.vars().log,12345);
  assert.equal(m.state(),'Q.R');
});
test('an external self transition leaves and reenters; an internal one does neither',()=>{
  const states=`  initial A;\n  state A { entry { log = log * 10 + 1; } exit { log = log * 10 + 2; } }`;
  const ext=session(model(`  event GO;\n${states}\n  transition T from A on GO external to A priority normal { action { log = log * 10 + 3; } }`));
  assert.equal(ext.vars().log,1);
  ext.s.dispatch('GO');
  assert.equal(ext.vars().log,1231);
  const int=session(model(`  event GO;\n${states}\n  transition T from A on GO internal priority normal { action { log = log * 10 + 3; } }`));
  int.s.dispatch('GO');
  assert.equal(int.vars().log,13);
});
test('rejected events leave every value and the state unchanged',()=>{
  const m=session(model(`  event GO;\n  event NONE;\n  initial A;\n  state A {}\n  state B {}
  transition T from A on GO external to B priority normal { guard log > 0; action { log = 9; } }`));
  const before=JSON.stringify(m.s.snapshot());
  for (const [event,code] of [['GO','EVENT_GUARD_REJECTED'],['NONE','EVENT_UNHANDLED']]) {
    const r=m.s.dispatch(event);
    assert.equal(r.rejected,true,event);
    assert.equal(r.code,code);
    assert.equal(JSON.stringify(m.s.snapshot()),before);
  }
});
test('timers fire by deadline, ties by UTF-8 name order, and exiting cancels them',()=>{
  // Timer names b and a in state P: same deadline, so P.a fires before P.b.
  const src=model(`  event LEAVE;\n  initial P;
  state P { timer b; timer a; timer late; entry { start P.b for 10ms; start P.a for 10ms; start P.late for 30ms; } }
  state Q {}
  transition Ta from P on timeout(P.a) internal priority normal { action { log = log * 10 + 1; } }
  transition Tb from P on timeout(P.b) internal priority normal { action { log = log * 10 + 2; } }
  transition Tl from P on timeout(P.late) internal priority normal { action { log = log * 10 + 3; } }
  transition L from P on LEAVE external to Q priority normal {}`);
  const m=session(src);
  assert.equal(m.s.advance(20000).ok,true);
  assert.equal(m.vars().log,12);
  m.s.dispatch('LEAVE');
  assert.equal(m.s.advance(60000).ok,true);
  assert.equal(m.vars().log,12,'the late timer was canceled with P');
});
test('an unhandled timeout is an error and the prover finds it',()=>{
  const src=model(`  initial P;\n  state P { timer t; entry { start P.t for 5ms; } }`);
  const m=session(src);
  const r=m.s.advance(5000);
  assert.equal(r.ok,false);
  assert.equal(r.rejected,false);
  assert.equal(r.code,'EVENT_UNHANDLED');
  const p=prove(src);
  assert.equal(p.result,'FAILS');
  assert.equal(p.code,'EVENT_UNHANDLED');
});
test('round resolves ties away from zero; floor and ceil return integers',()=>{
  const cases=[['2.5',3],['-2.5',-3],['0.49999999999999994',0],['-0.5',-1],['1.4999',1],['-7.5',-8]];
  for (const [x,want] of cases) {
    const m=session(model(`  event GO;\n  initial A;\n  state A {}\n  transition T from A on GO internal priority normal { action { log = round(${x}); } }`));
    m.s.dispatch('GO');
    assert.equal(m.vars().log,want,x);
  }
  const m=session(model(`  event GO;\n  initial A;\n  state A {}\n  transition T from A on GO internal priority normal { action { log = floor(-1.5) * 100 + ceil(-1.5); } }`));
  m.s.dispatch('GO');
  assert.equal(m.vars().log,-201);
});
test('% keeps the sign of the dividend on the engine and in the proof',()=>{
  const m=session(model(`  event GO;\n  initial A;\n  state A {}\n  transition T from A on GO internal priority normal { action { log = (0 - 7) % 3 * 10 + 7 % (0 - 3); } }`));
  m.s.dispatch('GO');
  assert.equal(m.vars().log,-9); // -7 % 3 = -1, 7 % -3 = 1
  // x runs -1, -2, ...: x % 3 is never positive, so the invariant holds only with the sign of the dividend.
  const src=model(`  event DEC;\n  initial A;\n  state A { invariant x % 3 <= 0; }
  transition T from A on DEC internal priority normal { guard x > -20; action { x = x - 1; } }`,'var x: int = 0;');
  assert.match(prove(src).result,/^PROVED/);
  const bad=src.replace('invariant x % 3 <= 0','invariant x % 3 >= 0');
  const p=prove(bad);
  assert.equal(p.result,'FAILS');
  assert.equal(p.code,'INVARIANT_FALSE');
});
test('division by zero and integer overflow are errors, never silent values',()=>{
  const zero=session(model(`  event GO;\n  initial A;\n  state A {}\n  transition T from A on GO internal priority normal { action { log = 5 % log; } }`));
  const r=zero.s.dispatch('GO');
  assert.equal(r.code,'EVAL_DIV_ZERO');
  assert.equal(r.rejected,false);
  const big=session(model(`  event GO;\n  initial A;\n  state A {}\n  transition T from A on GO internal priority normal { action { log = log + 1; } }`,'var log: int = 9007199254740991;'));
  assert.equal(big.s.dispatch('GO').code,'EVAL_OVERFLOW');
  // log runs 0, 1, 2, 3: the fourth GO divides by zero, which the prover must find.
  const p=prove(model(`  event GO;\n  initial A;\n  state A {}\n  transition T from A on GO internal priority normal { guard log < 10; action { log = log + 1 + 0 * (5 % (3 - log)); } }`));
  assert.equal(p.result,'FAILS');
  assert.equal(p.code,'EVAL_DIV_ZERO');
  assert.equal(p.replay.filter(s=>s.op==='dispatch').length,4);
});
test('invariants of every active ancestor are checked after automatic transitions settle',()=>{
  // Entering P.C sets log = 5, an automatic step then sets it to 1: P allows 1, C would reject 5.
  const src=model(`  event GO;\n  initial A;\n  state A {}
  state P { initial C; invariant log < 3; state C { entry { log = 5; } } }
  transition Go from A on GO external to P priority normal {}
  transition Fix from P.C on auto internal priority normal { guard log == 5; action { log = 1; } }`);
  const m=session(src);
  assert.equal(m.s.dispatch('GO').ok,true);
  assert.equal(m.vars().log,1);
  assert.match(prove(src).result,/^PROVED/);
  // Without the automatic repair, the ancestor's invariant fails.
  const bad=src.replace(/\n  transition Fix[^\n]*/,'');
  assert.equal(session(bad).s.dispatch('GO').code,'INVARIANT_FALSE');
  assert.equal(prove(bad).code,'INVARIANT_FALSE');
});
test('an automatic loop without progress is an error on the engine and in the proof',()=>{
  const src=model(`  event GO;\n  initial A;\n  state A {}\n  state B {}
  transition Go from A on GO external to B priority normal {}
  transition Back from B on auto external to A priority normal {}
  transition Again from A on auto external to B priority normal { guard log == 0; }`);
  // start settles A -> B -> A -> ... : the loop is found at start.
  const m=session(src);
  assert.equal(m.start.ok,false);
  assert.equal(m.start.code,'NON_PROGRESS_LOOP');
  assert.equal(prove(src).result,'FAILS');
});
test('a counterexample from the prover replays to the same failure on a fresh engine',()=>{
  const src=model(`  event INC;\n  event RESET;\n  initial S;\n  state S { invariant count <= 3; }
  transition Inc from S on INC internal priority normal { guard count < 5; action { count = count + 2; } }
  transition Reset from S on RESET internal priority high { action { count = 0; } }`,'var count: int = 0;');
  const p=prove(src);
  assert.equal(p.result,'FAILS');
  const m=dpp.createV53StepEngineFactory(src).createSession();
  let last;
  for (const step of p.replay) last=step.op==='start'?m.start(step.inputs||{}):m.dispatch(step.event,step.args||{});
  assert.equal(last.code,p.code);
  assert.equal(last.code,'INVARIANT_FALSE');
});

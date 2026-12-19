'use strict';
const assert=require('node:assert/strict');
const test=require('node:test');
const fs=require('node:fs');
const api=require('@stateprove/dpp');
const shapes=require('../packages/core/src/proof-shapes.cjs');
const counter=n=>`language dpp 1.0;
model Count { var x: int = 0; event INC; initial S;
  state S { invariant no_hit: x != ${n}; }
  transition inc from S on INC internal priority normal {
    guard x < ${n+1}; action { x = x + 1; }
  }
}`;
const quadratic=`language dpp 1.0;
model Sum { var x: int = 0; var y: int = 0; event STEP; initial S;
  state S { invariant bound: y >= x; }
  transition add from S on STEP internal priority normal {
    guard x < 500; action { y = y + 2*x + 1; x = x + 1; }
  }
}`;
function ring(n) {
  const ids=Array.from({length:n},(_,i)=>i);
  return `language dpp 1.0;
model Ring { var step: int = 0; event NEXT; initial S0;
  ${ids.map(i=>'state S'+i+' { entry { step = '+i+'; } invariant ok'+i+': step == '+i+'; }').join('\n')}
  ${ids.map(i=>'transition t'+i+' from S'+i+' on NEXT external to S'+((i+1)%n)+' priority normal { }').join('\n')}
}`;
}
test('named conditions survive formatting',()=>{
  const formatted=api.formatDpp(counter(15));
  assert.ok(api.compileDpp(formatted).ok);
  assert.match(formatted,/invariant no_hit\s*:/);
});
test('invariant labels cannot mask another invariant or malformed syntax',()=>{
  const s=counter(15);
  assert.ok(api.compileDpp(s.replace('no_hit: ','')).ok);
  assert.ok(!api.compileDpp(s.replace('no_hit:','no_hit: :')).ok);
  assert.ok(!api.compileDpp(s.replace('invariant','invariant first: true; invariant')).ok);
});
test('concrete and quadratic hints are selected structurally',()=>{
  const timers=Array(12).fill({}), edges=timers.map(()=>({triggerKind:'timeout'}));
  const loop={timers,states:timers.map(()=>({leaf:true})),transitions:edges};
  const chain={timers,states:[...loop.states,{leaf:true}],transitions:[...edges,{triggerKind:'event'}]};
  assert.ok(shapes.probeFirst(api.modelOf(counter(200))));
  assert.ok(shapes.probeFirst(loop));
  assert.ok(!shapes.probeFirst(chain));
  assert.ok(shapes.hiddenSquare(api.modelOf(quadratic)));
  assert.ok(!shapes.hiddenSquare(api.modelOf(quadratic.replace('y >= x','y == x*x'))));
  assert.ok(!shapes.chain(chain,{},50));
  assert.ok(shapes.chain(chain,{},9000));
});
test('a leaf proposal needs all certificate checks and original integer safety',()=>{
  const source=ring(25);
  const proof=api.proveDpp(source,{timeoutMs:20000});
  assert.equal(proof.leafGraph?.leaves,25);
  assert.equal(proof.result,'PROVED');
  assert.equal(proof.overflow.result,'NONE');
  const bad=api.proveDpp(source.replace('step = 1;', 'step = 2;'),{timeoutMs:20000});
  assert.equal(bad.result,'FAILS');
  assert.equal(bad.code,'INVARIANT_FALSE');
  assert.ok(!bad.leafGraph);
});
test('short counterexample probes preserve the failed operation and invariant label',()=>{
  const r=api.proveDpp(counter(200),{timeoutMs:12000});
  assert.equal(r.result,'FAILS');
  assert.equal(r.replay.length,201);
  assert.equal(r.replay.at(-1).code,'INVARIANT_FALSE');
  assert.match(r.message,/no_hit/);
  const translation=require('../packages/cli/src/display-message.cjs');
  assert.match(translation(r.message,'en'),/Invariant no_hit failed/);
});
test('the offline Playground never includes trusted-source execution',()=>{
  const html=fs.readFileSync('packages/playground/index.html','utf8');
  assert.doesNotMatch(html,/load-trusted\.cjs|new Function\('exports'/);
});
test('quadratic candidates must survive certification and overflow validation',()=>{
  const r=api.proveDpp(quadratic,{timeoutMs:30000});
  assert.equal(r.result,'PROVED');
  assert.equal(r.overflow.result,'NONE');
  assert.ok(r.ice.learned.some(c=>r.certificate.invariant.includes(c)));
  assert.ok(r.certificate.init&&r.certificate.step&&r.certificate.safe);
});

test('leaf filtering preserves n-ary implications, comparison chains and exact integers', () => {
  const {byLeaf}=require('../packages/core/src/compose.cjs');
  const E={conf:()=>({leaf:'|leaf#a|'}),leaves:['A','B','C']};
  const check=(formula,want)=>assert.deepEqual([...byLeaf(E,formula).keys()],want,formula);
  check('(=> true true (= |leaf#a| 2))',[0,1]);
  check('(=> false true false)',[]);
  check('(=> true true |unknown#a|)',[0,1,2]);
  check('(= (- |leaf#a| 1 1) 0)',[0,1]);
  check('(= |leaf#a| 1 2)',[0,1,2]);
  check('(<= 0 |leaf#a| 1)',[2]);
  check('(<= 9007199254740993 9007199254740992)',[0,1,2]);
});

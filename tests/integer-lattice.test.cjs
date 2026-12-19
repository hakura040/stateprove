'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs');
const d=require('@stateprove/dpp');
const {integerLattice}=require('../packages/core/src/integer-lattice.cjs');
const {integerWitness}=require('../packages/core/src/integer-witness.cjs');
const read=p=>fs.readFileSync(__dirname+'/../benchmarks/'+p+'.dpp','utf8');
const src=read('integers/coupled');
const infer=s=>integerLattice(d.modelOf(s),Date.now()+3000);

test('guarded lattice transfers upper and lower bounds between counters',()=>{
  const lemma=infer(src);
  assert.deepEqual([lemma.lo,lemma.hi],['0','500']);
  assert.deepEqual(lemma.bounds.map(b=>[b.variable,b.min,b.max]),
    [['x','0','1000'],['y','0','1500']]);
  const s=d.createV53StepEngineFactory(src).createSession();
  assert.ok(s.start({}).ok);
  for(const event of ['ADD','REMOVE']) {
    for(let i=0;i<500;i++) {
      assert.equal(s.dispatch(event,{}).fired.length,1);
      const {x,y}=s.snapshot().variables;
      assert.equal(x*3,y*2);
      assert.ok(x>=0 && x<=1000 && y>=0 && y<=1500);
    }
    assert.equal(s.dispatch(event,{}).fired.length,0);
  }
});
test('the last safe step depends on the residue of the initial counter',()=>{
  const odd=read('integers/odd');
  assert.equal(infer(odd).bounds[0].max,'9007199254740991');
  assert.equal(infer(odd.replace('x: int = 1','x: int = 0')),null);
  assert.equal(infer(odd.replace('x <','x <=')),null);
});
test('negative stride and nondivisible guards round conservatively',()=>{
  const s=src.replace('y: int = 0','y: int = 1500').replace('x + 2; y = y +','x + 2; y = y -').replace('x - 2; y = y -','x - 2; y = y +')
    .replace('y >= 3','y <= 1498');
  assert.equal(infer(s).bounds[1].min,'0');
  assert.equal(infer(s.replace('y <= 1498','y <= 1500')).bounds[0].min,'-2');
});
test('reject intermediate overflow even if it cancels before commit',()=>{
  assert.equal(infer(src.replace('x = x + 2;', 'x = x + 9007199254740991; x = x - 9007199254740989;')),null);
});
test('unsupported effects, independent updates and expired budgets fail closed',()=>{
  for(const edit of [
    src.replace('x - 2','x - 1'),
    src.replace('x + 2','x * 2'),
    src.replace('x < 999','x + 1 < 1000'),
    src.replace('event ADD;', 'event ADD(n: int);'),
    src.replace('var x','input z: int = 0; var x'),
    src.replace('invariant','entry { x = 0; } invariant')
  ]) assert.equal(infer(edit),null);
  assert.equal(integerLattice(d.modelOf(src),0),null);
});
test('a disjunction is valid only when its exception agrees with the affine path',()=>{
  const s=read('prove/models/170-GuardHole');
  const check=text=>integerWitness(d.modelOf(text),d.createV53StepEngineFactory(text),Date.now()+3000);
  assert.equal(check(s).firstUnsafeDispatch,'4503599627370496');
  assert.equal(check(s.replace('y == 20','y == 21')),null);
  assert.equal(check(s.replace('x != 3 OR y == 6','x != 300 OR y == 601')),null);
});
test('automatic replay budget is shared across candidates',()=>{
  const src=read('prove/models/259-EvCharger');
  const f=d.createV53StepEngineFactory(src);
  let calls=0;
  const wrapped={createSession(opts){
    const s=f.createSession(opts);
    for(const name of ['dispatch','advance']) {
      const fn=s[name].bind(s);
      s[name]=(...args)=>{calls++;return fn(...args);};
    }
    return s;
  }};
  assert.equal(integerWitness(d.modelOf(src),wrapped,Date.now()+5000),null);
  assert.ok(calls>0 && calls<=4000,String(calls));
});

test('API keeps arithmetic bounds separate from invariant violations and opt-out',()=>{
  const odd=read('integers/odd');
  const safe=d.proveDpp(odd,{timeoutMs:15000});
  assert.equal(safe.result,'PROVED');
  assert.equal(safe.overflow.result,'NONE');
  assert.deepEqual(safe.overflow.lemma,infer(odd));
  assert.equal(d.proveDpp(odd,{timeoutMs:15000,skipOverflow:true}).overflow?.lemma,undefined);
  const bad=src.replace('y >= 3','y >= 0');
  assert.equal(d.proveDpp(bad,{timeoutMs:15000}).result,'FAILS');
});

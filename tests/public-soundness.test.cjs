'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const os = require('node:os');
const {createMachine, createActor, assign} = require('xstate');
const {proveXState} = require('@stateprove/xstate');
const {runText} = require('@stateprove/smt');
const {runCli} = require('@stateprove/cli');

function capture(...args) {
  let out='',err='';
  const exit=runCli(args,{stdout:{write:s=>out+=s},stderr:{write:s=>err+=s}});
  return {exit,out,err};
}
function temp(t) {
  const dir=fs.mkdtempSync(path.join(os.tmpdir(),'sp-check-'));
  t.after(()=>fs.rmSync(dir,{recursive:true,force:true}));
  return file=>path.join(dir,file);
}

test('static XState verification respects JS assignment order, escape decoding and sync guards',()=>{
  for (const [actions,guard,expected] of [
    [assign(({context})=>({...context,a:1})),undefined,'PROVED'],
    [assign(({context})=>({a:1,...context})),undefined,'NOT_SUPPORTED'],
    [undefined,({context})=>context.status==='A','FAILS'],
    [undefined,({context})=>context.status==='\x41','FAILS'],
    [undefined,({context})=>context.status==='\u0041','FAILS'],
    [undefined,({context})=>context.status==='\u{41}','FAILS'],
    [undefined,async()=>false,'NOT_SUPPORTED']
  ]) {
    const machine=createMachine({id:'Sample',initial:'Ready',context:{a:0,status:'A'},
      states:{Ready:{on:{GO:{target:'Done',actions,guard}}},Done:{meta:{invariant:'a == 1'}}}});
    const actor=createActor(machine).start();
    actor.send({type:'GO'});
    const {value,context}=actor.getSnapshot();
    actor.stop();
    assert.equal(value,'Done');
    const report=proveXState(machine,{replayOnActor:true});
    assert.equal(report.result,expected);
    assert.equal(report.result==='PROVED',context.a===1);
  }
});

test('SMT restores declarations, definitions and outer assertions across nested scopes',()=>{
  const input=`
    (declare-const keep Bool) (assert keep)
    (push 1) (declare-const x Int) (assert (> x 0)) (assert (< x 1)) (check-sat)
    (push 1) (define-fun f () Int 2) (pop 1) (check-sat)
    (pop 1) (declare-const x Real) (assert (> x 0)) (assert (< x 1)) (check-sat)
    (push 2) (declare-fun f (Int) Int) (assert (= (f 1) 4)) (pop 2)
    (define-fun f () Bool true) (assert f) (check-sat)
    (assert (not keep)) (check-sat)`;
  assert.deepEqual(runText(input).answers,['unsat','unsat','sat','sat','unsat']);
  assert.throws(()=>runText('(push 1)(declare-const a Bool)(pop 1)(assert a)'));
  assert.throws(()=>runText('(set-option :global-declarations true)'));
});

test('quoted simple SMT identifiers have lexical scope',()=>{
  for(const [outer,inner] of [['x','|x|'],['|x|','x']]){
    const src='(declare-const '+outer+' Int)(assert (= x 1))(assert (let (('+inner+' 2)) (= '+outer+' 1)))(check-sat)';
    assert.deepEqual(runText(src).answers,['unsat']);
  }
  assert.deepEqual(runText('(define-fun |f| ((|x| Int)) Int x)(assert (= (f 1) 2))(check-sat)').answers,['unsat']);
});

test('CLI rejects ignored properties, malformed flags and ambiguous formats',()=>{
  for(const args of [['--solver'],['--solver','typo'],['--ablation','bad'],['--ablation','--json'],
    ['--lean-out'],['--lean-bin'],['--json','--junit'],['--strict-ci','--json','--sarif'],
    ...['--certify-lean','--emit-lean','--lean-gen','--export-chc','--export-smt2','--ablation'].map(flag=>
      ['--property','false',flag,...(flag==='--ablation'?['no-ice']:[])])]){
    const r=capture('examples/payment-checkout.dpp',...args);
    assert.equal(r.exit,2,args.join(' '));
    assert.equal(r.out,'');
    assert.ok(r.err);
  }
});

test('static XState CI compares source and IR, even when both proofs succeed',t=>{
  const file=temp(t), model=file('sample.json');
  for(const n of [1,2]){
    fs.writeFileSync(model,JSON.stringify({id:'Sample',initial:'Ready',context:{n},
      states:{Ready:{meta:{invariant:'n >= 0'}}}}));
    const r=capture(model,'--strict-ci','--json','--verify-cert');
    assert.equal(r.exit,0,r.err);
    const report=JSON.parse(r.out);
    assert.ok(report.scope.ir && report.scope.source);
    fs.writeFileSync(file(String(n)),r.out);
  }
  assert.equal(capture('compare',file('1'),file('1')).exit,0);
  const r=capture('compare',file('1'),file('2'));
  assert.equal(r.exit,2);
  assert.ok(JSON.parse(r.out).changes.some(c=>c.key==='scope'));
});

test('Lean verification returns the checked text and only accepts a checked result',t=>{
  const file=temp(t), source=file('tiny.dpp'), out=file('checked.lean');
  fs.writeFileSync(source,'language dpp 1.0; model Tiny { var n: int = 0; event GO; initial Ready; state Ready { invariant n >= 0; } transition Step from Ready on GO internal priority normal { action { n = 1; } } }');
  const args=[source,'--certify-lean','--lean-out',out,'--lean-bin'];
  const missing=capture(...args,file('missing'));
  assert.equal(missing.exit,2);
  assert.equal(fs.existsSync(out),false);
  if(process.env.STATEPROVE_LEAN){
    const r=capture(...args,process.env.STATEPROVE_LEAN);
    assert.equal(r.exit,0,r.out);
    assert.equal(JSON.parse(r.out).ok,true);
    assert.match(fs.readFileSync(out,'utf8'),/#print axioms no_error/);
  }
});

test('static callbacks agree with actors for both safe and unsafe inputs', () => {
  const { checkStatic } = require('../benchmarks/xstate/fuzz/static.cjs');
  const totals = checkStatic(10);
  assert.deepEqual(totals, { PROVED: 2, FAILS: 8 });
});

test('unsupported JS callbacks cannot silently become proofs', () => {
  const context = { a: 100 };
  for (const guard of [
    () => context.a === 100,
    ({event: context}) => context.a === 100,
    ({context = {}}) => context.a === 0,
    ({context}) => context?.a === 0,
    ({context}) => { return
      context.a === 0; },
    ({context}) => { context.a++; return true; },
    ({context}) => context.a == '0'
  ]) {
    const machine = createMachine({initial:'Ready',context:{a:0},states:{
      Ready:{on:{GO:{target:'Done',guard}}},Done:{meta:{invariant:'a == 1'}}
    }});
    assert.equal(proveXState(machine).result, 'NOT_SUPPORTED', guard.toString());
  }
});

test('strict proof assessment requires evidence and preserves counterexample exit status', () => {
  const { assessProof } = require('@stateprove/core');
  const checks = {init:true,step:true,safe:true};
  const report = {result:'PROVED',overflow:{result:'NONE'},certificate:{...checks,independent:checks}};
  const strict = result => assessProof(result,{strictCi:true});
  assert.equal(strict(report).exitCode,0);
  assert.equal(strict({...report,certificate:checks}).exitCode,2);
  assert.equal(strict({result:'FAILS'}).exitCode,1);
  assert.equal(strict({result:'PROVED_EXACT_REALS'}).exitCode,2);
  assert.equal(assessProof({result:'PROVED_EXACT_REALS'}).exitCode,0);
  assert.deepEqual(strict({result:'PROVED'}).ci.reasons,['OVERFLOW_UNAVAILABLE','CERTIFICATE_UNVERIFIED']);
});

'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const api=require('@stateprove/xstate/typescript.cjs');
const source=require('node:fs').readFileSync('examples/ts/stock.ts','utf8');
test('parse trusted subset without executing source',()=>{
  assert.equal(api.parse(source).config.initial.text,'open');
  assert.throws(()=>api.parse(source+'throw Error();'),{code:'EXTRA_STATEMENT',line:18});
  assert.throws(()=>api.parse(source+'('),{code:'SYNTAX'});
  assert.throws(()=>api.parse(source.replace('states:', 'invoke: {}, states:')),{code:'INVALID_KEY'});
});
test('reject effects, mutation, computed reads and async handlers',()=>{
  api.checkSyntax(source);
  for (const expr of ['Date.now()','context.units++','context["units"]','new Date()','context.units = 0'])
    assert.throws(()=>api.checkSyntax(source.replace('context.units - 1',expr)),{code:'UNSUPPORTED_EFFECT_OR_SYNTAX'});
  assert.throws(()=>api.checkSyntax(source.replace('TAKE: (','TAKE: async (')),{code:'EXPECTED_ARROW'});
});
test('CFG retains both paths including fallthrough',()=>{
  const {paths}=api.analyze(source).handlers[0];
  assert.deepEqual(paths.map(p=>p.conditions[0][1]),[true,false]);
  assert.throws(()=>api.analyze(source.replace('return { context: { units: context.units } };','')),{code:'MISSING_RETURN'});
  assert.throws(()=>api.analyze(source.replace('initial: \'open\'','initial: \'closed\'')),{code:'INVALID_INITIAL'});
});
test('SSA reads pre-state, resolves locals and refuses unbound names',()=>{
  const p=api.ssa(source.replace('if (','const old = context.units; if (').replace('units: context.units -','units: old -'));
  const delta=p.operations[p.edges[0].writes[0]];
  assert.equal(p.operations[delta.args[0]].value,'units');
  assert.throws(()=>api.ssa(source.replace('units - 1','units - external')),{code:'UNBOUND_LOCAL'});
  assert.throws(()=>api.ssa(source.replace('units - 1','units - true')),{code:'TYPE_MISMATCH'});
});
test('lower strict comparisons and branches into shared encoder AST',()=>{
  const nodes=api.expressions(source.replace('context.units - 1','context.units === 1 ? 0 : context.units - 1'));
  const ite=nodes.find(n=>n.kind==='ConditionalExpression');
  assert.equal(ite.test.operator,'==');
  assert.equal(ite.alternate.left.parts[0],'v_units');
  assert.throws(()=>api.expressions(source.replace('units - 1','units / 2')));
});
const core=require('@stateprove/core');
test('IR stages assignments for simultaneous exchange and state change',()=>{
  const swap=source.replace('units: 3','units: 3, other: 7')
    .replace('return { context: { units: context.units - 1 }','return { target: "closed", context: { units: context.other, other: context.units }')
    .replace('units: context.units }','units: context.units, other: context.other }')
    .replace('open: {','closed: {}, open: {');
  const m=api.compile(swap),s=core.createIRStepEngineFactory(m).createSession();
  s.start();s.dispatch('TAKE',{});
  const {state,variables}=s.snapshot();
  assert.deepEqual([state,variables.v_units,variables.v_other],['closed',7,3]);
  assert.ok(core.encoder(m));
});
const faulty=source.replace('> 0','>= 0');
test('shared IC3ia proves stock and finds an off-by-one counterexample',()=>{
  const r=api.proveMath(source);
  assert.equal(r.result,'PROVED');
  assert.match(r.solver,/IC3ia/);
  const bad=api.proveMath(faulty);
  assert.equal(bad.result,'FAILS');
  assert.equal(bad.replay.filter(s=>s.op==='dispatch').length,4);
  assert.equal(api.proveMath(source.replace('units - 1','units / 2')).result,'UNKNOWN');
});
const boundary=source.replace('units: 3','units: 9007199254740991');
test('JS safe integers include intermediates and eager const, honor short circuit',()=>{
  const overflow=boundary.replace('context.units - 1','(context.units + 1) - 1');
  assert.equal(api.prove(overflow).code,'EVAL_OVERFLOW');
  assert.equal(api.prove(boundary.replace('if (','const tmp = context.units + 1; if (')).code,'EVAL_OVERFLOW');
  assert.equal(api.prove(boundary.replace('units: 9007199254740991','units: 9007199254740992')).result,'UNKNOWN');
  assert.equal(api.prove(source).result,'PROVED');
  assert.equal(api.prove(source.replace('context.units - 1','false ? context.units + 9007199254740991 : context.units - 1')).result,'PROVED');
});
const x=require('xstate-v6');
test('replay original TS on fresh Actor, distinguish invisible intermediates',()=>{
  const report=api.proveMath(faulty);
  const live=api.replayTrusted(faulty,x,report);
  assert.equal(live.confirmed,true,live.reason);
  assert.deepEqual([live.step,live.context.units],[4,-1]);
  assert.equal(api.replayTrusted(source,x,report).confirmed,false);
  const plus=boundary.replace('units - 1','units + 1');
  assert.ok(api.replayTrusted(plus,x,api.prove(plus)).confirmed);
  const hidden=plus.replace('units + 1','units + 1 - 1');
  assert.equal(api.replayTrusted(hidden,x,api.prove(hidden)).reason,'NOT_OBSERVABLE_ON_ACTOR');
});
test('static TS CLI separates proof, counterexample and unsupported input',()=>{
  const {runCli}=require('@stateprove/cli');
  for (const [file,status] of [['stock.ts',0],['stock-bug.ts',1],['../../tests/research-types.ts',2]]) {
    let output='';
    const code=runCli(['ts','examples/ts/'+file],{stdout:{write:s=>{output+=s;}}});
    assert.equal(code,status);
    assert.equal(JSON.parse(output).result,['PROVED','FAILS','UNKNOWN'][status]);
  }
});

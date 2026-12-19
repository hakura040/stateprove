'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const {counter}=require('../benchmarks/integers/cases.cjs');
const x=require('@stateprove/xstate');
const ts=require('@stateprove/xstate/typescript.cjs');
const {createMachine,assign}=require('xstate');
const {analyzeSource}=require('../packages/cli/src/typescript.cjs');
const {proveText}=require('../packages/cli/src/mcp-xstate.cjs');
function machine(n) {
  const {v5}=counter(n);
  v5.states.A.on.INC.actions=assign({n:({context})=>context.n+1});
  return createMachine(v5);
}

test('deep counter has an exact decimal witness across v5, v6 MCP and DPP',async()=>{
  const c=counter();
  const d=require('@stateprove/dpp').proveDpp(c.dpp);
  assert.equal(d.overflow.witness.firstUnsafeDispatch,'9007199254740992');
  for (const r of [x.proveXState(c.v5),await x.proveXStateAsync(c.v5),proveText({typescript:c.v6})]) {
    assert.equal(r.result,'FAILS');
    assert.equal(r.code,'EVAL_OVERFLOW');
    assert.equal(r.overflow.witness.firstUnsafeDispatch,d.overflow.witness.firstUnsafeDispatch);
    assert.equal(r.replay,undefined);
    assert.equal(r.confirmation.confirmed,false);
  }
});
test('requested actor confirmation never stands in for a compressed model path',()=>{
  for (const r of [x.proveXState(machine(0),{replayOnActor:true}),
    analyzeSource(counter().v6,{replayFile:__filename})]) {
    assert.equal(r.result,'UNKNOWN');
    assert.equal(r.code,'REPLAY_LIMIT');
    assert.equal(r.modelResult,'FAILS');
  }
});
test('v5 and v6 actors reach the unsafe value after 5001 events',()=>{
  const n=Number.MAX_SAFE_INTEGER-5000;
  const a=x.proveXState(machine(n),{replayOnActor:true});
  assert.equal(a.actorReplay.code,'EVAL_OVERFLOW');
  assert.equal(a.actorReplay.trace.length,5002);
  const b=analyzeSource(counter(n).v6,{replayFile:__filename});
  assert.equal(b.confirmation.confirmed,true);
  assert.equal(b.confirmation.step,5001);
  assert.equal(b.confirmation.context.n,2**53);
  assert.equal(a.actorReplay.trace.at(-1).snapshot.variables.n,2**53);
});
test('bounded guards remain safe and witness opt-out is respected',()=>{
  const c=counter();
  assert.equal(x.proveXState(c.v5,{integerWitness:false}).overflow.result,'NOT_EXCLUDED');
  c.v5.states.A.on.INC.guard='n < 50000';
  const guarded=c.v6.replace('return','if(context.n<50000)return')
    .replace('+1}}','+1}};return {context:{n:context.n}}');
  for (const r of [x.proveXState(c.v5),ts.prove(guarded)]) {
    assert.equal(r.result,'PROVED');
    assert.equal(r.overflow.result,'NONE');
  }
});
test('an unsafe intermediate hidden by a second operation is not actor-confirmed',()=>{
  const {v5,v6}=counter(Number.MAX_SAFE_INTEGER);
  v5.states.A.on.INC.actions=assign({n:({context})=>(context.n+1)-1});
  const a=x.proveXState(createMachine(v5),{replayOnActor:true});
  const b=analyzeSource(v6.replace('context.n+1','(context.n+1)-1'),{replayFile:__filename});
  for (const r of [a,b]) {
    assert.equal(r.result,'UNKNOWN');
    assert.equal(r.code,'REPLAY_MISMATCH');
  }
  assert.equal(b.confirmation.reason,'NOT_OBSERVABLE_ON_ACTOR');
});
test('v5 and v6 prove the same bound on an event argument',()=>{
  const {v5,v6}=counter();
  v5.states.A.on.INC={guard:'event.amount <= 50000',actions:x.assign({n:'event.amount'})};
  v5.meta.invariant='n <= 50000';
  const source=v6.replace('({context})=>{return {context:{n:context.n+1}}',
    '({context,event})=>{if(event.amount<=50000)return {context:{n:event.amount}};return {context:{n:context.n}}')
    .replace('context.n>=0','context.n<=50000');
  const opts={eventParameters:{INC:['amount']}};
  for (const r of [x.proveXState(v5,opts),proveText({typescript:source,...opts})]) {
    assert.equal(r.result,'PROVED');
    assert.equal(r.overflow.result,'NONE');
    assert.equal(r.overflow.lemma.kind,'INTEGER_INPUTS');
  }
});

test('SARIF never describes a compressed path as an actor replay',()=>{
  const {toSarif}=require('../packages/cli/src/reports.cjs');
  const report={result:'FAILS',code:'EVAL_OVERFLOW',confirmation:{confirmed:false,reason:'REPLAY_LIMIT'}};
  assert.doesNotMatch(JSON.stringify(toSarif('counter.ts',report)),/confirmed by replay/);
});

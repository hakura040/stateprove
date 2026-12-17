'use strict';
const {test} = require('node:test');
const assert = require('node:assert/strict');
const v5 = require('@stateprove/xstate');
const v6 = require('@stateprove/xstate/typescript.cjs');
const {subject,run,options} = require('../benchmarks/capacity/payload.cjs');
const {guardPaths} = require('../packages/core/src/guard-paths.cjs');

for(const format of ['v5','v6','dpp']) {
  test(format+' derives the boundary from the balance and verifies the fix',()=>{
    const r=run(format,113,true);
    assert.equal(r.result,'FAILS');
    assert.equal(r.amount,131);
    if(format!=='dpp') assert.equal(r.confirmed,true);
    assert.equal(run(format,113,false).result,'PROVED');
  });
}

test('same parameter name on consecutive dispatches carries independent values',async()=>{
  const m={initial:'s',context:{x:0},meta:{invariant:'x >= 0'},states:{
    s:{on:{SET:{guard:'event.n >= 0',target:'a',actions:v5.assign({x:'event.n'})}}},
    a:{on:{PAY:{guard:'!(x != 71 || event.n != x + 42)',actions:v5.assign({x:'x - event.n'})}}}
  }};
  const r=await v5.proveXStateAsync(m,{eventParameters:{SET:['n'],PAY:['n']}});
  assert.equal(r.result,'FAILS');
  assert.deepEqual(r.replay.slice(1).map(s=>s.args.n),[71,113]);
});

test('reject undeclared, unsafe, duplicate or shadowing fields and tampered actor input',()=>{
  const m=subject('v5',113,true), s=subject('v6',113,true);
  for (const fields of [[],['amount','amount'],['balance'],['type'],['__proto__'],['other']]) {
    assert.equal(v5.proveXState(m,{eventParameters:{PAY:fields}}).result,'NOT_SUPPORTED');
  }
  assert.equal(v5.proveXState(m).result,'NOT_SUPPORTED');
  assert.equal(v6.prove(s).result,'UNKNOWN');
  const r=v6.prove(s,options);
  for (const args of [{},{amount:131,type:'PAY'},{amount:1.25},{amount:2**53}]) {
    r.replay.at(-1).args=args;
    assert.equal(v6.replayTrusted(s,require('xstate-v6'),r,options).confirmed,false);
  }
});

test('guided inputs satisfy strict, inclusive, reversed and negated integer constraints',()=>{
  for(const [guard,n] of [['event.amount > 110',111],['!(event.amount >= -12)',-13],
    ['event.amount >= 9007199254740991',Number.MAX_SAFE_INTEGER],
    ['-9007199254740991 >= event.amount',Number.MIN_SAFE_INTEGER],
    ['event.amount * 2 == 3 || event.amount == 231',231]]) {
    const m={initial:'s',context:{},states:{s:{on:{PAY:{guard}}}}};
    const values=[...guardPaths(v5.xstateToIR(m,options),Infinity)].map(p=>p[0].arguments.amount);
    assert.ok(values.includes(n),guard);
    assert.ok(values.every(Number.isSafeInteger));
  }
});

// The outer guard bounds all accepted inputs. The only transition goes to
// a terminal state, so enumerating [-3,3] covers every reachable successor.
test('proof verdict agrees with exhaustive one-step integer models',()=>{
  for(let k=-3;k<=3;k++) for(const neg of [true,false]) {
    const condition='(event.amount < '+k+' || event.amount == 2)';
    const guard='event.amount >= -3 && event.amount <= 3 && '+(neg?'!':'')+condition;
    const m={initial:'s',context:{x:0},meta:{invariant:'x >= 0'},states:{
      s:{on:{PAY:{guard,target:'end',actions:v5.assign({x:'event.amount'})}}},end:{}
    }};
    const failures=Array.from({length:7},(_,i)=>i-3).filter(n=>n<0 && ((n<k||n===2)!==neg));
    const r=v5.proveXState(m,options);
    assert.equal(r.result,failures.length?'FAILS':'PROVED',guard);
    if(failures.length) assert.ok(failures.includes(r.replay.at(-1).args.amount));
  }
});

test('standalone v5 replay validates the declared integer arguments',()=>{
  const model=subject('v5',113,true);
  const r=v5.proveXState(model,options);
  assert.ok(v5.replayOnXStateActor(model,r.replay,undefined,options).failed);
  r.replay.at(-1).args={amount:131.5};
  assert.throws(()=>v5.replayOnXStateActor(model,r.replay,undefined,options),/INVALID_ARGUMENTS/);
});

test('guarded integer boundary overflow is confirmed in a v6 actor',()=>{
  const source=subject('v6',113,true).replace('context.balance-event.amount','context.balance+event.amount');
  const r=v6.prove(source,options);
  assert.equal(r.code,'EVAL_OVERFLOW');
  assert.equal(r.replay.at(-1).args.amount,Number.MAX_SAFE_INTEGER);
  assert.equal(v6.replayTrusted(source,require('xstate-v6'),r,options).confirmed,true);
});

test('DPP and v6 match the same exhaustive integer oracle for disjunction and negation',()=>{
  const dpp=require('@stateprove/dpp');
  for(let k=-3;k<=3;k++) for(const neg of [false,true]) {
    const failures=Array.from({length:7},(_,i)=>i-3).filter(n=>n<0 && ((n<k||n===2)!==neg));
    const source=`import {createMachine} from 'xstate-v6';
export const machine=createMachine({id:'Range',initial:'s',context:{x:0},states:{
s:{on:{PAY:({context,event})=>{
if (event.amount >= -3 && event.amount <= 3 && ${neg?'!':''}(event.amount < ${k} || event.amount === 2))
return {target:'end',context:{x:event.amount}};
return {target:'end',context:{x:0}};
}}},end:{}}});
export const invariant=({context})=>context.x>=0;`;
    const spec=`language dpp 1.0;
model Range { var x: int = 0; event PAY(amount: int); initial s;
state s { invariant x >= 0; } state done { invariant x >= 0; }
transition T from s on PAY external to done priority normal {
guard amount >= -3 AND amount <= 3 AND ${neg?'NOT ':''}(amount < ${k} OR amount == 2);
action { x = amount; } } }`;
    for(const r of [v6.prove(source,options),dpp.proveDpp(spec,{timeoutMs:2000})]) {
      assert.equal(r.result, failures.length?'FAILS':'PROVED',JSON.stringify({k,neg,code:r.code}));
      if(failures.length) assert.ok(failures.includes(r.replay.at(-1).args.amount));
    }
  }
});

'use strict';
const assert = require('node:assert/strict');
const v5 = require('../../packages/xstate');
const v6 = require('../../packages/xstate/typescript.cjs');
const dpp = require('../../packages/dpp');
const options = {eventParameters:{PAY:['amount']}, timeoutMs:2000};

function subject(format,base,bug) {
  const cmp = bug ? '>' : '<=';
  if (format==='dpp') return `language dpp 1.0;
model Wallet { var balance: int = ${base}; event PAY(amount: int);
initial open; state open { invariant balance >= 0; }
transition T from open on PAY external to open priority normal {
guard (amount > 0 AND amount ${cmp} balance + ${bug?17:0}) OR amount == 0;
action { balance = balance - amount; } } }`;
  if (format==='v6') return `import {createMachine} from 'xstate-v6';
export const machine=createMachine({id:'Wallet',initial:'open',context:{balance:${base}},states:{
open:{on:{PAY:({context,event})=>{
if ((event.amount > 0 && event.amount ${cmp} context.balance + ${bug?17:0}) || event.amount === 0)
return {context:{balance:context.balance-event.amount}};
return {context:{balance:context.balance}};
}}}}});
export const invariant=({context})=>context.balance>=0;`;
  const runtime = require('xstate');
  return runtime.createMachine({id:'Wallet',initial:'open',context:{balance:base},
    meta:{invariant:'balance >= 0'},states:{open:{on:{PAY:{
      guard:bug ? ({context,event})=>(event.amount > 0 && event.amount > context.balance+17) || event.amount===0
        : ({context,event})=>(event.amount > 0 && event.amount <= context.balance) || event.amount===0,
      actions:runtime.assign({balance:({context,event})=>context.balance-event.amount})
    }}}}});
}

function run(format,base,bug) {
  const model=subject(format,base,bug);
  const start=performance.now();
  const r=format==='dpp'?dpp.proveDpp(model,{timeoutMs:2000}):format==='v5'?
    v5.proveXState(model,{...options,replayOnActor:true}):v6.prove(model,options);
  const ms=+(performance.now()-start).toFixed(2);
  const amount=r.replay?.at(-1).args?.amount;
  const confirmed=bug && format==='v6'?v6.replayTrusted(model,require('xstate-v6'),r,options).confirmed:
    bug && format==='v5'?r.actorReplay?.failed:undefined;
  return {format,base,bug,ms,result:r.result,code:r.code,amount,confirmed};
}
if (require.main===module) {
  for (const base of [113,997,4096]) for (const format of ['v5','v6','dpp']) for (const bug of [true,false]) {
    const r=run(format,base,bug);
    console.log(JSON.stringify(r));
    assert.equal(r.result,bug?'FAILS':'PROVED');
    if (bug) {
      assert.ok(r.amount>base+17);
      if (format!=='dpp') assert.equal(r.confirmed,true);
    }
  }
}
module.exports={subject,options,run};

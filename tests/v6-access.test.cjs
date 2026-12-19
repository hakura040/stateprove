'use strict';
const test=require('node:test'),assert=require('node:assert/strict');
const v=require('@stateprove/xstate/v6.cjs');
const src=`import {createMachine} from 'xstate-v6';
export const machine=createMachine({id:'inventory',initial:'open',context:{units:1,paid:0},
  states:{open:{on:{
    TAKE:({context})=>({context:{units:context.units-1,paid:context.paid}}),
    CLEAR:({context})=>({context:{units:context.units,paid:0}}),
    PAY:({context})=>{
      if(context.units>0)return {context:{units:context.units,paid:context.paid+1}};
      return {context:{units:context.units,paid:0}};
    },
    EXIT:({context})=>({target:'done'})
  }},done:{}}});
export const invariant=({context})=>context.units>=0;`;
test('static accesses include guards, all branches, writes and control targets',()=>{
  const r=v.analyzeAccess(src);
  assert.equal(r.result,'ANALYZED',r.reason);
  const pair=(a,b)=>r.pairs.find(p=>p.left===a&&p.right===b);
  assert.deepEqual(r.invariantReads,['units']);
  assert.deepEqual(r.events.find(e=>e.event==='PAY').guardReads,['units']);
  assert.deepEqual(pair('TAKE','PAY').leftWritesRightReads,['units']);
  assert.deepEqual(pair('CLEAR','PAY').writeWrite,['paid']);
  assert.equal(pair('TAKE','CLEAR').mayConflict,false);
  assert.equal(pair('TAKE','EXIT').mayConflict,true);
});
test('unsupported source is never evaluated or reported disjoint',()=>{
  const r=v.analyzeAccess('throw new Error("executed");'+src);
  assert.equal(r.result,'UNKNOWN');
  assert.notEqual(r.reason,'executed');
  assert.equal(r.pairs,undefined);
});

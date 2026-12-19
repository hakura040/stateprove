'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const {keyFactory}=require('../packages/xstate/v6-key.cjs');

test('a frozen parent does not hide descendant writes or new cycles',()=>{
  const key=keyFactory();
  const context={balance:0};
  const root=Object.freeze({context});
  const before=key(root);
  context.balance=-0;
  assert.notEqual(key(root),before);
  context.loop=root;
  assert.throws(()=>key(root),/UNSUPPORTED_DATA/);
  delete context.loop;
  context.balance=0;
  assert.equal(key(root),before);
  Object.freeze(context);
  assert.equal(key(root),key({context:{balance:0}}));
  assert.equal(key(root),before);
});

test('atom and subtree IDs distinguish types, nesting, prototypes and field order',()=>{
  const key=keyFactory();
  const values=[null,undefined,true,false,1,-0,0,'1','0','1,2',1.5,[],{},Object.create(null),
    [1,2],['1,2'],[[1],2],[1,[2]],{'0':1,'1':2},{a:1,b:2},{b:2,a:1},{a:undefined}];
  assert.equal(new Set(values.map(key)).size,values.length);
  const part=Object.freeze([Object.freeze({id:'same'})]);
  assert.equal(key([part,part]),key(structuredClone([part,part.map(x=>({...x}))])));
});

test('malformed data stays unsupported after interning',()=>{
  const key=keyFactory();
  key({}); key([]);
  let called=false;
  for(const value of [Object.defineProperty({},'x',{get(){called=true;},enumerable:true}),
    Object.defineProperty({},'hidden',{value:1}),{[Symbol()]:1},new Array(1),
    Object.assign([],{x:0}),Object.defineProperty([1],'0',{enumerable:false}),Infinity,1n])
    assert.throws(()=>key(value));
  assert.equal(called,false);
});

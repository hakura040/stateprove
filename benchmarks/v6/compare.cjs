'use strict';
const assert = require('node:assert/strict');
const x = require('xstate');
const {getShortestPaths} = require('xstate/graph');
const {propertyTest,createSut} = require('@xstate/test');
const fc = require('fast-check');
const {explore,replay} = require('@stateprove/xstate/v6.cjs');

const machine = x.createMachine({
  id:'retry', initial:'active', context:{count:0}, options:{maxIterations:100},
  states:{active:{on:{
    RETRY:({context})=>({context:{count:context.count+1}}),
    RESET:()=>({context:{count:0}})
  }}}
});
const events=[{type:'RETRY'},{type:'RESET'}];
const invariant=s=>s.context.count<=11;
async function compare() {
  let peak=0;
  const sut=createSut(machine,{
    create:()=>{
      let count=0;
      return {
        events:{RETRY:()=>{count++;},RESET:()=>{count=0;}},
        read:()=>{peak=Math.max(peak,count);assert.ok(count<=11);return count;}
      };
    },
    projectModel:s=>s.context.count
  });
  const settings={seed:1,numRuns:100,maxCommands:40};
  await propertyTest(machine,{...settings,events:{RETRY:fc.constant({}),RESET:fc.constant({})},sut});
  assert.ok(peak>0 && peak<=11);
  const graph=limit=>getShortestPaths(machine,{events,stopWhen:s=>s.context.count>=limit});
  assert.ok(graph(10).every(p=>invariant(p.state)));
  const r=explore(x,machine,{events,invariant,maxDepth:12});
  assert.equal(r.result,'FAILS');
  assert.equal(r.trace.length,12);
  const confirmation=replay(x,machine,{events,invariant},r.trace,{actorInvariant:invariant});
  assert.equal(confirmation.mode,'ACTOR');
  assert.ok(graph(12).some(p=>!invariant(p.state)));
  assert.equal(explore(x,machine,{events,invariant,maxDepth:10}).result,'UNKNOWN');
  console.log(JSON.stringify({settings,peak,stopWhen10:'no violation',stopWhen12:'violation',confirmation,trace:r.trace.map(o=>o.event.type)}));
}
compare().catch(e=>{console.error(e);process.exitCode=1;});

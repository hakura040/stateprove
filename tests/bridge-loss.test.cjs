'use strict';
const assert = require('node:assert/strict');
const test = require('node:test');
const dpp = require('@stateprove/dpp');
const xs = require('xstate');
const src = `language dpp 1.0;
model Counter {
  var n: int = 0;
  event GO;
  initial A;
  state A { entry { n = n + 1; } }
  transition Again from A on GO external to A priority normal { guard n < 3; }
}`;
test('Mermaid warns on semantic loss in both directions',()=>{
  const warnings = [];
  const diagram = dpp.dppToMermaid(src,{onWarning:m=>warnings.push(m)});
  assert.match(warnings[0],/guards/);
  assert.throws(()=>dpp.mermaidToDpp(diagram,{strict:true}),/omits/);
  assert.throws(()=>dpp.mermaidToDpp('stateDiagram-v2\nA --> B : GO [ok]',{strict:true}),/simplified/);
  assert.throws(()=>dpp.dppToMermaid(src,{strict:true}),/Conversion loss/);
});
test('external self transition preserves guard and reentry on XState',()=>{
  const js = dpp.dppToXState(src);
  const machine = Function('createMachine','assign',js.replace(/^import .*$/m,'').replace('export const','const')+'\nreturn CounterMachine;')(xs.createMachine,xs.assign);
  const actor = xs.createActor(machine).start();
  const session = dpp.createV53StepEngineFactory(src).createSession();
  session.start();
  for (const expected of [1,2,3,3]) {
    assert.equal(actor.getSnapshot().context.n,expected);
    assert.equal(session.snapshot().variables.n,expected);
    actor.send({type:'GO'});
    session.dispatch('GO');
  }
  actor.stop();
});

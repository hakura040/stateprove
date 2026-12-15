'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const {createMachine} = require('xstate');
const {replayOnXStateActor} = require('@stateprove/xstate');
const start = {op:'start'}, advance = {op:'advance',d:30};
function machine(meta) {
  return createMachine({id:'request',initial:'a',context:{n:0},states:{
    a:{after:{10:'b'},on:{STOP:'c'}},
    b:{after:{20:'c'},meta}, c:{on:{RETRY:'a'}}
  }});
}
test('one clock jump matches two deadlines and exposes intermediate invariant failures',()=>{
  const r = replayOnXStateActor(machine(),[start,advance]);
  assert.equal(r.trace.at(-1).snapshot.leafState,'request.c');
  const bad = replayOnXStateActor(machine({invariant:'n > 0'}),[start,advance]);
  assert.equal(bad.code,'INVARIANT_VIOLATION');
  assert.equal(bad.trace.at(-1).snapshot.logicalTime,10);
});
test('cancel and reenter restart the timer and a payload cannot replace the event',()=>{
  const send = event=>({op:'dispatch',event});
  const r = replayOnXStateActor(machine(),[start,{...send('STOP'),args:{type:'RETRY'}},
    send('STOP'),advance,send('RETRY'),{op:'advance',d:9},{op:'advance',d:1}]);
  assert.equal(r.trace[1].result.code,'EVENT_TYPE_MISMATCH');
  assert.deepEqual(r.trace.slice(-4).map(x=>x.snapshot.leafState),['request.c','request.a','request.a','request.b']);
});

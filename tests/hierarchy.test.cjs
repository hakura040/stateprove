'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const { createMachine, assign } = require('xstate');
const { proveParallelXState: prove } = require('@stateprove/xstate');
const options = {hierarchical:true, symbolic:true, optimized:true};
function controller(history) {
  return createMachine({id:'ctrl', initial:'on', states:{
    on:{initial:'work', on:{pause:'off'}, states:{
      work:{initial:'idle', states:{idle:{on:{go:'busy'}},busy:{}}},
      saved:{type:'history',history}
    }},
    off:{on:{resume:'on.saved'}}
  }});
}
const monitor = createMachine({id:'mon',initial:'waiting',states:{
  waiting:{on:{pause:'paused',go:'waiting'}},paused:{on:{resume:'resumed'}},resumed:{on:{go:'waiting'}}
}});
test('history distinguishes two suspended configurations with identical visible state',()=>{
  const forbidden=[{ctrl:'on.work.busy',mon:'resumed'}];
  for (const mode of [{symbolic:false}, {symbolic:true}, {symbolic:false,portfolio:true}]) {
    const opt={...options,...mode,forbidden};
    const deep=prove([controller('deep'),monitor],opt);
    assert.equal(deep.result,'FAILS');
    assert.deepEqual(deep.trace,['go','pause','resume']);
    assert.deepEqual(deep.replay.at(-1).states.ctrl,{on:{work:'busy'}});
    const shallow=prove([controller('shallow'),monitor],opt);
    assert.equal(shallow.result,'PROVED');
    if (mode.symbolic) assert.equal(shallow.code,'IC3_INDUCTIVE');
  }
});
test('parallel regions change atomically and accept partial and joint state values',()=>{
  const region=()=>({initial:'idle',states:{idle:{on:{go:'done'}},done:{}}});
  const m=createMachine({id:'pair',type:'parallel',states:{left:region(),right:region()}});
  const mismatch={pair:{left:'done',right:'idle'}};
  assert.equal(prove([m],{...options,forbidden:[mismatch]}).result,'PROVED');
  const r=prove([m],{...options,forbidden:[mismatch,{pair:{left:'done',right:'done'}}]});
  assert.equal(r.index,1);
  assert.deepEqual(r.trace,['go']);
  assert.deepEqual(r.replay.at(-1).states.pair,{left:'done',right:'done'});
  assert.equal(prove([m],{...options,forbidden:[{pair:'left.done'}]}).result,'FAILS');
  assert.throws(()=>prove([m],{...options,forbidden:[{pair:'left.typo'}]}),/Unknown state/);
});
test('child priority, exit/transition/entry assignment order, parent fallback and final state',()=>{
  const add=x=>assign({log:({context})=>context.log+x});
  const m=createMachine({id:'m',context:{log:''},initial:'p',states:{
    p:{initial:'a',on:{go:'end'},states:{
      a:{exit:add('x'),on:{go:{target:'b',actions:add('t')}}},
      b:{entry:add('e')}
    }},end:{type:'final'}
  }});
  const r=prove([m],{...options,forbidden:[{m:'end'}]});
  assert.equal(r.result,'FAILS');
  assert.deepEqual(r.trace,['go','go']);
  assert.equal(r.replay[1].contexts.m.log,'xte');
  assert.deepEqual(r.replay[1].states.m,{p:'b'});
  assert.equal(prove([m],{...options,forbidden:[{m:'p'}]}).trace.length,0);
});
test('local limits and unsupported effects cannot become proofs',()=>{
  const m=controller('deep');
  assert.equal(prove([m],{...options,maxLocalStates:1,forbidden:[{ctrl:'off'}]}).code,'LOCAL_STATE_LIMIT');
  let executed=false;
  for(const extra of [{entry:()=>{executed=true;}},{after:{10:'b'}},{on:{'*':'b'}},{invoke:{src:'worker'}}]){
    const bad=createMachine({id:'m',initial:'a',states:{a:extra,b:{}}});
    assert.throws(()=>prove([bad],{...options,forbidden:[{m:'b'}]}),TypeError);
  }
  assert.equal(executed,false);
});

test('guard failure falls through to the parent and completion settles in the same event',()=>{
  const m=createMachine({id:'m',initial:'p',context:{enabled:false},states:{
    p:{initial:'a',on:{go:'.finished'},onDone:'end',states:{
      a:{on:{go:{guard:({context})=>context.enabled,target:'b'}}},b:{},finished:{type:'final'}
    }},end:{type:'final'}
  }});
  const r=prove([m],{...options,forbidden:[{m:'p.b'},{m:'end'}]});
  assert.deepEqual(r.trace,['go']);
  assert.equal(r.result,'FAILS');
  assert.equal(r.index,1);
  assert.equal(r.replay.at(-1).states.m,'end');
  assert.equal(prove([m],{hierarchical:true,checkDeadlock:true}).code,'DEADLOCK');
});

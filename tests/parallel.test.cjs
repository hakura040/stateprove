'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const { createMachine } = require('xstate');
const { proveParallelXState } = require('@stateprove/xstate');
const worker = id => createMachine({ id, initial: 'idle', states: {
  idle: { on: { ['prepare'+id]: 'ready' } },
  ready: { on: { commit: 'done' } }, done: {},
} });
const ms = [worker('A'), worker('B')];
test('atomic commit, private prefix, full replay and deadlock', () => {
  const forbidden = [{ A:'done', B:'ready' }];
  assert.equal(proveParallelXState(ms, { forbidden }).result, 'PROVED');
  for (const options of [{ checkDeadlock:true }, { forbidden: [{ A:'done' }] }]) {
    const r = proveParallelXState(ms, options);
    assert.equal(r.result, 'FAILS');
    assert.equal(r.replay.length, 4);
    assert.deepEqual(r.replay.at(-1), { event:'commit', states:{ A:'done', B:'done' } });
  }
  assert.equal(proveParallelXState(ms, { forbidden, maxStates:1 }).result, 'UNKNOWN');
});
test('guards and implicit effects cannot disappear from the proof', () => {
  const guarded = createMachine({ id:'g', initial:'x', states: {
    x:{ on:{ commit:{ guard:() => false, target:'x' } } },
  } });
  assert.throws(() => proveParallelXState([guarded], { checkDeadlock:true }), /static event/);
});

test('rotated and partially ordered traces replay on original actor ids', () => {
  const rotation = [['A','B']];
  for (const mode of [{ rotation }, { por:true }, { rotation, por:true }]) {
    const r = proveParallelXState(ms, { checkDeadlock:true, ...mode });
    assert.equal(r.result,'FAILS');
    assert.deepEqual(r.replay.at(-1).states, { A:'done', B:'done' });
    if (mode.por) assert.equal(r.reducedExpansions, 1);
  }
  assert.throws(() => proveParallelXState(ms, { rotation, forbidden:[{ A:'done' }] }), /asymmetric/);
  const result = proveParallelXState(ms, { rotation, forbidden:[{ A:'ready' },{ B:'ready' }] });
  assert.equal(result.result,'FAILS');
  assert.equal(result.replay.at(-1).states[result.index === 0 ? 'A' : 'B'],'ready');
});

test('auto selects per property and replays the chosen path', () => {
  const forbidden = [{ A:'done', B:'done' }];
  for (const [mode, method] of [
    [{ forbidden }, 'boundary'],
    [{ checkDeadlock:true }, 'por'],
    [{ checkDeadlock:true, rotation:[['A','B']] }, 'rotation+por'],
  ]) {
    const r = proveParallelXState(ms, { strategy:'auto', ...mode });
    assert.equal(r.plan[0].method, method);
    assert.equal(r.result, 'FAILS');
    assert.deepEqual(r.replay.at(-1).states, forbidden[0]);
  }
  const limited = proveParallelXState(ms, { strategy:'auto', checkDeadlock:true, maxStates:2 });
  assert.equal(limited.code,'STATE_LIMIT');
  assert.equal(limited.plan[0].method,'por');
});
test('discover a checked generator and fall back for asymmetric observations', () => {
  const options = { strategy:'auto', rotation:'auto' };
  const r = proveParallelXState(ms,{...options, checkDeadlock:true});
  assert.deepEqual(r.detectedRotation,[['A','B']]);
  assert.equal(r.result,'FAILS');
  assert.equal(proveParallelXState(ms,{...options, forbidden:[{A:'ready'}]}).detectedRotation,null);
});

test('guarded local assign and synchronized guard replay', () => {
  const { assign } = require('xstate');
  const group = ['a','b'].map(id => createMachine({ id, initial:'idle', context:{n:0}, states:{
    idle:{on:{
      ['inc'+id]:{guard:({context}) => context.n<2, actions:assign({n:({context}) => context.n+1})},
      run:{guard:({context}) => context.n===2, target:'done'},
    }}, done:{},
  }}));
  const options = {guarded:true, forbidden:[{a:'done',b:'done'}]};
  const r=proveParallelXState(group, options);
  assert.equal(r.result,'FAILS');
  assert.equal(r.replay.length,6);
  const symbolic = proveParallelXState(group,{...options,symbolic:true,optimized:true});
  assert.equal(symbolic.symbolic.result,"FAILS");
  assert.deepEqual(symbolic.replay.at(-1),r.replay.at(-1));
  assert.deepEqual(symbolic.trace.slice(0,-1).sort(),['inca','inca','incb','incb']);
  assert.equal(proveParallelXState(group,{...options,portfolio:true}).attempts[0].method,"finite");
  assert.equal(proveParallelXState(group,{...options,maxLocalStates:2}).code,'LOCAL_STATE_LIMIT');
  assert.equal(proveParallelXState(group,{guarded:true,forbidden:[{a:'done',b:'idle'}]}).result,'PROVED');
});
test('finite shared register excludes simultaneous ownership', () => {
  const lock = createMachine({id:'lock',initial:'free', states:{
    free:{on:{takeA:'a', takeB:'b'}}, a:{}, b:{},
  }});
  const clients = ['A','B'].map(id=>createMachine({id,initial:'wait',states:{
    wait:{on:{['take'+id]:'held'}},held:{},
  }}));
  const r=proveParallelXState([lock,...clients],{shared:'lock',forbidden:[{A:'held',B:'held'}]});
  assert.equal(r.code,'ASSUME_GUARANTEE');
  assert.equal(r.contract.status,'excluded');
  const bad=proveParallelXState([lock,...clients],{shared:'lock',forbidden:[{A:'held'}]});
  assert.equal(bad.result,'FAILS');
  assert.equal(bad.replay.at(-1).states.lock,'a');
});

test('symbolic safety uses IC3ia and reproduces bad prefixes on actors', () => {
  const actors = ['a','b'].map(id => createMachine({id,initial:'idle',
    states:{idle:{on:{start:'busy'}},busy:{}}}));
  const safe=proveParallelXState(actors,{symbolic:true,forbidden:[{a:'busy',b:'idle'}]});
  assert.equal(safe.code,'IC3_INDUCTIVE');
  assert.ok(safe.symbolic.queries > 0);
  const bad=proveParallelXState(actors,{symbolic:true,forbidden:[{a:'busy',b:'busy'}]});
  assert.equal(bad.result,'FAILS');
  assert.deepEqual(bad.replay.at(-1).states,{a:'busy',b:'busy'});
  assert.throws(()=>proveParallelXState(actors,{symbolic:true,checkDeadlock:true}));
});

test('portfolio selects IC3 for tight budgets and replays finite failures', () => {
  const machines = ['a','b'].map(id => createMachine({id,initial:'idle',
    states:{idle:{on:{start:'busy'}},busy:{}}}));
  const options = {portfolio:true, forbidden:[{a:'busy',b:'idle'}]};
  const safe = proveParallelXState(machines,{...options,maxStates:1});
  assert.equal(safe.result,'PROVED');
  assert.equal(safe.attempts[0].method,'ic3');
  assert.ok(safe.symbolic.stats.primeHits>0);
  const bad = proveParallelXState(machines,{portfolio:true,forbidden:[{a:'busy',b:'busy'}]});
  assert.equal(bad.attempts[0].method,'finite');
  assert.deepEqual(bad.replay.at(-1).states,{a:'busy',b:'busy'});
  assert.throws(()=>proveParallelXState(machines,{...options,symbolic:true}),TypeError);
});

test('unbounded mathematical counters synchronize and replay beyond Number',()=>{
  const {proveParallelCounters:prove}=require('@stateprove/core');
  const ms=['a','b'].map(id=>({id,initial:0,transitions:[{event:'tick',delta:1}]}));
  assert.equal(prove(ms,{forbidden:[{a:{min:1},b:{max:0}}]}).result,'PROVED');
  ms[0].initial=Number.MAX_SAFE_INTEGER;
  const bad=prove(ms,{forbidden:[{b:{min:1}}]});
  assert.deepEqual(bad.snapshots.at(-1),['9007199254740992','1']);
  assert.deepEqual(bad.trace,['tick']);
  assert.equal(prove(ms,{forbidden:[{b:{min:1}}],maxStates:1}).result,'UNKNOWN');
});

test('contracts retain correlations with two finite registers',()=>{
  function machine(id,event) {
    return createMachine({id,initial:'off',states:{off:{on:{[event]:'on'}},on:{}}});
  }
  const ms=[machine('a','start'),machine('b','reset'),machine('x','start'),machine('y','reset')];
  const safe=proveParallelXState(ms,{shared:['x','y'],forbidden:[{a:'on',x:'off'}]});
  assert.equal(safe.code,'ASSUME_GUARANTEE');
  assert.equal(safe.contract.lemmas.length,4);
  const bad=proveParallelXState(ms,{shared:['x','y'],forbidden:[{a:'on',x:'on'}]});
  assert.deepEqual(bad.trace,['start']);
  assert.equal(bad.replay.at(-1).states.x,'on');
});

test('dynamic and stubborn reductions replay independent actions to deadlock',()=>{
  const actors=['a','b','c'].map(id=>createMachine({id,initial:'x',states:{
    x:{on:{[id]:'y'}},y:{}
  }}));
  for(const por of ['dpor','stubborn']){
    const r=proveParallelXState(actors,{por,checkDeadlock:true});
    assert.equal(r.code,'DEADLOCK');
    assert.ok(r.reducedExpansions>0);
    assert.deepEqual(r.replay.at(-1).states,{a:'y',b:'y',c:'y'});
  }
});

test('permutation group keys retain original Actor identities in witnesses',()=>{
  const ids=['a','b','c','d','e'];
  const machines=ids.map(id=>createMachine({id,initial:'x',states:{
    x:{on:{[id]:'y'}},y:{}
  }}));
  const generators=[[['a','b'],['c','d','e']],[['a','c']]];
  for(const symmetry of [[ids],{generators}]) {
    const r=proveParallelXState(machines,{symmetry,checkDeadlock:true});
    assert.equal(r.states,6);
    assert.equal(r.code,'DEADLOCK');
    assert.deepEqual(r.trace.slice().sort(),ids);
    assert.deepEqual(r.replay.at(-1).states,{a:'y',b:'y',c:'y',d:'y',e:'y'});
  }
  assert.throws(()=>proveParallelXState(machines,{symmetry:[ids],forbidden:[{a:'y'}]}),{code:'ASYMMETRIC'});
});

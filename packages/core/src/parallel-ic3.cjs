'use strict';
const { proveParallel } = require('./parallel-proof.cjs');
const literal = value => ({kind:'Literal',literalType:'int',value});
const binary = (operator,left,right) => ({kind:'BinaryExpression',operator,left,right});
const compare = (i,op,n) => binary(op,{kind:'NameExpression',parts:['p'+i]},literal(n));
function fold(op, xs) {
  while (xs.length > 1) {
    const next = [];
    for (let i=0;i<xs.length;i+=2) next.push(i+1<xs.length ? binary(op,xs[i],xs[i+1]) : xs[i]);
    xs = next;
  }
  return xs[0];
}

// Each participant reads only its own pre-state. Distinct assignment
// targets make sequential constant assignments equivalent to one atomic
// update. A unique input per rule gives exactly the enabled successors
// and harmless stuttering on disabled rules.
function compile(machines, labels, bad, maxRules) {
  const ranks = machines.map(m => new Map(m.states.map((s,i) => [s,i])));
  const invariant = fold('AND',bad.map(p => fold('OR',p.map(([i,s]) => compare(i,'!=',ranks[i].get(s))))));
  const states = [{name:'Run',parent:null,leaf:true,initialChild:null,entry:null,exit:null,invariant}];
  const values = machines.map((m,i) => ({name:'p'+i, storage:'var', type:'int',
    initial:{type:'int',value:ranks[i].get(m.initial)}}));
  const events = [], transitions = [];
  for (const [event,users] of labels) {
    let rows = [[]];
    for (const i of users) {
      const choices = machines[i].transitions.filter(t => t.event === event);
      if (rows.length * choices.length + transitions.length > maxRules) return null;
      rows = rows.flatMap(row => choices.map(t => [...row,[i,t]]));
    }
    for (const row of rows) {
      const trigger = 'E'+events.length;
      events.push({name:trigger,parameters:[]});
      transitions.push({id:'T'+trigger,source:'Run',sourceKind:'state',trigger,triggerKind:'event',
        kind:'internal',target:null,rank:[1,1,1],
        guard:fold('AND',row.map(([i,t]) => compare(i,'==',ranks[i].get(t.from)))),
        action:{kind:'Block',statements:row.map(([i,t])=>({kind:'AssignmentStatement',
          target:'p'+i,expression:literal(ranks[i].get(t.to))}))}});
    }
  }
  return {name:'Concurrent',initial:'Run',values,events,states,transitions,enums:[],timers:[],
    limits:{microsteps:64,evaluations:100000}};
}

function createParallelIC3(encoder, ic3prove) {
  return function proveParallelIC3(machines, options = {}) {
    const {timeoutMs=5000,maxRules=4096,forbidden,maxStates} = options;
    if (options.checkDeadlock || !forbidden?.length || !Number.isSafeInteger(timeoutMs) || timeoutMs<1 ||
        !Number.isSafeInteger(maxRules) || maxRules<1) throw new TypeError('Expected bounded safety options');
    const {validate} = require('./parallel-proof.cjs');
    const {search,partition} = require('./parallel-search.cjs');
    const input = validate(machines,options);
    const original = machines;
    if (options.optimized) machines = partition(machines,input).slice;
    const {labels,bad} = machines === original ? input : validate(machines,options);
    const model = compile(machines,labels,bad,maxRules);
    const localStates = machines.reduce((n,m)=>n+m.states.length,0);
    const base = {states:0,transitions:0,groups:1,retained:machines.length,localStates,classes:localStates};
    if (!model) return {...base,result:'UNKNOWN',code:'RULE_LIMIT'};
    const deadline = Date.now()+timeoutMs;
    const E = encoder(model,{math:true});
    const r = options.optimized || options.profile ?
      search(E,model,deadline,options.optimized) : ic3prove(E,model,{deadline});
    const symbolic = {result:r.result, queries:r.queries, rules:model.transitions.length, ms:r.ms, ...(r.stats && {stats:r.stats})};
    if (r.result==='PROVED') return {...base,result:'PROVED',code:'IC3_INDUCTIVE',symbolic};
    if (r.result!=='FAILS') return {...base,result:'UNKNOWN',code:'IC3_INCONCLUSIVE',symbolic};
    // Accept only a concrete labelled witness from the original tables.
    const replay = proveParallel(original,{forbidden,maxStates,decompose:false});
    if (replay.result==='PROVED') return {...base,result:'UNKNOWN',code:'IC3_DISAGREEMENT',symbolic};
    return {...replay,symbolic};
  };
}
module.exports = { createParallelIC3 };

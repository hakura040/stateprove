'use strict';
// Exhaust the small fixture matrix against the real beta runtime.
const assert=require('node:assert/strict');
const x=require('xstate-v6');
const ts=require('typescript');
const api=require('@stateprove/xstate/typescript.cjs');
const core=require('@stateprove/core');
const base=require('node:fs').readFileSync('examples/ts/stock.ts','utf8');
let count=0;
for (const initial of [0,1,2,5,9]) for (const op of ['>','>=','===','!==','<','<=']) {
  for (const amount of [1,2,3]) {
    const source=base.replace('units: 3','units: '+initial)
      .replace('units > 0','units '+op+' 2').replace('units - 1','units - '+amount);
    const subject={};
    const js=ts.transpileModule(source,{compilerOptions:{module:ts.ModuleKind.CommonJS,target:ts.ScriptTarget.ES2022}});
    new Function('exports','require',js.outputText)(subject,require);
    const ir=core.createIRStepEngineFactory(api.compile(source)).createSession();
    const actor=x.createActor(subject.machine).start();
    try {
      ir.start();
      for (let i=0;i<10;i++) {
        actor.send({type:'TAKE'});
        const state=actor.getSnapshot();
        const step=ir.dispatch('TAKE',{});
        const where=JSON.stringify({initial,op,amount,i});
        assert.equal(step.ok,subject.invariant(state),where);
        if (!step.ok) { assert.equal(step.code,'INVARIANT_VIOLATION',where); break; }
        assert.equal(ir.snapshot().variables.v_units,state.context.units,where);
      }
      count++;
    } finally { actor.stop(); }
  }
}
console.log('Actor/IR fixtures matched:',count);

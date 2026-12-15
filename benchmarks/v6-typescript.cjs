'use strict';
const fs=require('node:fs');
const assert=require('node:assert/strict');
const x=require('xstate-v6');
const ts=require('typescript');
const v=require('@stateprove/xstate/v6.cjs');
const api=require('@stateprove/xstate/typescript.cjs');
const good=fs.readFileSync('examples/ts/stock.ts','utf8');
const bad=fs.readFileSync('examples/ts/stock-bug.ts','utf8');
const large=good.replace('units: 3','units: 1000000');
const overflow=good.replace('units: 3','units: 9007199254740991').replace('units - 1','units + 1');
// Only the checked-in fixtures are executed here.
for (const [name,source,expected,finite] of [
  ['stock',good,'PROVED','EXHAUSTED'],['off-by-one',bad,'FAILS','FAILS'],
  ['million',large,'PROVED','UNKNOWN'],['safe-integer',overflow,'FAILS','EXHAUSTED'],
  ['unsupported',good.replace('units - 1','units / 2'),'UNKNOWN','UNKNOWN']
]) {
  const subject={};
  const js=ts.transpileModule(source,{compilerOptions:{target:ts.ScriptTarget.ES2022,module:ts.ModuleKind.CommonJS}}).outputText;
  new Function('exports','require',js)(subject,require);
  const start=performance.now();
  const bfs=v.explore(x,subject.machine,{events:[{type:'TAKE'}],invariant:subject.invariant,maxDepth:100,maxStates:1000});
  const split=performance.now();
  const proof=api.prove(source);
  const end=performance.now();
  const confirmation=proof.result==='FAILS'?api.replayTrusted(source,x,proof):undefined;
  console.log(JSON.stringify({name,bfs:bfs.result,states:bfs.states,bfsMs:+(split-start).toFixed(1),
    proof:proof.result,method:proof.method||proof.solver,code:proof.code,proofMs:+(end-split).toFixed(1),confirmation}));
  assert.equal(proof.result,expected);
  assert.equal(bfs.result,finite);
  if (confirmation) assert.equal(confirmation.confirmed,true);
}

'use strict';
// Trusted example only. Both phases execute the same local machine.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const { spawnSync } = require('node:child_process');
const ts = require('typescript');
const runtime = require('xstate-v6');
const source = fs.readFileSync(path.join(__dirname,'stock.ts'),'utf8');
assert.equal(source.replace('units >= 0) return','units > 0) return'),
  fs.readFileSync(path.join(__dirname,'fixed.ts'),'utf8'));
const code = ts.transpileModule(source, {compilerOptions:{
  module:ts.ModuleKind.CommonJS, target:ts.ScriptTarget.ES2022
}}).outputText;
const exportsOfDemo = {};
require('node:vm').compileFunction(code,['exports','require'])(exportsOfDemo,require);
const {machine,invariant} = exportsOfDemo;
let [state] = runtime.initialTransition(machine);
for (let order = 1; order <= 100; order++) {
  [state] = runtime.transition(machine,state,{type:'TAKE'});
  assert.ok(invariant(state));
  assert.equal(state.context.units,100-order);
}
console.log('PASS   100 orders tested   |   stock = 0');
function verify(file, exit) {
  const cli = process.argv[2] || path.resolve(path.dirname(require.resolve('@stateprove/cli')),'..','bin','stateprove.cjs');
  const result = spawnSync(process.execPath,[cli,'xstate',file,'--prove','--actor'],
    {cwd:__dirname,encoding:'utf8',timeout:60000});
  assert.equal(result.status,exit,result.stderr || result.stdout);
  return JSON.parse(result.stdout);
}
const bug = verify('stock.ts',1);
assert.equal(bug.result,'FAILS');
assert.equal(bug.confirmation.mode,'ACTOR');
assert.equal(bug.confirmation.confirmed,true);
assert.equal(bug.confirmation.step,101);
assert.equal(bug.confirmation.context.units,-1);
console.log('FAILS  Order 101           |   stock = -1');
console.log('ACTOR  Counterexample confirmed by XState v6');
console.log('FIX    units >= 0   →   units > 0');
assert.equal(verify('fixed.ts',0).result,'PROVED');
console.log('PROVED   Stock stays non-negative');

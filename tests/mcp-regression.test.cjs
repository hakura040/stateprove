'use strict';
const {test} = require('node:test');
const assert = require('node:assert/strict');
const {handleRequest} = require('@stateprove/cli/src/mcp.cjs');
const fs = require('node:fs');
const path = require('node:path');
const {spawnSync} = require('node:child_process');

test('MCP generates an executable regression only for a confirmed DPP failure',async t=>{
  const cwd = fs.mkdtempSync(path.join(__dirname,'regression-'));
  t.after(()=>fs.rmSync(cwd,{recursive:true,force:true}));
  const source = `language dpp 1.0;
model Counter {
  var n: int = 0;
  event GO;
  initial A;
  state A { invariant n <= 1; }
  transition Set from A on GO internal priority normal { action { n = 2; } }
}`;
  async function prove(text) {
    const res = await handleRequest({id:1,method:'tools/call',params:{name:'prove_dpp',arguments:{source:text,emitNodeTest:true}}});
    return JSON.parse(res.result.content[0].text);
  }
  const bad = await prove(source);
  fs.writeFileSync(path.join(cwd,'model.dpp'),source);
  let generated = '';
  assert.equal(require('@stateprove/cli').runCli([path.join(cwd,'model.dpp'),'--emit-node-test'],{stdout:{write:s=>generated+=s},stderr:process.stderr}),1);
  assert.equal(generated,bad.nodeTest);
  assert.equal(bad.result,'FAILS');
  fs.writeFileSync(path.join(cwd,'check.cjs'),bad.nodeTest);
  function run(text) {
    fs.writeFileSync(path.join(cwd,'model.dpp'),text);
    const env = {...process.env};
    delete env.NODE_TEST_CONTEXT;
    return spawnSync(process.execPath,['check.cjs'],{cwd,env,encoding:'utf8'});
  }
  const {nodeRegression} = require('../packages/cli/src/node-regression.cjs');
  const repeated = structuredClone(bad);
  repeated.replay.at(-1).times = 2;
  fs.writeFileSync(path.join(cwd,'check.cjs'),nodeRegression(repeated));
  assert.equal(run(source.replace('n = 2','n = n + 1')).status,1);
  fs.writeFileSync(path.join(cwd,'check.cjs'),bad.nodeTest);
  const before = run(source);
  assert.equal(before.status,1);
  assert.match(before.stdout,/INVARIANT_FALSE/);
  const fixed = source.replace('n = 2','n = 1');
  assert.equal(run(fixed).status,0);
  const after = await prove(fixed);
  assert.equal(after.result,'PROVED');
  assert.equal(after.nodeTest,null);
});

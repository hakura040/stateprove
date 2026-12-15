'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const {spawnSync} = require('node:child_process');
const root = path.join(__dirname,'..');
const read = file => fs.readFileSync(path.join(root,file),'utf8');
const call = (name,args) => ({jsonrpc:'2.0',id:2,method:'tools/call',params:{name,arguments:args}});
function send(lines) {
  const result = spawnSync(process.execPath,['packages/cli/bin/stateprove.cjs','--mcp'],{
    cwd:root, env:{...process.env,STATEPROVE_MCP_ALLOW_LEAN:'0'},timeout:15000,
    encoding:'utf8',input:lines.join('\n')+'\n'
  });
  assert.equal(result.status,0,result.stderr);
  return result.stdout.trim().split('\n').map(line=>JSON.parse(line));
}
test('stdio sessions enforce budgets, gate Lean and continue after tool errors',()=>{
  const source = read('examples/payment-checkout.dpp');
  const replies = send([{jsonrpc:'2.0',id:1,method:'initialize'},
    call('prove_dpp',{source,timeoutMs:30001}),call('prove_xstate',{config:{},timeoutMs:0}),
    call('certify_lean',{source,verify:true}),call('check_dpp',{source})].map(x=>JSON.stringify(x)));
  assert.equal(replies.length,5);
  for (const i of [1,2]) assert.match(replies[i].result.content[0].text,/timeoutMs/);
  assert.match(replies[3].result.content[0].text,/STATEPROVE_MCP_ALLOW_LEAN/);
  assert.ok(replies[4].result.content.length && !replies[4].result.isError);
});
test('stdio caps frames in bytes without echoing input',()=>{
  const [error] = send(['あ'.repeat(350000)]);
  assert.equal(error.error.code,-32001);
  assert.ok(!error.error.message.includes('あ'));
});
test('editor requires workspace trust and restricts webview resources',()=>{
  const manifest = JSON.parse(read('editors/vscode-stateprove/package.json'));
  assert.equal(manifest.capabilities.untrustedWorkspaces.supported,false);
  const ext = read('editors/vscode-stateprove/extension.js');
  assert.match(ext,/shell:\s*false/);
  assert.match(ext,/enableScripts: true, localResourceRoots: \[\]/);
  assert.doesNotThrow(()=>require('../editors/vscode-stateprove/extension.js').activate({}));
});
test('distributed workflows pin actions and restrict permissions',()=>{
  for(const file of ['.github/workflows/ci.yml','docs/github-actions-pr-diagram.yml','packages/cli/src/starter/stateprove.yml']){
    const yml=read(file);
    assert.match(yml,/contents: read/);
    assert.doesNotMatch(yml,/: write\b|pull_request_target/);
    assert.match(yml,/timeout-minutes:/);
    assert.equal(yml.match(/persist-credentials: false/g).length,yml.match(/actions\/checkout@/g).length);
    for(const [,ref] of yml.matchAll(/uses: (\S+)/g)) assert.match(ref,/@[a-f0-9]{40}$/);
  }
});

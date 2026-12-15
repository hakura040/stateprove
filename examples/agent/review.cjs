'use strict';
// Only text crosses the MCP boundary. No imports of the reviewed TypeScript.
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const {spawnSync} = require('node:child_process');
const [draft,fixed] = ['draft.ts','fixed.ts'].map(f=>fs.readFileSync(path.join(__dirname,f),'utf8'));
assert.equal(draft.split('export const invariant')[1],fixed.split('export const invariant')[1]);
const calls = [
  {id:1,method:'initialize',params:{protocolVersion:'2024-11-05',capabilities:{},clientInfo:{name:'review-demo',version:'1'}}},
  {method:'notifications/initialized'},
  ...[draft,fixed].map((typescript,i)=>({id:i+2,method:'tools/call',
    params:{name:'prove_xstate_v6',arguments:{typescript}}}))
];
const input = calls.map(c=>JSON.stringify({jsonrpc:'2.0',...c})).join('\n')+'\n';
const child = spawnSync(process.execPath,[path.resolve(__dirname,'../../packages/cli/bin/stateprove.cjs'),'--mcp'],{
  input,encoding:'utf8',timeout:30000,env:{...process.env,STATEPROVE_MCP_MODELS:'{}'}
});
assert.equal(child.status,0,child.stderr || String(child.error));
const replies = child.stdout.trim().split('\n').map(line=>JSON.parse(line));
assert.ok(replies.find(r=>r.id===1)?.result?.serverInfo);
const [bad,good]=[2,3].map(id=>{
  const r=replies.find(v=>v.id===id);
  assert.ok(r?.result && !r.result.isError,JSON.stringify(r));
  return JSON.parse(r.result.content[0].text);
});
assert.equal(bad.result,'FAILS');
const events=bad.replay.filter(e=>e.event).map(e=>e.event);
assert.deepEqual(events,['CONFIRM','CONFIRM']);
assert.equal(good.result,'PROVED');
console.log('Draft:',bad.result,events.join(' → '));
console.log('Fixed:',good.result,'(model only)');

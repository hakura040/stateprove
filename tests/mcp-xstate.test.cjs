'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const path = require('node:path');
const fs = require('node:fs');
const {spawnSync} = require('node:child_process');
const root = path.resolve(__dirname,'..');
const cli = path.join(root,'packages/cli/bin/stateprove.cjs');
const example = file=>path.join(root,'examples',file);
const read = file=>fs.readFileSync(file,'utf8');
const call = (name,args)=>({method:'tools/call',params:{name,arguments:args}});
const prove = args=>call('prove_xstate_v6',args);
const check = (modelId,actor=false)=>call('check_xstate',{modelId,actor});

function session(calls,models={}) {
  const requests = [{method:'initialize',params:{protocolVersion:'2024-11-05',capabilities:{},clientInfo:{name:'test',version:'1'}}},
    {method:'notifications/initialized'},...calls];
  const input = requests.map((r,i)=>JSON.stringify({jsonrpc:'2.0',id:i===1?undefined:i,...r})).join('\n')+'\n';
  const child = spawnSync(process.execPath,[cli,'--mcp'],{input,encoding:'utf8',timeout:60000,
    env:{...process.env,STATEPROVE_MCP_MODELS:JSON.stringify(models)}});
  assert.equal(child.status,0,child.stderr || String(child.error));
  const replies=child.stdout.trim().split('\n').map(line=>JSON.parse(line));
  assert.equal(replies.length,calls.length+1);
  return replies.slice(1).map((reply,i)=>{
    assert.equal(reply.id,i+2);
    assert.ok(reply.result,JSON.stringify(reply.error));
    return reply.result;
  });
}
function data(response) {
  assert.ok(!response.isError,response.content[0].text);
  return JSON.parse(response.content[0].text);
}

test('MCP v6 static proof matches CLI without executing submitted text',()=>{
  const file=example('check/payment.ts');
  const typescript=read(file);
  const [ok,bug,rejected] = session([
    prove({typescript}),prove({typescript:read(example('ts/stock-bug.ts'))}),
    prove({typescript:'process.exit(99);\n'+typescript})]);
  const expected=JSON.parse(spawnSync(process.execPath,[cli,'xstate',file,'--prove'],{encoding:'utf8'}).stdout);
  const proof=data(ok);
  assert.equal(proof.result,'PROVED');
  assert.equal(proof.analysis,'symbolic');
  assert.equal(proof.overflow.result,'NONE');
  assert.deepEqual(proof.scope,expected.scope);
  assert.equal(data(bug).result,'FAILS');
  assert.equal(data(bug).replay.filter(e=>e.event==='TAKE').length,4);
  assert.equal(data(rejected).result,'UNKNOWN');
});

test('MCP executes only registered aliases and replays authorized failures',t=>{
  const dir=fs.mkdtempSync(path.join(root,'.mcp-example-'));
  t.after(()=>fs.rmSync(dir,{recursive:true,force:true}));
  const file=path.join(dir,'repeat.cjs');
  fs.writeFileSync(file,read(example('v6/payment.cjs')).replace('paid:{on:{CONFIRM:{context:{charges:1','paid:{on:{CONFIRM:{context:{charges:2'));
  const models={
    finite:{file:example('check/payment-v5.cjs')}, v6:{file,allowActor:true},
    stock:{file:example('ts/stock-bug.ts'),allowActor:true},
    payment:{file:example('check/payment-v5.json')}
  };
  const [v5,model,live,stock,payment]=session([
    check('finite'),check('v6'),check('v6',true),check('stock',true),check('payment')],models).map(data);
  assert.equal(v5.result,'EXHAUSTED');
  assert.equal(model.analysis,'finite');
  assert.equal(model.confirmation.mode,'MODEL');
  assert.equal(live.result,'FAILS');
  assert.deepEqual(live.confirmation,{confirmed:true,mode:'ACTOR',step:2});
  assert.equal(stock.confirmation.mode,'ACTOR');
  assert.equal(stock.confirmation.context.units,-1);
  assert.equal(payment.result,'PROVED');
});

test('MCP rejects path selection, extra arguments and unauthorized actor replay, then continues',()=>{
  const results=session([check('../private'),check('constructor'),check('safe',true),
    check('safe','false'),prove({typescript:'bad',actor:true}),prove({typescript:'bad',timeoutMs:0}),
    call('check_xstate',{modelId:'safe',file:'other.cjs'}),{method:'tools/list'}],
    {safe:{file:example('v6/payment.cjs')}});
  assert.ok(results.pop().tools.some(t=>t.name==='check_xstate'));
  for(const r of results) assert.equal(r.isError,true);
});

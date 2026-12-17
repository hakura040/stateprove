'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const { runCli } = require('@stateprove/cli');
const { renderTrace } = require('../packages/cli/src/trace-html.cjs');
function cli(...args) {
  let out='', err='';
  const exit=runCli(args,{stdout:{write:s=>{out+=s;}},stderr:{write:s=>{err+=s;}},stdinText:'bad'});
  return {out,err,exit};
}

test('language choice is per invocation, flags override the environment',()=>{
  const old=process.env.STATEPROVE_LANG;
  try {
    process.env.STATEPROVE_LANG='ja';
    const ja=cli('--help').out,en=cli('--lang','en','--help').out;
    assert.match(ja,/使い方/);
    assert.match(en,/Usage/);
    const keys=s=>[...s.matchAll(/^  (--?[\w-]+)/gm)].map(m=>m[1]);
    assert.deepEqual(keys(ja),keys(en));
    assert.equal(cli('--lang','xx','--help').exit,2);
    assert.equal(cli('--lang','ja','--lang','en').exit,2);
  } finally {
    if (old===undefined) delete process.env.STATEPROVE_LANG;
    else process.env.STATEPROVE_LANG=old;
  }
});

test('model diagnostics are localized without changing JSON or verdicts',()=>{
  for (const lang of ['en','ja']) {
    const r=cli('benchmarks/consumer/payment.dpp','--explain','--lang',lang);
    assert.equal(r.exit,1);
    assert.match(r.out,/INVARIANT_FALSE/);
    assert.match(r.out,lang==='en'?/Invariant failed in Paid/:/再送/);
    const d=cli('check','--stdin','--lang',lang);
    assert.match(d.err,lang==='en'?/Expected "language"/:/必要です/);
  }
  const json=lang=>cli('check','--stdin','--json','--lang',lang);
  assert.deepEqual(json('en'),json('ja'));
  assert.equal(JSON.parse(json('ja').out).ok,false);
});

test('HTML reports localize labels and preserve escaped data',()=>{
  const report={code:'FAILS',states:2,transitions:1,cycleStart:0,trace:[{value:'状態<script>'}]};
  const en=renderTrace(report,'en');
  assert.match(en,/lang="en"/);
  assert.match(en,/Counterexample/);
  assert.match(en,/状態&lt;script&gt;/);
  assert.match(renderTrace(report,'ja'),/反例/);
});

test('MCP translates descriptions and appends guidance without rewriting the JSON',()=>{
  const {handleRequest}=require('@stateprove/cli/src/mcp.cjs');
  const list=lang=>handleRequest({id:1,method:'tools/list'},lang).result.tools;
  const ja=list('ja'),en=list('en');
  assert.deepEqual(en,list());
  assert.equal(ja.length,10);
  assert.ok(ja.some(t=>t.name==='review_xstate_repair'));
  ja.forEach((tool,i)=>{
    assert.equal(tool.name,en[i].name);
    assert.match(tool.description,/[ぁ-龠]/);
    for (const arg of Object.values(tool.inputSchema.properties)) assert.ok(arg.description);
  });
  const req={id:2,method:'tools/call',params:{name:'check_dpp',arguments:{source:'bad'}}};
  const call=lang=>handleRequest(req,lang).result.content;
  assert.equal(call().length,1);
  assert.deepEqual(call('en')[0],call()[0]);
  assert.match(call('en')[1].text,/Expected "language"/);
  assert.match(call('ja')[1].text,/必要です/);
  req.params={name:'review_dpp',arguments:{source:require('node:fs').readFileSync('benchmarks/consumer/payment.dpp','utf8')}};
  assert.match(call('en')[1].text,/duplicate updates/);
});

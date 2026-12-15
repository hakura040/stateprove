'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const {runCli} = require('@stateprove/cli');

function compare(t,before,after) {
  const dir=fs.mkdtempSync(path.join(os.tmpdir(),'review-'));
  t.after(()=>fs.rmSync(dir,{recursive:true,force:true}));
  const files=[before,after].map((r,i)=>{
    const file=path.join(dir,i+'.json');
    fs.writeFileSync(file,JSON.stringify(r));
    return file;
  });
  let output='';
  const exit=runCli(['compare',...files],{stdout:{write:s=>output+=s},stderr:{write:()=>{}}});
  return {exit,...(output && JSON.parse(output))};
}
const ok={result:'PROVED',model:'stock',scope:{kind:'dpp',source:'fixture'},overflow:{result:'NONE'}};
test('SML review compares stable results and requires complete proof',t=>{
  assert.equal(compare(t,ok,{...ok,ms:10}).exit,0);
  for (const report of [{result:'UNKNOWN'},{...ok,scope:undefined}, {...ok,overflow:undefined}, {...ok,ci:{passed:false}},
    {...ok,certificateStatus:{verified:false}}, {...ok,model:'changed'}, {},null]) {
    assert.equal(compare(t,ok,report).exit,2);
    assert.equal(compare(t,report,ok).exit,2);
  }
  const failure=compare(t,{result:'UNKNOWN'},{result:'FAILS',replay:[{event:'TAKE'}]});
  assert.equal(failure.exit,1);
  assert.equal(failure.state,'Failed');
  assert.ok(failure.changes.some(c=>c.key==='trace'));
});
test('exploration changes and incomplete directories require review',t=>{
  const finite={result:'EXHAUSTED',states:2,transitions:3,coverage:{exhaustive:true}};
  const project={result:'EXHAUSTED',reports:[{file:'test.ts',...finite}]};
  assert.equal(compare(t,project,project).exit,0);
  assert.equal(compare(t,finite,{...finite,states:3}).exit,2);
  for(const r of [{...project,reports:[]},{...project,attention:[{file:'skipped.ts'}]},
    {...finite,coverage:{exhaustive:false}}]) assert.equal(compare(t,r,r).exit,2);
});

test('report review identifies added and removed machines',t=>{
  const machine={file:'a.ts',result:'EXHAUSTED',states:1,transitions:1,coverage:{exhaustive:true}};
  const single={result:'EXHAUSTED',reports:[machine]};
  const pair={...single,reports:[machine,{...machine,file:'b.ts'}]};
  assert.deepEqual(compare(t,single,pair).changes,[{file:'b.ts',key:'MACHINE_ADDED'}]);
  assert.deepEqual(compare(t,pair,single).changes,[{file:'b.ts',key:'MACHINE_REMOVED'}]);
  assert.equal(compare(t,pair,{...pair,reports:[...pair.reports].reverse()}).exit,0);
});
test('same count does not imply same domain, event order is irrelevant',t=>{
  const events=[{type:'A',value:1},{type:'B'}];
  const report={result:'EXHAUSTED',states:2,transitions:2,scope:{events}};
  assert.equal(compare(t,report,{...report,scope:{events:[...events].reverse()}}).exit,0);
  assert.equal(compare(t,report,{...report,scope:{events:[events[0],{type:'C'}]}}).exit,2);
  const empty={...report,transitions:0,scope:{events:[]}};
  assert.ok(compare(t,empty,empty).reasons.includes('NO_TRANSITIONS'));
});

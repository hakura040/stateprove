'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const {spawnSync} = require('node:child_process');
const fs = require('node:fs');
const path = require('node:path');
const cli = path.resolve('packages/cli/bin/stateprove.cjs');
function run(...args) {
  const p = spawnSync(process.execPath,args,{encoding:'utf8',timeout:90000});
  assert.equal(p.status,0,p.stderr || p.stdout);
  return p.stdout;
}
test('Inventory baseline, real actor and corrected proof',()=>{
  assert.match(run('examples/compare/compare.cjs',cli),/Order 101/);
});
test('Practical examples and shared model claims',()=>{
  for (const name of ['payment-checkout','ai-agent-approval','retry-api-client'])
    assert.match(run(cli,'examples/'+name+'.dpp'),/: PROVED/);
  const dir='design/sml/shared/';
  const models=fs.readdirSync(dir).filter(x=>x.endsWith('.dpp'));
  assert.equal(models.length,8);
  for (const file of models) {
    const p=spawnSync(process.execPath,[cli,dir+file,'--json',...(file==='ProvePortfolio.dpp'?['--verify-cert']:[])],{encoding:'utf8',timeout:30000});
    const report=JSON.parse(p.stdout);
    if (file==='ProvePortfolio.dpp') {
      assert.equal(report.result,'PROVED');
      assert.equal(report.evaluations.method,'timer-free');
      assert.equal(report.evaluations.bound,236);
      assert.equal(report.certificateStatus.verified,true);
      assert.equal(report.overflow.result,'NOT_EXCLUDED');
      assert.ok(report.overflow.unbounded.includes('helpers'));
    } else assert.equal(report.result,'PROVED',file);
  }
});
test('Site output has bilingual canonical URLs and local links',t=>{
  const dir=fs.mkdtempSync(path.join(require('node:os').tmpdir(),'sp-site-'));
  t.after(()=>fs.rmSync(dir,{recursive:true,force:true}));
  const out=path.join(dir,'site');
  run('scripts/build-site.cjs',out);
  const map=fs.readFileSync(path.join(out,'sitemap.xml'),'utf8');
  const urls=[...map.matchAll(/<loc>(.*?)<\/loc>/g)].map(m=>m[1]);
  assert.equal(new Set(urls).size,12);
  for (const url of urls) {
    const file=new URL(url).pathname.split('/').pop() || 'index.html';
    const html=fs.readFileSync(path.join(out,file),'utf8');
    assert.ok(html.includes('rel="canonical" href="'+url+'"'));
    for (const [,ref] of html.matchAll(/(?:href|src)="([^"]+)"/g)) {
      if (ref.startsWith('https://')) continue;
      assert.ok(fs.existsSync(path.join(out,ref.split('?')[0])),ref);
    }
  }
});

'use strict';
const fs = require('node:fs');
const path = require('node:path');
const os = require('node:os');
const assert = require('node:assert/strict');
const {execFileSync} = require('node:child_process');
const root = path.resolve(__dirname, '..');
const cwd = fs.mkdtempSync(path.join(os.tmpdir(), 'stateprove-consumer-'));
const npm = (dir,...args) => execFileSync(process.execPath, [process.env.npm_execpath,...args], {cwd:dir, encoding:'utf8'});
try {
  const packages = JSON.parse(npm(root,'pack','--workspaces','--json','--ignore-scripts','--pack-destination',cwd));
  assert.equal(packages.length,5);
  const version = require('../packages/cli/package.json').version;
  if (process.env.GITHUB_REF_TYPE === 'tag') assert.equal(process.env.GITHUB_REF_NAME,'v'+version);
  const names = new Set(packages.map(p=>p.name));
  for (const pkg of packages) {
    assert.equal(pkg.version,version,pkg.name);
    const files = new Set(pkg.files.map(f=>f.path));
    for (const required of ['README.md','LICENSE-MIT','LICENSE-APACHE']) {
      assert(files.has(required),pkg.name+' missing '+required);
    }
    for (const file of files) {
      assert(!/\.(?:dpp|pem|map)$|(?:^|\/)\.env(?:\.|$)/i.test(file),pkg.name+' unexpected file '+file);
    }
    const manifest = require('../packages/'+pkg.name.split('/')[1]+'/package.json');
    for (const [name,range] of Object.entries(manifest.dependencies || {})) {
      if (!name.startsWith('@stateprove/')) continue;
      assert.ok(names.has(name),name);
      assert.equal(range,version,name);
    }
  }
  fs.writeFileSync(path.join(cwd,'package.json'),'{"private":true}');
  npm(cwd,'install','--offline','--ignore-scripts','--no-audit','--no-fund',
    ...packages.map(p=>path.join(cwd,p.filename)),
    ...['typescript','xstate','acorn'].map(dep=>{
      const dir = path.dirname(require.resolve(dep+'/package.json'));
      // npm 10 can run prepare even with npm pack --ignore-scripts.
      // Archive the installed dependency without invoking lifecycle hooks.
      const archive = path.join(cwd,dep+'.tgz');
      execFileSync('tar',['-czf',archive,'-C',path.dirname(dir),path.basename(dir)]);
      return archive;
    }));
  for (const pkg of packages) {
    const dir = path.join(cwd,'node_modules',pkg.name);
    assert.ok(!fs.lstatSync(dir).isSymbolicLink());
    for (const license of ['LICENSE-MIT','LICENSE-APACHE']) {
      assert.deepEqual(fs.readFileSync(path.join(dir,license)),fs.readFileSync(path.join(root,license)));
    }
    execFileSync(process.execPath,['--input-type=module','-e','await import('+JSON.stringify(pkg.name)+')'],{cwd});
  }
  // Exercise the declaration file and runtime of the packed solver together.
  fs.writeFileSync(path.join(cwd,'solver.ts'),`
    import {Solver,runText} from '@stateprove/smt';
    const s = new Solver();
    s.declare('x','Int');
    s.assert(s.parse('(> x 1)'));
    if (s.check() !== 'sat' || runText('(assert false)(check-sat)').answers[0] !== 'unsat') throw Error('SMT');
  `);
  for (const mode of ['NodeNext','CommonJS']) {
    execFileSync(process.execPath,['node_modules/typescript/bin/tsc','--strict','--target','es2022','--module',mode,'solver.ts'],{cwd});
    execFileSync(process.execPath,['solver.js'],{cwd});
  }
  const bin = path.join(cwd,'node_modules/@stateprove/cli/bin/stateprove.cjs');
  function run(status,...args) {
    const result = require('node:child_process').spawnSync(process.execPath,[bin,...args],
      {cwd,encoding:'utf8',timeout:60000});
    assert.equal(result.status,status,JSON.stringify({args,error:result.error,out:result.stdout,err:result.stderr}));
    return result.stdout;
  }
  for (const file of ['payment-checkout.dpp','xstate-finite.ts','ts/stock.ts','ts/stock-bug.ts','v6/payment.cjs']) {
    fs.copyFileSync(path.join(root,'examples',file),path.join(cwd,path.basename(file)));
  }
  run(0,'init');
  run(2,'init');
  assert.equal(JSON.parse(run(0,'doctor','v5','--json')).ok,true);
  assert.equal(JSON.parse(run(2,'doctor','v6','--json')).ok,false);
  fs.writeFileSync(path.join(cwd,'current.json'),run(0,'ts','stateprove/stock.ts.txt'));
  assert.equal(JSON.parse(run(0,'compare','stateprove/baseline.json','current.json')).passed,true);
  assert.ok(fs.existsSync(path.join(cwd,'stateprove/stateprove.yml')));
  const result = JSON.parse(run(0,'payment-checkout.dpp','--strict-ci','--json','--verify-cert'));
  assert.equal(result.result,'PROVED');
  assert.equal(result.certificateStatus.verified,true);
  const write=(file,text)=>fs.writeFileSync(path.join(cwd,file),text);
  const read=file=>fs.readFileSync(path.join(cwd,file),'utf8');
  assert.equal(fs.existsSync(path.join(cwd,'stateprove/stock.ts')),false);
  assert.match(read('stateprove/stateprove.yml'),/ts stateprove\/stock-bug.ts.txt /);
  assert.equal(JSON.parse(run(1,'ts','stateprove/stock-bug.ts.txt','--json')).result,'FAILS');
  run(2,'init','typed','--typed');
  assert.match(run(0,'ts','--help','--lang','ja'),/静的/);
  assert.match(run(0,'v6','--help'),/initial-only/);
  write('weak.ts',read('stock-bug.ts').replace('context.units >= 0;', 'true;'));
  write('weak.json',run(0,'ts','weak.ts','--json'));
  const weak=JSON.parse(run(2,'compare','current.json','weak.json'));
  assert.ok(weak.reasons.includes('TRIVIAL_INVARIANT'));
  assert.ok(weak.changes.some(c=>c.key==='scope'));
  write('cash.json',run(0,'verify','xstate-finite.ts'));
  write('explicit.json',run(0,'verify','xstate-finite.ts','--strict-ci','--property','currency == "JPY"'));
  assert.ok(!JSON.parse(read('cash.json')).coverage.properties.includes('invariant'));
  assert.ok(JSON.parse(run(2,'compare','explicit.json','cash.json')).changes.some(c=>c.key==='scope'));
  write('wire.ts',read('xstate-finite.ts').replace("Cash = 'cash'","Cash = 'wire'"));
  write('wire.json',run(0,'verify','wire.ts'));
  assert.ok(JSON.parse(run(2,'compare','cash.json','wire.json')).changes.some(c=>c.key==='domain'));
  fs.mkdirSync(path.join(cwd,'src'));
  write('src/a.ts',read('xstate-finite.ts'));
  write('src/b.ts',read('xstate-finite.ts').replace('export default','const machine ='));
  write('mixed.json',run(2,'verify','src','--strict-ci'));
  assert.equal(JSON.parse(read('mixed.json')).code,'UNCHECKED_MACHINES');
  const blocked=JSON.parse(run(2,'compare','mixed.json','mixed.json'));
  assert.ok(blocked.reasons.includes('UNCHECKED_MACHINES'));
  const xml=run(1,'verify','src','--property','false','--junit');
  for (const text of ['src/a.ts','INVARIANT_VIOLATION','src/b.ts','NO_DEFAULT_EXPORT','&quot;event&quot;']) assert.ok(xml.includes(text),xml);
  const findings=JSON.parse(run(1,'verify','src','--property','false','--sarif')).runs[0].results;
  assert.ok(findings.some(r=>r.message.text.includes('NO_DEFAULT_EXPORT')));
  assert.ok(findings.some(r=>r.properties?.trace?.length && r.locations[0].physicalLocation.artifactLocation.uri.endsWith('a.ts')));

  write('src/b.ts',read('xstate-finite.ts'));
  write('pair.json',run(0,'verify','src','--strict-ci'));
  fs.unlinkSync(path.join(cwd,'src/b.ts'));
  write('single.json',run(0,'verify','src','--strict-ci'));
  for (const [a,b,key] of [['pair','single','MACHINE_REMOVED'],['single','pair','MACHINE_ADDED']]) {
    const delta=JSON.parse(run(2,'compare',a+'.json',b+'.json'));
    assert.ok(delta.changes.some(c=>c.file==='b.ts' && c.key===key));
  }
  assert.equal(JSON.parse(run(0,'ts','stock.ts')).result,'PROVED');
  const bug = JSON.parse(run(1,'ts','stock-bug.ts'));
  assert.equal(bug.result,'FAILS');
  assert.equal(bug.replay.filter(e=>e.event==='TAKE').length,4);
  assert.equal(JSON.parse(run(2,'v6','payment.cjs')).result,'UNKNOWN');
  // Preserve the alias, since the actual package name is also xstate.
  fs.cpSync(path.dirname(require.resolve('xstate-v6/package.json')),path.join(cwd,'node_modules/xstate-v6'),{recursive:true});
  assert.equal(JSON.parse(run(0,'doctor','v6','--json')).ok,true);
  assert.equal(JSON.parse(run(0,'v6','payment.cjs')).result,'EXHAUSTED');
  assert.equal(JSON.parse(run(0,'v6','payment.cjs','--sarif')).version,'2.1.0');
  assert.match(run(0,'v6','payment.cjs','--junit'),/<testsuite/);
  run(0,'init','typed','--typed');
  assert.match(read('typed/stateprove.yml'),/ts typed\/stock.ts /);
  write('empty.cjs',read('payment.cjs').replace("[{type:'CONFIRM'}]",'[]'));
  assert.equal(JSON.parse(run(2,'v6','empty.cjs')).code,'NO_TRANSITIONS');
  assert.equal(JSON.parse(run(0,'v6','empty.cjs','--initial-only')).scope.initialOnly,true);
  console.log('Verified installed DPP, XState v5/v6, TS proof, counterexample and reports');
} finally {
  fs.rmSync(cwd,{recursive:true,force:true});
}

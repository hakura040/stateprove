'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs');
const os=require('node:os');
const path=require('node:path');
const {execFileSync,spawnSync}=require('node:child_process');
const {decide}=require('../scripts/drbfm.cjs');

const table={schema:'stateprove-drbfm/1',choice:'table',forUser:false,
  changes:[{id:'A',files:['x'],change:'fix',failureModes:[{mode:'lost',effect:'wrong',tests:['b']}]}],
  notChosen:[{packs:['c'],why:'unaffected'}]};
const plan={files:['x'],available:['a','b','c','d'],minimum:['a'],required:['b'],candidates:['c']};
test('mandatory tests, coverage and reasons cannot be omitted',()=>{
  assert.throws(()=>decide(table,{...plan,required:['c']}),/required test/);
  assert.throws(()=>decide(table,{...plan,files:['y']}),/uncovered/);
  assert.throws(()=>decide({...table,notChosen:[]},plan),/unexplained/);
  assert.throws(()=>decide({...table,notChosen:[{packs:['c'],why:' '}]},plan),/reason/);
  assert.throws(()=>decide({...table,choice:'auto'},plan),/invalid table/);
  assert.throws(()=>decide(table,{...plan,available:['a','c']}),/unknown test/);
  assert.throws(()=>decide({...table,all:{}},plan),/all.why/);
});
test('tables with malformed changes, modes or exclusions are rejected',()=>{
  const change=table.changes[0];
  assert.throws(()=>decide({...table,changes:[]},plan),/missing changes/);
  assert.throws(()=>decide({...table,changes:[change,{...change}]},plan),/invalid change/);
  assert.throws(()=>decide({...table,changes:[{...change,files:[]}]},plan),/invalid change/);
  assert.throws(()=>decide({...table,changes:[{...change,failureModes:[]}]},plan),/missing failureModes/);
  assert.throws(()=>decide({...table,changes:[{...change,failureModes:[{mode:'m',effect:'',tests:['b']}]}]},plan),/invalid failure mode/);
  assert.throws(()=>decide({...table,changes:[{...change,failureModes:[{mode:'m',effect:'e',tests:[]}]}]},plan),/invalid failure mode/);
  assert.throws(()=>decide({...table,notChosen:[{packs:['b'],why:'x'}]},{...plan,candidates:[]}),/conflicting exclusion b/);
  assert.throws(()=>decide({...table,notChosen:[{packs:['a'],why:'x'}]},{...plan,candidates:[]}),/conflicting exclusion a/);
  assert.throws(()=>decide({...table,forUser:'no'},plan),/invalid table/);
  for (const rotateMin of [0,-1,'5',Infinity,NaN])
    assert.throws(()=>decide({...table,rotateMin},plan),/invalid rotation/,String(rotateMin));
});
test('rotation favors oldest passes and expands for milestones',()=>{
  assert.equal(decide(table,plan).minutes,20);
  assert.equal(decide({...table,forUser:true},plan).minutes,60);
  assert.equal(decide(table,{...plan,foundation:true}).minutes,60);
  assert.equal(decide({...table,changes:[{...table.changes[0],unknownEffect:true}]},plan).minutes,60);
  const ledger={c:{last:2,seconds:45},d:{last:1,seconds:30}};
  assert.deepEqual(decide({...table,rotateMin:1},plan,ledger).tests,['a','b','d']);
  assert.deepEqual(decide({...table,rotateMin:1,all:{why:'requested'}},plan,ledger).tests,plan.available);
});
test('a pack longer than the whole budget still rotates when it is the oldest',()=>{
  const ledger={c:{last:1,seconds:3600},d:{last:2,seconds:10}};
  const r=decide({...table,rotateMin:1},plan,ledger);
  assert.deepEqual(r.rotation,['c']);
  // Once c has passed, it moves behind d.
  assert.deepEqual(decide({...table,rotateMin:1},plan,{c:{last:3,seconds:3600},d:{last:2,seconds:10}}).rotation,['d']);
  // Packs never passed come first, in name order.
  assert.deepEqual(decide({...table,rotateMin:2},plan,{}).rotation,['c','d']);
});

// End-to-end checks run the CLI in a throwaway Git project without node_modules.
const script=path.join(__dirname,'..','scripts','drbfm.cjs');
const env={...process.env,GIT_CONFIG_NOSYSTEM:'1',GIT_CONFIG_GLOBAL:os.devNull,
  GIT_AUTHOR_NAME:'drbfm-test',GIT_AUTHOR_EMAIL:'drbfm-test@example.invalid',
  GIT_COMMITTER_NAME:'drbfm-test',GIT_COMMITTER_EMAIL:'drbfm-test@example.invalid'};
delete env.NODE_TEST_CONTEXT;
const ok="require('node:test')('ok',()=>{});\n";
function project(t,extra={}) {
  const dir=fs.mkdtempSync(path.join(os.tmpdir(),'drbfm-'));
  t.after(()=>fs.rmSync(dir,{recursive:true,force:true}));
  const write=(f,s)=>{ fs.mkdirSync(path.dirname(path.join(dir,f)),{recursive:true}); fs.writeFileSync(path.join(dir,f),s); };
  const files={
    'package.json':JSON.stringify({private:true,workspaces:['packages/lib']}),
    'packages/lib/package.json':JSON.stringify({name:'@stateprove/lib',main:'./src/index.cjs',
      exports:{'.':{default:'./src/index.cjs'},'./extra':'./src/extra.cjs'}}),
    'packages/lib/src/index.cjs':"module.exports=require('./helper.cjs');\n",
    'packages/lib/src/helper.cjs':'module.exports=1;\n',
    'packages/lib/src/extra.cjs':'module.exports=2;\n',
    'packages/lib/bin/run.cjs':"require('../src/index.cjs');\n",
    'docs/guide.md':'# guide\n',
    'data/fixture.json':'{"n":1}\n',
    'tests/pack-targets.json':'{"packs":{}}\n',
    'tests/core-and-dpp.test.cjs':ok,'tests/ci-policy.test.cjs':ok,'tests/drbfm.test.cjs':ok,
    'tests/alpha.test.cjs':"require('@stateprove/lib');\n"+ok,
    'tests/beta.test.cjs':"const bin='packages/lib/bin/run.cjs';\n"+ok,
    'tests/gamma.test.cjs':"const doc='docs/guide.md';\n"+ok,
    'tests/delta.test.cjs':"require('../data/fixture.json');\n"+ok,
    'tests/eps.test.cjs':"require('@stateprove/lib/extra');\n"+ok,
    'tests/zeta.test.cjs':ok,
    'benchmarks/smt-unsat/replay.cjs':'','benchmarks/numeric/binary64-vs-reals.cjs':'',
    'scripts/verify-machines.cjs':'','scripts/check-docs.cjs':'','scripts/check-adapter.cjs':'',
    'scripts/drbfm.cjs':fs.readFileSync(script,'utf8'),
    ...extra};
  for (const [f,s] of Object.entries(files)) write(f,s);
  const git=(...a)=>execFileSync('git',a,{cwd:dir,env,encoding:'utf8'});
  git('init','-q','-b','main');
  git('add','-A');
  git('commit','-qm','base');
  const base=git('rev-parse','HEAD').trim();
  git('update-ref','refs/remotes/origin/main',base);
  const cli=(...a)=>{
    const r=spawnSync(process.execPath,['scripts/drbfm.cjs',...a],{cwd:dir,env,encoding:'utf8'});
    if (r.status!==0) throw Error((r.stderr||r.stdout).trim());
    return JSON.parse(r.stdout.slice(r.stdout.lastIndexOf('\n{')+1));
  };
  const review=(id,changes,more={})=>write('reviews/drbfm/'+id+'.json',JSON.stringify({
    schema:'stateprove-drbfm/1',release:id,base,choice:'table',forUser:false,changes,...more}));
  const commit=m=>{ git('add','-A'); git('commit','-qm',m); };
  return {dir,base,git,write,cli,review,commit,rm:f=>fs.rmSync(path.join(dir,f))};
}
const row=(files,tests,id='C1')=>({id,files,change:'edit',failureModes:[{mode:'m',effect:'e',tests}]});

test('workspace packages resolve without node_modules, through spawned paths too',t=>{
  const p=project(t);
  assert.ok(!fs.existsSync(path.join(p.dir,'node_modules')));
  p.write('packages/lib/src/helper.cjs','module.exports=3;\n');
  p.review('r1',[row(['packages/lib/src/helper.cjs'],['alpha'])]);
  const plan=p.cli('plan','r1');
  assert.deepEqual(plan.candidates,['alpha','beta']);
  assert.deepEqual(plan.files,['packages/lib/src/helper.cjs']);
  assert.throws(()=>p.cli('check','r1'),/unexplained candidate beta/);
  p.review('r1',[row(['packages/lib/src/helper.cjs'],['alpha','beta'])]);
  assert.deepEqual(p.cli('check','r1'),{valid:true});
});
test('exported subpaths, JSON data and deleted modules are followed',t=>{
  const p=project(t);
  p.write('data/fixture.json','{"n":2}\n');
  p.rm('packages/lib/src/extra.cjs');
  p.review('r1',[row(['data/fixture.json','packages/lib/src/extra.cjs'],['delta','eps'])]);
  assert.deepEqual(p.cli('plan','r1').candidates,['delta','eps']);
});
test('Markdown needs no table row but still selects the tests that read it',t=>{
  const p=project(t);
  p.write('docs/guide.md','# changed\n');
  p.review('r1',[row(['tests/zeta.test.cjs'],['zeta'])]);
  p.write('tests/zeta.test.cjs',ok+'// edit\n');
  const plan=p.cli('plan','r1');
  assert.deepEqual(plan.files,['tests/zeta.test.cjs']);
  assert.deepEqual(plan.candidates,['gamma','zeta']);
  assert.ok(plan.minimum.includes('docs'));
  assert.deepEqual(plan.required,['zeta']);
});
test('a require written inside a string is fixture text, not a load',t=>{
  // tests/drbfm.test.cjs itself writes such fixtures; plan stopped on them whenever it was not among the changed files
  const p=project(t,{'tests/writer.test.cjs':'const fixture="require(\'@stateprove/nope\');\\n", t2=`require(\'@stateprove/nope2\')`;\n'+ok});
  p.write('packages/lib/src/helper.cjs','module.exports=3;\n');
  p.review('r1',[row(['packages/lib/src/helper.cjs'],['alpha'])]);
  const plan=p.cli('plan','r1');
  assert.ok(plan.candidates.includes('alpha'));
  assert.ok(!plan.candidates.includes('writer'));
});
test('untracked files and unknown workspace packages are not silently skipped',t=>{
  const p=project(t);
  p.write('packages/lib/src/new.cjs','');
  p.review('r1',[row(['tests/zeta.test.cjs'],['zeta'])]);
  assert.throws(()=>p.cli('check','r1'),/uncovered file packages\/lib\/src\/new.cjs/);
  // Renaming a workspace leaves unchanged tests importing the old name.
  p.write('packages/lib/package.json',JSON.stringify({name:'@stateprove/lib2',main:'./src/index.cjs'}));
  assert.throws(()=>p.cli('plan','r1'),/unknown workspace package @stateprove\/lib/);
});
test('registry targets must exist and a changed registration is mandatory',t=>{
  const p=project(t,{'tests/pack-targets.json':JSON.stringify({packs:{
    zeta:{targets:['packages/lib/src/helper.cjs'],what:'helper'}}})});
  p.write('tests/pack-targets.json',JSON.stringify({packs:{zeta:{targets:['packages/lib/src/helpr.cjs'],what:'typo'}}}));
  p.review('r1',[row(['tests/pack-targets.json'],['zeta'])]);
  assert.throws(()=>p.cli('plan','r1'),/missing target packages\/lib\/src\/helpr.cjs of zeta/);
  p.write('tests/pack-targets.json',JSON.stringify({packs:{zeta:{targets:['./packages/lib/src/extra.cjs'],what:'x'}}}));
  assert.throws(()=>p.cli('plan','r1'),/missing target/);
  // Moving zeta to another target requires it, even though no target file changed.
  p.write('tests/pack-targets.json',JSON.stringify({packs:{zeta:{targets:['packages/lib/src/extra.cjs'],what:'extra'}}}));
  assert.deepEqual(p.cli('plan','r1').required,['zeta']);
  // Dropping the entry and editing its old target keeps it mandatory.
  p.write('tests/pack-targets.json','{"packs":{}}');
  p.write('packages/lib/src/helper.cjs','module.exports=4;\n');
  p.review('r1',[row(['tests/pack-targets.json','packages/lib/src/helper.cjs'],['alpha','beta'])]);
  assert.throws(()=>p.cli('check','r1'),/required test zeta/);
});
test('new tests need registration and test names must be selectable',t=>{
  const p=project(t);
  p.write('tests/eta.test.cjs',ok);
  p.review('r1',[row(['tests/eta.test.cjs'],['eta'])]);
  assert.throws(()=>p.cli('check','r1'),/register targets and what for tests\/eta.test.cjs/);
  p.write('tests/pack-targets.json',JSON.stringify({packs:{eta:{targets:['packages/lib/src/helper.cjs'],what:'helper'}}}));
  p.review('r1',[row(['tests/eta.test.cjs','tests/pack-targets.json'],['eta'])]);
  assert.deepEqual(p.cli('check','r1'),{valid:true});
  p.write('tests/odd.name.test.cjs',ok);
  assert.throws(()=>p.cli('plan','r1'),/rename to tests\/NAME.test.cjs.*odd.name.test.cjs/);
});
test('a stale base is reported plainly',t=>{
  const p=project(t);
  p.review('r1',[row(['tests/zeta.test.cjs'],['zeta'])],{base:'0'.repeat(40)});
  assert.throws(()=>p.cli('plan','r1'),/not an ancestor of HEAD|use full base SHA/);
  p.review('r1',[row(['tests/zeta.test.cjs'],['zeta'])],{base:'HEAD'});
  assert.throws(()=>p.cli('plan','r1'),/use full base SHA/);
});
test('run records every selected pack and verify rejects edits and tampering',t=>{
  const p=project(t);
  p.write('tests/zeta.test.cjs',ok+'// edit\n');
  p.review('r1',[row(['tests/zeta.test.cjs'],['zeta'])],{rotateMin:1});
  assert.throws(()=>p.cli('verify','r1'),/run the selection first/);
  const sel=p.cli('tests','r1');
  assert.deepEqual(p.cli('run','r1'),{record:'reviews/drbfm/runs/r1.json'});
  const file=path.join(p.dir,'reviews/drbfm/runs/r1.json');
  const rec=JSON.parse(fs.readFileSync(file,'utf8'));
  assert.deepEqual(Object.keys(rec.passed).sort(),sel.tests);
  assert.deepEqual(p.cli('verify','r1'),{verified:'r1',count:sel.tests.length});
  fs.writeFileSync(file,JSON.stringify({...rec,passed:{...rec.passed,zeta:0}}));
  assert.throws(()=>p.cli('verify','r1'),/missing result zeta/);
  fs.writeFileSync(file,JSON.stringify({...rec,finished:'later'}));
  assert.throws(()=>p.cli('verify','r1'),/invalid test record/);
  fs.writeFileSync(file,JSON.stringify(rec));
  p.write('tests/zeta.test.cjs',ok+'// edited after the run\n');
  assert.throws(()=>p.cli('verify','r1'),/stale test record/);
});
test('a failing pack leaves no record',t=>{
  const p=project(t);
  p.write('tests/zeta.test.cjs',"require('node:test')('fails',()=>{throw Error('boom')});\n");
  p.review('r1',[row(['tests/zeta.test.cjs'],['zeta'])],{rotateMin:1});
  assert.throws(()=>p.cli('run','r1'));
  assert.ok(!fs.existsSync(path.join(p.dir,'reviews/drbfm/runs/r1.json')));
});
test('earlier records drive the rotation and a review ID cannot be reused',t=>{
  const all={adapter:1,docs:1,machines:1,alpha:1,beta:1,delta:1,eps:1,gamma:1,zeta:1};
  const old={digest:'x',selection:{},finished:5,passed:{...all,alpha:undefined,gamma:30}};
  const p=project(t,{'reviews/drbfm/runs/old.json':JSON.stringify(old),
    'reviews/drbfm/runs/older.json':JSON.stringify({...old,finished:1,passed:{alpha:1,beta:1,gamma:1}})});
  p.write('tests/zeta.test.cjs',ok+'// edit\n');
  // alpha passed longest ago; beta's later pass wins over its older one.
  p.review('r1',[row(['tests/zeta.test.cjs'],['zeta'])],{rotateMin:1/60});
  assert.deepEqual(p.cli('tests','r1').rotation,['alpha']);
  // The latest duration (30 s) counts for gamma, so it no longer fits after the others.
  p.review('r1',[row(['tests/zeta.test.cjs'],['zeta'])],{rotateMin:0.1});
  assert.deepEqual(p.cli('tests','r1').rotation,['alpha','adapter','beta','delta','docs','eps']);
  p.review('old',[row(['tests/zeta.test.cjs'],['zeta'])]);
  assert.throws(()=>p.cli('check','old'),/use a new review ID/);
  p.write('reviews/drbfm/runs/bad.json','{"passed":{}}');
  p.commit('bad record');
  const base=p.git('rev-parse','HEAD').trim();
  p.write('tests/zeta.test.cjs',ok+'// again\n');
  p.write('reviews/drbfm/r2.json',JSON.stringify({schema:'stateprove-drbfm/1',release:'r2',base,choice:'table',
    forUser:false,changes:[row(['tests/zeta.test.cjs'],['zeta'])]}));
  assert.throws(()=>p.cli('check','r2'),/invalid test record reviews\/drbfm\/runs\/bad.json/);
});
test('gate accepts one committed review and refuses every shortcut',t=>{
  const p=project(t,{'reviews/drbfm/runs/old.json':JSON.stringify({digest:'x',selection:{},finished:1,passed:{zeta:1}})});
  p.write('tests/zeta.test.cjs',ok+'// edit\n');
  p.review('r1',[row(['tests/zeta.test.cjs'],['zeta'])],{rotateMin:1});
  p.commit('table only');
  assert.throws(()=>p.cli('gate'),/commit the test record runs\/r1.json/);
  p.cli('run','r1');
  assert.throws(()=>p.cli('gate'),/commit changes and test record first/);
  p.commit('record');
  assert.deepEqual(p.cli('gate'),{verified:'r1',count:p.cli('tests','r1').tests.length});
  p.write('reviews/drbfm/runs/unrelated.json','{}');
  p.commit('unrelated record');
  assert.throws(()=>p.cli('gate'),/only the review and its matching record/);
  p.git('revert','--no-edit','HEAD');
  p.write('reviews/drbfm/runs/old.json',JSON.stringify({digest:'x',selection:{},finished:9,passed:{zeta:1}}));
  p.commit('rewrite history');
  assert.throws(()=>p.cli('gate'),/do not edit or delete earlier DRBFM tables or records: reviews\/drbfm\/runs\/old.json/);
  p.git('revert','--no-edit','HEAD');
  p.review('r2',[row(['tests/zeta.test.cjs'],['zeta'])]);
  p.commit('second table');
  assert.throws(()=>p.cli('gate'),/exactly one new DRBFM table/);
  p.git('reset','-q','--hard','HEAD~1');
  // main moves on: the table's base is outdated.
  p.git('checkout','-q','-b','moved',p.base);
  p.write('tests/alpha.test.cjs',"require('@stateprove/lib');\n"+ok+'// main moved\n');
  p.commit('main moved');
  p.git('update-ref','refs/remotes/origin/main','moved');
  p.git('checkout','-q','main');
  assert.throws(()=>p.cli('gate'),/update table base to origin\/main/);
  // Merging main without updating the table still fails.
  p.git('merge','-q','--no-edit','moved');
  assert.throws(()=>p.cli('gate'),/update table base to origin\/main/);
});

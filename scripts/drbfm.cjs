'use strict';
// Local development tool. Plans contain pack IDs, never commands.
const fs=require('node:fs');
const path=require('node:path');
const {execFileSync}=require('node:child_process');
const {createHash}=require('node:crypto');
const root=path.resolve(__dirname,'..');
const read=f=>JSON.parse(fs.readFileSync(path.join(root,f),'utf8'));
const git=(...args)=>execFileSync('git',args,{cwd:root,encoding:'utf8',maxBuffer:32*1024*1024});
const list=(...args)=>git(...args).split('\0').filter(Boolean);
const unique=a=>[...new Set(a)].sort();
const pack=f=>/^tests\/([\w-]+)\.test\.cjs$/.exec(f)?.[1];
const minimum=['core-and-dpp','ci-policy','drbfm'];
const checks={smt:'benchmarks/smt-unsat/replay.cjs',numeric:'benchmarks/numeric/binary64-vs-reals.cjs',
  machines:'scripts/verify-machines.cjs',docs:'scripts/check-docs.cjs',adapter:'scripts/check-adapter.cjs'};
function requireThat(ok,message) { if (!ok) throw Error(message); }
const text=s=>typeof s==='string' && s.trim().length>0;
const array=a=>Array.isArray(a) && a.length>0 && a.every(text);

function decide(d,p,ledger={}) {
  requireThat(d.schema==='stateprove-drbfm/1' && d.choice==='table' && typeof d.forUser==='boolean','invalid table');
  requireThat(Array.isArray(d.changes) && d.changes.length,'missing changes');
  const named=new Set(),covered=new Set(),ids=new Set(),excluded=new Set();
  for (const c of d.changes) {
    requireThat(text(c.id)&&!ids.has(c.id)&&text(c.change)&&array(c.files),'invalid change');
    ids.add(c.id);
    c.files.forEach(f=>covered.add(f));
    requireThat(Array.isArray(c.failureModes)&&c.failureModes.length,'missing failureModes');
    for (const m of c.failureModes) {
      requireThat(text(m.mode)&&text(m.effect)&&array(m.tests),'invalid failure mode');
      m.tests.forEach(t=>named.add(t));
    }
  }
  for (const f of p.files) requireThat(covered.has(f),'uncovered file '+f);
  for (const g of d.notChosen??[]) {
    requireThat(text(g.why)&&array(g.packs),'missing exclusion reason');
    g.packs.forEach(t=>excluded.add(t));
  }
  for (const t of [...named,...excluded,...p.minimum,...p.required])
    requireThat(p.available.includes(t),'unknown test '+t);
  for (const t of p.required) requireThat(named.has(t),'required test '+t);
  for (const t of excluded) requireThat(!named.has(t)&&!p.minimum.includes(t),'conflicting exclusion '+t);
  for (const t of p.candidates) requireThat(named.has(t)||p.minimum.includes(t)||excluded.has(t),'unexplained candidate '+t);
  requireThat(d.all===undefined || text(d.all?.why),'missing all.why');
  const milestone=p.foundation||d.forUser||d.changes.some(c=>c.unknownEffect);
  const minutes=d.rotateMin??(milestone?60:20);
  requireThat(Number.isFinite(minutes)&&minutes>0,'invalid rotation');
  const selected=unique([...named,...p.minimum]);
  const queue=p.available.filter(t=>!selected.includes(t)).sort((a,b)=>
    (ledger[a]?.last??0)-(ledger[b]?.last??0));
  const rotation=[];
  let seconds=0;
  for (const t of queue) {
    const cost=ledger[t]?.seconds??60;
    // The oldest pack always runs, so one longer than the budget is never starved.
    if (rotation.length&&seconds+cost>minutes*60) continue;
    rotation.push(t);
    seconds+=cost;
  }
  return {selected,minutes,rotation,tests:d.all?p.available:unique([...selected,...rotation])};
}

// Literal CommonJS imports plus project file and directory references. Advisory
// only; dynamic loads must be documented through explicit targets. Workspace
// packages resolve from their package.json, so the result never depends on
// whether node_modules was installed.
const isFile=f=>{ try { return fs.statSync(path.join(root,f)).isFile(); } catch { return false; } };
const isDir=f=>{ try { return fs.statSync(path.join(root,f)).isDirectory(); } catch { return false; } };
const inside=f=>f!==''&&f!=='.'&&!f.startsWith('../')&&!path.posix.isAbsolute(f)&&!f.split('/').includes('node_modules');
// Every spelling a module path could resolve to, so a deleted module still matches.
function variants(f) {
  const out=[f,f+'.cjs',f+'.js',f+'.json',f+'/index.cjs',f+'/index.js'];
  if (isFile(f+'/package.json')) {
    try { const m=JSON.parse(fs.readFileSync(path.join(root,f,'package.json'),'utf8')).main;
      if (typeof m==='string') out.unshift(path.posix.normalize(path.posix.join(f,m))); } catch {}
  }
  return out;
}
let workspaces;
function workspace(id) {
  workspaces??=Object.fromEntries((read('package.json').workspaces??[]).map(dir=>[read(dir+'/package.json').name,dir]));
  const m=/^(@stateprove\/[^/]+)(?:\/(.+))?$/.exec(id);
  const dir=m&&workspaces[m[1]];
  requireThat(dir,'unknown workspace package '+id);
  const pkg=read(dir+'/package.json'),sub=m[2]?'./'+m[2]:'.';
  let target=pkg.exports?.[sub];
  if (target&&typeof target==='object') target=target.require??target.default;
  if (target===undefined&&sub==='.') target=pkg.main??'index.js';
  if (target===undefined&&!pkg.exports) target=sub;
  requireThat(typeof target==='string','unexported workspace path '+id);
  return path.posix.normalize(path.posix.join(dir,target));
}
// The require calls of the code, not the text of a string: a test that writes a fixture file holds "require('@stateprove/lib')"
// inside a double-quoted or template string, which is not a load of its own (before: read as one, so plan stopped with
// unknown workspace package whenever tests/drbfm.test.cjs was not among the changed files). A call after an odd number of " or `
// on its line is inside such a string; anything else still counts, so a load is never missed for a quote elsewhere.
function requires(source) {
  const out=[];
  for (const m of source.matchAll(/require\(\s*['"]([^'"]+)['"]\s*\)/g)) {
    const line=source.slice(source.lastIndexOf('\n',m.index)+1,m.index).replace(/\\./g,'');
    if ((line.split('"').length-1)%2===1||(line.split('`').length-1)%2===1) continue;
    out.push(m[1]);
  }
  return out;
}
function candidates(files,units) {
  const changed=new Set(files),cache=new Map();
  const hit=f=>variants(f).find(v=>changed.has(v));
  function scan(file) {
    const source=fs.readFileSync(path.join(root,file),'utf8');
    const dir=path.posix.dirname(file),deps=new Set(),dirs=new Set();
    for (const id of requires(source)) {
      if (id.startsWith('@stateprove/')) deps.add(workspace(id));
      else if (id.startsWith('.')) { const f=path.posix.normalize(path.posix.join(dir,id)); if (inside(f)) deps.add(f); }
    }
    for (const [,lit] of source.matchAll(/['"`]((?:\.{1,2}\/)?[\w@.-]+(?:\/[\w@.-]+)+)\/?['"`]/g))
      for (const f of new Set([path.posix.normalize(lit),path.posix.normalize(path.posix.join(dir,lit))])) {
        if (!inside(f)) continue;
        if (isFile(f)) deps.add(f);
        else if (isDir(f)) dirs.add(f+'/');
      }
    return {direct:files.some(f=>f.includes('/')&&source.includes(f)),deps:[...deps],dirs:[...dirs]};
  }
  function touches(file,seen) {
    if (changed.has(file)) return true;
    if (seen.has(file)) return false;
    seen.add(file);
    if (!cache.has(file)) cache.set(file,scan(file));
    const {direct,deps,dirs}=cache.get(file);
    if (direct||dirs.some(d=>files.some(f=>f.startsWith(d)))) return true;
    for (const d of deps) {
      if (hit(d)) return true;
      const real=variants(d).find(v=>isFile(v));
      if (real&&/\.([cm]?js|json)$/.test(real)&&touches(real,seen)) return true;
    }
    return false;
  }
  return units.filter(t=>touches('tests/'+t+'.test.cjs',new Set()));
}

function inspect(d) {
  requireThat(typeof d.base==='string'&&/^[a-f0-9]{40}$/.test(d.base),'use full base SHA');
  try { git('merge-base','--is-ancestor',d.base,'HEAD'); }
  catch { throw Error('base '+d.base+' is not an ancestor of HEAD; fetch origin main and merge it'); }
  const diff=unique([...list('diff','--name-only','--no-renames','-z',d.base,'--'),
    ...list('ls-files','--others','--exclude-standard','-z')]);
  // Markdown needs no table row, but tests that read it are still candidates.
  const touched=diff.filter(f=>!f.startsWith('reviews/drbfm/'));
  const files=touched.filter(f=>!f.endsWith('.md'));
  const names=fs.readdirSync(path.join(root,'tests'));
  const odd=names.filter(f=>/\.test\.[cm]?[jt]s$/.test(f)&&!pack('tests/'+f));
  requireThat(!odd.length,'rename to tests/NAME.test.cjs with NAME of letters, digits, - and _: '+odd.join(', '));
  const units=names.map(f=>pack('tests/'+f)).filter(Boolean);
  const available=unique([...units,...Object.keys(checks)]);
  requireThat(available.length===units.length+Object.keys(checks).length,'duplicate test ID');
  const registry=read('tests/pack-targets.json').packs;
  const old=list('ls-tree','-rz','--name-only',d.base,'--','tests');
  const requiredFromBase=[];
  // A registry edit cannot remove a mandatory target in the same review.
  const previous=old.includes('tests/pack-targets.json')?JSON.parse(git('show',d.base+':tests/pack-targets.json')).packs:{};
  for (const [t,e] of Object.entries(previous))
    if (units.includes(t)&&e.targets.some(f=>touched.includes(f))) requiredFromBase.push(t);
  // A pack whose registered targets changed must run in the same review.
  for (const t of new Set([...Object.keys(previous),...Object.keys(registry)]))
    if (units.includes(t)&&JSON.stringify(previous[t]?.targets)!==JSON.stringify(registry[t]?.targets)) requiredFromBase.push(t);
  const baseFiles=new Set(list('ls-tree','-rz','--name-only',d.base));
  const changed=files.filter(f=>pack(f)&&units.includes(pack(f)));
  const missing=changed.filter(f=>!old.includes(f)&&!Object.hasOwn(registry,pack(f)));
  const required=changed.map(pack).concat(requiredFromBase);
  for (const [t,e] of Object.entries(registry)) {
    requireThat(units.includes(t)&&text(e.what)&&array(e.targets),'invalid target '+t);
    for (const f of e.targets)
      requireThat(path.posix.normalize(f)===f&&inside(f)&&(isFile(f)||baseFiles.has(f)),'missing target '+f+' of '+t);
    if (e.targets.some(f=>touched.includes(f))) required.push(t);
  }
  const floor=[...minimum,'smt','numeric'];
  if (diff.some(f=>f.endsWith('.md'))) floor.push('docs');
  if (files.some(f=>/playground/.test(f))) floor.push('purity-and-playground');
  if (files.some(f=>/design\/sml|generated|machine\.cjs/.test(f))) floor.push('machines');
  if (files.some(f=>f.startsWith('packages/xstate/'))) floor.push('adapter');
  const foundation=files.some(f=>/^(package(-lock)?\.json|packages\/(core|smt)\/|scripts\/drbfm\.cjs|tests\/pack-targets\.json)/.test(f));
  const p={files,available,minimum:unique(floor),required:unique(required),missing,foundation,candidates:candidates(touched,units)};
  return {p,diff};
}

function main(action,id) {
  if (action==='gate') {
    const base=git('rev-parse','--verify','origin/main^{commit}').trim();
    const added=list('diff','--name-only','--no-renames','--diff-filter=A','-z',base,'HEAD','--','reviews/drbfm');
    const tables=added
      .filter(f=>/^reviews\/drbfm\/[\w-]+\.json$/.test(f));
    requireThat(tables.length===1,'commit exactly one new DRBFM table');
    // Earlier tables and records feed the rotation ledger; they are append-only.
    const edited=list('diff','--name-only','--no-renames','--diff-filter=a','-z',base,'HEAD','--','reviews/drbfm')
      .filter(f=>f.endsWith('.json'));
    requireThat(!edited.length,'do not edit or delete earlier DRBFM tables or records: '+edited.join(', '));
    requireThat(!git('status','--porcelain').trim(),'commit changes and test record first');
    const id=path.basename(tables[0],'.json');
    requireThat(git('ls-tree','--name-only','HEAD','--','reviews/drbfm/runs/'+id+'.json').trim(),'commit the test record runs/'+id+'.json');
    requireThat(added.length===2,'only the review and its matching record may be added');
    requireThat(read(tables[0]).base===base,'update table base to origin/main');
    return main('verify',id);
  }
  // without an ID, the forms and the IDs of the tables (before: only "supply a review ID")
  requireThat(['plan','check','tests','run','verify'].includes(action)&&/^[A-Za-z0-9][\w-]*$/.test(id||''),
    'usage: node scripts/drbfm.cjs plan|check|tests|run|verify ID  or  npm run drbfm -- gate\n'+
    'ID is the name of a table in reviews/drbfm (see docs/drbfm.md): '+
    fs.readdirSync(path.join(root,'reviews/drbfm')).filter(f=>/^[\w-]+\.json$/.test(f)).map(f=>f.slice(0,-5)).sort().join(', '));
  const dir='reviews/drbfm/',table=dir+id+'.json',record=dir+'runs/'+id+'.json';
  const d=read(table);
  requireThat(d.release===id,'release mismatch');
  const {p,diff}=inspect(d);
  if (action==='plan') return p;
  requireThat(!p.missing.length,'register targets and what for '+p.missing.join(', '));
  const ledger={};
  for (const file of list('ls-tree','-rz','--name-only',d.base,'--',dir+'runs')) {
    requireThat(file!==record,'use a new review ID');
    const r=JSON.parse(git('show',d.base+':'+file));
    requireThat(Number.isFinite(r.finished)&&r.passed&&typeof r.passed==='object','invalid test record '+file);
    for (const [t,seconds] of Object.entries(r.passed))
      if (!ledger[t]||ledger[t].last<r.finished) ledger[t]={last:r.finished,seconds};
  }
  const selection=decide(d,p,ledger);
  if (action==='check') return {valid:true};
  if (action==='tests') return selection;
  requireThat(action==='run'||action==='verify','use plan/check/tests/run/verify');
  const hash=createHash('sha256').update(d.base);
  for (const f of diff.filter(f=>f!==record)) {
    const file=path.join(root,f);
    const value=fs.existsSync(file)?createHash('sha256').update(fs.readFileSync(file)).digest('hex'):null;
    hash.update(JSON.stringify([f,value]));
  }
  const digest=hash.digest('hex');
  if (action==='verify') {
    requireThat(fs.existsSync(path.join(root,record)),'run the selection first: no '+record);
    const r=read(record);
    requireThat(Number.isFinite(r.finished)&&r.passed&&typeof r.passed==='object','invalid test record '+record);
    requireThat(r.digest===digest&&JSON.stringify(r.selection)===JSON.stringify(selection),'stale test record');
    for (const t of selection.tests) requireThat(Number.isFinite(r.passed[t])&&r.passed[t]>0,'missing result '+t);
    return {verified:id,count:selection.tests.length};
  }
  const passed={};
  for (const t of selection.tests) {
    const args=Object.hasOwn(checks,t)?[checks[t]]:['--test','tests/'+t+'.test.cjs'];
    const start=performance.now();
    execFileSync(process.execPath,args,{cwd:root,stdio:'inherit'});
    passed[t]=Math.ceil(performance.now()-start)/1000;
  }
  fs.mkdirSync(path.dirname(path.join(root,record)),{recursive:true});
  fs.writeFileSync(path.join(root,record),JSON.stringify({digest,selection,finished:Date.now(),passed},null,2)+'\n');
  return {record};
}
module.exports={decide,main};
if (require.main===module) {
  try { console.log(JSON.stringify(main(...process.argv.slice(2)),null,2)); }
  catch (err) { console.error(err.message); process.exitCode=1; }
}

'use strict';
const fs = require('node:fs');
const path = require('node:path');
const {createRequire} = require('node:module');
const {isDeepStrictEqual} = require('node:util');
const {ordered,domain}=require('./scope.cjs');
const {version} = require('../package.json');

function doctor(mode) {
  const project = createRequire(path.resolve('package.json'));
  const checks = [{name:'node',version:process.versions.node,ok:Number(process.versions.node.split('.')[0])>=20}];
  for (const name of ['@stateprove/xstate/typescript.cjs','@stateprove/xstate/v6.cjs','typescript']) {
    try { require.resolve(name); checks.push({name,ok:true}); }
    catch { checks.push({name,ok:false,fix:'npm ci'}); }
  }
  for (const [name,expected,install] of [
    ['xstate','5.', 'xstate@5.33.5'],
    ['xstate-v6','6.0.0-beta.12','xstate-v6@npm:xstate@6.0.0-beta.12']
  ]) {
    const required = mode === (name==='xstate'?'v5':'v6');
    let found;
    try { found=JSON.parse(fs.readFileSync(project.resolve(name+'/package.json'),'utf8')).version; }
    catch { found=null; }
    const ok = name==='xstate' ? !!found?.startsWith(expected) : found===expected;
    checks.push({name,version:found,required,ok,...(!ok && {fix:'npm install -D -E '+install})});
  }
  return {version,mode,checks,ok:checks.every(c=>c.ok || c.required===false)};
}

// Only compare stable verification fields. Timings and solver internals vary across runs.
function summary(report) {
  const {model,result,code,states,transitions,scope,attention,skipped} = report;
  if (!['PROVED','FAILS','UNKNOWN','EXHAUSTED'].includes(result)) throw Error('INVALID_RESULT');
  const row = {model,result,code,states,transitions,
    scope:scope && {...scope,events:ordered(scope.events)},domain:domain(report),
    attention:ordered(attention),skipped:ordered(skipped),
    trivial:report.warnings?.some(w=>w.code==='TRIVIAL_INVARIANT') || false,
    overflow:report.overflow?.result,verified:report.certificateStatus?.verified,
    strict:report.ci?.passed,exhaustive:report.coverage?.exhaustive,
    trace:report.trace ?? report.replay};
  if (report.reports !== undefined) {
    if (!Array.isArray(report.reports)) throw Error('INVALID_REPORTS');
    const names=report.reports.map(r=>r.file);
    if (names.some(name=>typeof name!=='string'||!name) || new Set(names).size!==names.length) throw Error('INVALID_FILENAMES');
    row.files = report.reports.map(r=>({file:r.file,...summary(r)})).sort((a,b)=>a.file<b.file?-1:a.file>b.file?1:0);
  }
  return row;
}

function problems(row) {
  const reasons=[];
  if (row.strict===false) reasons.push('CI_REJECTED');
  if (row.verified===false) reasons.push('UNVERIFIED_CERTIFICATE');
  if (row.attention?.length) reasons.push('UNCHECKED_MACHINES');
  if (row.trivial) reasons.push('TRIVIAL_INVARIANT');
  if (row.exhaustive===false) reasons.push('INCOMPLETE_COVERAGE');
  if (row.result==='PROVED') {
    if (!row.scope?.kind || (row.scope.kind==='ts' ? !row.scope.machine || !row.scope.invariant :
        !row.scope.source || (row.scope.kind==='xstate' && !row.scope.ir))) reasons.push('MISSING_SCOPE');
    if (!row.model || row.overflow!=='NONE') reasons.push('INCOMPLETE_PROOF');
  } else if (row.result==='EXHAUSTED') {
    if (row.files) {
      if (!row.files.length) reasons.push('NO_MACHINES');
    } else {
      if (!Number.isInteger(row.states) || row.states<1 || !Number.isInteger(row.transitions) ||
          row.transitions<0 || (row.exhaustive!==true && !Array.isArray(row.scope?.events))) reasons.push('INVALID_COVERAGE');
      if (row.transitions===0 && row.scope?.initialOnly!==true) reasons.push('NO_TRANSITIONS');
    }
  } else reasons.push(row.code || row.result);
  for (const child of row.files||[]) {
    for (const reason of problems(child)) reasons.push(child.file+':'+reason);
  }
  return reasons;
}

function differences(before,after) {
  const changes=[];
  function diff(a,b,file) {
    for (const key of new Set([...Object.keys(a),...Object.keys(b)])) {
      if (key==='files' || isDeepStrictEqual(a[key],b[key])) continue;
      changes.push({file,key,before:a[key],after:b[key]});
    }
  }
  diff(before,after);
  const index=row=>new Map((row.files||[]).map(r=>[r.file,r]));
  const old=index(before),current=index(after);
  for (const file of new Set([...old.keys(),...current.keys()])) {
    if (!old.has(file)) changes.push({file,key:'MACHINE_ADDED'});
    else if (!current.has(file)) changes.push({file,key:'MACHINE_REMOVED'});
    else diff(old.get(file),current.get(file),file);
  }
  return changes;
}

function review(before,after,changes) {
  const {ReportReviewMachine} = require('./report-review-machine.cjs');
  const machine = new ReportReviewMachine();
  const baseline=problems(before), current=problems(after);
  machine.start();
  machine.dispatch('BASELINE',{complete:baseline.length===0});
  machine.dispatch('CURRENT',{violation:after.result==='FAILS',complete:current.length===0,changed:changes.length>0});
  return {state:machine.state,exit:machine.v.exitCode,
    reasons:[...baseline.map(r=>'BASELINE:'+r),...current,...new Set(changes.map(c=>'CHANGED:'+c.key))]};
}

const usage=form=>Object.assign(Error(form),{usage:form});
function runProject([command,...args],io,ja) {
  const print = value=>io.stdout.write(JSON.stringify(value,null,2)+'\n');
  try {
    if (command==='init') {
      const typed=args.includes('--typed');
      const names=args.filter(a=>a!=='--typed');
      const name=names[0] ?? 'stateprove';
      if (names.length>1 || args.length!==names.length+Number(typed) || !/^[A-Za-z0-9_][A-Za-z0-9_-]*$/.test(name)) {
        throw usage('init [directory] [--typed]');
      }
      if (typed && !doctor('v6').ok) throw Error('stateprove doctor v6 — npm install -D -E xstate-v6@npm:xstate@6.0.0-beta.12');
      const dir=path.resolve(name);
      const ext=typed?'':'.txt';
      fs.mkdirSync(dir);
      for (const file of ['stock.ts','stock-bug.ts','baseline.json','stateprove.yml']) {
        let data=fs.readFileSync(path.join(__dirname,'starter',file),'utf8');
        if (file.endsWith('.yml')) data=data.replaceAll(' stateprove/', ' '+name+'/').replace(/\.ts(?= )/g,'.ts'+ext);
        fs.writeFileSync(path.join(dir,file+(file.endsWith('.ts')?ext:'')),data,{flag:'wx'});
      }
      io.stdout.write((ja?'作成しました。反例と修正版を確認します':'Created examples. Check the violation and fix')+
        '\nnpx stateprove ts '+name+'/stock-bug.ts'+ext+'\nnpx stateprove ts '+name+'/stock.ts'+ext+'\n');
      return 0;
    }
    if (command==='doctor') {
      const mode=args.find(a=>a!=='--json') || 'static';
      if (!['static','v5','v6'].includes(mode) || new Set(args).size!==args.length ||
          args.some(a=>a!==mode && a!=='--json')) throw usage('doctor [v5|v6] [--json]');
      const report=doctor(mode);
      if (args.includes('--json')) print(report);
      else {
        io.stdout.write('Stateprove '+version+' ('+mode+')\n');
        for (const check of report.checks) {
          const status=check.ok?'OK':check.required===false?(ja?'任意':'optional'):(ja?'要対応':'required');
          io.stdout.write([status,check.name,check.version,check.fix].filter(Boolean).join(' ')+'\n');
        }
      }
      return report.ok?0:2;
    }
    if (command==='compare' && args.length===2) {
      const [before,after]=args.map(file=>summary(JSON.parse(fs.readFileSync(file,'utf8'))));
      const changes=differences(before,after);
      const {state,exit,reasons}=review(before,after,changes);
      const hint=exit===0?undefined:exit===1
        ? (ja?'反例を確認してモデルを修正してください。':'Inspect the counterexample and fix the model.')
        : (ja?'未検証の対象と条件・イベントの差分を確認し、基準更新前に再検証してください。':'Check incomplete targets, properties and event domains. Reverify before updating the baseline.');
      print({result:after.result,state,passed:exit===0,reasons,hint,changes});
      return exit;
    }
    // only compare reaches here (init and doctor return above): its own form (before: the forms of all three, after "Error")
    throw usage('compare <baseline.json> <current.json>');
  } catch (error) {
    if (error.usage) { io.stderr.write((ja?'使い方: ':'Usage: ')+'stateprove '+error.usage+'\n'); return 2; }
    const hint=error.code==='EEXIST' ? (ja?'既存の stateprove を保持しました':'Preserved existing stateprove directory') : error.message;
    io.stderr.write((ja?'エラー':'Error')+' '+hint+'\n');
    return 2;
  }
}
module.exports={runProject};

'use strict';
const fs = require('node:fs');
const crypto = require('node:crypto');
const assert = require('node:assert/strict');
const {execFileSync} = require('node:child_process');
const {compileDpp} = require('@stateprove/dpp');
const {models} = require('../design/sml/tests/machines.json');
process.chdir(require('node:path').resolve(__dirname,'..'));
const read = p => fs.readFileSync(p,'utf8').replace(/\r\n/g,'\n');
const json = p => JSON.parse(read(p));
const hash = p => crypto.createHash('sha256').update(read(p)).digest('hex');
const dir = 'design/sml/reports/';
const check = process.argv.includes('--check');
const refresh = process.argv.includes('--measure');
assert(!(check && refresh));
const run = (args, cwd='.') => execFileSync(process.execPath,args,{cwd,encoding:'utf8'});
// Only report success after proving and replaying the complete suite.
const proof = run(['scripts/verify-machines.cjs']);
const coverage = refresh ? {} : json(dir+'coverage.json');
const pages = {};
const code = s => s ? '`'+s.replaceAll('|','&#124;')+'`' : '—';
const table = (cols,rows) => [cols,cols.map(()=> '---'),...rows].map(r=>'| '+r.join(' | ')+' |').join('\n');
const summary = [];
for(const {name,model,tests,output,adapter} of models){
  if (!model) continue;
  const inputs = [hash(model),hash(tests)];
  if(refresh){
    const cli = require('node:path').resolve(process.env.SML_HOME,'sml.cjs');
    const res = JSON.parse(run([cli,'coverage','model/'+name+'.dpp','tests/'+name+'.tests.json','--full'],'design/sml'));
    assert(res.ok && res.status==='PASS',name);
    const {states,transitions,guards,summary} = res.coverage;
    const counts = x => [x.covered,x.total];
    coverage[name] = {inputs,states:counts(states),transitions:counts(transitions),branches:counts(guards.branches),summary};
  }
  const cov = coverage[name];
  assert.deepEqual(cov.inputs,inputs,name+' needs fresh SML coverage');
  const metrics = ['statesPercent','transitionsPercent','guardBranchesPercent','stmHandledCellsPercent','stmUnhandledCellsVerifiedPercent'];
  assert(metrics.every(k=>Number.isFinite(cov.summary[k])),name);
  const src = read(model);
  const parsed = compileDpp(src);
  assert(parsed.ok,name);
  const decl = parsed.compilation.ast.model.declarations;
  const text = x => x && src.slice(x.span.start,x.span.end).replace(/\s+/g,' ').trim();
  const link = x => '[L'+src.slice(0,x.span.start).split('\n').length+'](../model/'+name+'.dpp#L'+src.slice(0,x.span.start).split('\n').length+')';
  const glossary = json(model.replace('.dpp','.contracts.json')).glossary;
  const invariants = [], transitions = [], dictionary = [];
  function visit(nodes,path=[]){
    for(const d of nodes){
      if(d.kind==='StateDeclaration') visit(d.members,[...path,d.name]);
      if(d.kind==='Invariant') invariants.push([code(path.join('.')||name),code(text(d.expression)),link(d)]);
      if(d.kind==='TransitionDeclaration') transitions.push([d.name,code(d.source.path.join('.')),code(d.trigger.event),code(text(d.guard)),code(text(d.action)),code(d.target?.join('.')||d.transitionKind),link(d)]);
      if(['ValueDeclaration','EventDeclaration'].includes(d.kind)){
        const g = d.kind==='ValueDeclaration'?glossary.values:glossary.events;
        dictionary.push([code(text(d)),g[d.name]?.meaning||'—',link(d)]);
      }
    }
  }
  visit(decl);
  assert.equal(transitions.length,cov.transitions[1],name);
  const suite = json(tests).cases;
  const origins = json(tests.replace('.tests.', '.origin-declarations.')).cases;
  const Machine = require('../'+output)[name+'Machine'];
  const trace = [], rejected = [], sequences = [];
  for(const c of suite){
    const m = new Machine(), steps = [], fired = [];
    const {reference,sourcePath} = origins[c.id];
    const heading = read('design/sml/'+sourcePath).split('\n')
      .find(l=>l.startsWith('## ') && l.slice(3).split(/[:\s]/)[0]===reference);
    assert(heading,reference);
    const anchor = heading.slice(3).toLowerCase().replace(/[^\p{L}\p{N} _-]/gu,'').replaceAll(' ','-');
    for(const op of c.operations){
      const before = m.state;
      assert(['start','dispatch'].includes(op.kind),op.kind);
      const r = op.kind==='start'?m.start(op.inputs||{}):m.dispatch(op.event,op.arguments||{});
      if(op.kind==='start') continue;
      const args = Object.entries(op.arguments||{}).map(([k,v])=>k+'='+v).join(', ');
      const event = op.event+(args?' ('+args+')':'');
      steps.push('  A->>M: '+event,'  M-->>A: '+m.state+' / '+r.code);
      fired.push(...(r.fired||[]));
      if(r.code!=='OK') rejected.push([code(before),code(event),r.code,c.id]);
    }
    sequences.push({steps,id:c.id,errors:steps.filter(s=>s.startsWith('  M--')&&!s.endsWith(' / OK')).length});
    trace.push(['['+reference+'](../'+sourcePath+'#'+anchor+')',fired.join(' → ')||'—',c.id]);
  }
  const example = sequences.sort((a,b)=>a.errors-b.errors || b.steps.length-a.steps.length)[0];
  const result = proof.split('\n').find(l=>l.startsWith('PROVED  '+name+' '));
  assert(result && result.includes('overflow: NONE'));
  const pct = metrics.map(k=>cov.summary[k]+'%');
  summary.push(['['+name+']('+name+'.md)','PROVED',suite.length,...pct]);
  pages[name+'.md'] = [
    '# '+name,'[一覧 / Overview](README.md) · [Diagram](../DIAGRAMS.md#'+name.toLowerCase()+') · [Adapter](../../../'+adapter+') · [Generated](../../../'+output+')',
    '## 検証結果 / Verification',
    'Stateprove PROVED · overflow NONE · '+suite.length+' replay cases passed. SML coverage (covered / total):',
    table(['状態 / States','遷移 / Transitions','ガード分岐 / Branches','Handled cells','Unhandled cells'],[[...[cov.states,cov.transitions,cov.branches].map(a=>a.join('/')),...pct.slice(3)]]),
    '## 実行例 / Sequence','[Test: '+example.id+'](../tests/'+name+'.tests.json)',
    ['```mermaid','sequenceDiagram','  participant A as Test driver','  participant M as '+name,...example.steps,'```'].join('\n'),
    '## 不変条件 / Invariants',table(['State','Invariant','DPP'],invariants),
    '## 状態遷移表 / Transitions',table(['Transition','From','Event','Guard','Action','To / Kind','DPP'],transitions),
    '## 用語 / Dictionary',table(['Declaration','Meaning','DPP'],dictionary),
    '## 拒否された操作 / Rejected operations',table(['State','Event','Result','Test'],rejected),
    '## 要求とテスト / Traceability','[Cases](../tests/'+name+'.tests.json) · [Origins](../tests/'+name+'.origin-declarations.json)',
    table(['Requirement','Fired transitions','Test ID'],trace)
  ].join('\n\n')+'\n';
}
pages['README.md'] = ['# 設計と検証 / Design and verification','[モデル一覧 / Models](../README.md)',
  'モデル名から遷移表、実行例、不変条件、辞書、拒否例、要求とテストの対応を確認できます。実行例は生成コードで再生したテストです。証明の対象は DPP の性質です。外部処理や全入力の網羅性は保証しません。',
  'Open a model for transitions, a replay sequence, invariants, vocabulary, rejection cases and traceability. Proofs cover DPP properties. Coverage measures the supplied suites, not arbitrary inputs or adapter correctness.',
  table(['Model','Proof','Replays','States','Transitions','Branches','Handled cells','Unhandled cells'],summary),
  '更新 / Refresh: `npm run docs:models`. CI: `npm run check:models`. モデル・テスト変更時は管理者が SML で再測定します。Maintainers refresh [SML measurements](coverage.json) with `SML_HOME=/path/to/sml npm run docs:models -- --measure`.'
].join('\n\n')+'\n';
pages['coverage.json'] = JSON.stringify(coverage,null,2)+'\n';
fs.mkdirSync(dir,{recursive:true});
for(const [file,body] of Object.entries(pages)){
  if(check) assert(read(dir+file)===body,'Stale report: '+file);
  else fs.writeFileSync(dir+file,body);
}
assert.deepEqual(fs.readdirSync(dir).sort(),Object.keys(pages).sort());
console.log(proof);

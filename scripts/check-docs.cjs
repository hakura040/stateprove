'use strict';
const fs=require('node:fs');
const path=require('node:path');
const assert=require('node:assert/strict');
const {runCli}=require('@stateprove/cli');
const root=path.resolve(__dirname,'..');
process.chdir(root);
const read=file=>fs.readFileSync(file,'utf8').replace(/\r\n/g,'\n');
function run(args,expected=0) {
  let text='',err='';
  const code=runCli(args,{stdout:{write:s=>text+=s},stderr:{write:s=>err+=s}});
  assert.equal(code,expected,args.join(' ')+' '+err);
  return text.trimEnd();
}
const flags=text=>[...new Set(text.match(/--[a-z][a-z0-9-]*/g)||[])].sort();
const help=lang=>run(['--lang',lang,'--help']);
assert.deepEqual(flags(help('en')),flags(help('ja')));
for (const lang of ['ja','en']) {
  const en=lang==='en', ext=en?'.en.md':'.md';
  const file='docs/cli'+ext;
  const contents=[
    en?'# CLI reference':'# CLI リファレンス',
    en?'[日本語](cli.md) · [CI](ci.en.md) · [Inputs](compatibility.en.md)':'[English](cli.en.md) · [CI](ci.md) · [入力](compatibility.md)',
    en?'Use npx stateprove after local installation. For verification, 0 means success in scope, 1 a violation and 2 an error or inconclusive result. Batch errors take precedence over violations. compare returns 2 for changes requiring review. check and fmt use their own diagnostic statuses.':
      '導入後は npx stateprove で実行します。検証では0が範囲内で成功、1が違反、2がエラーまたは未確定です。複数ファイルではエラー2が違反1より優先されます。compare の要確認は2です。check と fmt の診断終了値は別です。',
    en?'Flags depend on the command. The ts and v6 commands accept the forms shown below.':'オプションはコマンドごとに異なります。ts と v6 は末尾の個別形式に従ってください。',
    ...[help(lang),...['ts','v6','xstate'].map(cmd=>run([cmd,'--help','--lang',lang]))].map(s=>'~~~text\n'+s+'\n~~~')
  ].join('\n\n')+'\n';
  if (process.argv.includes('--write')) fs.writeFileSync(file,contents);
  assert.ok(read(file)===contents,file+' needs node scripts/check-docs.cjs --write');
}
const commands=text=>text.split('\n').filter(l=>l.startsWith('node packages/cli/bin/stateprove.cjs '));
const repoDocs = require('../package.json').homepage.split('#')[0]+'/blob/main/';
function checkLinks(file) {
  const text=read(file);
  for (const [,url] of text.matchAll(/\]\(([^)\s]+)\)/g)) {
    const hosted = url.startsWith(repoDocs);
    if (file.startsWith('packages/') && !url.startsWith('#')) {
      assert(hosted || /^https:\/\//.test(url),file+' link outside the installed package: '+url);
      if (url.includes('/blob/')) assert(hosted,file+' stale repository URL: '+url);
    }
    if (!hosted && /^[a-z]+:|^#/.test(url)) continue;
    const [relative,anchor]=(hosted ? url.slice(repoDocs.length) : url).split('#');
    const target=path.resolve(hosted ? '.' : path.dirname(file),decodeURI(relative));
    assert.ok(fs.existsSync(target),file+' -> '+url);
    if (anchor && target.endsWith('.md')) {
      const ids=read(target).split('\n').filter(l=>/^#+ /.test(l)).map(l=>
        l.replace(/^#+ /,'').toLowerCase().replace(/[^\p{L}\p{N} _-]/gu,'').replaceAll(' ','-'));
      assert.ok(ids.includes(decodeURIComponent(anchor)),file+' -> '+url);
    }
  }
}
for (const base of ['README','docs/index','docs/install','docs/traces','docs/xstate-v5','docs/xstate-async','docs/cli','docs/ci','docs/compatibility','docs/xstate-v6','docs/typescript-v6','docs/first-proof','docs/dpp-language','docs/mcp']) {
  const pair=(base==='README'?['.ja.md','.md']:['.md','.en.md']).map(ext=>read(base+ext));
  if (['docs/cli','docs/ci','docs/compatibility'].includes(base)) {
    assert.deepEqual(flags(pair[0]),flags(pair[1]),base+' flags');
    assert.deepEqual(commands(pair[0]),commands(pair[1]),base+' commands');
  }
  for (const ext of ['.md','.en.md']) checkLinks(base+ext);
}
for (const file of ['CONTRIBUTING.md','editors/vscode-stateprove/README.md',
  ...fs.readdirSync('design/sml/reports').filter(f=>f.endsWith('.md')).map(f=>'design/sml/reports/'+f),
  ...['cli','xstate','core','dpp','smt'].map(pkg=>'packages/'+pkg+'/README.md')]) checkLinks(file);
checkLinks('README.ja.md');
const examples=['examples/ts/stock-bug.ts','examples/ts/stock.ts'];
for (const file of ['README.md','README.ja.md']) {
  assert.deepEqual(commands(read(file)),examples.map(f=>'node packages/cli/bin/stateprove.cjs ts '+f));
}
const bug=JSON.parse(run(['ts',examples[0]],1));
assert.equal(bug.result,'FAILS');
assert.equal(bug.replay.filter(step=>step.event==='TAKE').length,4);
assert.equal(JSON.parse(run(['ts',examples[1]])).result,'PROVED');
// Use a fixed allowlist, never execute arbitrary Markdown or shell syntax.
const dir=fs.mkdtempSync(path.join(require('node:os').tmpdir(),'sp-guide-'));
try {
  const cli='node packages/cli/bin/stateprove.cjs ';
  const lines=commands(read('docs/ci.md'));
  const actual=path.join(dir,'actual.json'), reviewed=path.join(dir,'reviewed.json');
  const expected=[
    'inspect examples/project','verify examples/project --strict-ci --json > actual.json',
    'verify examples/project --strict-ci --json > actual.json','compare reviewed.json actual.json',
    'examples/payment-checkout.dpp --strict-ci --verify-cert --json > proof.json'
  ];
  assert.deepEqual(lines,expected.map(s=>cli+s));
  for (const [i,line] of expected.entries()) {
    const args=line.split(' > ')[0].split(' ').map(s=>s==='reviewed.json'?reviewed:s==='actual.json'?actual:s);
    const out=run(args), result=JSON.parse(out);
    if (i===0) assert.ok(result.candidates.length);
    if (i===1 || i===2) {
      assert.equal(result.result,'EXHAUSTED');
      fs.writeFileSync(i===1?reviewed:actual,out);
    }
    if (i===3) assert.equal(result.passed,true);
    if (i===4) assert.equal(result.certificateStatus.verified,true);
  }
} finally { fs.rmSync(dir,{recursive:true,force:true}); }
console.log('Verified bilingual CLI reference, guide links and CI examples');

// Every guide pair lists the same CLI commands, whatever the language flag (before: only cli, ci and compatibility were compared,
// so the English xstate-async, traces, xstate-v5 and prove-design guides lacked commands and steps of the Japanese ones)
const guideCommands=text=>[...new Set([...text.matchAll(/node packages\/cli\/bin\/stateprove\.cjs [^\n`<]*/g)]
  .map(m=>m[0].replace(/ --lang (en|ja)\b/g,'').trim()))].sort();
for (const file of fs.readdirSync('docs').filter(f=>f.endsWith('.en.md'))) {
  const ja='docs/'+file.replace(/\.en\.md$/,'.md');
  if (!fs.existsSync(ja)) continue;
  assert.deepEqual(guideCommands(read('docs/'+file)),guideCommands(read(ja)),'docs/'+file+' and '+ja+' list different commands');
}

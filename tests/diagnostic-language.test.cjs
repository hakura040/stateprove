'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs');
const ts=require('typescript');
const display=require('../packages/cli/src/display-message.cjs');
const messages=require('../packages/cli/src/diagnostics-en.json');

test('all Japanese DPP engine and fix templates have English catalog entries',()=>{
  const missing=new Set();
  for (const file of ['v53-engine','dpp-fix']) {
    const source=fs.readFileSync('packages/dpp/src/'+file+'.cjs','utf8');
    const tree=ts.createSourceFile('engine.js',source,ts.ScriptTarget.Latest,true,ts.ScriptKind.JS);
    function visit(n) {
      if (ts.isStringLiteralLike(n)||ts.isTemplateExpression(n)) {
        const key=ts.isTemplateExpression(n) ? n.head.text+n.templateSpans.map((s,i)=>'{'+i+'}'+s.literal.text).join('') : n.text;
        if (!key.includes('language dpp 1.0;\n') && /[ぁ-龠]/.test(key)&&!Object.hasOwn(messages,key)) missing.add(key.slice(0,80));
      }
      ts.forEachChild(n,visit);
    }
    visit(tree);
  }
  assert.deepEqual([...missing],[]);
});
test('templates preserve every argument and language fallback',()=>{
  for (const [ja,en] of Object.entries(messages)) {
    const sample=s=>s.replace(/\{(\d+)\}/g,(_,i)=>'Token'+i);
    assert.equal(display(sample(ja),'ja'),sample(ja));
    assert.equal(display(sample(ja),'en'),sample(en),ja);
    assert.doesNotMatch(en,/[ぁ-龠]/);
  }
  assert.equal(display('識別子 が必要ですが "$&" が見つかりました。','en'),'Expected an identifier, found "$&".');
  assert.equal(display('Aの初期値はintが必要ですがboolです。','en'),'initial value of A requires int, got bool.');
  assert.equal(display('未登録','en'),'未登録');
});

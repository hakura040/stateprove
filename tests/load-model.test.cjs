'use strict';
// The CLI supports Node 20, which cannot read TypeScript by itself. native:false takes that path on every version.
const test=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const Module=require('node:module');
const {loadModel}=require('../packages/cli/src/load-model.cjs');

test('a TypeScript model and its relative imports load without native support',()=>{
  const dir=fs.mkdtempSync(path.join(os.tmpdir(),'sp-load-'));
  const before=['.ts','.mts'].map(e=>Module._extensions[e]);
  try {
    fs.writeFileSync(path.join(dir,'part.ts'),'export const start: string = "open";\n');
    for (const name of ['model.ts','model.mts']) {
      fs.writeFileSync(path.join(dir,name),'import {start} from "./part.ts";\ninterface C { n: number }\nconst context: C = {n: 1};\nexport default {initial: start, context, states: {open: {}}};\n');
      assert.deepEqual(loadModel(path.join(dir,name),{native:false}).default,{initial:'open',context:{n:1},states:{open:{}}});
    }
    fs.writeFileSync(path.join(dir,'bad.ts'),'throw new Error("inside the model");\n');
    assert.throws(()=>loadModel(path.join(dir,'bad.ts'),{native:false}),/inside the model/);
    assert.deepEqual(['.ts','.mts'].map(e=>Module._extensions[e]),before,'loaders are restored, also after an error');
    const missing=()=>{ throw Object.assign(Error('x'),{code:'MODULE_NOT_FOUND'}); };
    assert.throws(()=>loadModel(path.join(dir,'model.ts'),{native:false,compiler:missing}),/needs the typescript package .* or Node 22\.18/);
    fs.writeFileSync(path.join(dir,'plain.cjs'),'module.exports={states:{}};\n');
    assert.deepEqual(loadModel(path.join(dir,'plain.cjs'),{native:false,compiler:missing}),{states:{}});
  } finally { fs.rmSync(dir,{recursive:true,force:true}); }
});

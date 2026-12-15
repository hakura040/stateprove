'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
test('inspect lists default exports without executing modules', t=>{
  const dir=fs.mkdtempSync(path.join(require('node:os').tmpdir(),'project-'));
  t.after(()=>fs.rmSync(dir,{recursive:true,force:true}));
  fs.writeFileSync(path.join(dir,'direct.ts'),"throw Error('executed'); export default createMachine({});");
  fs.writeFileSync(path.join(dir,'named.ts'),'export const m = createMachine({});');
  fs.writeFileSync(path.join(dir,'util.ts'),'export function helper() {}');
  let out='';
  const code=require('@stateprove/cli').runCli(['inspect',dir],{stdout:{write:s=>out+=s},stderr:process.stderr});
  const report=JSON.parse(out);
  assert.equal(code,0);
  assert.deepEqual(report.candidates,['direct.ts']);
  assert.deepEqual(report.attention,[{file:'named.ts',reason:'NO_DEFAULT_EXPORT'}]);
  assert.deepEqual(report.skipped,['named.ts','util.ts']);
});

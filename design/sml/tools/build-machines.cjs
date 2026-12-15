'use strict';
const fs = require('node:fs');
const crypto = require('node:crypto');
const assert = require('node:assert/strict');
const path = require('node:path');
const root = path.resolve(__dirname,'../../..');
const read = file => fs.readFileSync(path.join(root,file),'utf8').replace(/\r\n/g,'\n');
const models = require('../tests/machines.json').models;
const reviewed = {
  'packages/core/src/prove-run-machine.cjs': 'c78156c4eba77e66a6e03ea39b410baddfb4c9a676d065b530ef8f6d09824b66',
  'packages/cli/src/mcp-session-machine.cjs': '03a5ac533f0eb4c3955988c5385a8e7568f2356dfa86f4e4ff45ae01316365dc',
  'packages/smt/src/cdcl-loop-machine.cjs': '2265a8b91ef76b00bb2c14ea201101a93cc3ce2c2f6c6be00c0079ea644641e7',
};
for (const [file, digest] of Object.entries(reviewed)) {
  assert.equal(crypto.createHash('sha256').update(read(file)).digest('hex'),digest,file);
}
assert.deepEqual(fs.readdirSync(path.join(root,'design/sml/model')).filter(x=>x.endsWith('.dpp')).sort(),
  models.filter(m=>m.model).map(m=>m.name+'.dpp').sort());
for (const {model,output,name} of models) {
  if (!model) { assert.ok(reviewed[output]); continue; }
  const digest = crypto.createHash('sha256').update(read(model)).digest('hex');
  const prefix = 'model '+name+' sha256:';
  assert.ok(read(output).slice(0,600).includes(prefix+digest),
    name+' changed. Maintainers must regenerate the machine from the model.');
}

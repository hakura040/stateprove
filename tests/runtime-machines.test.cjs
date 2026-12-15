'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const {render} = require('../scripts/runtime-machines.cjs');

for (const [file,call] of [
  ['packages/playground/index.html','window.Stateprove.createPortfolioController'],
  ['packages/cli/src/cli.cjs','createCliBatchTracker'],
  ['packages/smt/src/smt.cjs','cdclStep'],
]) {
  test('runtime wiring detects commented-out '+call, () => {
    assert.throws(() => render(key => {
      const source = fs.readFileSync(path.resolve(__dirname,'..',key),'utf8');
      return key === file ? source.replaceAll(call+'(', '/* '+call+'( */ replacement(') : source;
    }), {message:file+' missing '+call});
  });
}

'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const {review} = require('../scripts/public-inventory.cjs');
test('block internal references and private addresses in release files', () => {
  for (const text of ['the user:'+' 「example」','design/'+'handover/notes','R3-'+'42','sample@'+'gmail.com','the user '+'2026-01-01']) {
    assert.throws(()=>review('example',text),/private references/);
  }
  review('example','https://github.com/hakura040/stateprove');
});

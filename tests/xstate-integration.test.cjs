'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const path = require('node:path');
const { runCli } = require('../packages/cli/src/cli.cjs');
const { compare } = require('../examples/checkout/verify.cjs');
const { session } = require('../examples/checkout/session.cjs');
const { xstateArgs } = require('../editors/vscode-stateprove/extension.js');

test('offline checkout agrees with V53 for both card inputs', () => {
  assert.equal(compare(true).states, 28);
  assert.equal(compare(false).states, 2);
});

test('late success cannot charge a timed out order', () => {
  const app = session();
  try {
    app.apply('SUBMIT');
    app.apply(5000);
    const s = app.apply('GATEWAY_OK');
    assert.equal(s.value, 'Failed');
    assert.equal(s.context.chargeCount, 0);
  } finally { app.stop(); }
});

test('VS Code selects sibling config or typed inference and keeps paths intact', () => {
  assert.deepEqual(xstateArgs('my machine.ts', false), ['verify', 'my machine.ts', '--trace-html']);
  assert.deepEqual(xstateArgs('my machine.cjs', true),
    ['my machine.cjs','--explore','my machine.json','--trace-html']);
  assert.throws(() => xstateArgs('my machine.cjs', false));
  assert.throws(() => xstateArgs('types.d.ts', false));
});

test('CI formats preserve failure status and render the correct verdict', () => {
  function report(name, format) {
    const base = path.resolve(__dirname, '../examples', name);
    let text = '';
    const code = runCli([base + '.cjs', '--explore', base + '.json', format],
      { stdout: { write(s) { text += s; } }, stderr: { write(s) { assert.fail(s); } } });
    return { text, code };
  }
  const ok = report('checkout/machine','--junit');
  assert.equal(ok.code, 0);
  assert.match(ok.text, /failures="0" errors="0"/);
  const bad = report('xstate-request','--sarif');
  assert.equal(bad.code, 1);
  assert.equal(JSON.parse(bad.text).runs[0].results[0].ruleId, 'NON_TERMINATING_CYCLE');
  assert.match(report('xstate-request','--junit').text, /failures="1"/);
});

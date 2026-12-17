'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');

const ROOT = path.resolve(__dirname, '..');

test('browser purity: @stateprove/smt and @stateprove/core contain zero direct node:fs or node:child_process imports', () => {
  for (const pkg of ['packages/smt/src', 'packages/core/src']) {
    const dir = path.join(ROOT, pkg);
    for (const f of fs.readdirSync(dir)) {
      if (!f.endsWith('.cjs') && !f.endsWith('.js')) continue;
      const src = fs.readFileSync(path.join(dir, f), 'utf8');
      assert.doesNotMatch(src, /require\(['"](?:node:)?fs['"]\)/, `${pkg}/${f} must not require fs`);
      assert.doesNotMatch(src, /require\(['"](?:node:)?child_process['"]\)/, `${pkg}/${f} must not require child_process`);
    }
  }
});

test('proprietary separation: @stateprove/dpp excludes SML codegen and conformance', () => {
  const walk = (dir) => {
    for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
      const full = path.join(dir, ent.name);
      if (ent.isDirectory()) { walk(full); continue; }
      const src = fs.readFileSync(full, 'utf8');
      assert.doesNotMatch(src, /function\s+codegen\b/, `${ent.name} must not include SML codegen`);
      assert.doesNotMatch(src, /function\s+genC\b/, `${ent.name} must not include SML genC`);
      assert.doesNotMatch(src, /function\s+conformance\b/, `${ent.name} must not include SML conformance`);
    }
  };
  walk(path.join(ROOT, 'packages/dpp/src'));
});

test('browser playground single-HTML bundle runs cleanly in a Node-free VM context', async () => {
  const html = fs.readFileSync(path.join(ROOT, 'packages/playground/index.html'), 'utf8');
  const m = /<script id="stateprove-bundle">([\s\S]*?)<\/script>/.exec(html);
  assert.ok(m, 'inline stateprove-bundle script tag found');
  const bundleJs = m[1].replace(/<\\\/script>/g, '</script>');
  const sandbox = {
    TextEncoder,
    TextDecoder,
    ArrayBuffer,
    Uint8Array,
    DataView,
    console,
    setTimeout,
    clearTimeout,
  };
  sandbox.self = sandbox;
  sandbox.globalThis = sandbox;
  vm.runInNewContext(bundleJs, sandbox, { timeout: 15000 });
  assert.ok(sandbox.Stateprove && sandbox.Stateprove.dpp, 'Stateprove global initialized');
  const res = sandbox.Stateprove.dpp.proveDpp(sandbox.Stateprove.dpp.SAMPLES['pump.dpp'], { timeoutMs: 10000 });
  assert.equal(res.result, 'FAILS');
  assert.equal(res.code, 'INVARIANT_FALSE');

  // Regression: real-valued model (timed-drive.dpp) must prove cleanly in Node-free browser VM without requiring node:child_process
  const timedRes = sandbox.Stateprove.dpp.proveDpp(sandbox.Stateprove.dpp.SAMPLES['timed-drive.dpp'], { timeoutMs: 10000 });
  assert.equal(timedRes.result, 'PROVED');
  assert.equal(timedRes.realInterval.status, 'CERTIFIED_BINARY64');

  // Regression: Playground diagnoseDpp & fixDpp work in Node-free browser VM
  const fixed = sandbox.Stateprove.dpp.fixDpp('model M { var x: int = 0; event E; initial S; state S {} transition T from S on E external to S priority normal { guard x >= 0 && x < 2; action { x++; } } }');
  assert.equal(fixed.ok, true);

  // Regression: Playground bundles @stateprove/xstate for browser-side XState paste-to-convert
  assert.ok(sandbox.Stateprove.xstate && typeof sandbox.Stateprove.xstate.xstateToDpp === 'function');
  const xsDpp = sandbox.Stateprove.xstate.xstateToDpp({
    id: 'PgXs',
    initial: 'Idle',
    states: { Idle: { on: { GO: 'Run' } }, Run: { on: { STOP: 'Idle' } } },
  });
  assert.equal(sandbox.Stateprove.dpp.proveDpp(xsDpp, { timeoutMs: 5000 }).result, 'PROVED');

  // Verify inline Playground UI script parses cleanly with zero JS syntax errors
  const parts = html.split('<script>');
  const uiScript = parts[parts.length - 1].split('</script>')[0];
  assert.doesNotThrow(() => new Function(uiScript));

  const samples = uiScript.slice(uiScript.indexOf('const EXTRA_SAMPLES ='), uiScript.indexOf('const ALL_SAMPLES ='));
  const loader = uiScript.slice(uiScript.indexOf('async function loadFromHashAsync'), uiScript.indexOf("editor.value = '';", uiScript.indexOf('async function loadFromHashAsync')));
  const launch = hash => vm.runInNewContext(samples + loader + 'loadFromHashAsync()', {
    location: { hash }, editor, storageEnabled: () => false, atob
  });
  const editor = { value: '' };
  assert.equal(await launch('#demo=stock'), 'demo');
  const verify = source => sandbox.Stateprove.dpp.proveDpp(source, {timeoutMs: 5000});
  const bug = verify(editor.value);
  assert.equal(bug.result, 'FAILS');
  assert.equal(bug.replay.filter(e => e.event === 'TAKE').length, 4);
  assert.equal(verify(editor.value.replace('guard stock >= 0', 'guard stock > 0')).result, 'PROVED');
  assert.equal(await launch('#demo=stock&code=QQ=='), false);
  assert.equal(await launch('#code=QQ=='), 'hash');
});

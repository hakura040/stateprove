'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const dpp = require('@stateprove/dpp');
const { runCli } = require('@stateprove/cli');

const ROOT = path.resolve(__dirname, '..');

function capture(argv) {
  let stdout = '', stderr = '';
  const code = runCli(argv, {
    stdout: { write: (s) => { stdout += s; } },
    stderr: { write: (s) => { stderr += s; } },
  });
  return { code, stdout, stderr };
}

test('practical Web & AI examples prove safe with NONE 53-bit overflow', () => {
  for (const name of ['payment-checkout.dpp', 'ai-agent-approval.dpp', 'retry-api-client.dpp']) {
    const src = fs.readFileSync(path.join(ROOT, 'examples', name), 'utf8');
    const r = dpp.proveDpp(src, { timeoutMs: 15000 });
    assert.equal(r.result, 'PROVED', `${name} expected PROVED, got ${r.result} (${r.code || r.why || ''})`);
    assert.equal(r.overflow.result, 'NONE', `${name} expected NONE overflow, got ${r.overflow && r.overflow.result}`);
  }
});

test('SCXML importer converts hierarchical SCXML into valid .dpp 1.0 that verifies PROVED', () => {
  const xml = `<?xml version="1.0" encoding="UTF-8"?>
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" name="DoorLock" initial="Locked">
  <state id="Locked">
    <transition event="UNLOCK" target="Unlocked"/>
  </state>
  <state id="Unlocked" initial="Closed">
    <state id="Closed">
      <transition event="OPEN" target="Opened"/>
    </state>
    <state id="Opened">
      <transition event="CLOSE" target="Closed"/>
    </state>
    <transition event="LOCK" target="Locked"/>
  </state>
</scxml>`;
  const dppSrc = dpp.scxmlToDpp(xml);
  assert.match(dppSrc, /language dpp 1\.0;/);
  assert.match(dppSrc, /model DoorLock/);
  assert.match(dppSrc, /transition T0 from Locked on UNLOCK external to Unlocked/);
  const r = dpp.proveDpp(dppSrc, { timeoutMs: 10000 });
  assert.equal(r.result, 'PROVED');

  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'sp-scxml-'));
  const scxmlFile = path.join(tmp, 'door.scxml');
  fs.writeFileSync(scxmlFile, xml, 'utf8');
  try {
    const rc = capture([scxmlFile, '--from-scxml']);
    assert.equal(rc.code, 0);
    assert.match(rc.stdout, /model DoorLock/);
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
});

test('dpp fmt canonical formatter is idempotent, preserves comments, and works via CLI', () => {
  const messy = `language   dpp 1.0;
// header comment
model   FmtDemo {
var   x: int = 0;
event GO;
initial   A;
state   A {
invariant x >= 0;
}
transition T from A on GO internal priority normal {}
}`;
  const f1 = dpp.formatDpp(messy, { check: true });
  const f2 = dpp.formatDpp(f1, { check: true });
  assert.equal(f1, f2, 'formatter must be idempotent');
  assert.match(f1, /\/\/ header comment/);
  assert.match(f1, /^  var x: int = 0;/m);
  assert.match(f1, /\{ \}/);

  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'sp-fmt-'));
  const file = path.join(tmp, 'messy.dpp');
  fs.writeFileSync(file, messy, 'utf8');
  try {
    const r = capture(['fmt', file]);
    assert.equal(r.code, 0);
    assert.equal(r.stdout, f1);
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
});

test('VS Code extension manifest and TextMate grammar are valid JSON', () => {
  const extDir = path.join(ROOT, 'editors/vscode-stateprove');
  const pkg = JSON.parse(fs.readFileSync(path.join(extDir, 'package.json'), 'utf8'));
  const lang = JSON.parse(fs.readFileSync(path.join(extDir, 'language-configuration.json'), 'utf8'));
  const grammar = JSON.parse(fs.readFileSync(path.join(extDir, 'syntaxes/dpp.tmLanguage.json'), 'utf8'));
  assert.equal(pkg.name, 'vscode-stateprove');
  assert.equal(pkg.contributes.languages[0].id, 'dpp');
  assert.ok(lang.comments.lineComment === '//');
  assert.equal(grammar.scopeName, 'source.dpp');
});

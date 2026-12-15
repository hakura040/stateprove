'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { runCli } = require('@stateprove/cli');
const core = require('@stateprove/core');
const dpp = require('@stateprove/dpp');
const dppLean = require('@stateprove/dpp/lean');

const ROOT = path.resolve(__dirname, '..');

function capture(argv, stdinText) {
  let stdout = '';
  let stderr = '';
  const code = runCli(argv, {
    stdout: { write: (s) => { stdout += s; } },
    stderr: { write: (s) => { stderr += s; } },
    stdinText,
  });
  return { code, stdout, stderr };
}

test('z3run returns structured Z3_NOT_FOUND instead of ReferenceError', () => {
  assert.throws(
    () => core.z3run('(check-sat)', { z3: 'nonexistent-z3-binary-xyz' }),
    (err) => err && err.code === 'Z3_NOT_FOUND' && /Z3 is not installed/.test(err.message)
  );
});

test('dppLean.certifyIc3 obtains invariant automatically instead of failing with e is not iterable', () => {
  const retrySrc = fs.readFileSync(path.join(ROOT, 'examples/retry-api-client.dpp'), 'utf8');
  const res = dppLean.certifyIc3(retrySrc, { lean: 'nonexistent-lean-xyz', timeoutMs: 15000 });
  assert.equal(res.result, 'UNCHECKED');
  assert.doesNotMatch(String(res.why || ''), /is not iterable/);
});

test('CLI XState --property verifies property (never false PROVED) and --to-svg emits SVG', () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'sp-xs-cli-'));
  const jsonFile = path.join(tmpDir, 'cnt.json');
  fs.writeFileSync(jsonFile, '\uFEFF' + JSON.stringify({
    id: 'Cnt',
    initial: 's',
    context: { x: 0 },
    states: {
      s: {
        on: {
          INC: { target: 's', guard: 'context.x < 3', actions: { type: 'assign', assignment: { x: 'context.x + 1' } } },
        },
      },
    },
  }), 'utf8');

  const propFail = capture([jsonFile, '--property', 'x >= 99', '--timeout', '15000']);
  assert.equal(propFail.code, 1);
  assert.match(propFail.stdout, /FAILS/);

  const propOk = capture([jsonFile, '--property', 'x >= 0', '--timeout', '15000']);
  assert.equal(propOk.code, 0);
  assert.match(propOk.stdout, /PROVED/);

  const svgRes = capture([jsonFile, '--to-svg']);
  assert.equal(svgRes.code, 0);
  assert.ok(svgRes.stdout.trim().startsWith('<svg'));
  assert.ok(svgRes.stdout.trim().endsWith('</svg>'));

  const namedCjs = path.join(tmpDir, 'named.cjs');
  fs.writeFileSync(namedCjs, "module.exports = { myMachine: { id: 'Named', initial: 'a', states: { a: { on: { GO: 'b' } }, b: {} } } };\n", 'utf8');
  const namedRes = capture([namedCjs]);
  assert.equal(namedRes.code, 0);
  assert.match(namedRes.stdout, /Named: PROVED/);

  fs.rmSync(tmpDir, { recursive: true, force: true });
});

test('CLI verifies all files when multiple files are passed, guards directories, prints --version, and normalizes SARIF URI', () => {
  const pkg = require('@stateprove/cli/package.json');
  for (const flag of ['--version', '-v']) {
    const v = capture([flag]);
    assert.equal(v.code, 0);
    assert.equal(v.stdout.trim(), `@stateprove/cli ${pkg.version}`);
  }

  const dirRes = capture([path.join(ROOT, 'examples')]);
  assert.equal(dirRes.code, 2);
  assert.match(dirRes.stderr, /directory|ディレクトリ/);

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'sp-multi-'));
  const badFile = path.join(tmpDir, 'bad.dpp');
  fs.writeFileSync(badFile, `language dpp 1.0;
model Bad {
  var c: int = 0;
  event E;
  initial S;
  state S { invariant c <= 1; }
  transition T from S on E external to S priority normal { action { c = c + 1; } }
}`, 'utf8');

  const okFile = path.join(ROOT, 'examples/retry-api-client.dpp');
  const multiRes = capture([okFile, badFile]);
  assert.equal(multiRes.code, 1);
  assert.match(multiRes.stdout, /RetryApiClient: PROVED/);
  assert.match(multiRes.stdout, /Bad: FAILS/);

  const sarifRes = capture([badFile, '--sarif']);
  assert.equal(sarifRes.code, 1);
  const sarif = JSON.parse(sarifRes.stdout);
  const uri = sarif.runs[0].results[0].locations[0].physicalLocation.artifactLocation.uri;
  assert.doesNotMatch(uri, /\\/);

  // Multi-file structured outputs (--json, --sarif, --junit) must emit a single valid document
  const multiJson = capture([okFile, badFile, '--json']);
  assert.equal(multiJson.code, 1);
  const parsedJson = JSON.parse(multiJson.stdout);
  assert.ok(Array.isArray(parsedJson) && parsedJson.length === 2);

  const multiSarif = capture([okFile, badFile, '--sarif']);
  assert.equal(multiSarif.code, 1);
  const parsedSarif = JSON.parse(multiSarif.stdout);
  assert.equal(parsedSarif.version, '2.1.0');
  assert.equal(parsedSarif.runs.length, 1);
  assert.ok(parsedSarif.runs[0].results.length >= 1);

  const multiJunit = capture([okFile, badFile, '--junit']);
  assert.equal(multiJunit.code, 1);
  assert.equal((multiJunit.stdout.match(/<\?xml/g) || []).length, 1);
  assert.equal((multiJunit.stdout.match(/<testsuites>/g) || []).length, 1);

  // Missing input file on subcommands writes concise error to stderr, nothing to stdout
  for (const args of [['check'], ['fmt'], ['--to-svg'], ['verify']]) {
    const miss = capture(args);
    assert.equal(miss.code, 2);
    assert.equal(miss.stdout, '');
    assert.match(miss.stderr, /missing input file/i);
  }

  fs.rmSync(tmpDir, { recursive: true, force: true });
});

test('MCP validates missing source arguments and exposes abstractEffects on prove_xstate', () => {
  const { handleRequest, TOOLS } = require('../packages/cli/src/mcp.cjs');
  const xsTool = TOOLS.find((t) => t.name === 'prove_xstate');
  assert.ok(xsTool && xsTool.inputSchema.properties.abstractEffects);
  for (const name of ['check_dpp', 'fix_dpp', 'prove_dpp', 'generate_lean', 'certify_lean']) {
    const res = handleRequest({ jsonrpc: '2.0', id: 1, method: 'tools/call', params: { name, arguments: {} } });
    assert.equal(res.result.isError, true, `${name} should return isError on missing source`);
    assert.match(res.result.content[0].text, /Expected non-empty string argument "source"/);
  }
});

test('VS Code extension Webview has CSP nonce and findTransitionLine accepts string ID', () => {
  const ext = require(path.join(ROOT, 'editors/vscode-stateprove/extension.js'));
  const retrySrc = fs.readFileSync(path.join(ROOT, 'examples/retry-api-client.dpp'), 'utf8');
  const byStr = ext.findTransitionLine(retrySrc, 'TripCircuit');
  assert.ok(byStr && byStr.id === 'TripCircuit');

  const html = ext.buildPreviewHtml();
  const m = html.match(/Content-Security-Policy" content="[^"]*script-src 'nonce-([^']+)'/);
  assert.ok(m, 'Expected CSP with script-src nonce');
  assert.ok(html.includes(`<script nonce="${m[1]}">`));
});

test('IRStepEngine setInputs rolls back on invariant violation', () => {
  const src = `language dpp 1.0;
model InputRollback {
  input x: int = 0;
  initial S;
  state S { invariant x <= 5; }
}`;
  const ir = core.createIRStepEngineFactory(dpp.modelOf(src)).createSession();
  ir.start({});
  const r = ir.setInputs({ x: 10 });
  assert.equal(r.ok, false);
  assert.equal(ir.snapshot().inputs.x, 0);
});

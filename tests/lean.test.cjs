'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const dpp = require('@stateprove/dpp');
const dppLean = require('@stateprove/dpp/lean');
const { runCli } = require('@stateprove/cli');
const { handleRequest } = require('@stateprove/cli/src/mcp.cjs');

const BOUNDED_COUNTER = `
language dpp 1.0;
model BoundedCounter {
  var count: int = 0;
  event INC;
  event RESET;
  initial S;
  state S {
    invariant count >= 0 AND count <= 10;
  }
  transition Inc from S on INC internal priority normal {
    guard count < 10;
    action { count = count + 1; }
  }
  transition Reset from S on RESET internal priority normal {
    action { count = 0; }
  }
}
`;

function capture(argv) {
  let stdout = '', stderr = '';
  const code = runCli(argv, {
    stdout: { write: (s) => { stdout += s; } },
    stderr: { write: (s) => { stderr += s; } },
  });
  return { code, stdout, stderr };
}

test('@stateprove/dpp/lean generates Lean 4 operational semantics for .dpp models', () => {
  const g1 = dppLean.generateLean(BOUNDED_COUNTER, { name: 'BoundedCounter' });
  assert.equal(g1.ok, true);
  assert.match(g1.lean, /namespace «?BoundedCounter»?/);
  assert.match(g1.lean, /def step\b/);

  const g2 = dppLean.generateLean(dpp.SAMPLES['timed-drive.dpp'], { name: 'TimedDrive' });
  assert.equal(g2.ok, true);
  assert.match(g2.lean, /namespace «?TimedDrive»?/);
});

test('@stateprove/dpp/lean issues full Lean 4 IC3 proof certificate (init_ok, inv_reach, no_error)', () => {
  const r = dpp.proveDpp(BOUNDED_COUNTER, { timeoutMs: 15000 });
  assert.equal(r.result, 'PROVED');
  assert.ok(r.invariant);

  const cert = dppLean.buildIc3Certificate(BOUNDED_COUNTER, r.invariant, { name: 'BoundedCounter' });
  assert.ok(cert.lean && cert.lean.length > 2000);
  assert.match(cert.lean, /theorem init_ok/);
  assert.match(cert.lean, /theorem inv_reach/);
  assert.match(cert.lean, /theorem no_error/);
});

test('@stateprove/cli --lean-gen and --emit-lean issue full Lean 4 model and IC3 certificate', () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'stateprove-lean-test-'));
  const dppFile = path.join(tmpDir, 'BoundedCounter.dpp');
  const leanOut = path.join(tmpDir, 'BoundedCounterCert.lean');
  fs.writeFileSync(dppFile, BOUNDED_COUNTER, 'utf8');
  try {
    const g = capture([dppFile, '--lean-gen']);
    assert.equal(g.code, 0);
    assert.match(g.stdout, /namespace «?BoundedCounter»?/);

    const e = capture([dppFile, '--emit-lean', '--lean-out', leanOut, '--timeout', '15000']);
    assert.equal(e.code, 0);
    assert.match(e.stdout, /theorem init_ok/);
    assert.match(e.stdout, /theorem inv_reach/);
    assert.match(e.stdout, /theorem no_error/);
    assert.equal(fs.readFileSync(leanOut, 'utf8'), e.stdout);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test('@stateprove/cli MCP server exposes generate_lean and certify_lean tools', () => {
  const list = handleRequest({ jsonrpc: '2.0', id: 10, method: 'tools/list' });
  assert.ok(list.result.tools.some((t) => t.name === 'generate_lean'));
  assert.ok(list.result.tools.some((t) => t.name === 'certify_lean'));

  const genRes = handleRequest({
    jsonrpc: '2.0',
    id: 11,
    method: 'tools/call',
    params: { name: 'generate_lean', arguments: { source: BOUNDED_COUNTER, name: 'BoundedCounter' } },
  });
  const genData = JSON.parse(genRes.result.content[0].text);
  assert.equal(genData.ok, true);
  assert.match(genData.lean, /namespace «?BoundedCounter»?/);

  const certRes = handleRequest({
    jsonrpc: '2.0',
    id: 12,
    method: 'tools/call',
    params: { name: 'certify_lean', arguments: { source: BOUNDED_COUNTER, name: 'BoundedCounter', verify: false } },
  });
  const certData = JSON.parse(certRes.result.content[0].text);
  assert.equal(certData.ok, true);
  assert.match(certData.lean, /theorem no_error/);
});

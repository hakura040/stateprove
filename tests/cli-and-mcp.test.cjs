'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const path = require('node:path');
const { runCli } = require('@stateprove/cli');
const { handleRequest } = require('@stateprove/cli/src/mcp.cjs');
const dpp = require('@stateprove/dpp');

function capture(argv) {
  let stdout = '', stderr = '';
  const code = runCli(argv, {
    stdout: { write: (s) => { stdout += s; } },
    stderr: { write: (s) => { stderr += s; } },
  });
  return { code, stdout, stderr };
}

test('@stateprove/cli verifies benchmark .dpp with --json, --sarif, --export-chc, --emit-lean', () => {
  const stepsPath = path.join(__dirname, '..', 'benchmarks/smt-unsat/models/Steps.dpp');

  const rJson = capture([stepsPath, '--json', '--timeout', '15000']);
  assert.equal(rJson.code, 0);
  const parsed = JSON.parse(rJson.stdout);
  assert.ok(parsed.result === 'PROVED' || parsed.result === 'PROVED_EXACT_REALS');

  const rSarif = capture([stepsPath, '--sarif', '--timeout', '15000']);
  assert.equal(rSarif.code, 0);
  const sarif = JSON.parse(rSarif.stdout);
  assert.equal(sarif.version, '2.1.0');
  assert.equal(sarif.runs[0].results.length, 0);

  const rChc = capture([stepsPath, '--export-chc']);
  assert.equal(rChc.code, 0);
  assert.match(rChc.stdout, /\(set-logic HORN\)/);

  const rSmt2 = capture([stepsPath, '--export-smt2', '--depth', '5']);
  assert.equal(rSmt2.code, 0);
  assert.match(rSmt2.stdout, /\(check-sat\)/);
  assert.doesNotMatch(rSmt2.stdout, /\[object Object\]/);

  const rLean = capture([stepsPath, '--emit-lean', '--timeout', '15000']);
  assert.equal(rLean.code, 2);
  assert.equal(rLean.stdout, '');
  assert.match(rLean.stderr, /Lean certificate unavailable/);
});

test('@stateprove/cli MCP server handles initialize, tools/list, and tools/call', () => {
  const init = handleRequest({ jsonrpc: '2.0', id: 1, method: 'initialize' });
  assert.equal(init.result.serverInfo.name, 'stateprove');

  const list = handleRequest({ jsonrpc: '2.0', id: 2, method: 'tools/list' });
  assert.ok(list.result.tools.some((t) => t.name === 'prove_dpp'));
  assert.ok(list.result.tools.some((t) => t.name === 'prove_xstate'));

  const call = handleRequest({
    jsonrpc: '2.0',
    id: 3,
    method: 'tools/call',
    params: { name: 'prove_dpp', arguments: { source: dpp.SAMPLES['pump.dpp'], timeoutMs: 10000 } },
  });
  const payload = JSON.parse(call.result.content[0].text);
  assert.equal(payload.result, 'FAILS');
});

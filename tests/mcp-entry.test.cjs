'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const {execFileSync}=require('node:child_process');
const manifest=require('../server.json');
const cli=require('../packages/cli/package.json');
test('Registry installs the matching local stdio server',()=>{
  const [pkg]=manifest.packages;
  assert.equal(manifest.name,cli.mcpName);
  assert.equal(pkg.identifier,cli.name);
  assert.equal(pkg.version,cli.version);
  assert.equal(manifest.version,cli.version);
  assert.equal(pkg.transport.type,'stdio');
  assert.equal(pkg.packageArguments[0].name,'--mcp');
});
test('AI draft fails on duplicate confirmation and the fix proves',()=>{
  const report=execFileSync(process.execPath,['examples/agent/review.cjs'],{encoding:'utf8'});
  assert.match(report,/FAILS CONFIRM → CONFIRM/);
  assert.match(report,/Fixed: PROVED/);
});

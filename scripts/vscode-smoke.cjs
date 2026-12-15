'use strict';
// Loaded by VS Code's extension test host. Use only a trusted, clean checkout.
const assert = require('node:assert/strict');
const path = require('node:path');
const vscode = require('vscode');

async function run() {
  const extension = vscode.extensions.getExtension('stateprove.vscode-stateprove');
  assert.ok(extension, 'Extension missing');
  const restricted = process.env.STATEPROVE_TEST_MODE === 'restricted';
  assert.equal(vscode.workspace.isTrusted, !restricted);
  if (restricted) {
    const doc = await vscode.workspace.openTextDocument(path.resolve(__dirname,'../examples/payment-checkout.dpp'));
    await vscode.window.showTextDocument(doc);
    await assert.rejects(vscode.commands.executeCommand('stateprove.verify'),/not found/i);
    console.log('Stateprove commands unavailable in Restricted Mode');
    return;
  }
  await extension.activate();
  const open = async file => {
    const doc = await vscode.workspace.openTextDocument(path.resolve(__dirname, '..', file));
    await vscode.window.showTextDocument(doc);
    assert.equal(doc.languageId, 'dpp');
    await vscode.commands.executeCommand('stateprove.verify');
    return vscode.languages.getDiagnostics(doc.uri).filter(d => d.source === 'stateprove-verify');
  };
  const violations = await open('benchmarks/prove/models/013-Count.dpp');
  assert.equal(violations.length, 1, 'Expected a counterexample diagnostic');
  assert.equal(violations[0].severity, vscode.DiagnosticSeverity.Error);
  assert.deepEqual(await open('examples/payment-checkout.dpp'), []);
  console.log('Stateprove editor smoke passed on '+vscode.version+' / '+process.platform);
}
module.exports = {async run() {
  await run();
  require('node:fs').writeFileSync(process.env.STATEPROVE_TEST_RESULT,'ok',{flag:'wx'});
}};

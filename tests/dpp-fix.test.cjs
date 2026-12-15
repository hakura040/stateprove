'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const dpp = require('../packages/dpp');
const { runCli } = require('../packages/cli/src/cli.cjs');
const { handleRequest } = require('../packages/cli/src/mcp.cjs');

test('fixDpp repairs common .dpp writing mistakes and compiles cleanly', () => {
  const broken = [
    'model Demo {',
    '  enum Mode { Idle, Active }',
    '  var count: int = 0;',
    '  var flag: bool = TRUE;',
    '  var ratio: real = 0.5;',
    '  event GO;',
    '  initial Idle;',
    '  state Idle {',
    '    transition Start from Idle on GO external to Active priority normal {',
    '      guard count >= 0 && !flag || count == 0;',
    '      action { count++; ratio = ratio + 1; }',
    '    }',
    '  }',
    '  state Active {',
    '    state Sub {}',
    '    initial Sub;',
    '  }',
    '  transition Reset from Sub on GO external to Idle priority normal;',
    '}',
  ].join('\n');

  const res = dpp.fixDpp(broken);
  assert.equal(res.ok, true, 'Remaining diagnostics: ' + JSON.stringify(res.remaining));
  assert.equal(res.changed, true);
  assert.ok(res.applied.length >= 6);
  assert.equal(dpp.compileDpp(res.source).ok, true);
  assert.equal(dpp.proveDpp(res.source, { timeoutMs: 5000, skipOverflow: true }).result, 'PROVED_EXACT_REALS');
});

test('diagnoseDpp provides didYouMean suggestions and fixDpp --all repairs typos', () => {
  const typoModel = [
    'language dpp 1.0;',
    'model TypoTest {',
    '  var count: int = 0;',
    '  event TICK;',
    '  initial Idle;',
    '  state Idle {}',
    '  state Running {}',
    '  transition T1 from Idle on TICK external to Runing priority normal {',
    '    guard cunt < 5;',
    '    action { count = count + 1; }',
    '  }',
    '}',
  ].join('\n');

  const diag = dpp.diagnoseDpp(typoModel);
  assert.equal(diag.ok, false);
  const targetDiag = diag.diagnostics.find((d) => d.code === 'MODEL_TARGET_INVALID');
  assert.ok(targetDiag);
  assert.equal(targetDiag.didYouMean, 'Running');
  assert.ok(targetDiag.fix);
  assert.ok(targetDiag.patch);

  // Safe mode holds heuristic guesses; all: true applies them
  const safeRes = dpp.fixDpp(typoModel, { all: false });
  assert.equal(safeRes.ok, false);
  assert.equal(safeRes.needsDecision, true);

  const allRes = dpp.fixDpp(typoModel, { all: true });
  assert.equal(allRes.ok, true, 'Remaining: ' + JSON.stringify(allRes.remaining));
  assert.equal(dpp.compileDpp(allRes.source).ok, true);
});

test('CLI check, fix --write --all, unknown flag suggestion, and MCP check_dpp / fix_dpp', () => {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'sp-fix-'));
  const file = path.join(tmp, 'broken.dpp');
  const src = [
    'model CliFix {',
    '  var x: int = 0;',
    '  event INC;',
    '  initial S0;',
    '  state S0 {}',
    '  transition T1 from S0 on INC external to S0 priority normal {',
    '    guard x < 3 && x >= 0;',
    '    action { x++; }',
    '  }',
    '}',
  ].join('\n');
  fs.writeFileSync(file, src, 'utf8');

  const capture = (argv) => {
    let stdout = '', stderr = '';
    const code = runCli(argv, {
      stdout: { write: (s) => { stdout += s; } },
      stderr: { write: (s) => { stderr += s; } },
    });
    return { code, stdout, stderr };
  };

  try {
    // 1. CLI unknown flag & subcommand typo suggestions
    const badFlag = capture([file, '--to-mermid']);
    assert.equal(badFlag.code, 2);
    assert.match(badFlag.stderr, /Did you mean "--to-mermaid"\?/);
    const badSub = capture(['chek', file]);
    assert.equal(badSub.code, 2);
    assert.match(badSub.stderr, /Did you mean subcommand "check"\?/);

    // 1b. CLI --stdin check & fmt
    let stdinErr = '';
    const stdinChk = runCli(['check', '--stdin'], {
      stdinText: src,
      stdout: { write() {} },
      stderr: { write: (s) => { stdinErr += s; } },
    });
    assert.equal(stdinChk, 1);
    assert.match(stdinErr, /Hint:/);

    // 2. CLI check reports rich diagnostics + auto-fix hint
    const chk = capture(['check', file]);
    assert.equal(chk.code, 1);
    assert.match(chk.stderr, /Hint:/);
    assert.match(chk.stderr, /Auto-fix available/);

    // 3. CLI fix --write repairs file in place
    const fx = capture(['fix', file, '--write']);
    assert.equal(fx.code, 0);
    assert.match(fx.stdout, /FIXED:/);
    const after = fs.readFileSync(file, 'utf8');
    assert.equal(dpp.compileDpp(after).ok, true);

    // 4. CLI check now passes & human-readable replay on FAILS
    const chk2 = capture(['check', file]);
    assert.equal(chk2.code, 0);
    assert.match(chk2.stdout, /^OK:/);

    const pumpFile = path.join(tmp, 'pump.dpp');
    fs.writeFileSync(pumpFile, dpp.SAMPLES['pump.dpp'], 'utf8');
    const pumpRun = capture([pumpFile]);
    assert.equal(pumpRun.code, 1);
    assert.match(pumpRun.stdout, /1\. start\(.*requestedSpeed=101.*\) -> OK/);
    assert.match(pumpRun.stdout, /2\. dispatch\(START\) -> INVARIANT_FALSE/);

    // 5. MCP check_dpp, fix_dpp, and prove_dpp structured COMPILE_ERROR
    const mcpProveBroken = handleRequest({
      jsonrpc: '2.0',
      id: 0,
      method: 'tools/call',
      params: { name: 'prove_dpp', arguments: { source: src } },
    });
    const brokenData = JSON.parse(mcpProveBroken.result.content[0].text);
    assert.equal(brokenData.result, 'COMPILE_ERROR');
    assert.equal(brokenData.ok, false);
    assert.ok(brokenData.diagnostics.length > 0);
    assert.ok(brokenData.autoFix && brokenData.autoFix.fixes > 0);
    const mcpCheck = handleRequest({
      jsonrpc: '2.0',
      id: 1,
      method: 'tools/call',
      params: { name: 'check_dpp', arguments: { source: src } },
    });
    const checkData = JSON.parse(mcpCheck.result.content[0].text);
    assert.equal(checkData.ok, false);
    assert.ok(checkData.diagnostics.length > 0);

    const mcpFix = handleRequest({
      jsonrpc: '2.0',
      id: 2,
      method: 'tools/call',
      params: { name: 'fix_dpp', arguments: { source: src, all: true } },
    });
    const fixData = JSON.parse(mcpFix.result.content[0].text);
    assert.equal(fixData.ok, true);
    assert.equal(dpp.compileDpp(fixData.source).ok, true);
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
});

test('CLI --stdin supports formal verification (--json) and live SVG preview (--to-svg)', () => {
  const capture = (argv, stdinText) => {
    let stdout = '';
    let stderr = '';
    const code = runCli(argv, {
      stdout: { write: (s) => { stdout += s; } },
      stderr: { write: (s) => { stderr += s; } },
      stdinText,
    });
    return { code, stdout, stderr };
  };

  // PROVED via --stdin --json
  const paymentSrc = fs.readFileSync(path.resolve(__dirname, '../examples/payment-checkout.dpp'), 'utf8');
  const proved = capture(['--stdin', '--json'], paymentSrc);
  assert.equal(proved.code, 0, proved.stderr);
  const provedJson = JSON.parse(proved.stdout);
  assert.equal(provedJson.result, 'PROVED');
  assert.equal(provedJson.model, 'PaymentCheckout');

  // FAILS via --stdin --json
  const failed = capture(['--stdin', '--json'], dpp.SAMPLES['pump.dpp']);
  assert.equal(failed.code, 1, failed.stderr);
  const failedJson = JSON.parse(failed.stdout);
  assert.equal(failedJson.result, 'FAILS');
  assert.ok(Array.isArray(failedJson.replay) && failedJson.replay.length >= 2);

  // SVG preview via --stdin --to-svg
  const svg = capture(['--stdin', '--to-svg'], dpp.SAMPLES['pump.dpp']);
  assert.equal(svg.code, 0, svg.stderr);
  assert.ok(svg.stdout.includes('<svg'), 'expected SVG output from --stdin --to-svg');
  assert.ok(svg.stdout.includes('data-id='), 'expected clickable data-id attributes in SVG');
});

test('VS Code extension manifest, snippets, and failure-analysis / click-to-jump helpers', () => {
  const vsDir = path.resolve(__dirname, '../editors/vscode-stateprove');
  const pkg = JSON.parse(fs.readFileSync(path.join(vsDir, 'package.json'), 'utf8'));
  const snippets = JSON.parse(fs.readFileSync(path.join(vsDir, 'snippets/dpp.json'), 'utf8'));
  const ext = require(path.join(vsDir, 'extension.js'));

  // Manifest checks: editor/title menus, keybindings, snippets
  assert.ok(Array.isArray(pkg.contributes.snippets) && pkg.contributes.snippets.length >= 1);
  assert.ok(Array.isArray(pkg.contributes.menus['editor/title']) && pkg.contributes.menus['editor/title'].length >= 3);
  assert.ok(Array.isArray(pkg.contributes.keybindings) && pkg.contributes.keybindings.length >= 2);
  assert.ok(snippets['DPP Model'] && snippets['DPP State'] && snippets['DPP External Transition'] && snippets['DPP Invariant']);

  // Expand default placeholders in "DPP Model" snippet and verify it compiles cleanly
  const modelSnippetExpanded = snippets['DPP Model'].body
    .join('\n')
    .replace(/\$\{\d+:([^}]+)\}/g, '$1')
    .replace(/\$\d+/g, '');
  const snippetCompiled = dpp.compileDpp(modelSnippetExpanded);
  assert.equal(snippetCompiled.ok, true, `DPP Model snippet must compile cleanly: ${JSON.stringify(snippetCompiled.diagnostics || snippetCompiled.error)}`);

  // Pure helper checks on pump.dpp
  const pumpSrc = dpp.SAMPLES['pump.dpp'];
  const pumpLine = ext.findStateBlockLine(pumpSrc, 'Pump');
  const stoppedLine = ext.findStateBlockLine(pumpSrc, 'Pump.Stopped');
  assert.ok(pumpLine >= 0, 'should locate state Pump');
  assert.ok(stoppedLine > pumpLine, 'should locate nested state Pump.Stopped');

  const inv = ext.findInvariantLineInState(pumpSrc, 'Pump');
  assert.ok(inv && inv.line > pumpLine, 'should locate invariant line inside Pump');
  assert.ok(inv.expr && inv.expr.includes('speed'), 'should extract invariant expression');

  const tr = ext.findTransitionLine(pumpSrc, { event: 'START', fromState: 'Pump.Stopped' });
  assert.ok(tr && tr.line >= 0, 'should locate culprit START transition');

  // Verify buildFailureAnalysis produces exact line + Japanese fix guidance
  const proveRes = dpp.proveDpp(pumpSrc);
  assert.equal(proveRes.result, 'FAILS');
  const analysis = ext.buildFailureAnalysis(pumpSrc, proveRes);
  assert.equal(analysis.diagnosticLine, inv.line, 'diagnostic should point to exact invariant line, not line 0');
  assert.ok(analysis.diagnosticLine > 0, 'diagnosticLine must not be hardcoded to 0');
  assert.ok(analysis.diagnosticMessage.includes('Pump'), 'diagnostic message should mention broken state');
  assert.ok(analysis.reportLines.some((l) => l.includes('修正の選択肢')), 'should include Japanese fix guidance');
  assert.ok(analysis.reportLines.some((l) => l.includes('ロールバック')), 'should explain rollback behavior');
});

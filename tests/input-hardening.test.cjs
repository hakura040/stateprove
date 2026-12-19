'use strict';
// Lean names cannot inject commands, MCP arguments are checked against each tool's inputSchema, a property that
// does not compile is an error with the compiler's reason, and the CLI's usage messages name only the command that was used.
const test = require('node:test');
const assert = require('node:assert/strict');
const path = require('node:path');
const { spawnSync } = require('node:child_process');
const { handleRequest, TOOLS } = require('../packages/cli/src/mcp.cjs');
const dppLean = require('@stateprove/dpp/lean');
const root = path.join(__dirname, '..');
const SRC = 'language dpp 1.0;\nmodel C { var c: int = 0; event INC; initial S; state S { invariant c >= 0; } ' +
  'transition I from S on INC internal priority normal { guard c < 3; action { c = c + 1; } } }';
const call = (name, args, lang) => handleRequest({ jsonrpc: '2.0', id: 1, method: 'tools/call', params: { name, arguments: args } }, lang).result;
const cli = (...args) => spawnSync(process.execPath, ['packages/cli/bin/stateprove.cjs', ...args], { cwd: root, encoding: 'utf8' });
const INJECT = 'X»\n#eval IO.println "INJECTED"\nnamespace «Y';

test('a Lean name cannot end the quoted identifier and add commands', () => {
  for (const name of ['generate_lean', 'certify_lean']) {
    for (const bad of [INJECT, 'a»b', 'a\nb', 'a\u0000b', '']) {
      const r = call(name, { source: SRC, name: bad });
      assert.equal(r.isError, true, name + ' ' + JSON.stringify(bad));
      assert.doesNotMatch(r.content[0].text, /INJECTED/);
    }
    const ok = call(name, { source: SRC, name: 'Good.Name' });
    assert.ok(!ok.isError, ok.content[0].text);
    assert.match(JSON.parse(ok.content[0].text).lean, /namespace «Good\.Name»/);
  }
  // the generators refuse such a name too, whoever calls them
  const proof = require('@stateprove/dpp').proveDpp(SRC);
  assert.ok(proof.invariant);
  assert.throws(() => dppLean.buildIc3Certificate(SRC, proof.invariant, { name: INJECT }), /Invalid Lean name/);
  const g = dppLean.generateLean(SRC, { name: INJECT });
  assert.equal(g.ok, false);
  assert.doesNotMatch(JSON.stringify(g), /namespace «X»/);
});

test('MCP arguments follow the inputSchema of each tool', () => {
  for (const tool of TOOLS) assert.equal(tool.inputSchema.additionalProperties, false, tool.name);
  const cases = [
    ['prove_dpp', { source: SRC, bogus: 1 }, /Unknown argument "bogus"/],
    ['check_dpp', { source: SRC, extra: true }, /Unknown argument "extra"/],
    ['fix_dpp', { source: SRC, all: 'yes' }, /Expected boolean all/],
    ['prove_xstate', {}, /Missing required argument "config"/],
    ['prove_xstate', { config: 'notjson' }, /must be object/],
    ['prove_dpp', { source: SRC, property: 'c >= 0 AND' }, /Property does not compile: c >= 0 AND \(PARSE_EXPECTED_TOKEN/],
    ['prove_dpp', { source: SRC, property: 'zz > 0' }, /Property does not compile: zz > 0 \(NAME_UNDEFINED/],
    ['prove_dpp', {}, /Expected non-empty string argument "source"/],
  ];
  for (const [name, args, message] of cases) {
    const r = call(name, args);
    assert.equal(r.isError, true, name + ' ' + JSON.stringify(args));
    assert.match(r.content[0].text, message);
  }
  assert.match(call('prove_dpp', { source: SRC, property: 'zz > 0' }, 'en').content[0].text, /zz is not declared/);
  const good = call('prove_dpp', { source: SRC, property: 'c <= 3' });
  assert.ok(!good.isError, good.content[0].text);
  assert.equal(JSON.parse(good.content[0].text).result, 'PROVED');
});

test('CLI usage names only the command used, a typo is one error, and --timeout takes a unit', () => {
  let r = cli('compare');
  assert.equal(r.status, 2);
  assert.equal(r.stderr, 'Usage: stateprove compare <baseline.json> <current.json>\n');
  r = cli('doctor', 'zz');
  assert.equal(r.stderr, 'Usage: stateprove doctor [v5|v6] [--json]\n');
  r = cli('chek', 'foo.dpp');
  assert.equal(r.status, 2);
  assert.equal(r.stderr.trim().split('\n').length, 1, r.stderr);
  assert.match(r.stderr, /unknown command "chek"\. Did you mean subcommand "check"\?/);
  r = cli('examples/ts/stock.ts', '--timeout', '8s', '--json');
  assert.equal(r.status, 0, r.stderr);
  r = cli('examples/ts/stock.ts', '--timeout', '8h');
  assert.equal(r.status, 2);
  assert.match(r.stderr, /milliseconds, or with a unit/);
  r = spawnSync(process.execPath, ['scripts/drbfm.cjs'], { cwd: root, encoding: 'utf8' });
  assert.equal(r.status, 1);
  assert.match(r.stderr, /usage: node scripts\/drbfm\.cjs plan\|check\|tests\|run\|verify ID/);
  assert.match(r.stderr, /proof-review/);
});

test('optional MCP arguments may be omitted but malformed containers and budgets are refused', () => {
  for (const bad of [null, [], 0, 'text', false]) {
    const r = call('review_dpp', bad);
    assert.equal(r.isError, true);
    assert.match(r.content[0].text, /object for tool arguments/);
  }
  assert.ok(!call('review_dpp', undefined).isError);
  for (const timeoutMs of [0, 1.5, '500', 30001]) {
    const r = call('review_dpp', { timeoutMs });
    assert.equal(r.isError, true);
    assert.match(r.content[0].text, /timeoutMs in 1\.\.30000/);
  }
});

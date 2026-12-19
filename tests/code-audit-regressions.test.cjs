'use strict';
// Regressions for defects found by the checklist code audit.
const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');

// A1: compose.cjs byLeaf decides which proof obligations of the compose certificate a leaf may skip. A literal it reads as
// true by the leaf alone removes that leaf's obligation, so a wrong true is unsound. SMT-LIB - is n-ary, = and comparisons
// chain, and integers are exact.
test('A1 compose byLeaf evaluates leaf literals with SMT-LIB arity and exact integers', () => {
  const { byLeaf } = require('../packages/core/src/compose.cjs');
  const E = { conf: () => ({ leaf: '|leaf#a|' }), leaves: ['A', 'B', 'C'] };
  const leaves = (lemma) => [...byLeaf(E, lemma).keys()];
  // (- l 1 1) is l - 2: trivially true at leaf 2 only (before: l - 1, leaf 1 was dropped)
  assert.deepEqual(leaves('(or (= (- |leaf#a| 1 1) 0) |x#a|)'), [0, 1]);
  // (= l 1 2) is never true (before: compared l and 1 only)
  assert.deepEqual(leaves('(or (= |leaf#a| 1 2) |x#a|)'), [0, 1, 2]);
  // 2^53 + 1 <= 2^53 is false (before: both rounded to 2^53, true, and every leaf was dropped)
  assert.deepEqual(leaves('(or (<= 9007199254740993 9007199254740992) |x#a|)'), [0, 1, 2]);
  // a chain 0 <= l <= 1 is true at leaves 0 and 1
  assert.deepEqual(leaves('(or (<= 0 |leaf#a| 1) |x#a|)'), [2]);
  // the ordinary forms keep their meaning
  assert.deepEqual(leaves('(or (= |leaf#a| 1) |x#a|)'), [0, 2]);
  assert.deepEqual(leaves('(=> (= |leaf#a| 2) |x#a|)'), [2]);
  assert.deepEqual(leaves('(or (not (= |leaf#a| 0)) |x#a|)'), [0]);
  // a literal that reads anything but the leaf is never decided
  assert.deepEqual(leaves('(or (= |leaf#a| |y#a|) |x#a|)'), [0, 1, 2]);
  // a sort mismatch is not decided either
  assert.deepEqual(leaves('(or (= |leaf#a| true) |x#a|)'), [0, 1, 2]);
});

const COUNTER = `language dpp 1.0;
model Counter {
  var n: int = 0;
  event Tick;
  initial Idle;
  state Idle { invariant n >= 0 AND n <= 3; }
  transition Step from Idle on Tick internal priority normal { guard n < 3; action { n = n + 1; } }
}
`;

function call(name, args) {
  const { handleRequest } = require('../packages/cli/src/mcp.cjs');
  return handleRequest({ jsonrpc: '2.0', id: 1, method: 'tools/call', params: { name, arguments: args } }, undefined);
}

// A2: the stdio adapter kills a tool process after 35 s. A timeoutMs past 30 s, or a non-integer one, is refused with a message
// (before: accepted, and the tool ended as "Tool failed or exceeded its time" instead of UNKNOWN).
test('A2 MCP proof tools accept timeoutMs in 1..30000 only', () => {
  for (const name of ['prove_dpp', 'certify_lean']) {
    for (const timeoutMs of [30001, 0, -5, 1.5, '1000']) {
      const r = call(name, { source: COUNTER, timeoutMs });
      assert.equal(r.result.isError, true, name + ' ' + timeoutMs);
      assert.match(r.result.content[0].text, /timeoutMs in 1\.\.30000/);
    }
  }
  const r = call('prove_xstate', { config: { id: 'm', initial: 'a', states: { a: {} } }, timeoutMs: 60000 });
  assert.equal(r.result.isError, true);
  const { TOOLS } = require('../packages/cli/src/mcp.cjs');
  for (const name of ['prove_dpp', 'prove_xstate', 'certify_lean']) {
    const schema = TOOLS.find((t) => t.name === name).inputSchema.properties.timeoutMs;
    assert.deepEqual([schema.type, schema.minimum, schema.maximum], ['integer', 1, 30000], name);
  }
  const ok = call('prove_dpp', { source: COUNTER, timeoutMs: 10000 });
  assert.equal(JSON.parse(ok.result.content[0].text).result, 'PROVED');
});

// A3: certify_lean with verify:true uses the Lean executable the CLI uses (STATEPROVE_LEAN), and the proof and the Lean check
// share the one budget, so Lean is stopped inside timeoutMs (before: STATEPROVE_LEAN was ignored, and Lean got its own full
// timeoutMs after the proof).
test('A3 MCP certify_lean verify honours STATEPROVE_LEAN and one shared budget', { skip: process.platform === 'win32' }, () => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'sp-fake-lean-'));
  const fake = path.join(dir, 'lean');
  fs.writeFileSync(fake, '#!' + process.execPath + '\nsetTimeout(() => {}, 60000);\n', { mode: 0o755 });
  const saved = process.env.STATEPROVE_LEAN, allow = process.env.STATEPROVE_MCP_ALLOW_LEAN;
  process.env.STATEPROVE_LEAN = fake;
  process.env.STATEPROVE_MCP_ALLOW_LEAN = '1';
  try {
    const t0 = Date.now();
    const r = call('certify_lean', { source: COUNTER, verify: true, timeoutMs: 4000 });
    const ms = Date.now() - t0;
    const data = JSON.parse(r.result.content[0].text);
    assert.equal(data.result, 'UNKNOWN', JSON.stringify(data));
    assert.match(data.why, /Lean did not finish/);
    assert.ok(ms < 4000 + 2500, 'took ' + ms + ' ms');
    // the executable named by STATEPROVE_LEAN is the one that runs
    fs.writeFileSync(fake, '#!' + process.execPath + '\nconsole.log("Cert.lean:1:1: error: fake lean ran");process.exit(1);\n', { mode: 0o755 });
    const named = JSON.parse(call('certify_lean', { source: COUNTER, verify: true, timeoutMs: 4000 }).result.content[0].text);
    assert.equal(named.result, 'NOT_PROVED', JSON.stringify(named));
    assert.match(named.errors.join('\n'), /fake lean ran/);
  } finally {
    if (saved === undefined) delete process.env.STATEPROVE_LEAN; else process.env.STATEPROVE_LEAN = saved;
    if (allow === undefined) delete process.env.STATEPROVE_MCP_ALLOW_LEAN; else process.env.STATEPROVE_MCP_ALLOW_LEAN = allow;
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

// D1: the formatter read /*/ as a whole comment, so the code after it (in the compiler: still the comment) moved the indentation.
test('D1 formatDpp: /*/ opens a block comment', () => {
  const { formatDpp } = require('@stateprove/dpp');
  assert.equal(formatDpp('model M {\nvar x: int = 0; /*/ { */\nevent E;\n}\n'), 'model M {\n  var x: int = 0; /*/ { */\n  event E;\n}\n');
});

// D2: SCXML 3.6, <initial><transition target/></initial> names the initial child; <parallel> and <history> have no .dpp form.
test('D2 scxmlToDpp: the <initial> element, and <parallel> and <history> refused', () => {
  const { scxmlToDpp } = require('@stateprove/dpp');
  const out = scxmlToDpp('<scxml initial="A"><state id="A"><initial><transition target="A2"/></initial><state id="A1"/><state id="A2"/></state></scxml>');
  assert.match(out, /initial A2;/);
  assert.throws(() => scxmlToDpp('<scxml><state id="A"/><parallel id="P"><state id="X"/></parallel></scxml>'), /parallel/);
  assert.throws(() => scxmlToDpp('<scxml><state id="A"><history id="H"/><state id="B"/></state></scxml>'), /history/);
});

// D3, D4, D5: dppToXState gives the machine V53 runs: the transition of the highest priority, round with ties away from zero; a timer
// the after of XState cannot keep is reported.
test('D3-D5 dppToXState: priority order, round, timers outside an entry', () => {
  const dpp = require('@stateprove/dpp');
  const { createMachine, createActor, assign } = require('xstate');
  const src = 'language dpp 1.0;\nmodel M {\n  var r: int = 0;\n  event E; event F;\n  initial A;\n  state A { }\n  state B { }\n  state C { }\n' +
    '  transition T1 from A on E external to B priority low { }\n  transition T2 from A on E external to C priority high { }\n' +
    '  transition T3 from A on F internal priority normal { action { r = round(-2.5); } }\n}\n';
  const js = dpp.dppToXState(src).replace(/^import.*$/m, '').replace('export const', 'const').replace(/const (\w+) = createMachine/, 'return createMachine');
  const machine = new Function('createMachine', 'assign', js)(createMachine, assign);
  const run = (ev) => { const a = createActor(machine).start(); a.send({ type: ev }); const s = a.getSnapshot(); a.stop(); return s; };
  const v53 = (ev) => { const s = dpp.createV53StepEngineFactory(src).createSession(); s.start({}); s.dispatch(ev, {}); return s.snapshot(); };
  assert.equal(run('E').value, v53('E').state);
  assert.equal(v53('E').state, 'C');
  assert.equal(run('F').context.r, v53('F').variables.r);
  assert.equal(v53('F').variables.r, -3);
  const timed = 'language dpp 1.0;\nmodel M {\n  event E;\n  initial A;\n  state A { timer t; }\n  state B { }\n' +
    '  transition S from A on E internal priority normal { action { start A.t for 10ms; } }\n  transition T from A on timeout(A.t) external to B priority normal { }\n}\n';
  const warnings = [];
  dpp.dppToXState(timed, { onWarning: (m) => warnings.push(m) });
  assert.ok(warnings.some((m) => /timer started outside an entry/.test(m)), JSON.stringify(warnings));
});

// D6: the masking of comments and strings for the fixer is one pass: the // of a string is not a comment.
test('D6 fixDpp: a // inside a string does not hide the rest of the line', () => {
  const src = fs.readFileSync(path.join(__dirname, '../packages/dpp/src/dpp-fix.cjs'), 'utf8');
  const maskSrc = new Function(src.match(/function maskSrc[\s\S]*?\n}/)[0] + '; return maskSrc;')();
  assert.equal(maskSrc('a "http://x" { b // c'), 'a "        " { b     ');
  assert.equal(maskSrc('/* "x\n */ "y" { z'), '     \n    " " { z');
});

// D7: the comparison of the generated Lean step with V53 (lean-gen crossCheck, AT-LEAN-05) reads the state and the values of each
// step; DPP.run gave the snapshot only, so crossCheck stopped with a TypeError on every model.
test('D7 lean dpp-compat run gives each step its state and values', () => {
  const { DPP } = require('../packages/dpp/src/lean/dpp-compat.cjs');
  const src = 'language dpp 1.0;\nmodel M {\n  input i: int = 0;\n  var x: int = 0;\n  event E;\n  initial A;\n  state A { }\n' +
    '  transition T from A on E internal priority normal { action { x = x + 1 + i; } }\n}\n';
  const r = DPP.run(src, [{ kind: 'start', inputs: {} }, { kind: 'setInputs', inputs: { i: 2 } }, { kind: 'dispatch', event: 'E' }]);
  assert.equal(r.ok, true);
  assert.deepEqual(r.steps.map((s) => [s.state, s.values]), [['A', { x: 0, i: 0 }], ['A', { x: 0, i: 2 }], ['A', { x: 3, i: 2 }]]);
});

// S1: AGENTS.md 最優先事項 — no personal address in Git. The guard read addresses in <...> only; a bare one in a message passed.
test('S1 guard-identity refuses an address in a commit message with or without < >', () => {
  const { spawnSync } = require('node:child_process');
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'sp-guard-'));
  const env = { ...process.env, GIT_AUTHOR_NAME: 't', GIT_AUTHOR_EMAIL: '1+t@users.noreply.github.com', GIT_COMMITTER_NAME: 't', GIT_COMMITTER_EMAIL: '1+t@users.noreply.github.com', GIT_CONFIG_GLOBAL: '/dev/null', GIT_CONFIG_NOSYSTEM: '1' };
  const git = (...a) => spawnSync('git', a, { cwd: dir, env, encoding: 'utf8' });
  const guard = (range) => spawnSync(process.execPath, [path.join(__dirname, '../scripts/guard-identity.cjs'), range], { cwd: dir, env, encoding: 'utf8' }).status;
  try {
    git('init', '-q');
    git('commit', '-q', '--allow-empty', '-m', 'safe\n\nCo-authored-by: t <2+u@users.noreply.github.com>');
    assert.equal(guard('HEAD'), 0);
    git('commit', '-q', '--allow-empty', '-m', 'mail me at someone@example.com');
    assert.equal(guard('HEAD'), 1);
    git('commit', '-q', '--allow-empty', '--amend', '-m', 'Signed-off-by: s <someone@example.com>');
    assert.equal(guard('HEAD'), 1);
  } finally { fs.rmSync(dir, { recursive: true, force: true }); }
});

'use strict';
// Regression tests for the audit of 2026-12-12 (soundness, certificate checks, converters, CLI / MCP).
const test = require('node:test');
const assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');
const path = require('node:path');
const { runText, Unsupported } = require('../packages/smt/src/smt.cjs');
const { checkProof } = require('../packages/smt/src/check-unsat.cjs');
const core = require('../packages/core/src/index.cjs');
const BA = require('../packages/core/src/bounds-analysis.cjs');
const CS = require('../packages/core/src/concrete-search.cjs');
const dpp = require('../packages/dpp/src/index.cjs');
const { handleRequest } = require('../packages/cli/src/mcp.cjs');
const { proveXState } = require('../packages/xstate/src/index.cjs');
const { createMachine, assign } = require('xstate');

const ans = (t) => runText(t).answers;

test('smt: functions are checked even with products (tan x = 0 at x = 1 is not sat)', () => {
  assert.notEqual(ans('(declare-fun x () Real)(assert (= x 1.0))(assert (= (tan x) 0.0))(check-sat)')[0], 'sat');
  assert.deepEqual(ans('(declare-fun x () Real)(assert (= x 0.0))(assert (= (tan x) 0.0))(check-sat)'), ['sat']);
});

test('smt: a function value that cannot be enclosed is unknown, never sat', () => {
  assert.notEqual(ans('(declare-fun x () Real)(assert (= x 2.0))(assert (= (pow x 100.0) 1.0))(check-sat)')[0], 'sat');
});

test('smt: the integer model of utvpi is the one the products are checked on', () => {
  const D = '(declare-fun x () Int)(declare-fun y () Int)(declare-fun w () Int)';
  assert.deepEqual(ans(D + '(assert (>= (+ x y) 1))(assert (<= (- x y) 0))(assert (= w 2))(assert (= (* x w) 1))(check-sat)'), ['unsat']);
});

test('smt: congruence sees the values of div / mod / by zero', () => {
  const I = '(declare-fun x () Int)(declare-fun y () Int)(declare-fun f (Int) Int)(assert (= y 0))';
  assert.deepEqual(ans(I + '(assert (= (div x y) 1))(assert (= (f (div x y)) 10))(assert (= (f 1) 20))(check-sat)'), ['unsat']);
  assert.deepEqual(ans(I + '(assert (= (div x y) 1))(assert (= (f (div x y)) 10))(assert (= (f 2) 20))(check-sat)'), ['sat']);
  assert.deepEqual(ans('(declare-fun x () Real)(declare-fun y () Real)(declare-fun f (Real) Real)(assert (= y 0.0))(assert (= (/ x y) 1.0))(assert (= (f (/ x y)) 10.0))(assert (= (f 1.0) 20.0))(check-sat)'), ['unsat']);
});

test('smt: numerals keep their sort; UF argument sorts; push/pop; ; ends a token', () => {
  assert.deepEqual(ans('(declare-fun r () Real)(declare-fun x () Int)(assert (= r 2.0))(assert (= (div x 2) 1))(check-sat)'), ['sat']);
  assert.throws(() => runText('(declare-fun f (Int) Int)(assert (= (f true) 1))(check-sat)'), Unsupported);
  assert.throws(() => runText('(pop 1)(check-sat)'), Unsupported);
  assert.deepEqual(ans('(declare-fun x () Int)(assert (= x x;c\n))(check-sat)'), ['sat']);
  assert.throws(() => runText('(declare-fun b () (_ BitVec 4))(assert (= ((_ zero_extend 1.5) b) b))(check-sat)'), Unsupported);
});

test('check-unsat: an enclosure of pow(x, x) at two values of x is refused', () => {
  const r = runText('(declare-fun x () Real)(assert (= x 2.0))(assert (= (pow x x) 5.0))(check-sat)', { proof: true });
  assert.deepEqual(r.answers, ['unsat']);
  const P = r.solver.proofData();
  assert.equal(checkProof(P, { assumptions: [] }).ok, true);
  const F = JSON.parse(JSON.stringify(P, (k, v) => (typeof v === 'bigint' ? v.toString() : v)));
  for (const e of F.log) if (e.k === 'enc') e.b = '3';
  assert.equal(checkProof(F, { assumptions: [] }).ok, false);
});

const OV = `language dpp 1.0;
model Ov {
  var y: int = 0;
  event SET(v: int);
  initial A;
  state A { }
  transition T from A on SET internal priority normal { action { y = (v + 1) - v; } }
}`;

test('core: proveAsync makes the second proof of the overflow as prove does', async () => {
  const a = dpp.proveDpp(OV, { timeoutMs: 20000 });
  const b = await dpp.proveDppAsync(OV, { timeoutMs: 20000 });
  assert.equal(a.result, 'FAILS');
  assert.equal(b.result, 'FAILS');
  assert.equal(b.overflow.result, 'FOUND');
});

test('core: bigW counts internal and global automatic transitions', () => {
  const src = `language dpp 1.0;
model Big {
  var y: int = 0;
  var z: int = 0;
  event SET(v: int);
  initial A;
  state A { }
  transition T from A on SET internal priority normal { action { y = v; } }
  transition U from A on auto internal priority normal { guard y != 0; action { z = 1; y = 0; } }
}`;
  assert.deepEqual([...BA.bigW(dpp.modelOf(src))].sort(), ['y', 'z']);
});

test('core: proveProperty with a one-argument function', () => {
  const src = `language dpp 1.0;
model P {
  var y: int = 0;
  event GO(v: int);
  initial A;
  state A { }
  transition T from A on GO internal priority normal { guard v >= -5 AND v <= 5; action { y = v; } }
}`;
  assert.equal(dpp.proveDppProperty(src, { id: 'p', kind: 'invariant', expression: 'abs(y) <= 5' }, { timeoutMs: 20000 }).result, 'PROVED');
  assert.equal(dpp.proveDppProperty(src, { id: 'p', kind: 'invariant', expression: 'abs(y) <= 3' }, { timeoutMs: 20000 }).result, 'FAILS');
});

test('core: IRStepEngine exits and enters as V53 (parent to child), divides reals, reads durations', () => {
  const src = `language dpp 1.0;
model I {
  var n: int = 0;
  var r: real = 0.0;
  var d: duration = 0ms;
  event GO;
  initial P;
  state P {
    initial A;
    entry { n = n + 1; }
    state A { }
    state B { }
  }
  transition T from P on GO external to P.B priority normal { action { r = 1.0 / 2.0; d = 10ms; } }
}`;
  const ir = new core.IRStepEngine(dpp.modelOf(src)); ir.start(); assert.equal(ir.dispatch('GO').ok, true);
  const v = dpp.createV53StepEngineFactory(src).createSession(); v.start(); v.dispatch('GO');
  assert.deepEqual(ir.snapshot().variables, v.snapshot().variables);
  assert.deepEqual(ir.snapshot().variables, { n: 2, r: 0.5, d: 10000 });
});

test('core: a failing start is a failure found by the concrete search', () => {
  const src = 'language dpp 1.0;\nmodel Z {\n  var x: int = 1;\n  event E;\n  initial A;\n  state A { invariant x == 0; }\n  transition T from A on E internal priority normal { }\n}';
  const r = CS.search(dpp.createV53StepEngineFactory(src), dpp.modelOf(src), {});
  assert.equal(r.found, true);
  assert.equal(r.code, 'INVARIANT_FALSE');
});

test('dpp: scxml keeps quoted > in attributes, splits events, refuses cond', () => {
  const out = dpp.scxmlToDpp('<scxml initial="A"><state id="A"><transition event="go stop" target="B"/></state><state id="B"><onentry><log expr="a > b"/></onentry></state></scxml>');
  assert.match(out, /from A on go external to B/);
  assert.match(out, /from A on stop external to B/);
  assert.match(out, /\n  state B \{ \}/);
  assert.throws(() => dpp.scxmlToDpp('<scxml initial="A"><state id="A"><transition event="go" cond="x > 0" target="B"/></state><state id="B"/></scxml>'), /cond/);
});

test('dpp: dppToXState reads event arguments and duration units', () => {
  const js = dpp.dppToXState(`language dpp 1.0;
model Q {
  var n: int = 0;
  const K: int = 3;
  event GO(v: int);
  initial A;
  state A { timer t; entry { start A.t for 10s; } }
  state B { timer u; entry { start B.u for 500us; } }
  transition T from A on GO external to B priority normal { action { n = v + K; } }
  transition U from A on timeout(A.t) external to B priority normal { }
  transition W from B on timeout(B.u) external to A priority normal { }
}`);
  assert.match(js, /event\.v/);
  assert.match(js, /10000: \{/);
  assert.match(js, /0\.5: \{/);
});

test('dpp: formatter keeps strings and comments; propertyAst ignores } in comments; mermaid ids', () => {
  const f = dpp.formatDpp('language dpp 1.0;\nmodel M {\n  var s: string = "a  {  b";\n  /* { */ initial A;\n  state A {   }\n}\n');
  assert.match(f, /"a {2}\{ {2}b"/);
  assert.match(f, /\n {2}state A \{ \}\n\}/);
  const c = 'language dpp 1.0;\nmodel M {\n  var x: int = 0;\n  initial A;\n  state A { }\n}\n// trailing }\n';
  assert.doesNotThrow(() => dpp.propertyAst(c, 'x >= 0'));
  const m = dpp.dppToMermaid('language dpp 1.0;\nmodel M {\n  event E;\n  initial A;\n  state A { initial B; state B { } }\n  state A_B { }\n  transition T from A.B on E external to A_B priority normal { }\n}\n');
  assert.match(m, /A_B --> A_B_2 : E/);
});

test('xstate: onDone and history are refused; a target inside the state does not re-enter it', () => {
  const inv = (s) => ({ meta: { invariant: s } });
  const P = (cfg) => proveXState(createMachine(cfg), { timeoutMs: 20000 }).result;
  assert.equal(P({ id: 'h', context: { n: 0 }, initial: 'A', states: { A: { ...inv('n == 0'), initial: 'X', states: { X: { on: { E: 'Y' } }, Y: { type: 'final' } }, onDone: { target: 'B', actions: assign({ n: 1 }) } }, B: inv('n == 0') } }), 'NOT_SUPPORTED');
  assert.equal(P({ id: 'hi', context: { n: 0 }, initial: 'A', states: { A: { initial: 'X', states: { X: { on: { E: 'Y' } }, Y: {}, H: { type: 'history' } }, on: { OUT: 'B' } }, B: { on: { BACK: { target: 'A.H', actions: assign({ n: 1 }) } } } } }), 'NOT_SUPPORTED');
  const rel = (t) => ({ id: 'r', context: { n: 0 }, initial: 'P', states: { P: { ...inv('n <= 1'), entry: assign({ n: ({ context }) => context.n + 1 }), initial: 'A', on: { GO: t }, states: { A: {}, B: {} } } } });
  assert.equal(P(rel('.B')), 'PROVED');
  assert.equal(P(rel({ target: '.B', reenter: true })), 'FAILS');
});

test('mcp: notifications get no answer, ping, invalid requests, null arguments', () => {
  assert.equal(handleRequest({ jsonrpc: '2.0', method: 'notifications/cancelled', params: { requestId: 1 } }), null);
  assert.deepEqual(handleRequest({ jsonrpc: '2.0', id: 2, method: 'ping' }), { jsonrpc: '2.0', id: 2, result: {} });
  assert.equal(handleRequest(null).error.code, -32600);
  const r = handleRequest({ jsonrpc: '2.0', id: 3, method: 'tools/call', params: { name: 'check_dpp', arguments: null } });
  assert.equal(r.id, 3);
  assert.ok(r.result);
});

test('cli: fmt --stdin of an invalid source exits 1 without a stack trace; --timeout needs a value', () => {
  const bin = path.join(__dirname, '../packages/cli/bin/stateprove.cjs');
  const a = spawnSync(process.execPath, [bin, 'fmt', '--stdin'], { input: 'model {{{ bad', encoding: 'utf8' });
  assert.equal(a.status, 1);
  assert.doesNotMatch(a.stderr, /at .*formatter\.cjs/);
  const b = spawnSync(process.execPath, [bin, path.join(__dirname, '../examples/retry-api-client.dpp'), '--timeout'], { encoding: 'utf8' });
  assert.equal(b.status, 2);
  const c = spawnSync(process.execPath, [bin, '--mcp', '--bogus'], { input: '', encoding: 'utf8' });
  assert.equal(c.status, 2);
});

test('lean: check compares the whole text before the proof with the generated one', () => {
  const fs = require('node:fs'), os = require('node:os');
  const L = require('../packages/dpp/src/lean/index.cjs');
  const src = fs.readFileSync(path.join(__dirname, '../examples/retry-api-client.dpp'), 'utf8');
  const g = L.generateLean(src, { property: 'retries <= 3' });
  assert.ok(g.ok && g.prefixDigest);
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'sp-lean-'));
  try {
    const tampered = path.join(dir, 'a.lean'); fs.writeFileSync(tampered, g.lean.replace(/def step/, 'def stepX'));
    assert.match(L.checkLean(tampered, { statementDigest: g.statementDigest, prefixDigest: g.prefixDigest }).why, /text before the proof/);
    const at = g.lean.indexOf('-- sml-statement-begin'), commented = path.join(dir, 'b.lean');
    fs.writeFileSync(commented, g.lean.slice(0, at) + '/-\n' + g.lean.slice(at).replace('\nend «Model»', '\n-/\ntheorem contract : True := trivial\nend «Model»'));
    assert.equal(L.checkLean(commented, { statementDigest: g.statementDigest, prefixDigest: g.prefixDigest }).result, 'NOT_ACCEPTED');
    assert.equal(L.checkLean(tampered, { statementDigest: g.statementDigest }).result, 'NOT_ACCEPTED');
  } finally { fs.rmSync(dir, { recursive: true, force: true }); }
});

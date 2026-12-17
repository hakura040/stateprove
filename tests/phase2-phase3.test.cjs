'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { createMachine, assign } = require('xstate');
const dpp = require('@stateprove/dpp');
const xstate = require('@stateprove/xstate');
const { runCli } = require('@stateprove/cli');

function capture(argv) {
  let stdout = '', stderr = '';
  const code = runCli(argv, {
    stdout: { write: (s) => { stdout += s; } },
    stderr: { write: (s) => { stderr += s; } },
  });
  return { code, stdout, stderr };
}

test('Mermaid <-> .dpp bidirectional bridge round-trips and verifies cleanly', () => {
  const mmd = dpp.dppToMermaid(dpp.SAMPLES['pump.dpp']);
  assert.match(mmd, /^stateDiagram-v2/);
  assert.match(mmd, /Pump_Stopped --> Pump_Running : START/);

  const imported = dpp.mermaidToDpp(`
stateDiagram-v2
  [*] --> Idle
  Idle --> Active : START
  Active --> Idle : STOP
`, { modelName: 'SimpleFlow' });
  assert.match(imported, /language dpp 1\.0;/);
  assert.match(imported, /model SimpleFlow/);
  const r = dpp.proveDpp(imported, { timeoutMs: 10000 });
  assert.equal(r.result, 'PROVED');
});

test('XState v5 -> .dpp bridge emits valid .dpp 1.0 that verifies PROVED', () => {
  const machine = createMachine({
    id: 'BridgeCounter',
    initial: 'Idle',
    context: { count: 0 },
    meta: { invariant: 'count >= 0 && count <= 4' },
    states: {
      Idle: {
        on: {
          INC: {
            target: 'Idle',
            guard: ({ context }) => context.count < 4,
            actions: assign({ count: ({ context }) => context.count + 1 }),
          },
        },
      },
    },
  });
  const dppSrc = xstate.xstateToDpp(machine);
  assert.match(dppSrc, /language dpp 1\.0;/);
  assert.match(dppSrc, /invariant \(\(count >= 0\) AND \(count <= 4\)\);/);
  const r = dpp.proveDpp(dppSrc, { timeoutMs: 10000 });
  assert.equal(r.result, 'PROVED');
  assert.equal(r.overflow.result, 'NONE');
});

test('CLI --junit, --emit-vitest, --to-mermaid, --from-mermaid, --to-dpp, --escalate-z3', () => {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'sp-p23-'));
  const pumpFile = path.join(tmp, 'pump.dpp');
  const mmdFile = path.join(tmp, 'flow.mmd');
  const xFile = path.join(tmp, 'x.json');
  fs.writeFileSync(pumpFile, dpp.SAMPLES['pump.dpp'], 'utf8');
  fs.writeFileSync(mmdFile, 'stateDiagram-v2\n  [*] --> A\n  A --> B : GO\n', 'utf8');
  fs.writeFileSync(xFile, JSON.stringify({
    id: 'XBridge',
    initial: 'S0',
    context: { n: 0 },
    meta: { invariant: 'n <= 1' },
    states: { S0: { on: { INC: { target: 'S0', actions: { type: 'assign', assignment: { n: 'n + 1' } } } } } },
  }), 'utf8');

  try {
    // --junit on FAILS
    const rj = capture([pumpFile, '--junit']);
    assert.equal(rj.code, 1);
    assert.match(rj.stdout, /<testsuite name="Stateprove" tests="1" failures="1"/);
    assert.match(rj.stdout, /<failure message="INVARIANT_FALSE"/);

    // --emit-vitest on FAILS (.dpp & xstate)
    const rv1 = capture([pumpFile, '--emit-vitest']);
    assert.equal(rv1.code, 1);
    assert.match(rv1.stdout, /from '@stateprove\/dpp'/);
    assert.match(rv1.stdout, /session\.dispatch\("START"/);

    const rv2 = capture([xFile, '--emit-vitest']);
    assert.equal(rv2.code, 1);
    assert.match(rv2.stdout, /runActorRegression/);
    assert.match(rv2.stdout, /INC/);
    assert.doesNotMatch(rv2.stdout, /toBeDefined/);

    // --to-mermaid, --from-mermaid, --to-dpp
    const rm1 = capture([pumpFile, '--to-mermaid']);
    assert.equal(rm1.code, 0);
    assert.match(rm1.stdout, /^stateDiagram-v2/);

    const rm2 = capture([mmdFile, '--from-mermaid']);
    assert.equal(rm2.code, 0);
    assert.match(rm2.stdout, /language dpp 1\.0;/);

    const rtd = capture([xFile, '--to-dpp']);
    assert.equal(rtd.code, 0);
    assert.match(rtd.stdout, /model XBridge/);

    // --escalate-z3 flag accepted cleanly
    const rz = capture([path.join(__dirname, '..', 'benchmarks/smt-unsat/models/ModVar.dpp'), '--escalate-z3', '--json']);
    assert.equal(rz.code, 0);
    assert.equal(JSON.parse(rz.stdout).result, 'PROVED');
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
});

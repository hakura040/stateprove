'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const core = require('@stateprove/core');
const dpp = require('@stateprove/dpp');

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

const UNBOUNDED_COUNTER = `
language dpp 1.0;
model UnboundedCounter {
  var count: int = 0;
  event INC;
  initial S;
  state S {
    invariant count >= 0;
  }
  transition Inc from S on INC internal priority normal {
    action { count = count + 1; }
  }
}
`;

test('@stateprove/dpp proves bounded counter with NONE 53-bit overflow (zero false positives)', () => {
  const r = dpp.proveDpp(BOUNDED_COUNTER, { timeoutMs: 15000 });
  assert.equal(r.result, 'PROVED');
  assert.equal(r.overflow.result, 'NONE');
  assert.ok(Array.isArray(r.invariantParts) && r.invariantParts.length > 0);
  const lean = core.emitLeanCertificate(dpp.modelOf(BOUNDED_COUNTER), r);
  assert.match(lean, /namespace Stateprove\.BoundedCounter/);
});

test('@stateprove/dpp detects unbounded 53-bit overflow on UnboundedCounter', () => {
  const r = dpp.proveDpp(UNBOUNDED_COUNTER, { timeoutMs: 15000 });
  assert.equal(r.result, 'PROVED');
  assert.equal(r.overflow.result, 'NOT_EXCLUDED');
});

test('@stateprove/dpp finds and replays counterexample on pump.dpp', () => {
  const r = dpp.proveDpp(dpp.SAMPLES['pump.dpp'], { timeoutMs: 15000 });
  assert.equal(r.result, 'FAILS');
  assert.equal(r.code, 'INVARIANT_FALSE');
  assert.ok(Array.isArray(r.replay) && r.replay.length >= 2);
});

test('@stateprove/dpp certifies timed-drive.dpp including binary64 rounding', () => {
  const r = dpp.proveDpp(dpp.SAMPLES['timed-drive.dpp'], { timeoutMs: 15000 });
  assert.equal(r.result, 'PROVED');
  assert.equal(r.realInterval.status, 'CERTIFIED_BINARY64');
  assert.equal(r.overflow.result, 'NONE');
});

test('@stateprove/dpp proves and refutes invariant properties via proveDppProperty', () => {
  const okProp = dpp.proveDppProperty(BOUNDED_COUNTER, { id: 'P1', kind: 'invariant', expression: 'count <= 10' }, { timeoutMs: 15000 });
  assert.equal(okProp.result, 'PROVED');

  const badProp = dpp.proveDppProperty(BOUNDED_COUNTER, { id: 'P2', kind: 'invariant', expression: 'count < 5' }, { timeoutMs: 15000 });
  assert.equal(badProp.result, 'FAILS');
});

test('@stateprove/dpp proves benchmark models (Steps.dpp, MinMaxPair.dpp)', () => {
  for (const name of ['Steps.dpp', 'MinMaxPair.dpp']) {
    const src = fs.readFileSync(path.join(__dirname, '..', 'benchmarks/smt-unsat/models', name), 'utf8');
    const r = dpp.proveDpp(src, { timeoutMs: 20000 });
    assert.ok(r.result === 'PROVED' || r.result === 'PROVED_EXACT_REALS', `${name} expected PROVED, got ${r.result}`);
  }
});

test('@stateprove/core ProveRun state machine and portfolio strategy', () => {
  assert.ok(core.proveRunMachine);
  assert.equal(core.choosePortfolioStrategy(2).mode, 'sequential');
  assert.equal(core.choosePortfolioStrategy(4).mode, 'parallel-1+1');
  assert.equal(core.choosePortfolioStrategy(8).mode, 'parallel-1+1+bmc');
});

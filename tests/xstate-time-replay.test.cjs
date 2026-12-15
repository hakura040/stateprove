'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { createMachine } = require('xstate');
const { exploreXState, replayExploration } = require('@stateprove/xstate');
const make = after => createMachine({ initial: 'wait', states: {
  wait: { after, on: { GO: 'done', AGAIN: 'wait' } }, done: { type: 'final' },
} });
const options = { events: [{ type: 'GO', n: 1 }], timeStepMs: 10, replayOnActor: true };

test('bounded response cannot assume prompt external input', () => {
  for (const machine of [make(), make({ 1000: {} })]) {
    const opts = { ...options, liveness: { to: 'done', withinMs: 10 } };
    const r = exploreXState(machine, opts);
    assert.equal(r.code, 'RESPONSE_TIMEOUT', r.message);
    assert.ok(r.replays.trace.matched);
    assert.equal(r.replays.trace.observed.at(-1).elapsedMs, 20);
    assert.ok(!replayExploration(machine, r.trace, { ...opts, expectedCode: r.code,
      liveness: { to: 'done', withinMs: 30 } }).matched);
    const [a, b] = exploreXState(machine, { ...options, target: 'done' }).witness;
    assert.ok(!replayExploration(machine, [a, { ...a, advanceMs: 1000 }, b], opts).matched);
  }
});

test('input interval, optional silence, payload and fairness', () => {
  const machine = make();
  const opts = { ...options, minEventDelayMs: 20, target: 'done' };
  const r = exploreXState(machine, opts);
  assert.equal(r.replays.witness.observed.at(-1).elapsedMs, 20);
  const path = structuredClone(r.witness);
  path.at(-1).event.n = 2;
  assert.ok(!replayExploration(machine, path, opts).matched);
  assert.ok(!replayExploration(machine, [path[0], r.witness.at(-1)], opts).matched);
  const waiting = { ...options, waitForInput: true, liveness: { to: 'done' } };
  const cycle = exploreXState(machine, waiting);
  assert.equal(cycle.zeroTimeCycle, false);
  assert.equal(exploreXState(machine, { ...waiting, liveness: { to: 'done', weakFairness: ['GO'] } }).result, 'EXHAUSTED');
});

test('timer grid and actual timer identities are checked independently', () => {
  const m = make({ 20: 'done' });
  const opts = { ...options, events: [], target: 'done' };
  const { witness } = exploreXState(m, opts);
  for (const change of [{ advanceMs: 21 }, { advanceMs: 30 }, { fired: ['bogus'] }]) {
    assert.equal(replayExploration(m, [witness[0], { ...witness[1], ...change }], opts).matched, false);
  }
});

test('reject invalid loop and unfair counterexamples', () => {
  const m = make();
  const opts = { ...options, events: [...options.events, { type: 'AGAIN' }], liveness: { to: 'done' } };
  const r = exploreXState(m, opts);
  assert.equal(r.zeroTimeCycle, true);
  const check = { ...opts, expectedCode: r.code, cycleStart: r.cycleStart };
  assert.ok(!replayExploration(m, r.trace, { ...check, cycleStart: 1 }).matched);
  assert.ok(!replayExploration(m, r.trace, { ...check, liveness: { to: 'done', weakFairness: ['GO'] } }).matched);
});

test('no synthetic idle loops or overlong deadline steps', () => {
  const m = make();
  const opts = { ...options, checkTermination: true };
  const [first] = exploreXState(m, { ...opts, target: 'wait' }).witness;
  const fake = { ...first, advanceMs: 10, fired: [] };
  assert.equal(replayExploration(m, [first, fake], {
    ...opts, expectedCode: 'NON_TERMINATING_CYCLE', cycleStart: 0,
  }).matched, false);
  assert.equal(replayExploration(m, [first, { ...fake, advanceMs: 5000 }], {
    ...options, liveness: { to: 'done', withinMs: 10 }, expectedCode: 'RESPONSE_TIMEOUT',
  }).matched, false);
});

test('verify-trace CLI checks both source and recorded data', t => {
  const fs = require('node:fs');
  const path = require('node:path');
  const { runCli } = require('../packages/cli/src/cli.cjs');
  const file = require.resolve('../examples/xstate-request.cjs');
  const dir = fs.mkdtempSync(path.join(require('node:os').tmpdir(), 'sp-trace-'));
  t.after(() => fs.rmSync(dir, { recursive: true }));
  const json = path.join(dir, 'trace.json');
  let out = '';
  const io = { stdout: { write(s) { out += s; } }, stderr: { write() {} } };
  assert.equal(runCli([file, '--explore', require.resolve('../examples/xstate-request.json'), '--trace-bundle'], io), 1);
  fs.writeFileSync(json, out);
  const recorded = JSON.parse(out);
  assert.equal(runCli(['verify-trace', file, json], io), 0);
  assert.equal(runCli(['verify-trace', require.resolve('../examples/xstate-order.cjs'), json], io), 2);
  recorded.payload.trace.pop();
  fs.writeFileSync(json, JSON.stringify(recorded));
  assert.equal(runCli(['verify-trace', file, json], io), 2);
});

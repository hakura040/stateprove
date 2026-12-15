'use strict';
const { performance } = require('node:perf_hooks');
const assert = require('node:assert/strict');
const { createMachine, assign } = require('xstate');
const { exploreXState, exploreActorSystem } = require('@stateprove/xstate');
const request = require('../../examples/xstate-request.cjs');
const actors = require('../../examples/xstate-actors.cjs');
const rounds = Number(process.argv[2] || 7);
if (!Number.isSafeInteger(rounds) || rounds < 1) throw new Error('Expected a positive run count');
const counter = createMachine({ context: { n: 0 }, on: {
  INC: { actions: assign({ n: ({ context }) => (context.n + 1) % 1000 }) },
} });
const fair = createMachine({ initial: 'a', states: {
  a: { on: { WAIT: 'a', EXIT: 'done' } }, done: { type: 'final' },
} });
const graph = createMachine({ type: 'parallel', states: Object.fromEntries(
  Array.from({ length: 7 }, (_, i) => ['r' + i, { initial: 'off', states: {
    off: { on: { ['T' + i]: 'on' } }, on: { on: { ['T' + i]: 'off' } },
  } }])) });
const scenarios = [
  ['counter', 'NON_TERMINATING_CYCLE', () => exploreXState(counter,
    { events: [{ type: 'INC' }], checkTermination: true })],
  ['parallel', 'EVENTS_EXHAUSTED', () => exploreXState(graph, {
    events: Array.from({ length: 7 }, (_, i) => ({ type: 'T' + i })), invariant: () => true })],
  ['weak-fairness', 'EVENTS_EXHAUSTED', () => exploreXState(fair, {
    events: [{ type: 'WAIT' }, { type: 'EXIT' }], liveness: { to: 'done', weakFairness: ['EXIT'] } })],
  ['window', 'TARGET_REACHED', () => exploreXState(request, {
    ...require('../../examples/xstate-window.json'), target: 'timeout' })],
  ['actors', 'TARGET_REACHED', () => exploreActorSystem(actors, require('../../examples/xstate-actors.json'))],
];
const results = scenarios.map(([name, code, run]) => {
  const baseline = run();
  assert.equal(baseline.code, code, name);
  const samples = [];
  for (let i = 0; i < rounds; i++) {
    const start = performance.now();
    const r = run();
    samples.push(performance.now() - start);
    assert.equal(r.code, code);
    assert.equal(r.states, baseline.states);
    assert.equal(r.transitions, baseline.transitions);
  }
  samples.sort((a,b) => a - b);
  const quantile = q => +samples[Math.ceil(rounds * q) - 1].toFixed(3);
  return { name, code, states: baseline.states, transitions: baseline.transitions,
    medianMs: quantile(0.5), p95Ms: quantile(0.95) };
});
console.log(JSON.stringify({ node: process.version, xstate: require('xstate/package.json').version,
  rounds, results }, null, 2));

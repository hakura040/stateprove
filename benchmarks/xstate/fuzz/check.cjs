'use strict';
const xs = require('xstate');
const reference = require('xstate-reference');
const { exploreXState, exploreActorSystem } = require('@stateprove/xstate');
const { build } = require('./models.cjs');

function key(s) {
  const job = s.children.job;
  return JSON.stringify([s.value, s.context, s.status, job?.getSnapshot ? job.getSnapshot().value : job?.value]);
}

// The reference path only uses public actor operations. In timed cases we
// sample every millisecond, including ticks that didn't fire any transitions.
function oracle(spec, runtime) {
  const machine = build(spec, runtime);
  const paths = new Map();
  const queue = [[]];
  for (const path of queue) {
    const clock = new runtime.SimulatedClock();
    const actor = runtime.createActor(machine, { clock }).start();
    try {
      for (const event of path) actor.send(event);
      const state = key(actor.getSnapshot());
      if (paths.has(state)) continue;
      paths.set(state, path);
      if (paths.size > 100) throw new Error('Unbounded generated case');
      for (const event of spec.events) queue.push([...path, event]);
      if (spec.family === 'timer') {
        for (let t = 1; t <= Math.max(...spec.delays); t++) {
          clock.increment(1);
          const timed = key(actor.getSnapshot());
          if (!paths.has(timed)) paths.set(timed, [{ elapsedMs: t }]);
        }
      }
    } finally { actor.stop(); }
  }
  return paths;
}

function compare(spec) {
  const expected = oracle(spec, xs);
  const other = oracle(spec, reference);
  const seen = new Set();
  const explore = spec.family === 'actor' ? exploreActorSystem : exploreXState;
  const r = explore(build(spec, xs), { events: spec.events,
    ...(spec.family === 'timer' ? { timeStepMs: 1 } : {}),
    invariant(s) { seen.add(key(s)); return true; },
  });
  if (!r.coverage.exhaustive) return { kind: 'incomplete-' + r.code, message: r.message };
  for (const [source, actual] of [['stateprove', seen], ['reference', other]]) {
    for (const [state, path] of expected) {
      if (!actual.has(state)) return { kind: source + '-missing', state, path };
    }
    for (const state of actual.keys()) {
      if (!expected.has(state)) return { kind: source + '-extra', state, path: other.get(state) };
    }
  }
  return null;
}

// Greedily remove external input symbols, then lower payloads, guard constants,
// destinations and delays while retaining the same failure classification.
function shrink(input, fails) {
  let best = structuredClone(input);
  function attempt(edit) {
    const candidate = structuredClone(best);
    edit(candidate);
    if (fails(candidate)) best = candidate;
  }
  for (let i = best.events.length - 1; i >= 0 && best.events.length > 1; i--) {
    attempt(s => s.events.splice(i, 1));
  }
  if (best.initial) attempt(s => { s.initial = 0; });
  best.events.forEach((_, i) => attempt(s => { s.events[i].amount = 1; }));
  best.delays.forEach((_, i) => attempt(s => { s.delays[i] = 1; }));
  best.edges.forEach((row, i) => row.forEach((edge, j) => {
    for (const k of Object.keys(edge)) {
      if (edge[k]) attempt(s => { s.edges[i][j][k] = 0; });
    }
  }));
  return best;
}
module.exports = { compare, shrink };

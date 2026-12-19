'use strict';
// What proveParallelXState promises (README: the product of flat machines, an event shared by the machines whose alphabet has it taken
// by all of them at once; the reductions -- partial order, stubborn sets, sleep sets, the automatic plan, the full product -- give the
// same verdict), checked against a plain breadth-first search of the product on random machines.
const test = require('node:test');
const assert = require('node:assert/strict');
const { createMachine } = require('xstate');
const { proveParallelXState } = require('@stateprove/xstate');

function rng(s) { let x = s >>> 0 || 1; return () => ((x = (Math.imul(1664525, x) + 1013904223) >>> 0) >>> 8) / 16777216; }
const pick = (r, a) => a[Math.floor(r() * a.length)];

function system(seed) {
  const r = rng(seed), n = 2 + Math.floor(r() * 3), size = 2 + Math.floor(r() * 3), machines = [];
  const S = Array.from({ length: size }, (_, k) => 's' + k);
  for (let i = 0; i < n; i++) {
    const states = {};
    for (const s of S) { const on = {}; for (const e of ['a' + i, 'b' + i, 'sync', 'sync2']) if (r() < 0.45) on[e] = pick(r, S); states[s] = { on }; }
    machines.push({ id: 'M' + i, initial: 's0', states });
  }
  const forbidden = [];
  if (r() < 0.8) { const f = {}; for (const m of machines) if (r() < 0.6) f[m.id] = pick(r, S); if (Object.keys(f).length) forbidden.push(f); }
  return { machines, forbidden, checkDeadlock: r() < 0.4 || !forbidden.length };
}

// the oracle: every product state, an event enabled when every machine of its alphabet has a transition on it
function product({ machines, forbidden, checkDeadlock }) {
  const alphabet = machines.map((m) => new Set(Object.values(m.states).flatMap((s) => Object.keys(s.on))));
  const events = [...new Set(alphabet.flatMap((a) => [...a]))];
  const first = machines.map((m) => m.initial), seen = new Set([first.join()]), queue = [first];
  for (const v of queue) {
    if (forbidden.some((f) => Object.entries(f).every(([id, s]) => v[machines.findIndex((m) => m.id === id)] === s))) return 'FAILS';
    let enabled = false;
    for (const e of events) {
      const users = machines.map((_, i) => i).filter((i) => alphabet[i].has(e));
      if (!users.every((i) => machines[i].states[v[i]].on[e])) continue;
      enabled = true;
      const next = v.slice(); for (const i of users) next[i] = machines[i].states[v[i]].on[e];
      if (!seen.has(next.join())) { seen.add(next.join()); queue.push(next); }
    }
    if (!enabled && checkDeadlock) return 'FAILS';
  }
  return 'PROVED';
}

test('every reduction of proveParallelXState gives the verdict of the full product', () => {
  const modes = [{}, { por: true }, { por: 'stubborn' }, { por: 'dpor' }, { strategy: 'auto' }, { decompose: false }];
  const verdicts = { PROVED: 0, FAILS: 0 };
  for (let seed = 1; seed <= 400; seed++) {
    const g = system(seed), want = product(g);
    verdicts[want]++;
    for (const mode of modes) {
      const r = proveParallelXState(g.machines.map((m) => createMachine(m)), { ...(g.forbidden.length ? { forbidden: g.forbidden } : {}), checkDeadlock: g.checkDeadlock, ...mode });
      assert.equal(r.result, want, 'seed ' + seed + ' ' + JSON.stringify(mode) + ' ' + JSON.stringify(g));
    }
  }
  assert.ok(verdicts.PROVED >= 100 && verdicts.FAILS >= 100, JSON.stringify(verdicts));
});

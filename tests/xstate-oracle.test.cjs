'use strict';
// What the XState adapter promises (README: proveXState checks the machine XState runs; xstateToDpp gives the same machine in .dpp),
// checked against the real XState actor on random machines: nested states, guarded transition lists (the first enabled wins), targetless
// transitions, reenter, entry actions, always, state ids. The oracle is the actor alone (createActor, one actor per path, breadth first).
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { createActor, createMachine, assign } = require('xstate');
const xs = require('@stateprove/xstate');
const dpp = require('@stateprove/dpp');

function rng(s) { let x = s >>> 0 || 1; return () => ((x = (Math.imul(1664525, x) + 1013904223) >>> 0) >>> 8) / 16777216; }
const pick = (r, a) => a[Math.floor(r() * a.length)];
const TARGETS = ['#m.A', '#m.B', '#m.C', '#cc.C2', '#m.C.C1', undefined];
const EVENTS = ['X', 'Y', 'Z'];

function machine(seed) {
  const r = rng(seed);
  // inside C a target C is refused (C again from C, or from a child of C: see the regressions below), so it is not drawn there
  const transitions = (inC) => {
    const list = [];
    for (let i = 0, k = 1 + Math.floor(r() * 2); i < k; i++) {
      const t = {}, target = pick(r, inC ? TARGETS.filter((x) => x !== '#m.C') : TARGETS);
      if (target) t.target = target;
      if (r() < 0.6) t.guard = new Function('return ({ context }) => context.n ' + pick(r, ['<', '<=', '===', '!==']) + ' ' + Math.floor(r() * 5))();
      if (r() < 0.7) {
        const d = 1 + Math.floor(r() * 3), f = pick(r, ['(context.n + ' + d + ') % 5', 'context.n + ' + d, 'context.m - context.n', '(context.m + ' + d + ') % 3']);
        t.actions = assign({ [f.includes('m +') ? 'm' : 'n']: new Function('return ({ context }) => ' + f)() });
      }
      if (target && r() < 0.2) t.reenter = true;
      list.push(t);
    }
    return list;
  };
  const on = (inC) => { const o = {}; for (const e of EVENTS) if (r() < 0.6) o[e] = transitions(inC); return o; };
  const inv = () => (r() < 0.4 ? { meta: { invariant: pick(r, ['n <= 3', 'n < 5', 'm <= 2', 'n >= 0', 'n != 4', 'm >= -3']) } } : {});
  const entry = () => (r() < 0.25 ? { entry: assign({ n: ({ context }) => (context.n + 1) % 5 }) } : {});
  return { id: 'm', context: { n: 0, m: 0 }, initial: 'A', states: {
    A: { on: on(), ...inv(), ...entry() }, B: { on: on(), ...inv() },
    C: { id: 'cc', initial: 'C1', on: on(true), ...inv(), ...entry(), states: {
      C1: { on: on(true), ...inv() },
      C2: { on: on(true), ...inv(), ...(r() < 0.3 ? { always: [{ guard: ({ context }) => context.n > 3, target: '#m.A' }] } : {}) } } } } };
}

function holds(snapshot) {
  for (const node of snapshot._nodes) {
    const text = node.meta && node.meta.invariant;
    if (text && !new Function('n', 'm', 'return ' + text)(snapshot.context.n, snapshot.context.m)) return false;
  }
  return true;
}

// every configuration the actor reaches by the events, breadth first; the first one that breaks an invariant
function actorSearch(cfg, limit = 400) {
  const m = createMachine(cfg), seen = new Set(), queue = [[]];
  for (const path of queue) {
    const actor = createActor(m); let error = null;
    actor.subscribe({ error: (e) => { error = e; } });
    try { actor.start(); for (const e of path) actor.send({ type: e }); } catch (e) { error = e; }
    const s = actor.getSnapshot(); actor.stop();
    if (error || s.status === 'error') return { complete: false };
    const key = JSON.stringify([s.value, s.context]);
    if (seen.has(key)) continue;
    seen.add(key);
    if (!holds(s)) return { complete: true, violation: path };
    if (seen.size > limit) return { complete: false };
    for (const e of EVENTS) queue.push([...path, e]);
  }
  return { complete: true, violation: null };
}

test('proveXState agrees with the real actor on random machines', () => {
  const seen = {};
  for (let seed = 1; seed <= 60; seed++) {
    const cfg = machine(seed), oracle = actorSearch(cfg);
    // the invariants only: overflow is its own claim
    const r = xs.proveXState(createMachine(cfg), { timeoutMs: 10000, replayOnActor: true, skipOverflow: true });
    const where = 'seed ' + seed + ' ' + r.result + ' ' + (r.message || '');
    if (r.result === 'PROVED') assert.ok(!oracle.violation, where + ': the actor breaks an invariant after ' + JSON.stringify(oracle.violation));
    if (r.result === 'FAILS') assert.ok(!oracle.complete || oracle.violation, where + ': the actor keeps every invariant');
    assert.notEqual(r.result, 'UNKNOWN', where);
    const k = r.result + '/' + (!oracle.complete ? 'open' : oracle.violation ? 'fails' : 'holds');
    seen[k] = (seen[k] || 0) + 1;
  }
  // Not vacuous: proofs and refutations on machines the actor settles both ways.
  assert.ok((seen['PROVED/holds'] || 0) >= 8 && (seen['FAILS/fails'] || 0) >= 8, JSON.stringify(seen));
});

test('xstateToDpp gives the machine the actor runs (V53 on the .dpp, the actor on the machine)', () => {
  const leaf = (v) => (typeof v === 'string' ? v : Object.entries(v).map(([k, x]) => k + '.' + leaf(x))[0]);
  let converted = 0, operations = 0;
  for (let seed = 1; seed <= 300; seed++) {
    const cfg = machine(seed);
    for (const s of [cfg.states.A, cfg.states.B, cfg.states.C, cfg.states.C.states.C1, cfg.states.C.states.C2]) delete s.meta;
    let src;
    try { src = xs.xstateToDpp(createMachine(cfg)); dpp.createV53StepEngineFactory(src); } catch { continue; }
    converted++;
    for (let run = 0; run < 5; run++) {
      const r = rng(seed * 7 + run), actor = createActor(createMachine(cfg)); let error = null;
      actor.subscribe({ error: (e) => { error = e; } });
      actor.start();
      const session = dpp.createV53StepEngineFactory(src).createSession(), events = [];
      session.start({});
      for (let i = 0; i < 10; i++) {
        const e = pick(r, EVENTS); events.push(e); operations++;
        actor.send({ type: e });
        const v = session.dispatch(e, {}), s = actor.getSnapshot(), where = 'seed ' + seed + ' ' + events.join('') + '\n' + src;
        const actorFailed = !!error || s.status === 'error', engineFailed = !v.ok && !v.rejected;
        assert.equal(engineFailed, actorFailed, where);
        if (actorFailed) break;
        const snap = session.snapshot();
        assert.deepEqual([snap.state, snap.variables.n, snap.variables.m], ['m.' + leaf(s.value), s.context.n + 0, s.context.m + 0], where); // -0 of JavaScript is 0 in .dpp
      }
      actor.stop();
    }
  }
  assert.ok(converted >= 40 && operations >= 2000, converted + ' converted, ' + operations + ' operations');
});

test('regressions: state ids, a target that contains the source, conditionals moved to guards', () => {
  // #pp.Y is the child Y of the state with id pp, not the top-level Y
  const ids = createMachine({ id: 'm', context: { n: 0 }, initial: 'A', states: { A: { on: { GO: '#pp.Y' } }, Y: { meta: { invariant: 'n == 1' } }, P: { id: 'pp', initial: 'X', states: { X: {}, Y: {} } } } });
  assert.deepEqual(xs.xstateToIR(ids).transitions.map((t) => t.target), ['m.P.Y']);
  assert.equal(xs.proveXState(ids, { timeoutMs: 10000 }).result, 'PROVED');
  // XState enters C again on a transition from C.C1 to C: refused, as the model here keeps C (before: PROVED, the actor reaches n = 2)
  const up = createMachine({ id: 'm', context: { n: 0 }, initial: 'C', states: { C: { initial: 'C1', entry: assign({ n: ({ context }) => context.n + 1 }), meta: { invariant: 'n <= 1' }, states: { C1: { on: { Z: '#m.C' } }, C2: {} } } } });
  const a = createActor(up).start(); a.send({ type: 'Z' });
  assert.equal(a.getSnapshot().context.n, 2);
  assert.equal(xs.proveXState(up, { timeoutMs: 10000 }).result, 'NOT_SUPPORTED');
  // the test of a conditional reads the values the assignments before it gave
  const cond = createMachine({ id: 'm', context: { n: 0, k: 0 }, initial: 'A', states: { A: { on: { GO: { target: 'B', actions: [assign({ n: 5 }), assign({ k: ({ context }) => (context.n > 3 ? 1 : 2) })] } } }, B: {} } });
  const s = dpp.createV53StepEngineFactory(xs.xstateToDpp(cond)).createSession();
  s.start({}); s.dispatch('GO', {});
  assert.equal(s.snapshot().variables.k, 1);
  // a conditional reading a value an exit writes has no guard form
  const exitWrites = createMachine({ id: 'm', context: { n: 0, k: 0 }, initial: 'A', states: { A: { exit: assign({ n: 5 }), on: { GO: { target: 'B', actions: assign({ k: ({ context }) => (context.n > 3 ? 1 : 2) }) } } }, B: {} } });
  assert.throws(() => xs.xstateToDpp(exitWrites), /exit action/);
});

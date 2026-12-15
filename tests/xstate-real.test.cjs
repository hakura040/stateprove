'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const { createMachine, assign, setup, createActor, SimulatedClock, and, or, not } = require('xstate');
const { proveXState, proveXStateAsync, replayOnXStateActor, xstateToDpp } = require('@stateprove/xstate');
const dpp = require('@stateprove/dpp');

test('real XState v5 createMachine + assign: proves safe bounded counter (PROVED, overflow NONE)', () => {
  const machine = createMachine({
    id: 'RealCounter',
    initial: 'Idle',
    context: { count: 0 },
    meta: { invariant: 'count >= 0 && count <= 5' },
    states: {
      Idle: {
        on: {
          INC: {
            target: 'Idle',
            guard: ({ context }) => context.count < 5,
            actions: assign({ count: ({ context }) => context.count + 1 }),
          },
          RESET: {
            target: 'Idle',
            actions: assign({ count: 0 }),
          },
        },
      },
    },
  });

  const res = proveXState(machine, { timeoutMs: 15000 });
  assert.equal(res.result, 'PROVED');
  assert.equal(res.overflow.result, 'NONE');
});

test('real XState v5 createMachine: finds bug and confirms counterexample on real XState createActor()', () => {
  const buggyMachine = createMachine({
    id: 'RealBuggy',
    initial: 'Ready',
    context: { retries: 0 },
    meta: { invariant: 'retries <= 2' },
    states: {
      Ready: {
        on: {
          RETRY: {
            target: 'Ready',
            actions: assign({ retries: ({ context }) => context.retries + 1 }),
          },
        },
      },
    },
  });

  const res = proveXState(buggyMachine, { timeoutMs: 15000 });
  assert.equal(res.result, 'FAILS');
  assert.ok(Array.isArray(res.replay) && res.replay.length >= 2);

  // Replay the exact counterexample on the REAL XState v5 Actor runtime
  const actorReplay = replayOnXStateActor(buggyMachine, res.replay);
  assert.equal(actorReplay.failed, true);
  assert.equal(actorReplay.code, 'INVARIANT_VIOLATION');
  const lastSnap = actorReplay.trace[actorReplay.trace.length - 1].snapshot;
  assert.equal(lastSnap.variables.retries, 3);
});

test('real XState v5 createMachine with hierarchical states & after timer: proves safety', () => {
  const workflow = createMachine({
    id: 'ApprovalFlow',
    initial: 'Pending',
    context: { approved: false, attempts: 0 },
    states: {
      Pending: {
        meta: { invariant: '!approved && attempts >= 0 && attempts <= 3' },
        after: {
          500: {
            target: 'Expired',
          },
        },
        on: {
          APPROVE: {
            target: 'Approved',
            actions: assign({ approved: true }),
          },
          RETRY: {
            target: 'Pending',
            guard: ({ context }) => context.attempts < 3,
            actions: assign({ attempts: ({ context }) => context.attempts + 1 }),
          },
        },
      },
      Approved: {
        meta: { invariant: 'approved' },
      },
      Expired: {
        meta: { invariant: '!approved' },
      },
    },
  });

  const res = proveXState(workflow, { timeoutMs: 15000 });
  assert.equal(res.result, 'PROVED');
  assert.equal(res.overflow.result, 'NONE');
});

test('real XState v5: nested hierarchy, multi-guard array, always auto, and useRealActor direct replay', () => {
  const hier = createMachine({
    id: 'Hier',
    initial: 'Off',
    context: { level: 0, active: false },
    states: {
      Off: {
        entry: assign({ active: false, level: 0 }),
        meta: { invariant: '!active && level == 0' },
        on: { POWER: 'On' },
      },
      On: {
        initial: 'Low',
        entry: assign({ active: true }),
        meta: { invariant: 'active && level >= 0 && level <= 2' },
        on: { POWER: 'Off' },
        states: {
          Low: { entry: assign({ level: 1 }), on: { BOOST: 'High' } },
          High: { entry: assign({ level: 2 }), on: { DROP: 'Low' } },
        },
      },
    },
  });
  assert.equal(proveXState(hier, { timeoutMs: 15000 }).result, 'PROVED');

  const timedBug = createMachine({
    id: 'TimedBug',
    initial: 'Wait',
    context: { timedOut: false },
    states: {
      Wait: { after: { 100: { target: 'Done', actions: assign({ timedOut: true }) } } },
      Done: { meta: { invariant: '!timedOut' } },
    },
  });
  const r = proveXState(timedBug, { timeoutMs: 15000, useRealActor: true });
  assert.equal(r.result, 'FAILS');
  const ar = replayOnXStateActor(timedBug, r.replay);
  assert.equal(ar.failed, true);
  assert.equal(ar.code, 'INVARIANT_VIOLATION');
});

test('real XState v5 soundness regressions: and()/or()/not() combinators & event.xxx non-aliasing', () => {
  // S1: Guard combinators must evaluate faithfully (safe -> PROVED, unsafe -> FAILS)
  const safeComb = setup({
    guards: {
      underLimit: ({ context }) => context.count < 3,
      isLocked: ({ context }) => context.locked,
    },
  }).createMachine({
    id: 'SafeCombinator',
    initial: 'A',
    context: { count: 0, locked: false },
    meta: { invariant: 'count >= 0 && count <= 3' },
    states: {
      A: {
        on: {
          INC: {
            guard: and(['underLimit', not('isLocked')]),
            actions: assign({ count: ({ context }) => context.count + 1 }),
          },
          RESET: {
            guard: or(['isLocked', ({ context }) => context.count >= 3]),
            actions: assign({ count: 0 }),
          },
        },
      },
    },
  });
  assert.equal(proveXState(safeComb, { timeoutMs: 15000 }).result, 'PROVED');

  const unsafeComb = setup({
    guards: {
      underFive: ({ context }) => context.count < 5,
      isLocked: ({ context }) => context.locked,
    },
  }).createMachine({
    id: 'UnsafeCombinator',
    initial: 'A',
    context: { count: 0, locked: false },
    meta: { invariant: 'count >= 0 && count <= 3' },
    states: {
      A: {
        on: {
          INC: {
            guard: and(['underFive', not('isLocked')]),
            actions: assign({ count: ({ context }) => context.count + 1 }),
          },
        },
      },
    },
  });
  const unsafeRes = proveXState(unsafeComb, { timeoutMs: 15000, useRealActor: true });
  assert.equal(unsafeRes.result, 'FAILS', 'unsafe guard combinator must NOT falsely return PROVED');
  assert.equal(replayOnXStateActor(unsafeComb, unsafeRes.replay).failed, true);

  // S2: event.count must NOT alias context.count and falsely prove an unsafe machine
  const eventAlias = createMachine({
    id: 'EventAliasUnsafe',
    initial: 'A',
    context: { count: 0 },
    meta: { invariant: 'count >= 0 && count <= 5' },
    states: {
      A: {
        on: {
          SET: {
            actions: assign({ count: ({ event }) => event.count }),
          },
        },
      },
    },
  });
  const aliasRes = proveXState(eventAlias, { timeoutMs: 15000 });
  assert.equal(aliasRes.result, 'NOT_SUPPORTED', 'event.count must be rejected rather than aliased to context.count');
});

test('real XState v5 guarded transition arrays (first-match), function-form assign, ternary ?:, and named setup() delays', () => {
  // B1: First-match fallback in guarded transition array
  const firstMatch = createMachine({
    id: 'FirstMatchArray',
    initial: 'Active',
    context: { count: 0 },
    meta: { invariant: 'count >= 0 && count <= 3' },
    states: {
      Active: {
        on: {
          STEP: [
            { guard: ({ context }) => context.count < 3, target: 'Active', actions: assign({ count: ({ context }) => context.count + 1 }) },
            // Only reachable when count >= 3 in XState v5 first-match semantics
            { target: 'Active', actions: assign({ count: ({ context }) => context.count - 3 }) },
          ],
        },
      },
    },
  });
  assert.equal(proveXState(firstMatch, { timeoutMs: 15000 }).result, 'PROVED');
  assert.equal(proveXState(firstMatch, { timeoutMs: 15000, useRealActor: true }).result, 'PROVED');
  assert.equal(dpp.proveDpp(xstateToDpp(firstMatch), { timeoutMs: 15000 }).result, 'PROVED');

  // Function-form assign + ternary operator + named setup({ delays })
  const idioms = setup({
    delays: { TIMEOUT: 5000 },
  }).createMachine({
    id: 'XStateV5Idioms',
    initial: 'Active',
    context: { count: 0, timedOut: false },
    meta: { invariant: 'count >= 0 && count <= 3' },
    states: {
      Active: {
        on: {
          INC: {
            actions: assign(({ context }) => ({
              count: context.count < 3 ? context.count + 1 : 3,
            })),
          },
        },
        after: {
          TIMEOUT: {
            target: 'Done',
            actions: assign(({ context }) => ({ ...context, timedOut: true })),
          },
        },
      },
      Done: {},
    },
  });
  assert.equal(proveXState(idioms, { timeoutMs: 15000 }).result, 'PROVED');
  assert.equal(dpp.proveDpp(xstateToDpp(idioms), { timeoutMs: 15000 }).result, 'PROVED');
});

test('dppToXState emits runnable XState v5 code (with input/const) and Playground extracts setup() machines', () => {
  // B2: dppToXState on examples/payment-checkout.dpp runs cleanly on real XState v5
  const paymentDpp = fs.readFileSync(path.resolve(__dirname, '../examples/payment-checkout.dpp'), 'utf8');
  const xsCode = dpp.dppToXState(paymentDpp);
  const runnable = xsCode
    .replace(/import\s+\{[^}]+\}\s+from\s+['"]xstate['"];?\s*/g, '')
    .replace(/export\s+const\s+(\w+)\s*=/, 'const $1 =') + '\nreturn PaymentCheckoutMachine;';
  const machine = new Function('createMachine', 'assign', runnable)(createMachine, assign);
  const clock = new SimulatedClock();
  const actor = createActor(machine, { clock }).start();
  assert.deepEqual(actor.getSnapshot().value, { Checkout: 'Cart' });
  actor.send({ type: 'SUBMIT' });
  assert.deepEqual(actor.getSnapshot().value, { Checkout: 'Authorizing' });
  actor.send({ type: 'GATEWAY_OK' });
  assert.deepEqual(actor.getSnapshot().value, { Checkout: 'Paid' });
  assert.equal(actor.getSnapshot().context.charged, true);
  assert.equal(actor.getSnapshot().context.chargeCount, 1);

  // B3: Playground extractXStateFromText supports setup({ guards, actions, delays }).createMachine(...)
  const html = fs.readFileSync(path.resolve(__dirname, '../packages/playground/index.html'), 'utf8');
  const i0 = html.indexOf('function extractXStateFromText(source)');
  const i1 = html.indexOf('function detectForeignInput(text)');
  assert.ok(i0 > 0 && i1 > i0, 'extractXStateFromText should exist in playground/index.html');
  const sb = { module: { exports: {} } };
  vm.runInNewContext(html.slice(i0, i1) + '\nmodule.exports = { extractXStateFromText };', sb);
  const setupSrc = `
    import { setup, assign, and, not } from 'xstate';
    export const m = setup({
      guards: {
        canInc: ({ context }) => context.count < 3,
        locked: ({ context }) => context.isLocked,
      },
      actions: {
        inc: assign(({ context }) => ({ count: context.count + 1 })),
      },
    }).createMachine({
      id: 'PlaygroundSetup',
      initial: 'Active',
      context: { count: 0, isLocked: false },
      meta: { invariant: 'count >= 0 && count <= 3' },
      states: {
        Active: {
          on: {
            INC: { guard: and(['canInc', not('locked')]), actions: 'inc' },
          },
        },
      },
    });
  `;
  const extracted = sb.module.exports.extractXStateFromText(setupSrc);
  assert.ok(extracted && extracted.config && extracted.implementations, 'should extract both config and setup implementations');
  const dppFromSetup = xstateToDpp(extracted, { abstractEffects: false });
  assert.equal(dpp.proveDpp(dppFromSetup, { timeoutMs: 15000 }).result, 'PROVED');
});

test('proveXStateAsync matches proveXState including PROVED_EXACT_REALS on real-number models', async () => {
  const realMachine = createMachine({
    id: 'RealAsyncParity',
    initial: 'Idle',
    context: { temp: 0.5 },
    meta: { invariant: 'temp >= 0.0 && temp <= 10.0' },
    states: {
      Idle: {
        on: {
          WARM: {
            target: 'Idle',
            guard: ({ context }) => context.temp <= 9.5,
            actions: assign({ temp: ({ context }) => context.temp + 0.5 }),
          },
        },
      },
    },
  });
  const syncRes = proveXState(realMachine, { timeoutMs: 15000 });
  const asyncRes = await proveXStateAsync(realMachine, { timeoutMs: 15000 });
  assert.equal(syncRes.result, 'PROVED_EXACT_REALS');
  assert.equal(asyncRes.result, 'PROVED_EXACT_REALS');
});

test('one assign swaps from the old context, including in DPP and actor replay', async () => {
  const machine = createMachine({
    id: 'Swap', initial: 'Ready', context: { a: 1, b: 2, spOld0: 99 },
    states: {
      Ready: { on: { GO: { target: 'Done', actions: assign({
        a: ({ context }) => context.b,
        b: ({ context }) => context.a,
      }) } } },
      Done: { meta: { invariant: 'a == b' } },
    },
  });
  const result = proveXState(machine);
  assert.equal(result.result, 'FAILS');
  const replay = replayOnXStateActor(machine, result.replay);
  assert.equal(replay.code, 'INVARIANT_VIOLATION');
  assert.deepEqual(replay.trace.at(-1).snapshot.variables, { a: 2, b: 1, spOld0: 99 });
  const asyncResult = await proveXStateAsync(machine, { replayOnActor: true });
  assert.equal(asyncResult.result, 'FAILS');
  assert.deepEqual(asyncResult.actorReplay, replay);
  assert.deepEqual(proveXState(machine, { replayOnActor: true }).actorReplay, replay);
  assert.equal(dpp.proveDpp(xstateToDpp(machine)).result, 'FAILS');
  assert.match(xstateToDpp(machine), /spOld1 = a; a = b; b = spOld1;/);
});

test('separate assign actions read previous updates, with a fresh snapshot per action', () => {
  const shift = assign({
    a: ({ context }) => context.a + 1,
    b: ({ context }) => context.a + 10,
  });
  const machine = createMachine({
    id: 'Shift', initial: 'Ready', context: { a: 0, b: 0 },
    states: {
      Ready: { on: { GO: { target: 'Done', actions: [shift, shift] } } },
      Done: { meta: { invariant: 'a == 2 && b == 11' } },
    },
  });
  assert.equal(proveXState(machine).result, 'PROVED');
  const actor = createActor(machine).start();
  actor.send({ type: 'GO' });
  assert.deepEqual(actor.getSnapshot().context, { a: 2, b: 11 });
  actor.stop();
});

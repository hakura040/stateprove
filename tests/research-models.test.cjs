'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { createMachine, assign, setup } = require('xstate');
const dpp = require('@stateprove/dpp');
const xstate = require('@stateprove/xstate');

test('classic research models in Mermaid stateDiagram-v2 convert to .dpp 1.0 and prove PROVED', () => {
  const models = {
    TCP: `
stateDiagram-v2
    [*] --> Closed
    Closed --> Listen : Passive Open
    Closed --> SynSent : Active Open
    Listen --> SynReceived : Receive SYN
    SynSent --> SynReceived : Receive SYN/ACK
    SynSent --> Established : Send ACK (Simultaneous Open)
    SynReceived --> Established : Receive ACK
    Established --> FinWait1 : Close / Send FIN
    Established --> CloseWait : Receive FIN
    FinWait1 --> FinWait2 : Receive ACK
    FinWait1 --> TimeWait : Receive FIN (Simultaneous Close)
    FinWait2 --> TimeWait : Receive FIN
    TimeWait --> Closed : 2MSL Timeout
    CloseWait --> LastAck : Send FIN
    LastAck --> Closed : Receive ACK
    Closed --> [*]
`,
    Elevator: `
stateDiagram-v2
    [*] --> Idle
    Idle --> Moving : Call Received
    state Moving {
        [*] --> Accelerating
        Accelerating --> Cruising : Reaching Speed
        Cruising --> Decelerating : Approaching Floor
    }
    Moving --> DoorsOpen : Arrived
    state DoorsOpen {
        [*] --> Opening
        Opening --> Open : Fully Open
        Open --> Closing : Door Close
        Closing --> Open : Obstruction
    }
    DoorsOpen --> Idle : All Done
`,
    VendingMachine: `
stateDiagram-v2
    [*] --> Idle
    Idle --> AcceptingMoney : Insert Coin
    AcceptingMoney --> ItemSelected : Press Button
    state choice_funds <<choice>>
    ItemSelected --> choice_funds : Evaluate Balance
    choice_funds --> Dispensing : Balance Sufficient
    choice_funds --> AcceptingMoney : Balance Insufficient
    Dispensing --> Idle : Exact Amount Paid
`,
    ABP: `
stateDiagram-v2
    [*] --> Sender
    state "Sender State" as Sender {
        [*] --> Wait0
        Wait0 --> Send0 : Send Packet 0
        Send0 --> WaitAck0 : Wait ACK 0
        WaitAck0 --> Wait1 : Receive ACK 0
        WaitAck0 --> Send0 : Timeout 0
        Wait1 --> Send1 : Send Packet 1
        Send1 --> WaitAck1 : Wait ACK 1
        WaitAck1 --> Wait0 : Receive ACK 1
        WaitAck1 --> Send1 : Timeout 1
    }
`,
  };

  for (const [name, mmd] of Object.entries(models)) {
    const src = dpp.mermaidToDpp(mmd, { modelName: name });
    assert.equal(dpp.compileDpp(src).ok, true, `${name} should compile`);
    assert.equal(dpp.proveDpp(src, { timeoutMs: 10000 }).result, 'PROVED', `${name} should prove`);
  }
});

test('classic research models in XState v5 (including setup() named guards/actions & reserved var names) convert to .dpp and prove PROVED', () => {
  const elevator = createMachine({
    id: 'Elevator',
    initial: 'Idle',
    context: { floor: 1, doorOpen: false },
    meta: { invariant: 'floor >= 1 && floor <= 5' },
    states: {
      Idle: {
        entry: assign({ doorOpen: false }),
        on: {
          CALL_UP: { target: 'Moving', guard: ({ context }) => context.floor < 5, actions: assign({ floor: ({ context }) => context.floor + 1 }) },
          CALL_DOWN: { target: 'Moving', guard: ({ context }) => context.floor > 1, actions: assign({ floor: ({ context }) => context.floor - 1 }) },
        },
      },
      Moving: {
        initial: 'Accelerating',
        states: {
          Accelerating: { on: { AT_SPEED: 'Cruising' } },
          Cruising: { on: { ARRIVED: '#Elevator.DoorsOpen' } },
        },
      },
      DoorsOpen: {
        entry: assign({ doorOpen: true }),
        meta: { invariant: 'doorOpen' },
        after: { 3000: 'Idle' },
        on: { CLOSE_BTN: 'Idle' },
      },
    },
  });

  const abp = setup({
    guards: { canRetry: ({ context }) => context.retries < 3 },
    actions: {
      incRetry: assign({ retries: ({ context }) => context.retries + 1 }),
      resetRetry: assign({ retries: 0 }),
      flipBit: assign({ bit: ({ context }) => 1 - context.bit }),
    },
  }).createMachine({
    id: 'AlternatingBit',
    initial: 'WaitSend',
    context: { bit: 0, retries: 0 },
    meta: { invariant: 'retries >= 0 && retries <= 3 && bit >= 0 && bit <= 1' },
    states: {
      WaitSend: { on: { SEND: { target: 'WaitAck', actions: 'resetRetry' } } },
      WaitAck: {
        on: {
          ACK_OK: { target: 'WaitSend', actions: ['resetRetry', 'flipBit'] },
          TIMEOUT: { target: 'WaitAck', guard: 'canRetry', actions: 'incRetry' },
          GIVE_UP: { target: 'WaitSend', actions: 'resetRetry' },
        },
      },
    },
  });

  for (const m of [elevator, abp]) {
    assert.equal(xstate.proveXState(m, { timeoutMs: 10000 }).result, 'PROVED');
    const src = xstate.xstateToDpp(m);
    assert.equal(dpp.compileDpp(src).ok, true);
    assert.equal(dpp.proveDpp(src, { timeoutMs: 10000 }).result, 'PROVED');
  }
});

test('GitHub corpus regressions: auto loopOf, Mermaid reserved words, XState sanitization & NOT_SUPPORTED', () => {
  // 1. Unlabeled Mermaid cycle triggers NON_PROGRESS_LOOP cleanly (previously crashed with loopOf is not defined)
  const cycleMmd = 'stateDiagram-v2\n  [*] --> A\n  A --> B\n  B --> A\n';
  const cycleSrc = dpp.mermaidToDpp(cycleMmd, { modelName: 'CycleCheck' });
  assert.equal(dpp.compileDpp(cycleSrc).ok, true);
  const cycleRes = dpp.proveDpp(cycleSrc, { timeoutMs: 5000, skipOverflow: true });
  assert.equal(cycleRes.result, 'FAILS');
  assert.equal(cycleRes.code, 'NON_PROGRESS_LOOP');

  // 2. Mermaid reserved words (start, state, for) are escaped cleanly
  const reservedMmd = 'stateDiagram-v2\n  [*] --> start\n  start --> state : start\n  state --> for : for\n';
  const reservedSrc = dpp.mermaidToDpp(reservedMmd, { modelName: 'ReservedCheck' });
  assert.equal(dpp.compileDpp(reservedSrc).ok, true);
  assert.equal(dpp.proveDpp(reservedSrc, { timeoutMs: 5000, skipOverflow: true }).result, 'PROVED');

  // 3. XState xstateToDpp sanitizes "/" and "-" in state/event names and handles non-string id
  const slashMachine = {
    id: { expr: 'dynamic' },
    initial: 'step-1',
    states: {
      'step-1': { on: { 'nav/next': 'step-2' } },
      'step-2': { on: { 'nav/back': 'step-1' } },
    },
  };
  const slashRes = xstate.proveXState(slashMachine, { timeoutMs: 5000 });
  assert.equal(slashRes.result, 'PROVED');
  const slashDpp = xstate.xstateToDpp(slashMachine);
  assert.equal(dpp.compileDpp(slashDpp).ok, true);

  // 4. Unsupported assign RHS and missing/invalid initial return NOT_SUPPORTED instead of throwing
  const badAssign = {
    id: 'BadAssign',
    initial: 'idle',
    context: { count: 0 },
    states: {
      idle: { on: { INC: { target: 'idle', actions: { type: 'assign', assignment: { count: { __expr: 'fn()' } } } } } },
    },
  };
  assert.equal(xstate.proveXState(badAssign).result, 'NOT_SUPPORTED');

  const badInitial = {
    id: 'BadInit',
    initial: 'nonExistent',
    states: { idle: {} },
  };
  assert.equal(xstate.proveXState(badInitial).result, 'NOT_SUPPORTED');

  // 5. Unresolved external named guard returns NOT_SUPPORTED instead of throwing
  const unresolvedGuard = {
    id: 'ExternalGuard',
    initial: 'idle',
    states: { idle: { on: { GO: { target: 'done', guard: 'isOk' } } }, done: {} },
  };
  assert.equal(xstate.proveXState(unresolvedGuard).result, 'NOT_SUPPORTED');
});

test('Ecosystem goals: proveDppAsync, dppToXState (--to-xstate), XState string context, dppToSvg (--to-svg)', async () => {
  const fs = require('node:fs');
  const path = require('node:path');
  const { runCli } = require('../packages/cli/src/cli.cjs');

  // 1. proveDppAsync with async onStuck hook
  const samplePath = path.join(__dirname, '..', 'examples', 'ai-agent-approval.dpp');
  const sampleSrc = fs.readFileSync(samplePath, 'utf8');
  const asyncRes = await dpp.proveDppAsync(sampleSrc, {
    timeoutMs: 10000,
    async onStuck() { return []; },
  });
  assert.equal(asyncRes.result, 'PROVED');

  // 2. .dpp -> XState v5 bridge (API + CLI --to-xstate)
  const xsCode = dpp.dppToXState(sampleSrc);
  assert.match(xsCode, /createMachine\(/);
  assert.match(xsCode, /id: "AIAgentApproval"/);
  assert.match(xsCode, /AwaitingHuman/);
  assert.match(xsCode, /context\["approved"\] = false;/);
  assert.match(xsCode, /30000:/);
  let cliXsOut = '';
  const xsExit = runCli([samplePath, '--to-xstate'], { stdout: { write: (s) => { cliXsOut += s; } }, stderr: { write() {} } });
  assert.equal(xsExit, 0);
  assert.match(cliXsOut, /createMachine\(/);

  // 3. XState finite string context + string guard & assign
  const strMachine = {
    id: 'ThemeSwitcher',
    initial: 'Light',
    context: { mode: 'light', clicks: 0 },
    meta: { invariant: 'clicks >= 0 && clicks <= 5' },
    states: {
      Light: {
        on: {
          TOGGLE: {
            target: 'Dark',
            guard: ({ context }) => context.mode === 'light' && context.clicks < 5,
            actions: xstate.assign({ mode: 'dark', clicks: ({ context }) => context.clicks + 1 }),
          },
        },
      },
      Dark: {
        on: {
          TOGGLE: {
            target: 'Light',
            guard: ({ context }) => context.mode === 'dark',
            actions: xstate.assign({ mode: 'light' }),
          },
        },
      },
    },
  };
  assert.equal(xstate.proveXState(strMachine, { timeoutMs: 10000 }).result, 'PROVED');
  const strDpp = xstate.xstateToDpp(strMachine);
  assert.equal(dpp.compileDpp(strDpp).ok, true);
  assert.equal(dpp.proveDpp(strDpp, { timeoutMs: 10000 }).result, 'PROVED');

  // 4. Standalone SVG export (API + CLI --to-svg)
  const svg = dpp.dppToSvg(sampleSrc);
  assert.match(svg, /^<svg /);
  assert.match(svg, /sp-leaf/);
  assert.match(svg, /sp-edge/);
  let cliSvgOut = '';
  const svgExit = runCli([samplePath, '--to-svg'], { stdout: { write: (s) => { cliSvgOut += s; } }, stderr: { write() {} } });
  assert.equal(svgExit, 0);
  assert.match(cliSvgOut, /^<svg /);

  // 5. XState abstractEffects mode (invoke + object context + side effects) & int/real promotion + dot-key sanitization
  const realWorldMachine = {
    id: 'Timer.Widget',
    initial: 'Idle',
    context: { elapsed: 0, interval: 0.1, metaObj: { a: 1 } },
    states: {
      Idle: { on: { START: 'Running' } },
      Running: {
        invoke: { src: 'fetchData', onDone: 'Done', onError: 'Idle' },
        on: {
          TICK: {
            target: 'Running',
            actions: [
              'logSideEffect',
              xstate.assign({ elapsed: ({ context }) => context.elapsed + context.interval }),
            ],
          },
        },
      },
      Done: {},
    },
  };
  assert.equal(xstate.proveXState(realWorldMachine).result, 'NOT_SUPPORTED');
  const absRes = xstate.proveXState(realWorldMachine, { abstractEffects: true, timeoutMs: 5000, skipOverflow: true });
  assert.equal(absRes.result, 'UNKNOWN');
  assert.equal(absRes.abstractResult.result, 'PROVED_EXACT_REALS');
  const absDpp = xstate.xstateToDpp(realWorldMachine, { abstractEffects: true });
  assert.equal(dpp.compileDpp(absDpp).ok, true);
  assert.equal(dpp.proveDpp(absDpp, { timeoutMs: 5000, skipOverflow: true }).result, 'PROVED_EXACT_REALS');
});

# Verify an XState v5 machine

[日本語](xstate-v5.md) · [Guides](index.en.md) · [Scope](compatibility.en.md)

## Inspect before executing

From the repository root, run these commands only on trusted sources. The first checks the candidate list without executing the machine. The second runs the machine with the supplied predicate.

~~~sh
node packages/cli/bin/stateprove.cjs inspect examples/project
node packages/cli/bin/stateprove.cjs verify examples/xstate-finite.ts --property 'currency == "JPY"'
~~~

Expect EXHAUSTED for the inferred PAY and CANCEL inputs. Inspect inferred.events to check the domain. Use [strict CI and comparison](ci.en.md) for a directory of machines.

## Replay a failing XState v5 assignment

Run this from the repository root after installation. Actor replay executes actions. Use trusted models with external writes replaced by test doubles.

```js
const { createMachine, assign } = require('xstate');
const { proveXState } = require('@stateprove/xstate');

const machine = createMachine({
  id: 'Swap',
  initial: 'Ready',
  context: { a: 1, b: 2 },
  states: {
    Ready: {
      on: {
        GO: {
          target: 'Done',
          actions: assign({
            a: ({ context }) => context.b,
            b: ({ context }) => context.a,
          }),
        },
      },
    },
    Done: { meta: { invariant: 'a == b' } },
  },
});

const result = proveXState(machine, { replayOnActor: true });
console.log(result.result, result.actorReplay?.code);
console.log(result.actorReplay?.trace.at(-1)?.snapshot.variables);
```

All fields in one assign read the same pre-transition context. After GO, a is 2 and b is 1. Expect FAILS and INVARIANT_VIOLATION.

`replayOnActor` is off by default. To enable it, pass the return value of `createMachine` or `setup(...).createMachine`. It also works with `proveXStateAsync`. When a counterexample is found, a real actor is started for its steps and stopped at the end. Actions run too, so replace external writes with test implementations.

`result.result` is the verdict of the model. To confirm an invariant violation on the real actor, check that `actorReplay.code` is `INVARIANT_VIOLATION` and inspect the events, reached states and variables in `trace`.

## Explore with given XState event values

This uses the pure transition API of XState 5.33.5. The example limits the payment amount to 1 and 2 and checks the path to a completed order and termination.

```bash
node packages/cli/bin/stateprove.cjs examples/xstate-order.cjs --explore examples/xstate-order.json
node packages/cli/bin/stateprove.cjs examples/xstate-order.cjs --explore examples/xstate-order.json --property 'paid <= 3'
```

The second command returns a counterexample where paying 2 twice makes paid 4. The CLI returns 0 when the exploration completes or reaches the target, 1 for a violation or an unreachable target, and 2 for an inconclusive result or an input error.

```js
const { exploreXState } = require('@stateprove/xstate');
const order = require('./examples/xstate-order.cjs');
const result = exploreXState(order, {
  events: [{ type: 'PAY', amount: 1 }, { type: 'PAY', amount: 2 }, { type: 'FINISH' }],
  invariant: snapshot => snapshot.context.paid <= 3,
  target: 'complete',
  checkTermination: true,
  maxStates: 10000,
  timeoutMs: 5000,
});
console.log(result.code, result.trace, result.witness);
```

- The verdict covers only the given events and initial input. State the conditions to check explicitly. Exploration does not apply meta.invariant automatically.
- The search is breadth-first. The path to the target is recorded in witness and the violating path in trace. REACHED means the target was reached and EXHAUSTED that the exploration completed. When the target is not reached, code is TARGET_UNREACHABLE. Hitting a limit gives UNKNOWN.
- checkDeadlock looks for unfinished states with no enabled event. checkTermination also looks for cycles that can repeat on enabled external events. cycleStart is where the cycle starts in trace. No fairness is assumed.
- Parallel states are supported. context must be a plain object and can hold nested objects, arrays, null, strings, booleans and safe integers. Use pure, deterministic and terminating functions. The time limit is checked between transitions. An invoke without given outcomes, or an unsupported external effect, gives an inconclusive result.

### Check automatic transitions, completion and history

```bash
node packages/cli/bin/stateprove.cjs examples/xstate-completion.cjs --explore examples/xstate-completion.json
```

In this example, when both the ACCEPT event and the review finishing after 100 ms have happened, onDone of the parallel state fires and the machine moves from approved to complete by always. The witness is the initial state and three operations, and the elapsed time on the real actor is 100 ms.

- exploreXState checks the machine after XState settles following initialization, an event or a time step. approved, which is passed only momentarily, is not observed by target or invariant.
- maxMicrosteps limits the iterations of XState's internal processing. The default is 1000. A smaller maxIterations of the machine takes precedence. Reaching the limit gives UNKNOWN / MICROSTEP_LIMIT, which can also happen for long finite transition sequences. This needs an XState version with maxIterations (checked with 5.33.5).
- Shallow and deep history are supported. The same state and variables with a different return target are explored separately. history in trace and witness maps history node IDs to the saved state node IDs, and replay checks it too.
- The scope is the finite exploration API and the CLI's --explore.

### What an exploration result covers

`coverage.exhaustive` in the API and the CLI is true only when the exploration completed for the given inputs, events,
response candidates and time step. It is false when the target is reached early or a counterexample is found.
`properties` lists the checked items, `eventCount` the event candidates including different data,
`eventTypes` their kinds, and `invocations` the candidates, possible missing response and delay of each service.
`assumptions` are the assumptions of the model and `inconclusiveReason` is the reason for UNKNOWN.
`replay: "matched"` means the returned path was replayed successfully, not that every path was checked on a real actor.

Event names starting with `xstate.` are reserved for external input of the exploration. The final `output` is part of state identity and of the replay check.

### Generate exploration inputs from TypeScript

```sh
node packages/cli/bin/stateprove.cjs verify examples/xstate-finite.ts
node packages/cli/bin/stateprove.cjs verify examples/xstate-typed.ts --trace-html > sampled.html
```

`verify` enumerates literal unions, enums, booleans, optional fields, object intersections and combinations of finite tuples
from EventFrom of a trusted TypeScript machine, type-checks the generated JSON again,
and then checks for deadlocks and unreached states. It shows the declared type of context and uses the initial value from the machine
definition. It does not enumerate arbitrary initial context values.
`--property` adds an invariant.

Up to 512 candidates and nesting depth 5 are used. For wide number and string types, constants in comparisons in the file
and the integers next to them are sampled. A result limited to the candidates is kept in sampledCode,
and safety or deadlock for all values is not concluded: the result is UNKNOWN (exit code 2).
An invariant violation that was actually reproduced is FAILS. When you need variable-length arrays, recursive types, machine input or asynchronous
outcome candidates, give them explicitly with `--explore`.

### Check a project

`node packages/cli/bin/stateprove.cjs verify examples/project` recursively finds .ts / .mts files in a trusted directory
that call createMachine or provide and have a default export, and runs each candidate. Check what will run before you use it.
Dependencies, dist and declaration files are skipped, and other sources are listed under skipped. Files with only named exports
and re-exports are not detected automatically. The result covers only the detected machines.
inferred.locations records the source positions of import, guard, invoke, after, assign and similar constructs, and
observedRanges the minimum and maximum of integers directly under context that were observed during exploration.

[Explore asynchronous work and time](xstate-async.en.md) · [Inspect a saved counterexample](traces.en.md)

## Explore effects and inspect traces

Run `node packages/cli/bin/stateprove.cjs examples/xstate-typed.ts --explore examples/xstate-typed.json --trace-html > trace.html` to inspect a local timeline. Keep trace data private. For timers and promises supply finite delays and modeled outcomes. Replay only checks the selected path. See the [timeout example](../examples/xstate-timeout.cjs) and [event definitions](../examples/xstate-timeout.json).

## Functions supported by static verification

Use synchronous guards and assignments with an expression body or a single return statement.
Aliases such as `({ context: c }) => c.count === 0` are supported.
Place any `...context` spread first in the returned assignment object.
Captured variables, calls, parameter defaults and loose equality (`==`) are unsupported in callbacks.
String invariants still accept `==`.

Run `node benchmarks/xstate/fuzz/static.cjs 300 12345` from the repository to compare static results with live actors for generated initial values. The arguments set the case count and seed.

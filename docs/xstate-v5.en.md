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

## Explore effects and inspect traces

Run `node packages/cli/bin/stateprove.cjs examples/xstate-typed.ts --explore examples/xstate-typed.json --trace-html > trace.html` to inspect a local timeline. Keep trace data private. For timers and promises supply finite delays and modeled outcomes. Replay only checks the selected path. See the [timeout example](../examples/xstate-timeout.cjs) and [event definitions](../examples/xstate-timeout.json).

## Functions supported by static verification

Use synchronous guards and assignments with an expression body or a single return statement.
Aliases such as `({ context: c }) => c.count === 0` are supported.
Place any `...context` spread first in the returned assignment object.
Captured variables, calls, parameter defaults and loose equality (`==`) are unsupported in callbacks.
String invariants still accept `==`.

Run `node benchmarks/xstate/fuzz/static.cjs 300 12345` from the repository to compare static results with live actors for generated initial values. The arguments set the case count and seed.

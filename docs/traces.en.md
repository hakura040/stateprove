# Diagnose, save and replay a counterexample

[日本語](traces.md) · [Guides](index.en.md) · [Install](../README.md#run-from-source) · [Scope](compatibility.en.md)

## TypeScript and the HTML timeline

```sh
node packages/cli/bin/stateprove.cjs examples/xstate-typed.ts --explore examples/xstate-typed.json --trace-html > trace.html
node packages/cli/bin/stateprove.cjs examples/xstate-actors.cjs --explore examples/xstate-actors.json --actor-system --trace-html > actors.html
npm run bench:xstate -- 15
```

The CLI loads the default export of a `.ts` file as the machine and type-checks the JSON event array against
XState's `EventFrom<typeof machine>` at compile time.
A machine without types gives weaker constraints on the events. Event coverage is not checked.
The nearest tsconfig.json is read and the type check runs with strict and strictNullChecks.
Local .ts / .mts files and paths aliases are resolved, and ES module syntax is converted to CommonJS
in memory. Top-level await and ESM-only dependencies that need asynchronous loading are not supported.
The module really runs, so use trusted files only.

`--trace-html` prints a single HTML file to standard output instead of JSON.
Open a step to see its event, context, output, child actors and delivery order.
A counterexample is shown first. Without one, the path to the target is shown. The file contains input data, so review it before sharing.
The exit codes are the same as for JSON: 1 for a counterexample or an unreachable target, 2 for an inconclusive result or an input error.

The benchmark warms up a counter, seven parallel regions, weak fairness, a response-time range and parent-child messages once each,
then records the median and p95 (ms) over the given number of runs. It also checks that the verdicts and the numbers of states and transitions
are reproducible. Cases with path replay include the replay time.

## Diagnose the checked conditions

`warnings` in the result is shown by the API, the CLI and the HTML. A state name in a liveness property that does not exist
gives `UNKNOWN_STATE_REFERENCE` and UNKNOWN. The existing target check keeps its
reachability verdict and warns with the same code about undeclared state names.
Only when the exploration is complete, unreached sources are reported as `UNREACHABLE_TRIGGER`, properties that therefore never
raised a request as `VACUOUS_PROPERTY`, and kinds of external input that were never accepted as
`UNUSED_EVENT`. The scope is the stable states and the given input candidates.

## Shorten and explain a counterexample

Add `minimize: true` to the options of `exploreXState` and `--explore`. For the termination check
it searches for shorter cycles, and it removes contiguous unnecessary segments from the counterexample.
Each candidate is replayed on a real actor to confirm the conditions of the original violation code and the remaining steps.
Shortening has time and search limits and does not guarantee the globally shortest path.
For a saved counterexample, use `minimizeCounterexample(machine, result, options)` and pass the original
options, including functions. Synchronous actor systems, mailboxes and batched properties are out of scope.

`explain: true` shows differences without shortening. The JSON analysis and the HTML record
the trigger of each transition, the elapsed time, and the changed context paths with their values before and after.
These are material for investigation and do not establish the root cause in the source code.

## A checkout app and the development environment

```sh
node examples/checkout/session.cjs SUBMIT GATEWAY_FAIL SUBMIT GATEWAY_OK REFUND
node examples/checkout/session.cjs SUBMIT 5000 GATEWAY_OK
npm run check:checkout
node packages/cli/bin/stateprove.cjs examples/checkout/machine.cjs --explore examples/checkout/machine.json --junit
node packages/cli/bin/stateprove.cjs verify examples/xstate-finite.ts --sarif
```

The offline checkout app and the exploration use the same machine. Numbers are elapsed milliseconds.
No external payment service is contacted. For a valid and an invalid card, the actor's state, charge status and attempt count are compared with the existing
`examples/payment-checkout.dpp`.
Five event kinds and time steps of one second are covered, and the continuation from the same DPP state, variables and remaining time
is explored once. Double charges, the retry limit and termination are checked separately.

In the VS Code extension, open a saved machine in a trusted workspace and run
"Stateprove: Verify Trusted XState Machine". A JSON file with the same name supplies the settings;
otherwise they are inferred from the TypeScript. The machine runs, so use it only on trusted code. CI compares the payment model
and checks the type inference sample, and stores JUnit XML for each Node version.

When several temporal properties are checked together, the clock always advances by timeStepMs whether or not events are unused. AX, EX and X count transitions by external input or responses as one step too. A single check can disable skipping of idle time with `skipIdleTime: false`.

## Replay a saved counterexample in another process

Run each command separately from a trusted checkout after npm ci. Use a fresh output path.

```sh
node packages/cli/bin/stateprove.cjs examples/xstate-request.cjs --explore examples/xstate-request.json --trace-bundle > trace.json
node packages/cli/bin/stateprove.cjs verify-trace examples/xstate-request.cjs trace.json
```

The first command saves the counterexample and exits 1 when it finds one. The second exits 0 when the replay succeeds, 1 on a mismatch and
2 on an input error. It does not explore again: it compares the real actor's clock, firings, inputs and cycle conditions.
The SHA-256 digests detect changes to the single machine file and the saved settings and path. They are not a signature, and
dependencies are not covered. Use the same trusted dependencies, and handle the input data with care.

In a batched check, a response property whose trigger never holds returns VACUOUS_PROPERTY with the property's name,
and a property that was not evaluated returns UNCHECKED_PROPERTY. When the exploration is complete, for branches on explicit external events,
it reports guards that were evaluated but never passed (NEVER_ENABLED_GUARD), candidates always hidden by an earlier branch
(SHADOWED_TRANSITION), other branches never chosen (UNREACHABLE_BRANCH), and declared events missing from the input candidates
(INCOMPLETE_EVENT_DOMAIN).
These are observations within the given inputs. Wildcards and internal events are not counted as branches.

## Exploration coverage

`coverage.report` of `exploreXState` and the CLI's `--trace-html` show the share of declared states reached,
of explicit external event branches chosen, of guards evaluated, of input kinds accepted, and of properties decided.
The input kinds are the union of the declared and given candidates. Internal events and wildcards are not
counted as branches. An evaluated guard does not mean both outcomes were covered. Violations count as decided.
In the HTML, state labels are green when reached, red for the state of an invariant violation, yellow when unconfirmed and grey when unreached within the explored scope.

Keep a failing regression example alongside the fixed model and [check both in CI](ci.en.md).

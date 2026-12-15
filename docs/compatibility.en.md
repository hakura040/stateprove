# Inputs and guarantees

[Guides](index.en.md)

[日本語](compatibility.md) · [CLI](cli.en.md) · [CI](ci.en.md)

| Input | Entry | Scope |
|---|---|---|
| DPP 1.0 | model.dpp --strict-ci | Supported invariant proofs, integer safety and certificate checks |
| XState v5 (5.33.5) | verify | Default exports, inferred finite events, deadlocks and supplied predicates |
| XState v6 (6.0.0-beta.12) | v6 | Finite exploration and replay of trusted single and multi-actor configurations |
| TypeScript 5.9 v6 models | ts | Static proofs for a pure integer and branching subset |

## Library extensions

See the [adapter](../packages/xstate/README.md) for v5 proveXState and replay. In v6.cjs, exploreSystem uses systemTransition. CTL, LTL, fairness and partial reduction of delivery orders are [library APIs](xstate-v6.en.md). See the [static subset](typescript-v6.en.md) for ts.

## Interpret results

PROVED holds for the model under its assumptions. EXHAUSTED covers the configured inputs and time horizon. UNKNOWN is unresolved. Replay checks one trace. External services, omitted inputs and equality of captured values remain outside this guarantee. Comparison does not decide logical implication.

## One XState command (source checkout)

Run from the repository root after npm ci. These commands require @stateprove/cli 0.2.0 or later.

~~~sh
node packages/cli/bin/stateprove.cjs xstate examples/check/payment-v5.cjs --actor
node packages/cli/bin/stateprove.cjs xstate examples/v6/payment.cjs --actor
node packages/cli/bin/stateprove.cjs xstate examples/check/payment-v5.json --prove
node packages/cli/bin/stateprove.cjs xstate examples/check/payment.ts --prove
node packages/cli/bin/stateprove.cjs xstate examples/ts/stock-bug.ts --prove --actor
~~~

- For finite exploration on v5 and v6, export `module.exports = { runtime, model, options }` from CJS. Supply the XState runtime, the machine and options containing events and a boolean invariant function. EXHAUSTED covers only the declared event domain and assumptions.
- Loading CJS executes code. Use trusted files only. With --actor, counterexamples run on a live actor and may trigger side effects. Check confirmation.mode for ACTOR. Mismatches return UNKNOWN. A v6 system needs actorInvariant and replay may be unavailable for multiple actors or external responses. The existing v6 command also accepts --actor.
- Use --prove for supported v5 JSON with meta.invariant or v6 TypeScript with named machine and invariant exports. PROVED covers arbitrarily many transitions under the model assumptions. It does not establish equivalence to a separate CJS file or safety of arbitrary JavaScript. Adding --actor to TypeScript executes trusted code on a counterexample. The last example intentionally fails on the fourth TAKE (exit 1).

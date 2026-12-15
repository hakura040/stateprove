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

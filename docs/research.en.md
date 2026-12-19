# Research guide

[日本語](research.md) · [Proof catalog](../research/lean/) · [Citation](../CITATION.cff)

Run `npm ci` at the repository root with Node.js 22. Start with the
[typed API example](../tests/research-types.ts) and the [core types](../packages/core/index.d.ts).

| Experiment | Interface |
| --- | --- |
| Supply a custom transition system and replay engine | `prove` or `proveAsync` with `TransitionSystemIR` and `StepEngineFactory` |
| Suggest invariant candidates after an inconclusive round | `proveDppAsync` or `proveXStateAsync` with `candidates`, `onStuck(report, {round, candidates})` and `maxOnStuckRounds` |
| Measure search strategies | `ablation` controls ICE, widening, interpolation and acceleration. Compare telemetry under identical budgets. Missing counters are null. |
| Compare external solvers | Export CHC or SMT-LIB via `--export-chc` or `--export-smt2`. Record the solver version, inputs and timeouts. |
| Inspect evidence | `--verify-cert --json` reports recorded checks. `--emit-lean` emits a certificate. `--certify-lean` requires Lean. |

## Reproduce an experiment

```sh
npm run check:research
node packages/cli/bin/stateprove.cjs benchmarks/smt-unsat/models/Steps.dpp --ablation no-ice --json-trace
node packages/cli/bin/stateprove.cjs benchmarks/smt-unsat/models/Steps.dpp --export-chc > steps.smt2
node packages/cli/bin/stateprove.cjs examples/payment-checkout.dpp --verify-cert --json
node packages/cli/bin/stateprove.cjs examples/payment-checkout.dpp --emit-lean --lean-out Cert.lean
```

Keep UNKNOWN separate from failures and proofs. Record the commit, Node version, machine, budgets and raw outputs.

## Check the Lean files

Install elan, then run the following from the repository root.

```sh
elan toolchain install leanprover/lean4:v4.19.0
elan toolchain install leanprover/lean4:v4.25.0
npm run check:lean
```

The script checks 17 files with 4.19.0, three SMT modules with 4.25.0 and a generated SMT replay.
Read the [implementation map](../research/lean/implementation.md) before interpreting results.
Theorems apply under their Lean hypotheses. JavaScript parsing, encoding and implementation equivalence remain separate obligations.
Redistribution rights for the 19 upstream files still require confirmation.

## Binary64 interval induction

From a checkout with the new API, pass a DPP source string to the following function.
~~~js
const { proveDpp } = require('@stateprove/dpp');
function inspectBounds(source) {
  const result = proveDpp(source, { binary64Box: true });
  if (result.realInterval?.method === 'inductive-box') {
    console.log(result.realInterval.bounds, result.realInterval.writes);
  }
  return result;
}
~~~

The option is off by default. After an exact-real proof with integer overflow
excluded, the checker intersects the bounds of every state into a single
invariant. It checks initial values and each guarded write independently.
Each arithmetic node uses JavaScript rounding, including intermediate results.
A successful check reports PROVED with CERTIFIED_BINARY64. This is a built-in
check. The exact-real certificate alone does not establish the binary64 result.

Use one real assignment per transition, inclusive bounds joined by AND, and
finite +, -, *, / expressions. Integer inputs may be converted with to_real.
A possible zero divisor, unbounded intermediate overflow, unsupported function
or inconclusive interval falls back to the existing verifier. Setting
binary64 or realInterval to false disables this check. The async API uses the same option.

[Results and reproduction for 27 models](../benchmarks/binary64-intervals.md)

# Prove integer invariants directly from TypeScript

[Guides](index.en.md)

The CLI accepts `.ts` and the `.ts.txt` examples from `init`. Use `ts --help` or `ts model.ts --json`. The machine and invariant fingerprints allow compare to flag changes. Review changes manually, including equivalent rewrites. [CLI](cli.en.md)

**English** · [日本語](typescript-v6.md) · [Installation](../README.en.md#run-from-source) · [Finite exploration](xstate-v6.en.md)

This experimental Node entry point targets TypeScript 5.9.3 and the xstate-v6 alias for XState 6.0.0-beta.12. The existing v5 verify command remains available. Use a checkout for unreleased features. External API consumers need @stateprove/xstate and TypeScript 5.9 in the same environment.

~~~sh
npm ci
npm run check:ts
node packages/cli/bin/stateprove.cjs ts examples/ts/stock.ts
node packages/cli/bin/stateprove.cjs ts examples/ts/stock-bug.ts
~~~

The last command intentionally exits with 1. The ts command reads the source statically and does not import it or start an actor. Type-check separately with tsc. The check:ts script type-checks both examples in strict mode, then executes trusted fixtures.

## Read the result

The [buggy model](../examples/ts/stock-bug.ts) permits TAKE at zero. Starting at three, the fourth TAKE reaches −1. The [fix](../examples/ts/stock.ts) requires context.units > 0 and leaves the invariant unchanged.

|Exit|JSON result|Meaning|
|---|---|---|
|0|PROVED|The invariant and safe-integer bounds for arithmetic have been proved for the generated model.|
|1|FAILS|An invariant or safe-integer check failed. The replay field contains IR operations.|
|2|UNKNOWN|Unsupported syntax, an incomplete proof or unresolved numeric safety. Do not count this as success.|

The property must hold initially and after every event for arbitrary finite sequences of declared events. Unhandled events leave state unchanged. Check line and column (one-based) for syntax diagnostics.

## Accepted subset

1. Begin with `import { createMachine } from 'xstate-v6';`. Export const machine, then const invariant. Extra top-level statements and named helpers are unsupported. Type annotations do not supply proof assumptions.
2. Use a flat machine with optional id and required initial, context and states. Names start with an ASCII letter and continue with letters, digits or underscores. Avoid Object.prototype names. Initialize every field with a decimal safe integer. Negative zero is treated as zero. Strings as data, floating-point arithmetic, bit operations and object identity are unsupported.
3. Each handler under on is a synchronous arrow taking `({ context })`. Return a static target, a complete context object, or both. Omit context to keep all fields. Every assignment reads the previous snapshot, even when two fields swap. Event data, nested states, concurrent actors, timers, invoke and I/O are outside this subset.
4. Use leading const declarations, if/else, return, conditional expressions, integer addition and subtraction, integer comparisons including === and !==, and boolean &&, || and !. Limits are 128 paths per function, 1,000 SSA operations overall and 1,024 expanded nodes per expression. Use a valid v6 model and test it against the runtime too.

## Confirm a counterexample

~~~js
const api = require('@stateprove/xstate/typescript.cjs');
const source = require('node:fs').readFileSync('examples/ts/stock-bug.ts', 'utf8');
const result = api.prove(source, { timeoutMs: 5000 });
if (result.result === 'FAILS') {
  console.log(api.replayTrusted(source, require('xstate-v6'), result));
}
~~~

**Only pass trusted input to replayTrusted.** It transpiles and runs the original code with your permissions. A fresh actor must match the IR state and variables before failure and exhibit the violation at the end. Intermediate overflow can disappear from the final snapshot. NOT_OBSERVABLE_ON_ACTOR means the actor did not confirm it. JavaScript does not throw merely because a value leaves the safe range.

compile produces TransitionSystemIR. proveMath exposes the low-level engine result, which can establish an integer invariant while leaving numeric safety unresolved. Use prove or ts for CI. Concrete search handles short failures and the shared IC3ia engine proves invariants. timeoutMs is a search budget, not a hard process deadline.

## Compare the approaches

Run `npm run demo:ts` for the [comparison](../benchmarks/v6-typescript.cjs). Direct exploration checks nonnegative stock at depth 100 with at most 1,000 states. The TypeScript path also checks every supported arithmetic operation for integer safety.

|Input|Direct search|Static TS|
|---|---|---|
|Fixed, stock 3|EXHAUSTED, 4 states|PROVED|
|Off-by-one bug|FAILS|FAILS, actor reaches −1 on step 4|
|Fixed, stock 1,000,000|UNKNOWN, 101 states|PROVED|
|Increment 2⁵³−1|EXHAUSTED, 2 states|FAILS, actor reaches 2⁵³ on step 1|
|Division|UNKNOWN, depth limit|UNKNOWN, unsupported syntax|

At 2⁵³, adding one can round back to the same value. The nonnegativity check alone can therefore exhaust its graph without detecting the precision loss. Timings exclude transpilation for the direct search and actor replay for the static check. They do not establish a general speed advantage.

The [differential check](../benchmarks/v6-typescript-differential.cjs) compares five initial values, six comparison operators and three withdrawal sizes. It checks stock and the first violation for up to ten events in 90 cases. This provides evidence for those cases only.

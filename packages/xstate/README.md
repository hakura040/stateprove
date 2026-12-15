# @stateprove/xstate

Check XState v5 and v6 beta state machines, find counterexamples and replay traces with Stateprove. [Try the inventory demo](https://raw.githack.com/hakura040/stateprove/4280c8bc9c699aab784fe4c55f25800fc2b854c6/packages/playground/index.html?lang=en#demo=stock)

Node.js 20+ · [CLI guide / 利用手順](https://github.com/hakura040/stateprove/blob/main/packages/cli/README.md) · [Limits](https://github.com/hakura040/stateprove/blob/main/docs/compatibility.en.md) · [保証範囲](https://github.com/hakura040/stateprove/blob/main/docs/compatibility.md)

XState v5 machine analyzer, `TransitionSystemIR` / `.dpp 1.0` compiler, and real-actor `StepEngine` adapter for [Stateprove](https://github.com/hakura040/stateprove).

## Features

- Formally verify XState v5 machines (`createMachine` / `setup()`) with `meta.invariant`
- Supports hierarchical states, `after` timers, guarded transition arrays, `assign`, and `and()`/`or()`/`not()` guard combinators
- Optional actor replay checks the reported trace. Isolate side effects before running it.
- Bidirectional conversion between XState v5 and `.dpp 1.0`

## XState v6 beta / XState v6 ベータ版

Use `@stateprove/xstate/v6.cjs` with xstate-v6@npm:xstate@6.0.0-beta.12 for finite
explore/exploreSystem, replay, CTL/LTL, fairness and limited delivery reduction.
Use `@stateprove/xstate/typescript.cjs` with TypeScript 5.9 for static proof of
supported integer models. These entry points are separate from the v5 compiler.
See the [support matrix](https://github.com/hakura040/stateprove/blob/main/docs/compatibility.en.md).

v5 は既定の入口、v6 の有限探索は v6.cjs、TS 静的証明は typescript.cjs です。
探索と実機再生の保証範囲は[対応表](https://github.com/hakura040/stateprove/blob/main/docs/compatibility.md)を参照してください。

## Install

```bash
npm install @stateprove/xstate xstate@5.33.5
```

## Documentation

See the main repository: https://github.com/hakura040/stateprove

## License

Dual-licensed under `MIT OR Apache-2.0`.

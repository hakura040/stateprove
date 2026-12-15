# @stateprove/core

Node.js 20+ · [CLI guide / 利用手順](https://github.com/hakura040/stateprove/blob/main/packages/cli/README.md) · [Limits](https://github.com/hakura040/stateprove/blob/main/docs/compatibility.en.md) · [保証範囲](https://github.com/hakura040/stateprove/blob/main/docs/compatibility.md)

Before publication, install all five matching archives from your distributor or run `npm ci` at the checkout root. Registry commands apply after publication.
公開前は同一版の5配布物またはリポジトリ直下の `npm ci` を使用してください。

JavaScript transition system model checker for [Stateprove](https://github.com/hakura040/stateprove).

## Features

- **IC3ia / PDR**, **Houdini** invariant synthesis, and **Craig interpolation** over `@stateprove/smt`
- Replay checks use a `StepEngine`. Their scope is the encoded model and the supplied engine. Validate against real application behavior separately.
- **53-bit safe integer overflow analysis** (`±(2^53 - 1)`)
- **TransitionSystemIR / StepEngine** contract for plugging in custom state-machine frontends
- Runs in Node.js (`>=20`) and browser Web Workers with zero native/WASM dependencies

## Install

```bash
npm install @stateprove/core
```

## Documentation

See the main repository: https://github.com/hakura040/stateprove

## License

Dual-licensed under `MIT OR Apache-2.0`.

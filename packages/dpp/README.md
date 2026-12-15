# @stateprove/dpp

Node.js 20+ · [CLI guide / 利用手順](https://github.com/hakura040/stateprove/blob/main/packages/cli/README.md) · [Limits](https://github.com/hakura040/stateprove/blob/main/docs/compatibility.en.md) · [保証範囲](https://github.com/hakura040/stateprove/blob/main/docs/compatibility.md)

Before publication, install all five matching archives from your distributor or run `npm ci` at the checkout root. Registry commands apply after publication.
公開前は同一版の5配布物またはリポジトリ直下の `npm ci` を使用してください。

Parser, canonical formatter, diagnostic auto-fixer, V53 step execution core, Mermaid/SCXML/XState bridges, Lean 4 certificate emitter, and formal verifier for `.dpp 1.0` state machines.

## Install

```bash
npm install @stateprove/dpp
```

## Quick Example

```js
const { proveDpp } = require('@stateprove/dpp');

const source = `
language dpp 1.0;

model BoundedCounter {
  var count: int = 0;
  event INC;

  initial Ready;
  state Ready {
    invariant count >= 0 AND count <= 10;
  }

  transition Step from Ready on INC external to Ready priority normal {
    guard count < 10;
    action { count = count + 1; }
  }
}
`;

const result = proveDpp(source);
console.log(result.result, result.overflow?.result); // PROVED NONE
```

## Documentation

- Language specification: https://github.com/hakura040/stateprove/blob/main/docs/dpp-language.md
- Main repository: https://github.com/hakura040/stateprove

## License

Dual-licensed under `MIT OR Apache-2.0`.

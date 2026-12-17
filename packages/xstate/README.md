# @stateprove/xstate

Check XState v5 and v6 beta state machines, find counterexamples and replay traces with Stateprove. [Try the inventory demo](https://hakura040.github.io/stateprove/playground/?lang=en#demo=stock)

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

## Safe integer event fields / イベントの整数引数

Declare required safe integer fields per event in the JavaScript proof API.
Validate inputs at your application boundary. A proof assumes these fields
are always present and satisfy `Number.isSafeInteger`. Never include `type`
or fields shadowing context names. The option does not validate application traffic.

~~~js
const { createMachine, assign } = require('xstate');
const { proveXState } = require('@stateprove/xstate');
const options = { eventParameters: { PAY: ['amount'] } };
const wallet = createMachine({
  initial: 'open',
  context: { balance: 113 },
  meta: { invariant: 'balance >= 0' },
  states: { open: { on: { PAY: {
    guard: ({ context, event }) => event.amount > context.balance + 17,
    actions: assign({ balance: ({ context, event }) => context.balance - event.amount })
  } } } }
});
const report = proveXState(wallet, { ...options, replayOnActor: true });
console.log(report.result, report.replay?.at(-1)?.args, report.actorReplay?.failed);
~~~

The example intentionally allows overdrafts. Replace the guard with
`event.amount > 0 && event.amount <= context.balance` and verify again.
For trusted v6 beta TypeScript machines, destructure `({ context, event })`
in handlers. Pass the same options to `api.prove(source, options)` and
`api.replayTrusted(source, runtime, report, options)` using
`@stateprove/xstate/typescript.cjs`. Actor replay executes application code.

JavaScript API の `eventParameters` でイベントごとに必須の安全な整数フィールドを指定します。
実際の入力値はアプリ側で検査してください。上の例では残高113に対して支払額131で
残高が負になります。修正後は再検証してください。v6 の静的証明と実アクター再生には
同じ指定が必要です。再生は信頼できるコードだけに使用してください。
この指定を使う v5 モデルの DPP 変換には未対応です。DPP ではモデルに
`event PAY(amount: int);` と宣言します。

## XState v5 regression tests / 回帰テスト

Use a trusted, side-effect-isolated XState v5 machine. Save the generated test
beside `machine.cjs` exporting the live machine as `module.exports = { machine }`.
The CLI exits with status 1 when it finds a counterexample. The file is test
source even on that exit status. Use `--emit-vitest` with a `.test.mjs` file
for Vitest, or `--emit-node-test` with a `.test.cjs` file for Node.

~~~sh
npx stateprove machine.cjs --emit-node-test > wallet.test.cjs
node --test wallet.test.cjs
~~~

For the wallet payload example above use the API so the input contract is retained.

~~~js
const { generateActorRegression, xstateToIR } = require('@stateprove/xstate');
const testSource = generateActorRegression(xstateToIR(wallet, options), report);
require('node:fs').writeFileSync('wallet.test.cjs', testSource);
~~~

Run the test on the original first and require an invariant error at the
reported step. Run it again after repairing the transition. A rejected final
dispatch is an allowed repair. A rejected prefix or changed invariant fails
the test. The generated test covers one witness. Rerun proof separately.

実機で実行するため、副作用を分離した信頼できる v5 マシンを使います。
CLI は反例を検出すると終了コード1でテストを出力します。引数付きの場合は
上記の API に同じ options を渡します。生成テストは同じディレクトリの
machine.cjs を読み込みます。別の場所なら環境変数 STATEPROVE_MACHINE に
絶対パスを指定してください。元の違反でテストが失敗することを確認し、
修正後に再実行してください。最終イベントのガードによる拒否は許容しますが、
途中の拒否や不変条件の変更は失敗します。修正後の証明は別途実行してください。

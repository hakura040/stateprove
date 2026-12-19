# XState v5 の検証と反例再生

[English](xstate-v5.en.md) · [ガイド一覧](index.md) · [導入](../README.ja.md#初めての導入) · [保証範囲](compatibility.md)

信頼できるマシンに限定し、決済や通知などの処理はテスト用に置き換えてください。複数ファイルを調べる場合は [CI での検証漏れ防止](ci.md)も参照してください。

## XState v5 の反例を実機で確認する

リポジトリ直下で `npm ci` を実行すると、次の例を Node.js で試せます。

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

1 回の `assign` は全項目で更新前の context を読みます。この例では GO 後に a=2、b=1 となり、`FAILS` と `INVARIANT_VIOLATION` が出ます。複数の `assign` を配列で指定すると、後続の処理は直前の更新結果を読みます。

`replayOnActor` は既定で無効です。有効にする場合は `createMachine` または `setup(...).createMachine` の戻り値を渡します。`proveXStateAsync` でも使えます。反例の手順を取得したときに実際の Actor を起動し、終了時に停止します。アクションも実行されるため、外部への書き込みはテスト用の実装に置き換えてください。

`result.result` はモデルの判定です。実機で不変条件違反を確認するには `actorReplay.code` が `INVARIANT_VIOLATION` であることと、`trace` 内のイベント・到達状態・変数を確認します。

## XState のイベント値を指定して探索する

XState 5.33.5 の pure transition API を使います。次の例では支払い額を 1 と 2 に限定して、注文完了までの経路と終了性を調べます。

```bash
node packages/cli/bin/stateprove.cjs examples/xstate-order.cjs --explore examples/xstate-order.json
node packages/cli/bin/stateprove.cjs examples/xstate-order.cjs --explore examples/xstate-order.json --property 'paid <= 3'
```

2 行目では 2 を 2 回入金すると paid が 4 になる反例を返します。CLI は探索完了・到達で 0、違反・目標到達不能で 1、判定保留・入力エラーで 2 を返します。

```js
const { exploreXState } = require('@stateprove/xstate');
const order = require('./examples/xstate-order.cjs');
const result = exploreXState(order, {
  events: [{ type: 'PAY', amount: 1 }, { type: 'PAY', amount: 2 }, { type: 'FINISH' }],
  invariant: snapshot => snapshot.context.paid <= 3,
  target: 'complete',
  checkTermination: true,
  maxStates: 10000,
  timeoutMs: 5000,
});
console.log(result.code, result.trace, result.witness);
```

- 判定範囲は指定したイベントと初期 input に限定されます。検査する条件は明示してください。探索は meta.invariant を自動適用しません。
- 幅優先で到達経路を witness、違反経路を trace に記録します。REACHED は目標到達、EXHAUSTED は探索完了です。目標に届かなければ code が TARGET_UNREACHABLE になります。上限到達時は UNKNOWN です。
- checkDeadlock は未完了で有効なイベントがない状態を探します。checkTermination はさらに有効な外部イベントで繰り返せる閉路を探します。cycleStart は trace 中の閉路開始位置です。公平性の仮定は置きません。
- 並列状態に対応します。context はプレーンオブジェクトで、入れ子のオブジェクト・配列・null・文字列・真偽値・安全整数を扱えます。純粋で決定的かつ停止する関数を使用してください。時間制限は遷移の間で確認します。結果を指定していない invoke や未対応の外部作用は判定保留になります。

### 自動遷移、完了、履歴を検査する

```bash
node packages/cli/bin/stateprove.cjs examples/xstate-completion.cjs --explore examples/xstate-completion.json
```

この例では、同意イベント ACCEPT と 100 ms 後の審査完了が両方そろうと、並列状態の onDone が発火し、approved から always で complete に進みます。witness は初期状態と 3 操作、実機での経過時間は 100 ms です。

- exploreXState は初期化、イベント、時間進行の後で XState が安定した時点を検査します。途中で一瞬だけ通る approved は target や invariant の観測対象から外れます。
- maxMicrosteps で XState の内部処理の反復上限を指定できます。既定は 1000 で、マシン側の maxIterations が小さい場合はそちらを優先します。上限到達は UNKNOWN / MICROSTEP_LIMIT です。長い有限の遷移列でも上限に達することがあります。実行には maxIterations を備えた XState が必要です（5.33.5 で確認）。
- history の shallow と deep に対応し、同じ状態と変数でも復帰先が違えば別々に探索します。trace と witness の history は履歴ノード ID と保存された状態ノード ID の対応です。実機再生でも照合します。
- 対応範囲は有限探索 API と CLI の --explore です。

### 探索結果の保証範囲

API と CLI の `coverage.exhaustive` は、指定した入力・イベント・応答候補・時間刻みで
探索を完了した場合に限り true です。目標への早期到達や反例発見でも false です。
`properties` は指定した検査項目、`eventCount` はデータ違いを含むイベント候補数、
`eventTypes` は種類、`invocations` は各サービスの候補数・無応答の可能性・遅延を示します。
`assumptions` はモデルの前提、`inconclusiveReason` は UNKNOWN の理由です。
`replay: "matched"` は返された経路の照合成功を示し、全経路の実機検査を意味しません。

探索の外部入力では `xstate.` で始まるイベント名を予約しています。終了時の `output` は状態の識別と再生照合に含めます。

### TypeScript から検証入力を生成

```sh
node packages/cli/bin/stateprove.cjs verify examples/xstate-finite.ts
node packages/cli/bin/stateprove.cjs verify examples/xstate-typed.ts --trace-html > sampled.html
```

`verify` は信頼できる TypeScript マシンの EventFrom からリテラル Union、列挙型、
真偽値、任意フィールド、オブジェクトの交差型、有限タプルの組合せを列挙し、生成した JSON を再度型検査してから
デッドロックと未到達状態を調べます。context の宣言型を表示し、初期値はマシンの
定義を使います。任意の context 初期値を列挙する機能ではありません。
`--property` で不変条件も指定できます。

最大512候補、入れ子は深さ5までです。広い number/string 型ではファイル内の比較式の
定数や整数の前後をサンプルとします。候補に限った探索結果は sampledCode に残し、
全称的な安全性やデッドロックを断定せず UNKNOWN（終了コード2）とします。
実際に再現した不変条件違反は FAILS です。可変長配列・再帰型やマシンの入力・非同期の
結果候補が必要な場合は `--explore` で明示的に指定してください。

### プロジェクト検査

`node packages/cli/bin/stateprove.cjs verify examples/project` は信頼済みのディレクトリから
createMachine または provide 呼び出しと default export のある .ts / .mts を再帰的に検出し、
各候補を実行します。実行対象を確認してから利用してください。依存パッケージ、dist、宣言
ファイルを対象にせず、候補外のソースは skipped に表示します。名前付き export のみの
ファイルや再エクスポートは自動検出しません。結果は検出したマシンの範囲内に限られます。
inferred.locations に import、guard、invoke、after、assign 等のソース位置を、
observedRanges に探索中に観測した context 直下の整数値の最小・最大を記録します。

ローカルのタイムラインは `node packages/cli/bin/stateprove.cjs examples/xstate-typed.ts --explore examples/xstate-typed.json --trace-html > trace.html` で確認できます。トレースには入力データが含まれるため、共有しないでください。

[非同期処理や時間の探索](xstate-async.md) · [保存した反例を調べる](traces.md)

## 静的検証で使える関数

ガードや代入には同期関数を使い、式を直接返すか、ブロック内で一度だけ `return` してください。
`({ context: c }) => c.count === 0` のように別名を付けられます。
関数形式の代入で `...context` を使う場合はオブジェクトの先頭に置きます。
外部変数、関数呼び出し、分割代入の既定値、型変換を伴う `==` は静的検証の対象外です。
文字列で書く不変条件には引き続き `==` を使えます。

開発時には `node benchmarks/xstate/fuzz/static.cjs 300 12345` で、生成した初期値に対する静的判定と実際のアクターの動作を比較できます。引数はケース数と乱数シードです。

## 実行前に確認する

リポジトリ直下で、信頼できるソースだけに次のコマンドを実行します。1行目はマシンを実行せずに候補の一覧を確認します。2行目は指定した条件でマシンを実行します。

~~~sh
node packages/cli/bin/stateprove.cjs inspect examples/project
node packages/cli/bin/stateprove.cjs verify examples/xstate-finite.ts --property 'currency == "JPY"'
~~~

推定した PAY と CANCEL の入力で EXHAUSTED になります。inferred.events で入力の範囲を確認してください。複数のマシンを含むディレクトリには [CI での検証漏れ防止](ci.md) を使います。

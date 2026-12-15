# 入力と保証範囲

[ガイド一覧](index.md)

[English](compatibility.en.md) · [CLI](cli.md) · [CI](ci.md)

| 入力 | 入口 | 確認できること |
|---|---|---|
| DPP 1.0 | model.dpp --strict-ci | 対応する不変条件の証明、安全整数、証明書 |
| XState v5 (5.33.5) | verify | default export、有限イベント推論、デッドロック、指定条件の探索 |
| XState v6 (6.0.0-beta.12) | v6 | 信頼済み設定による単一・複数アクターの有限探索、反例再生 |
| TypeScript 5.9 の v6 記述 | ts | 純粋な整数演算と条件分岐のサブセットを静的に証明 |

## ライブラリでの拡張

v5 の proveXState と実機再生は[利用例](../packages/xstate/README.md)を参照してください。v6.cjs の exploreSystem は systemTransition を使用します。CTL、LTL、公平性、配送順序の一部縮約は[専用API](xstate-v6.md)です。ts の対象構文は[静的解析ガイド](typescript-v6.md)を参照してください。

## 結果の読み方

PROVED はモデルと仮定に対する証明です。EXHAUSTED は設定した入力・時間の範囲での探索完了です。UNKNOWN は未解決です。反例再生はその経路のみを確認します。外部サービス、未指定の入力、閉包内の値の同一性まで保証しません。比較は論理的な強弱を判定しません。

## XState 共通コマンド（ソース版）

リポジトリ直下で npm ci の後に実行します。npm 版は @stateprove/cli 0.2.0 以降で利用できます。

~~~sh
node packages/cli/bin/stateprove.cjs xstate examples/check/payment-v5.cjs --actor
node packages/cli/bin/stateprove.cjs xstate examples/v6/payment.cjs --actor
node packages/cli/bin/stateprove.cjs xstate examples/check/payment-v5.json --prove
node packages/cli/bin/stateprove.cjs xstate examples/check/payment.ts --prove
node packages/cli/bin/stateprove.cjs xstate examples/ts/stock-bug.ts --prove --actor
~~~

- v5・v6 の有限探索は CJS で `module.exports = { runtime, model, options }` を指定します。runtime は XState、model は生成したマシン、options は events と真偽値を返す invariant を含みます。EXHAUSTED は指定したイベントと条件での探索完了です。
- CJS は読み込み時に実行されます。信頼できるファイルだけを使ってください。--actor を付けると反例を実アクターで再生します。副作用が発生し得ます。確認できたときは confirmation.mode が ACTOR、不一致は UNKNOWN です。v6 の system には actorInvariant が必要で、複数アクターや外部応答など再生できないケースがあります。従来の v6 コマンドも --actor に対応します。
- --prove は対応する v5 JSON（meta.invariant が必須）または v6 TypeScript（machine と invariant の名前付きエクスポート）を記号検証します。PROVED はモデルの仮定内で任意の遷移回数について成立することを示します。別ファイルの CJS との等価性や任意の JavaScript の安全性は保証しません。TypeScript で --actor を併用すると、反例時に信頼済みコードを実行します。最後の例は意図的に4回目の TAKE で失敗します（終了値1）。

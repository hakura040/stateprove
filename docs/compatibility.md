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

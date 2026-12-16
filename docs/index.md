# Stateprove の使い方

[MCP で AI が書いた XState を検証](https://hakura040.github.io/stateprove/mcp-ja.html) · [Claude Code / Codex](agents.md)

[トップ](../README.ja.md) · [English](index.en.md)

**[▶ Playgroundで試す（インストール不要）](https://hakura040.github.io/stateprove/playground/?lang=ja#demo=stock)** · [モデル規模と実測値](https://hakura040.github.io/stateprove/capacity-ja.html)

## はじめに

- [在庫のバグを再現する](../README.ja.md#初めての導入) — 4回の注文で在庫が負になる原因を調べます。
- [既存プロジェクトに導入する](install.md) — 手元の npm プロジェクトで使います。
- [対応範囲と保証](compatibility.md) — PROVED、EXHAUSTED、UNKNOWN の違いを確認します。

## ブラウザで試す

開くと自動で検証し、4回目の注文で `FAILS` と表示されます。`guard stock >= 0;` を `guard stock > 0;` に変更し、**形式検証を実行** を押すと `PROVED` になります。

上のリンクは Raw.githack で配信する固定版です。非公開のモデルには、以下のオフライン版をご利用ください。

[Playground の HTML](../packages/playground/index.html) を取得し、保存したファイルをブラウザで開きます。サーバーや npm は不要です。言語を日本語に切り替え、サンプルの「ポンプ制御」を選び、結果画面で反例をたどります。

初期設定では保存しません。**履歴**から下書きと履歴の保存を有効にしたり、編集中の内容、保存データ、現在のURLのモデル部分を消去したりできます。保存をオフにしても既存データは残ります。共有URL、埋め込み、PRレポートにはモデル全文が含まれます。受け取った内容を確認し、自分で検証を開始してください。既に渡したリンク、クリップボード、ブラウザ履歴は消去できません。

## 仕様を書く・検証する

| 入力 | 選ぶ手順 |
|---|---|
| XState v5 | [実機再生](xstate-v5.md) · [Promise・タイマー・アクター](xstate-async.md) |
| XState v6 ベータ版 | [複数アクター・時間・公平性](xstate-v6.md) · [TypeScript の静的証明](typescript-v6.md) |
| DPP | [二重課金の反例を直す](first-proof.md) · [文法と型](dpp-language.md) |
| AI コーディング支援 | [MCP 接続](mcp.md) · [エージェント用スキル](../skills/stateprove-dpp/SKILL.ja.md) |

## 反例を調べる・継続して使う

- [反例の診断・保存・再検証](traces.md)
- [CI での比較と更新](ci.md) · [コマンドと終了値](cli.md)
- [導入時のトラブルと問い合わせ](../packages/cli/README.md#日本語) · [表示言語](localization.md)
- [開発・保守・研究用の資料](../CONTRIBUTING.md)

- [研究者向けAPIとLean証明](research.md)

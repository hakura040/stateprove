# Stateprove

[MCP で AI が書いた XState を検証](https://hakura040.github.io/stateprove/mcp-ja.html) · [Claude Code / Codex](docs/agents.md)

[![npm](https://img.shields.io/npm/v/%40stateprove%2Fcli.svg)](https://www.npmjs.com/package/@stateprove/cli)
[![CI](https://github.com/hakura040/stateprove/actions/workflows/ci.yml/badge.svg)](https://github.com/hakura040/stateprove/actions/workflows/ci.yml)
[![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue)](LICENSE-MIT) · [Apache 2.0](LICENSE-APACHE)

**日本語** · [English](README.md)　｜　[使い方](docs/index.md) · [CLI](docs/cli.md) · [CI](docs/ci.md)

**[▶ Playgroundで試す（インストール不要）](https://hakura040.github.io/stateprove/playground/?lang=ja#demo=stock)** · [オフライン版](docs/index.md#ブラウザで試す) · [モデル規模と実測値](https://hakura040.github.io/stateprove/capacity-ja.html)

Stateprove は、XState や独自のDSL（DPP）で書いた状態遷移を検証する JavaScript ツールです。条件を破るイベント列を見つけ、対応するモデルでは、何回操作しても条件が保たれることを証明できます。

**在庫が3個のとき、4回目の注文を受け付けてしまわないか？** 同梱の例では、在庫が 0 のときも注文を受け付けるため、次の反例が見つかります。

```text
在庫 3 ── TAKE → 2 ── TAKE → 1 ── TAKE → 0 ── TAKE → −1  ✗
```

開くと自動で検証し、4回目の注文で `FAILS` と表示されます。`guard stock >= 0;` を `guard stock > 0;` に変更し、**形式検証を実行** を押すと `PROVED` になります。

[既存プロジェクトに導入する](docs/install.md) · [XState の対応範囲](docs/compatibility.md)

**実行前の注意**　TypeScript の静的解析には `ts` を使います。`verify`、`v6`、実機再生はプロジェクトのコードを実行するため、信頼できる入力に限定してください。

[XState v5](https://hakura040.github.io/stateprove/xstate-v5-ja.html) · [XState v6 beta](https://hakura040.github.io/stateprove/xstate-v6-ja.html) · [実用例](https://hakura040.github.io/stateprove/examples-ja.html)

100回の注文テストは合格。101回目の反例を実アクターで再生し、修正後の在庫モデルを証明します。

[![XState · TAKE × 101 · −1 → PROVED](site/demo.gif)](examples/compare/README.md)

[StackBlitz](https://stackblitz.com/github/hakura040/stateprove/tree/main/examples/compare?startScript=start) · [SML / DPP](design/sml/shared/README.md)

## npm から導入する

~~~sh
npm install -D -E @stateprove/cli@0.5.0
npx stateprove init
npx stateprove ts stateprove/stock.ts.txt
~~~

`PROVED` が表示されれば成功です。[XState](docs/compatibility.md)・[MCP](docs/mcp.md) の使い方も参照してください。

## 初めての導入

Node.js 22 と npm を使います。[配布ファイルをお持ちの方はこちら](packages/cli/README.md#日本語)。

```sh
git clone https://github.com/hakura040/stateprove.git
cd stateprove
npm ci
```

## 反例を見つけて直す

まず[バグのある在庫モデル](examples/ts/stock-bug.ts)を検証します。

```sh
node packages/cli/bin/stateprove.cjs ts examples/ts/stock-bug.ts
```

結果は **FAILS**（終了1）です。`replay` に4回の `TAKE` が並びます。注文を受け付ける条件を `units >= 0` から `units > 0` に変えた[修正版](examples/ts/stock.ts)を検証します。

```sh
node packages/cli/bin/stateprove.cjs ts examples/ts/stock.ts
```

**PROVED**（終了0）なら、このモデルでは在庫が負にならないことが証明できました。**UNKNOWN** は未解決です。[結果の読み方](docs/compatibility.md)

## 自分のモデルで使う

| やりたいこと | 次に読むページ |
|---|---|
| XState のマシンを検証する | [v5 の実機再生](docs/xstate-v5.md) · [v6 ベータ版の探索](docs/xstate-v6.md) · [TypeScript の静的証明](docs/typescript-v6.md) |
| 条件を書いて二重課金を防ぐ | [DPP のチュートリアル](docs/first-proof.md) |
| 検証漏れや仕様変更を検出する | [CI の設定と結果比較](docs/ci.md) |

[すべてのガイド](docs/index.md) · [開発者向け資料](CONTRIBUTING.md) · [MIT](LICENSE-MIT) / [Apache-2.0](LICENSE-APACHE)

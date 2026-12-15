# English and Japanese support / 日英切り替えの対応一覧

[English guide](../README.md) · [日本語ガイド](../README.ja.md)

## How to switch / 切り替え方法

- **Playground** — Select English or 日本語 in the header. A shared URL can specify `?lang=en` or `?lang=ja` before the model hash. The choice you make is saved locally. If storage is unavailable the selector still works on the page.
- **CLI** — Use `--lang en` or `--lang ja`. The flag overrides `STATEPROVE_LANG`. With no selection, the CLI keeps its existing output for compatibility. A static HTML report uses the language selected when it is generated.
- **Playground** は URL 指定 → 保存した設定 → ブラウザの言語の順で決定。日本語以外のブラウザは英語で開始する。共有リンクを開くだけでは保存設定は変わらない。
- **CLI** はコマンドごとに指定可能。設定なしでは従来の出力を維持する。生成後の HTML の言語を変更するには、希望する言語で再出力する。

~~~sh
node packages/cli/bin/stateprove.cjs --lang en --help
node packages/cli/bin/stateprove.cjs examples/payment-checkout.dpp --lang ja --verify-cert
STATEPROVE_LANG=en node packages/cli/bin/stateprove.cjs benchmarks/consumer/payment.dpp --explain
~~~

The last command demonstrates a duplicate charge and exits with 1. 最後の例は反例を再現するため終了値1が正常。

## Coverage / 対応箇所

|Priority|Surface / 対象|Status / 状況|
|---|---|---|
|P0|README、導入、反例修正、回帰テスト、CI / First proof|Done · [English](first-proof.en.md) / [日本語](first-proof.md)。英語 README は導入と主要機能を中心に構成|
|P0|Playground の操作、設定保存、サンプル、取込、ガイド、ラベル / Controls|Done · 編集中のコードを維持|
|P0|状態遷移図、結果、反例、再生位置、修正案 / Diagram and replay|Done · 選択中の手順を維持して再描画|
|P0|CLI ヘルプ、判定、証明書、反例説明 / CLI help and results|Done · 英語と日本語を明示指定可能|
|P1|共有 URL、埋め込み、PR 用 Markdown、HTML タイムライン / Sharing and HTML|Done · 表示言語を引き継ぐ。埋め込み画面では URL で指定|
|P1|コンパイラ診断・実行時エラー・修正候補 / DPP diagnostics|Done · V53 と dpp-fix の日本語テンプレートを英訳。外部エラーや未登録の組み合わせは原文を保持|
|P1|XState v6、TypeScript、DPP / Reference manuals|Done · [v6](xstate-v6.en.md) / [TS](typescript-v6.en.md) / [DPP](dpp-language.en.md)|
|P2|MCP と AI エージェント / Developer integrations|Done · [English](mcp.en.md) / [日本語](mcp.md)。明示指定時は MCP のツール説明と追加の解説を現地化。最初の JSON は保持|
|Later|研究資料、生成コードのコメント、外部ツールの診断 / Research and external tools|Out of scope · 原文のまま|
|Contract|JSON / JSONL / SARIF / JUnit、判定コード、変数名、モデル、トレースの値|Unchanged · Keep machine-readable output and user data intact. 翻訳対象外|

## Regression checks / 回帰確認

~~~sh
npm run build:playground
node --test tests/language.test.cjs tests/diagnostic-language.test.cjs tests/english-guides.test.cjs
python3 scripts/test-tutorial.py
python3 benchmarks/latency/language_ux.py
~~~

The last check needs Python Playwright and Chromium. The language selector is part of the offline HTML build. Regenerate it after changing the catalog or the shared diagnostic formatter.

Playground の固定文言は scripts/playground-en.json、選択処理は scripts/playground-language.cjs。動的な表示には ui タグを使用し、利用者の値は補間部分に渡す。HTML に挿入する値のエスケープは呼び出し元で行う。診断文の変換は packages/cli/src/display-message.cjs に限定し、元の診断と解析処理を変更しない。翻訳カタログは packages/cli/src/diagnostics-en.json。原文の追加や変更は tests/diagnostic-language.test.cjs で検出する。

## Keeping both editions in sync / 日英ドキュメントの更新

Run `npm run check:docs` after a CLI change. Use `node scripts/check-docs.cjs --write`
to refresh both CLI references, then review the diff. CI compares command forms
and option sets for CLI, CI and compatibility guides and executes the CI walkthrough.
The checks do not evaluate translation quality.

CLI 更新後は両言語のリファレンスを再生成し、差分と訳文を確認します。
CLI・CI・対応表のコマンドやオプションは機械照合します。翻訳の意味は人がレビューしてください。

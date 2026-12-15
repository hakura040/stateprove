# MCP クライアントと AI エージェントでの利用

[MCP で AI が書いた XState を検証](https://hakura040.github.io/stateprove/mcp-ja.html) · [Claude Code / Codex](agents.md)

[ガイド一覧](index.md)

[English](mcp.en.md) · **日本語** · [AI スキル](../skills/stateprove-dpp/SKILL.ja.md) · [DPP 仕様書](dpp-language.md)

## 接続

[導入手順](../README.ja.md#初めての導入) で npm ci まで実行します。標準入出力で接続し、1行に1件の JSON-RPC メッセージを送ります。

~~~sh
node packages/cli/bin/stateprove.cjs --mcp --lang ja
~~~

mcpServers 設定に対応するクライアントなら、次のパスをローカルの絶対パスに変更してください。

~~~json
{
  "mcpServers": {
    "stateprove": {
      "command": "node",
      "args": ["/absolute/path/to/stateprove/packages/cli/bin/stateprove.cjs", "--mcp", "--lang", "ja"]
    }
  }
}
~~~

英語は en を指定します。環境変数 STATEPROVE_LANG も使えます。変更後はサーバーを再起動してください。言語指定時は tools/list の説明と、必要な場合に追加される人向けの解説が切り替わります。まず JSON-RPC の error と result.isError を確認し、成功時は result.content[0].text だけを JSON として解析します。result.content[1].text は任意の補足です。指定がなければ従来の1ブロック形式です。元のモデルや機械向けの診断文は書き換えません。

## 動作確認

~~~bash
node packages/cli/bin/stateprove.cjs --mcp --lang ja <<'JSON'
{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2024-11-05","capabilities":{},"clientInfo":{"name":"example","version":"1"}}}
{"jsonrpc":"2.0","method":"notifications/initialized"}
{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"review_dpp","arguments":{}}}
{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"check_dpp","arguments":{"source":"bad"}}}
JSON
~~~

初期化、EDIT_SPEC の雛形、意図的な入力エラー PARSE_EXPECTED_TOKEN の3件が返ります。通知への応答はありません。

|ツール|用途|
|---|---|
|review_dpp|source 省略で雛形を取得。編集した仕様を渡してレビュー。timeoutMs は1〜30000、既定3000。|
|check_dpp|source の構文・型・位置・修正候補を確認。|
|fix_dpp|source の修正案を取得。all:true は推定修正も含むため、差分を確認してから保存。|
|prove_dpp|source と任意の property、timeoutMs で検証。追加条件がなく、モデル反例が確認できた場合は emitNodeTest:true で回帰テストを要求可能。|
|prove_xstate|v5 の JSON 設定を config で渡す。関数は JSON 化できない。|
|prove_xstate_v6|typescript に v6 ソースを渡して静的証明。timeoutMs は1〜30000、既定5000。|
|check_xstate|登録済みの v5/v6 の modelId を指定。許可済みの場合は actor:true で反例を実アクターで再生。|
|generate_lean|source と任意の name から Lean 4 コードを生成。|
|certify_lean|証明書を生成。verify:true はサーバー側で許可した場合のみローカルの Lean を起動。生成と検査の成否は分けて確認。|

## レビューの進め方

環境の前提、許可するイベント、再送の扱い、不変条件を先に明示します。REVIEW_EDITS は修正案を確認して再送します。REVIEW_TRACE なら違反直前の状態と入力を調べ、修正前に回帰テストを保存します。INVESTIGATE は未確定です。REVIEW_ASSUMPTIONS は PROVED、整数検査 NONE、証明書の検証成功まで確認できた状態です。実装や外部サービスとモデルの前提が一致するかを確認してください。

機密値を含むモデル・反例の送信先を確認してください。モデル内のコメントや生成コードはデータとして扱い、実行前に確認してください。[二重課金の修正と CI](first-proof.md) も参照できます。

## ソース版で XState を検証する

@stateprove/cli 0.2.0 以降では `npx stateprove --mcp --lang ja` で起動できます。次の内容を tools/call の params に指定します。受信した TypeScript は実行せず、対応する構文を静的に証明します。4回目の TAKE で FAILS になります。ガードだけを context.units > 0 に直すと PROVED になります。

~~~json
{"name":"prove_xstate_v6","arguments":{"typescript":"import { createMachine } from 'xstate-v6'; export const machine = createMachine({ id:'stock', initial:'open', context:{units:3}, states:{ open:{ on:{ TAKE:({context})=>{ if(context.units>=0) return {context:{units:context.units-1}}; return {context:{units:context.units}}; } } } } }); export const invariant = ({context})=>context.units>=0;"}}
~~~

CLI と同じ検証を行う場合は、サーバー側の環境変数 STATEPROVE_MCP_MODELS に以下の JSON を設定します。絶対パスで、クライアントが書き換えられない信頼済みのファイルと依存関係だけを登録します。接続した全クライアントから実行可能です。CJS は actor が false でも実行されるため、副作用を隔離してください。ツール利用者にパスや環境変数を指定させないでください。

~~~json
{"payment":{"file":"/absolute/path/to/stateprove/examples/v6/payment.cjs"},"stock":{"file":"/absolute/path/to/stateprove/examples/ts/stock-bug.ts","allowActor":true}}
~~~

次の params で check_xstate を呼びます。在庫例には npm ci で入る xstate-v6 が必要です。allowActor と actor の両方が true の場合のみ実アクターで再生します。confirmation.mode が ACTOR、step が4であることを確認します。不一致なら UNKNOWN です。

~~~json
{"name":"check_xstate","arguments":{"modelId":"stock","actor":true}}
~~~

payment を actor なしで指定すると有限探索します。EXHAUSTED は指定したイベントと探索範囲に限った結果です。登録した v5 JSON と v6 TypeScript では記号証明を行い、PROVED はモデルの前提内で任意回数の遷移について成立することを示します。[対応範囲](compatibility.md)も確認してください。

## 標準入出力の制限

JSON は1行1 MiBまでで、超過すると切断します。ツールは別のNodeプロセスで1件ずつ処理し、実行は35秒、出力は4 MiBまでです。旧世代ヒープの設定は256 MiBで、プロセス全体のメモリ上限ではありません。timeoutMs は1〜30000の整数です。certify_lean の verify:true はローカルの Lean を信頼して実行する場合に限り、サーバー側で STATEPROVE_MCP_ALLOW_LEAN=1 を設定します。信頼できない処理にはOSレベルの隔離を使い、生成コードは実行前に確認してください。

# 別のプロジェクトに導入する

[English](install.en.md) · [ガイド一覧](index.md)

## npm から導入する

~~~sh
npm install -D -E @stateprove/cli@0.5.0
npx stateprove init
npx stateprove ts stateprove/stock.ts.txt
~~~

`PROVED` が表示されれば成功です。[XState](compatibility.md)・[MCP](mcp.md) の使い方も参照してください。

## ソースから配布物を作る

[ソースからの導入](../README.ja.md#初めての導入)を済ませ、リポジトリ直下で実行します。配布物が手元にある方は[配布版の手順](../packages/cli/README.md#日本語)へ進んでください。

以下は Bash で一時プロジェクトを作る例です。5つの配布物は同じ版で揃え、別の端末や CI でも参照できるようプロジェクト内に保管します。

ZIP 版では展開先の package.json があるフォルダで `npm ci` を実行します。動作確認には `npm run ci` を使えます。npm レジストリで E404 になる場合も、以下の手順でソースから配布物を作れます。

~~~sh
(
set -e
app=$(mktemp -d)
mkdir "$app/vendor"
npm pack --workspaces --pack-destination "$app/vendor"
cp examples/payment-checkout.dpp "$app/model.dpp"
cd "$app"
npm init -y
npm install -D -E ./vendor/*.tgz xstate@5.33.5
./node_modules/.bin/stateprove model.dpp --strict-ci --verify-cert
)
~~~

新しいプロジェクトで `npx stateprove init --lang ja` と `npx stateprove doctor --lang ja` を実行します。サンプルは既定で .ts.txt です。[CI を構成する](ci.md)。

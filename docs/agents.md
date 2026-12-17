# MCP で AI が書いた XState を検証

[English](agents.en.md) · [日本語](agents.md) · [MCP](mcp.md)

Claude Code や Codex からローカルの Stateprove を使い、二重請求を検出します。 機密情報は送らないでください。AI クライアントが入力を外部に送信する場合があります。静的証明では提出した TypeScript を実行しません。アクター再生では許可された信頼できるコードのみを使ってください。

Node 22 と POSIX シェルで利用するクライアントを選びます。初回起動時に指定した npm パッケージを取得します。

## Claude Code

~~~sh
claude mcp add --transport stdio --scope local stateprove -- npx -y @stateprove/cli@0.3.0 --mcp --lang ja
claude mcp get stateprove
~~~

## Codex

~~~sh
codex mcp add stateprove -- npx -y @stateprove/cli@0.3.0 --mcp --lang ja
codex mcp get stateprove
~~~

再起動して prove_xstate_v6 を確認します。削除コマンドは `claude mcp remove stateprove --scope local` / `codex mcp remove stateprove`.

## 二重請求を検証

~~~sh
git clone https://github.com/hakura040/stateprove.git
cd stateprove
npm ci --ignore-scripts
node examples/agent/review.cjs
~~~

AI が書いた例は確定通知ごとに請求を増やします。CONFIRM が2回来ると FAILS です。重複を無視する修正版で PROVED になるのはモデル上の不変条件だけです。外部の決済処理は保証範囲外です。

リポジトリ直下でエージェントに渡す指示例

> 請求が最大1回であることを検査してください。examples/agent/draft.ts をテキストとして読み、prove_xstate_v6 を呼び出して反例を示してください。不変条件を変更せず examples/agent/fixed.ts を再検証してください。両ファイルとも実行しないでください。

## 任意のプロジェクト用スキル

内容を確認し、該当する2行だけを実行します。既存のディレクトリは上書きしません。

~~~sh
# Claude Code
mkdir -p .claude/skills
test -e .claude/skills/stateprove-review || cp -R skills/stateprove-review .claude/skills/

# Codex
mkdir -p .agents/skills
test -e .agents/skills/stateprove-review || cp -R skills/stateprove-review .agents/skills/
~~~

[SKILL.md](../skills/stateprove-review/SKILL.md) · [DPP](../skills/stateprove-dpp/SKILL.md)

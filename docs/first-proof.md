# 二重課金を防ぐ最初の検証

[ガイド一覧](index.md)

[English](first-proof.en.md) · **日本語**

目標は「確認通知が2回届いても決済済みの課金回数は1」。この例は仕様上のカウンターを検証する。外部決済サービスの動作は別に確認する。

[導入手順](../README.ja.md#初めての導入) の npm ci まで終え、リポジトリ直下で Bash を開く。下のブロックは同じシェルで順に実行する。作業用ファイルは新規ディレクトリに保存する。

## 1　条件を読む

[決済仕様](../benchmarks/consumer/payment.dpp) の Waiting では charges == 0、Paid では charges == 1 が不変条件。Pay は最初の通知、Duplicate は再送を扱う。

~~~bash
set -eu
cli=packages/cli/bin/stateprove.cjs
work=$(mktemp -d ./proof-demo.XXXXXX)
cp benchmarks/consumer/payment.dpp "$work/model.dpp"
node "$cli" check "$work/model.dpp"
~~~

check の成功は文法や名前の検査を通ったこと。次にイベントを送っても条件が保たれるかを調べる。

## 2　反例を保存する

~~~bash
expect_failure() {
  if "$@"; then return 1; else test "$?" -eq 1; fi
}
expect_failure node "$cli" "$work/model.dpp"
expect_failure node "$cli" "$work/model.dpp" --emit-node-test > "$work/regression.test.cjs"
test -s "$work/regression.test.cjs"
export STATEPROVE_MODEL="$work/model.dpp"
expect_failure node --test "$work/regression.test.cjs"
~~~

2回目の CONFIRM で課金回数が2になり、INVARIANT_FALSE が出る。今回は失敗を確認するため終了値1を期待する。生成されたテストは保存し、修正後に上書きしない。生成コードを実行するのは信頼する仕様に限る。

## 3　修正して再証明する

Duplicate の action だけを charges = 1; に変更する。再送を受けても1のままにするためで、Paid の不変条件は緩めない。次のコマンドでこの編集を再現できる。

~~~bash
node -e 'const fs=require("node:fs"),p=process.env.STATEPROVE_MODEL,s=fs.readFileSync(p,"utf8");fs.writeFileSync(p,s.replace(/(transition Duplicate[^}]*?)charges = charges \+ 1;/,"$1charges = 1;"))'
node --test "$work/regression.test.cjs"
node "$cli" "$work/model.dpp" --strict-ci --verify-cert
~~~

同じイベント列で再発しないことと、モデル全体が PROVED、整数検査が NONE、検査記録が verified: true になることの両方を確認する。CI では最後の2コマンドを毎回実行し、検証の終了値2も要確認とする。別プロジェクトでは CLI を ./node_modules/.bin/stateprove に置き換える。作業終了後は work が指す練習用フォルダーだけを片付ける。

## 失敗直前を調べる

`node packages/cli/bin/stateprove.cjs benchmarks/consumer/payment.dpp --explain` で直前の Paid と charges=1 を確認できる。再送の可能性は修正の手掛かりで、原因の断定ではない。DPP モデルの反例のみ、最大1万操作を新規セッションで再生する。--json では explanation が null のとき説明なし。変数の値を含むため公開ログへの転載に注意する。

# CI で検証漏れを防ぐ

[ガイド一覧](index.md)

[English](ci.en.md) · [CLI](cli.md) · [対応表](compatibility.md)

## 初回の基準

信頼できるリポジトリで npm ci を済ませ、次の例をルートで実行します。verify はマシンと依存先を実行します。外部の決済や送信はテスト用に置き換えてください。

~~~sh
node packages/cli/bin/stateprove.cjs inspect examples/project
node packages/cli/bin/stateprove.cjs verify examples/project --strict-ci --json > actual.json
~~~

候補と予定一覧を照合し、初回のみレビュー済みの actual.json を reviewed.json として保存します。両方を同じ実行結果から毎回作ると退行を検出できません。

## 変更ごとの検証

~~~sh
node packages/cli/bin/stateprove.cjs verify examples/project --strict-ci --json > actual.json
node packages/cli/bin/stateprove.cjs compare reviewed.json actual.json
node packages/cli/bin/stateprove.cjs examples/payment-checkout.dpp --strict-ci --verify-cert --json > proof.json
~~~

各コマンドの失敗をジョブに伝え、失敗時も JSON を保存します。verify では未検証候補、DPP では未証明・安全整数未確認・証明書未確認を厳格モードが拒否します。反例位置は --sarif、テスト結果は --junit で別途出力します。イベント値と機密情報に注意してください。

## 結果が変わったら

- FAILS は反例の最初の違反を修正し、同じ入力で再検証します。
- UNKNOWN は時間、イベント範囲、依存関係、未検証ファイルを確認します。EXHAUSTED は指定範囲だけの結果です。
- Blocked は reasons と changes を確認します。ファイル追加・削除、条件やイベント変更をレビューしてから基準を別途更新します。
- 更新前後の比較は同じ CLI 版で行います。旧基準に識別情報がない場合はレビュー済みの旧ソースを再検証します。戻す場合は依存定義とロック、配布物、基準を一緒に復元します。

GitHub Actions の例は init で出力されます。[導入とトラブル対応](../packages/cli/README.md)も参照してください。

## 検証対象と証明書

静的 XState の JSON は元ファイルと変換後のモデルのハッシュを記録します。
対象を識別できない古い PROVED レポートは compare が拒否します。旧版の結果を保存し、
同じ入力を再検証して差分を確認した後にベースラインを更新してください。

--emit-lean は完全な DPP の IC3 証明書を生成できなければ終了2です。
--certify-lean は Lean の検査と公理の確認に成功した場合のみ終了0になります。
--lean-out には新しいパスを使い、成功時だけ成果物を使用してください。
--property は Lean 出力・外部形式への変換・アブレーションとの併用に対応していません。

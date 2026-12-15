# 反例の診断・保存・再検証

[English](traces.en.md) · [ガイド一覧](index.md) · [導入](../README.ja.md#初めての導入) · [保証範囲](compatibility.md)

## TypeScript と HTML タイムライン

```sh
node packages/cli/bin/stateprove.cjs examples/xstate-typed.ts --explore examples/xstate-typed.json --trace-html > trace.html
node packages/cli/bin/stateprove.cjs examples/xstate-actors.cjs --explore examples/xstate-actors.json --actor-system --trace-html > actors.html
npm run bench:xstate -- 15
```

CLI は `.ts` の default export をマシンとして読み込み、JSON のイベント配列を
XState の `EventFrom<typeof machine>` に照らしてコンパイル時に検査します。
型の付いていないマシンではイベントの制約も弱くなります。イベントの網羅性は検査しません。
最寄りの tsconfig.json を読み込み、strict と strictNullChecks を有効にして型検査します。
ローカルの .ts / .mts と paths 別名を解決し、ES モジュール構文をメモリ上で CommonJS に
変換します。トップレベル await や非同期ロードを要する ESM 専用依存には対応しません。
実際にモジュールを実行するため、信頼できるファイルだけを使用してください。

`--trace-html` は JSON の代わりに単一の HTML を標準出力に出します。
ステップを開くとイベント、context、出力、子 Actor、配送順を確認できます。
反例を優先し、反例がなければ到達経路を表示します。入力データを含むため共有前に確認してください。
終了コードは JSON と共通で、反例・到達不能は 1、判定保留・入力エラーは 2 です。

ベンチマークはカウンター、7並列領域、弱公平性、応答時間範囲、親子通信を各1回
ウォームアップし、指定回数の中央値と p95（ms）を記録します。判定と状態数・遷移数の
再現性も検査します。経路の再生を有効にしたケースはその時間を含みます。

## 検証条件の診断

結果の `warnings` は API・CLI・HTML で確認できます。存在しない活性条件の状態名は
`UNKNOWN_STATE_REFERENCE` として UNKNOWN を返します。従来の target 検査では
到達性判定を維持し、宣言にない状態名を同じコードで警告します。
全探索完了時のみ、未到達の起点を `UNREACHABLE_TRIGGER`、そのために一度も要求が
発生しなかった条件を `VACUOUS_PROPERTY`、一度も受理できなかった外部入力の種類を
`UNUSED_EVENT` として報告します。判定対象は安定状態と指定した入力候補に限られます。

## 反例の短縮と差分分析

`exploreXState` と `--explore` のオプションに `minimize: true` を加えると、
終了性検査では短い閉路を追加探索し、反例から連続した不要な区間を削除します。
各候補を実 Actor で再生し、元の違反コードの条件と残存ステップの一致を確認します。
短縮には時間・探索回数の上限があり、大域的な最短性は保証しません。
保存済みの反例には `minimizeCounterexample(machine, result, options)` を使用し、
関数を含む元の検査条件を渡します。同期 Actor システム、メールボックス、一括式は対象外です。

`explain: true` は短縮を行わずに差分を表示します。JSON の analysis と HTML に
遷移の引き金、経過時間、変更された context のパスと前後の値を記録します。
これらは原因の調査材料であり、ソースコード上の根本原因を確定するものではありません。

## 決済アプリと開発環境での検証

```sh
node examples/checkout/session.cjs SUBMIT GATEWAY_FAIL SUBMIT GATEWAY_OK REFUND
node examples/checkout/session.cjs SUBMIT 5000 GATEWAY_OK
npm run check:checkout
node packages/cli/bin/stateprove.cjs examples/checkout/machine.cjs --explore examples/checkout/machine.json --junit
node packages/cli/bin/stateprove.cjs verify examples/xstate-finite.ts --sarif
```

オフラインの決済アプリと探索が同じマシンを使います。数字は経過ミリ秒です。
外部の決済サービスには接続しません。カード有効・無効それぞれで、既存の
`examples/payment-checkout.dpp` と Actor の状態、課金状況、試行回数を比較します。
イベント5種と1秒刻みの時間進行を対象とし、同じ DPP 状態・変数・残り時間からの
後続探索は1回です。二重課金、再試行上限、終了性も別途検査します。

VS Code 拡張では信頼済みのワークスペースで保存済みのマシンを開き、
「Stateprove: Verify Trusted XState Machine」を実行します。同名の JSON があれば
その設定を使い、なければ TypeScript から推定します。マシンは実行されるため、
信頼できるコードにのみ使用してください。CI は決済モデルの比較と型推定サンプルの
検査を実行し、Node バージョン別に JUnit XML を保存します。

時相式の一括検査では、未使用イベントの有無にかかわらず、時計は必ず timeStepMs ごとに進みます。AX・EX・X は外部入力や応答の遷移も1ステップに数えます。単独検査でも `skipIdleTime: false` で待機時間のスキップを無効化できます。

## 保存した反例を別プロセスで再検証

```sh
node packages/cli/bin/stateprove.cjs examples/xstate-request.cjs --explore examples/xstate-request.json --trace-bundle > trace.json
node packages/cli/bin/stateprove.cjs verify-trace examples/xstate-request.cjs trace.json
```

1行目は反例を検出したときに終了コード1で保存します。2行目は再現成功で0、不一致で1、
入力エラーで2です。探索は再実行せず、実 Actor の時計、発火、入力、循環条件を照合します。
SHA-256 は入力マシンの単一ファイルと保存した条件・経路の変更検出用です。署名ではなく、
依存ファイルも対象外です。信頼できる同じ依存環境を使い、入力データの取り扱いに注意してください。

一括検査でも response の起点が一度も成立しない場合は式名付きで VACUOUS_PROPERTY を、
未評価の式には UNCHECKED_PROPERTY を返します。探索完了時には明示的な外部イベントの
分岐を対象に、評価して一度も通らなかったガード（NEVER_ENABLED_GUARD）、先行分岐に
常に隠れた候補（SHADOWED_TRANSITION）、その他の未選択分岐（UNREACHABLE_BRANCH）、
入力候補にない宣言イベント（INCOMPLETE_EVENT_DOMAIN）を報告します。
結果は与えた入力集合内での観測で、ワイルドカードや内部イベントは分岐集計の対象外です。

## 探索カバレッジ

`exploreXState` の `coverage.report` と CLI の `--trace-html` に、宣言状態の到達率、
明示的な外部イベント分岐の選択率、ガード評価率、入力種別の受理率、検査条件の判定率を
表示します。入力種別の母数は宣言と指定候補の和集合です。内部イベント・ワイルドカードは
分岐の母数に含めません。ガード評価は真偽両方の網羅を意味しません。違反も判定数に含めます。
HTML の状態ラベルは緑が到達、赤が不変条件違反時の状態、黄が未確認、灰が探索範囲内で未到達です。

# CLI リファレンス

[English](cli.en.md) · [CI](ci.md) · [入力](compatibility.md)

導入後は npx stateprove で実行します。検証では0が範囲内で成功、1が違反、2がエラーまたは未確定です。複数ファイルではエラー2が違反1より優先されます。compare の要確認は2です。check と fmt の診断終了値は別です。

オプションはコマンドごとに異なります。ts と v6 は末尾の個別形式に従ってください。

~~~text
使い方 stateprove <file.dpp | file.json | file.cjs> [options]
       stateprove ci-diff <directory> [trusted-baseline.json]
       stateprove init [directory] [--typed]
       stateprove doctor [v5|v6] [--json]
       stateprove compare <baseline.json> <current.json>
       stateprove check <file.dpp> [--json]
       stateprove fix <file.dpp> [--all] [--write] [--json]
       stateprove fmt <file.dpp> [--write]
       stateprove ts <model.ts|model.ts.txt> [--json]                 (unbounded symbolic proof for TypeScript models)
       stateprove verify <file.ts|dir> [--strict-ci]          (finite typed exploration for XState TypeScript)
       stateprove inspect <directory>           （TypeScript を実行せずに解析）
       stateprove xstate <trusted.cjs> [--actor]                 (XState v5/v6 finite exploration)
       stateprove xstate <model.json> --prove                    (symbolic proof for supported v5 JSON)
       stateprove xstate <model.ts> --prove [--actor]             (symbolic proof for supported v6 TypeScript)
       stateprove v6 <trusted.cjs> [--actor] [--initial-only]              (explore XState v6 project config)
       stateprove infer-async <machine.cjs|ts>  (infer async invoke/timer exploration options)
       stateprove verify-trace <machine> <trace.json>

オプション一覧
  verify と v6 はコードを実行します。信頼できるプロジェクトだけに使い、静的解析には ts を選んでください。
  --lang <en|ja>       表示言語（環境変数 STATEPROVE_LANG でも指定可）
  --timeout <ms>       検証時間の上限（ミリ秒。8s、2min のように単位も指定可。既定 120000）
  --depth <n>          有界モデル検査の深さ（既定 30）
  --solver <own|z3>    SMT ソルバー（既定 own）
  --skip-overflow      53ビット安全整数のオーバーフロー検査を省略
  --property <expr>    不変条件の式を指定
  --json               結果を JSON で出力
  --json-trace         計測値とトレースを JSONL で出力
  --sarif              CI 用 SARIF 2.1.0 レポートを出力
  --junit              CI 用 JUnit XML レポートを出力
  --emit-node-test     DPP・XState v5 の反例から node:test 回帰テストを生成
  --emit-vitest        反例から Vitest/Jest 回帰テストを生成
  --to-mermaid         .dpp を Mermaid stateDiagram-v2 に変換
  --to-xstate          .dpp を XState v5 の JavaScript に変換
  --to-svg             .dpp を SVG 状態遷移図に変換
  --from-mermaid       Mermaid (.mmd/.md) を .dpp 1.0 に変換
  --from-scxml         W3C SCXML (.scxml/.xml) を .dpp 1.0 に変換
  --to-dpp             XState v5 (.json/.cjs) を .dpp 1.0 に変換
  --abstract           抽象モデルの結果のみ表示（全体は UNKNOWN）
  --trace-bundle       反例・探索条件・SHA-256 をまとめて出力
  --trace-html         探索結果を時系列の HTML で表示
  --actor-system       信頼済みの同期 Actor を --explore で実行
  --explore FILE       有限イベントの JSON 設定で XState (.cjs/.ts) を探索
  --all                fix で誤字の推定修正も行う
  --write, -w          整形または修正した .dpp を上書き保存
  --escalate-z3        純 JS が UNKNOWN のとき外部 Z3 CLI を使用
  --export-chc         モデルを制約付きホーン節で出力（SMT-LIB2）
  --export-smt2        有界展開を SMT-LIB2 で出力
  --explain            DPP 反例を再生し調査箇所を表示
  --strict-ci          DPP の証明・安全整数・証明書を要求。verify で未検証候補を拒否
  --verify-cert        証明書の独立検証結果を表示
  --lean-gen           Lean 4 V53 操作的意味論モデルを生成（.dpp 限定）
  --emit-lean          Lean 4 IC3 証明書を出力
  --certify-lean       Lean 4 CLI で証明書を生成し検査
  --lean-out <path>    Lean 4 コードまたは証明書の出力先
  --lean-bin <path>    Lean 4 実行ファイル（既定 lean）
  --ablation <flags>   カンマ区切りの設定 no-ice,no-widen,no-interp,no-accel
  --mcp                標準入出力で MCP サーバーを起動
  -v, --version        CLI のバージョンを表示
  -h, --help           このヘルプを表示
~~~

~~~text
stateprove ts <model.ts|model.ts.txt> [--json]
静的解析。machine と invariant を名前付きでエクスポートします。
~~~

~~~text
stateprove v6 <trusted.cjs> [--actor] [--json|--sarif|--junit] [--initial-only]
信頼できる設定だけを実行してください。初期状態だけを調べる場合は --initial-only を指定します。
~~~

~~~text
stateprove xstate <trusted.cjs> [--actor] [--json]
stateprove xstate <model.json> --prove [--json]
stateprove xstate <model.ts|model.ts.txt> --prove [--actor] [--json]
CJS は実行されます。--actor は信頼できるモデルでのみ使用してください。
~~~

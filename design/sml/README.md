# Stateprove の状態遷移モデル / State machines

[設計書と検証結果 / Design reports](reports/README.md) · [状態遷移図 / Diagrams](DIAGRAMS.md) · [貢献ガイド / Contributing](../../CONTRIBUTING.md) · [呼び出し元と実行例 / Runtime scenarios](RUNTIME.md)

全12機械の DPP、生成コード、テストを収録しています。9件は model、ProveRun、McpSession、CdclLoop は [shared](shared/README.md) にあります。
後者3件は公開用にコメント行を除いており、生成物は別途ハッシュと動作を検査します。
[証明の判定条件](requirements/prove.md)と[MCPの要求](requirements/mcp.md)も参照してください。

All twelve runtime machines have DPP, generated code and tests. Nine models use the registry below.
[Shared snapshots](shared/README.md) cover ProveRun, McpSession and CdclLoop plus five additional proof models.
The three generated artifacts retain independent digest and replay checks. The snapshots omit comment lines, so their bytes differ from the generator inputs.

| DPP | 要求 / Requirements | 図 / Diagram | 契約 / Contracts | 入出力 | 実装 / Code | テスト / Tests |
|---|---|---|---|---|---|---|
| [DeliveryBinding](model/DeliveryBinding.dpp) | [delivery-binding.md](requirements/delivery-binding.md) | [Mermaid](DIAGRAMS.md#deliverybinding) | [Contract](model/DeliveryBinding.contracts.json) | [I/O](model/DeliveryBinding.io-manifest.json) | [Adapter](../../packages/xstate/v6-binding.cjs) · [Generated](../../packages/xstate/v6-binding-machine.cjs) | [2 cases](tests/DeliveryBinding.tests.json) · [IDs](tests/DeliveryBinding.origin-declarations.json) |
| [DeliveryPlan](model/DeliveryPlan.dpp) | [delivery-plan.md](requirements/delivery-plan.md) | [Mermaid](DIAGRAMS.md#deliveryplan) | [Contract](model/DeliveryPlan.contracts.json) | [I/O](model/DeliveryPlan.io-manifest.json) | [Adapter](../../packages/xstate/v6-auto.cjs) · [Generated](../../packages/xstate/v6-plan-machine.cjs) | [4 cases](tests/DeliveryPlan.tests.json) · [IDs](tests/DeliveryPlan.origin-declarations.json) |
| [DeliveryBacktrack](model/DeliveryBacktrack.dpp) | [delivery-backtrack.md](requirements/delivery-backtrack.md) | [Mermaid](DIAGRAMS.md#deliverybacktrack) | [Contract](model/DeliveryBacktrack.contracts.json) | [I/O](model/DeliveryBacktrack.io-manifest.json) | [Adapter](../../packages/xstate/v6-dpor.cjs) · [Generated](../../packages/xstate/v6-backtrack-machine.cjs) | [4 cases](tests/DeliveryBacktrack.tests.json) · [IDs](tests/DeliveryBacktrack.origin-declarations.json) |
| [WorkerPortfolio](model/WorkerPortfolio.dpp) | [portfolio.md](requirements/portfolio.md) | [Mermaid](DIAGRAMS.md#workerportfolio) | [Contract](model/WorkerPortfolio.contracts.json) | [I/O](model/WorkerPortfolio.io-manifest.json) | [Adapter](../../packages/core/src/worker-portfolio.cjs) · [Generated](../../packages/core/src/worker-portfolio-machine.cjs) | [18 cases](tests/WorkerPortfolio.tests.json) · [IDs](tests/WorkerPortfolio.origin-declarations.json) |
| [VsCodeVerify](model/VsCodeVerify.dpp) | [vscode.md](requirements/vscode.md) | [Mermaid](DIAGRAMS.md#vscodeverify) | [Contract](model/VsCodeVerify.contracts.json) | [I/O](model/VsCodeVerify.io-manifest.json) | [Adapter](../../editors/vscode-stateprove/extension.js) · [Generated](../../editors/vscode-stateprove/vscode-verify-machine.cjs) | [10 cases](tests/VsCodeVerify.tests.json) · [IDs](tests/VsCodeVerify.origin-declarations.json) |
| [CliBatchRun](model/CliBatchRun.dpp) | [cli-batch.md](requirements/cli-batch.md) | [Mermaid](DIAGRAMS.md#clibatchrun) | [Contract](model/CliBatchRun.contracts.json) | [I/O](model/CliBatchRun.io-manifest.json) | [Adapter](../../packages/cli/src/cli-batch.cjs) · [Generated](../../packages/cli/src/cli-batch-machine.cjs) | [10 cases](tests/CliBatchRun.tests.json) · [IDs](tests/CliBatchRun.origin-declarations.json) |
| [VsCodePreview](model/VsCodePreview.dpp) | [vscode-preview.md](requirements/vscode-preview.md) | [Mermaid](DIAGRAMS.md#vscodepreview) | [Contract](model/VsCodePreview.contracts.json) | [I/O](model/VsCodePreview.io-manifest.json) | [Adapter](../../editors/vscode-stateprove/vscode-preview.cjs) · [Generated](../../editors/vscode-stateprove/vscode-preview-machine.cjs) | [14 cases](tests/VsCodePreview.tests.json) · [IDs](tests/VsCodePreview.origin-declarations.json) |
| [VsCodeLiveCheck](model/VsCodeLiveCheck.dpp) | [vscode-live-check.md](requirements/vscode-live-check.md) | [Mermaid](DIAGRAMS.md#vscodelivecheck) | [Contract](model/VsCodeLiveCheck.contracts.json) | [I/O](model/VsCodeLiveCheck.io-manifest.json) | [Adapter](../../editors/vscode-stateprove/vscode-live-check.cjs) · [Generated](../../editors/vscode-stateprove/vscode-live-check-machine.cjs) | [12 cases](tests/VsCodeLiveCheck.tests.json) · [IDs](tests/VsCodeLiveCheck.origin-declarations.json) |
| [ReportReview](model/ReportReview.dpp) | [report-review.md](requirements/report-review.md) | [Mermaid](DIAGRAMS.md#reportreview) | [Contract](model/ReportReview.contracts.json) | [I/O](model/ReportReview.io-manifest.json) | [Adapter](../../packages/cli/src/project.cjs) · [Generated](../../packages/cli/src/report-review-machine.cjs) | [12 cases](tests/ReportReview.tests.json) · [IDs](tests/ReportReview.origin-declarations.json) |

## 変更の流れ / Changing behavior

1. 要求 ID、モデル、テスト、対応表を更新します。Update the requirement, DPP, cases and origin IDs together.
2. ルートで以下を実行します。Run from the repository root.

```sh
npm ci
node scripts/make-diagrams.cjs
npm run check:models
```

3. モデル変更後は管理者が SML で再生成するまでハッシュ検査が失敗します。生成コードやハッシュを手で変更せず、期待する結果を添えて PR を作成してください。
   After a model edit the digest check will fail until maintainers regenerate with SML.
   Submit the expected behavior in the PR. Never edit generated code or hashes by hand.

このリポジトリの検査はモデルの証明、生成コードでのテスト再生、アダプターとモデルの照合を行います。
ハッシュは入力モデルの一致を検査します。生成結果の完全一致は管理者が別途確認します。
Local checks prove model properties, replay cases on generated code and check adapter references.
The digest covers the source model. Maintainers verify byte-for-byte regeneration separately.

## 実行経路の確認 / Checking runtime calls

SMTソルバーは [CdclLoop](RUNTIME.md#cdclloop) を使います。
[専用テスト](../../tests/smt-bound-index.test.cjs)で各状態・真偽値入力での生成コードの一致を検査します。
Playground は WorkerPortfolio の PHASE1_PROVED で補助探索を止め、主探索の数値境界検査を待ちます。
補助探索からは再生列付きの FAILS のみを採用します。

The SMT solver uses CdclLoop for search decisions.
The Playground stops auxiliary workers on PHASE1_PROVED and waits for the primary
result. Only auxiliary failures with replay steps may settle the run.
After changing a caller or scenario, rebuild and check the diagrams from the project root.
The last command requires Python Playwright and Chromium.

~~~sh
npm run build:playground
node scripts/runtime-machines.cjs --write
npm run check:models
npm test
python3 -B benchmarks/latency/worker_smoke.py
~~~

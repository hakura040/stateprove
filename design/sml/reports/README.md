# 設計と検証 / Design and verification

[モデル一覧 / Models](../README.md)

モデル名から遷移表、実行例、不変条件、辞書、拒否例、要求とテストの対応を確認できます。実行例は生成コードで再生したテストです。証明の対象は DPP の性質です。外部処理や全入力の網羅性は保証しません。

Open a model for transitions, a replay sequence, invariants, vocabulary, rejection cases and traceability. Proofs cover DPP properties. Coverage measures the supplied suites, not arbitrary inputs or adapter correctness.

| Model | Proof | Replays | States | Transitions | Branches | Handled cells | Unhandled cells |
| --- | --- | --- | --- | --- | --- | --- | --- |
| [WorkerPortfolio](WorkerPortfolio.md) | PROVED | 18 | 100% | 100% | 100% | 100% | 100% |
| [VsCodeVerify](VsCodeVerify.md) | PROVED | 10 | 100% | 100% | 100% | 100% | 100% |
| [CliBatchRun](CliBatchRun.md) | PROVED | 10 | 100% | 100% | 100% | 100% | 100% |
| [VsCodePreview](VsCodePreview.md) | PROVED | 14 | 100% | 100% | 100% | 100% | 100% |
| [VsCodeLiveCheck](VsCodeLiveCheck.md) | PROVED | 12 | 100% | 100% | 100% | 100% | 100% |
| [ReportReview](ReportReview.md) | PROVED | 12 | 100% | 100% | 100% | 100% | 100% |
| [DeliveryPlan](DeliveryPlan.md) | PROVED | 4 | 100% | 100% | 100% | 100% | 100% |
| [DeliveryBacktrack](DeliveryBacktrack.md) | PROVED | 4 | 100% | 100% | 100% | 100% | 100% |
| [DeliveryBinding](DeliveryBinding.md) | PROVED | 2 | 100% | 100% | 100% | 100% | 100% |

更新 / Refresh: `npm run docs:models`. CI: `npm run check:models`. モデル・テスト変更時は管理者が SML で再測定します。Maintainers refresh [SML measurements](coverage.json) with `SML_HOME=/path/to/sml npm run docs:models -- --measure`.

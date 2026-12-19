# Shared DPP models / 共用モデル

These are the executable declarations, guards, actions and invariants from the
seven shared SML proof models plus the Stateprove MCP session. The export
removes full-line comments only. No external repository is needed to read or
check them. Generated machine headers hash the original inputs including
comments. These snapshots do not replace the generator or establish equivalence
between a model and a JavaScript implementation.

SML と共有する証明モデル7件と Stateprove の MCP セッションを収録。
コメントだけの行を除き、ガード・遷移・不変条件は原本と同じです。
生成コードのハッシュはコメントを含む原本に対応します。モデルの証明だけで
JavaScript 実装との等価性は保証されません。

| Model | Scope / 範囲 | Source CLI / ソース版 |
|---|---|---|
| [ProveRun](ProveRun.dpp) | Proof orchestration / 証明の進行 | PROVED |
| [McpSession](McpSession.dpp) | Session lifecycle / 接続管理 | PROVED |
| [CdclLoop](CdclLoop.dpp) | SAT search / SAT 探索 | PROVED |
| [Ic3Loop](Ic3Loop.dpp) | IC3 control flow / IC3 の進行 | PROVED |
| [ComposeRun](ComposeRun.dpp) | Composition / 合成 | PROVED |
| [ConcreteFirst](ConcreteFirst.dpp) | Concrete search / 具体探索 | PROVED |
| [ProveWorker](ProveWorker.dpp) | Worker lifecycle / ワーカー制御 | PROVED |
| [ProvePortfolio](ProvePortfolio.dpp) | Strategy scheduling / 戦略の実行順 | PROVED (invariants only / 不変条件のみ) |

Run from the repository root after npm ci / npm ci 後にルートから実行

~~~sh
node packages/cli/bin/stateprove.cjs design/sml/shared/CdclLoop.dpp
~~~

ProvePortfolio has no timers or automatic transitions. The source CLI bounds
one operation at 236 evaluations and verifies the invariant certificate.
Integer overflow remains NOT_EXCLUDED for helpers. Repeating STARTED with
graph=false can increment it without a model-level bound. The published
0.4.0 CLI uses a more conservative cost bound and reports NOT_SUPPORTED.

ProvePortfolio はタイマーと自動遷移がなく、ソース版では1操作の上界が236回となり、
不変条件の証明書を検査できます。graph=false の STARTED を繰り返すと helpers が増え続けるため、
整数オーバーフローは未除外です。npm 0.4.0 は保守的な上界を使い NOT_SUPPORTED を返します。

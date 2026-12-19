# Contributing to Stateprove

Use Node.js 22 and npm. Run `npm ci`, then `npm run ci` from the repository root.
Use `npm run bench:xstate` for a local benchmark. To try the browser version, open
`packages/playground/index.html` after `npm run build:playground`.

Please include a minimal machine, expected and observed results, and a regression test.
For generated machine files, submit the requested behavior and test. Maintainers
regenerate those files from the [DPP models](design/sml/README.md). No external generator is needed
to build or test this checkout. Report security issues via [SECURITY.md](SECURITY.md).

## 日本語

Node.js 22 で `npm ci`、続いて `npm run ci` を実行してください。
不具合の報告には、最小のモデルと期待結果、実際の結果を添えてください。
生成された状態遷移コードの変更は、期待する振る舞いを示すテストで提案できます。
管理者が[状態遷移モデル](design/sml/README.md)から再生成します。通常の開発とテストはこのリポジトリだけで完結します。

[証明性能の測定 / Proof benchmarks](benchmarks/prove/README.md)

## ZIP and Git checks / ZIP と Git での検査

Run `npm ci` and `npm run ci` in either a ZIP extraction or a clone.
From a Git checkout, also run `npm run check:public` before distribution.
GitHub Actions runs both checks. Stage new files before checking the tracked inventory.

ZIP でも Git でも `npm ci` と `npm run ci` を実行できます。
配布前は追加ファイルをステージし、Git の作業コピーで `npm run check:public` も実行してください。

## Review a first release / 初回配布の検査

Use a fresh repository with a single reviewed commit. Before publishing, run
`node scripts/public-inventory.cjs` in a full clone to check the initial commit
and its email addresses. This checks HEAD only. Inspect all remote branches,
tags, pull requests and automation logs separately. Enable private vulnerability
reporting before announcing the project.

初回配布にはレビュー済みの1コミットだけを含む新規リポジトリを使います。
完全なクローンで `node scripts/public-inventory.cjs` を実行します。
この検査は HEAD の履歴だけを対象にします。他のブランチ、タグ、PR、実行ログは別途確認してください。
DPP の変更時は他プロジェクトの生成元との重複を確認し、承認した内容だけで
`scripts/check-public.cjs` のハッシュを更新します。公開告知前に脆弱性の非公開報告を有効にしてください。

## Platform checks / 公開先とエディターの検査

Run `node scripts/check-hosting.cjs OWNER/REPO` with an authenticated GitHub CLI.
It reads main protection, private vulnerability reporting, default workflow permissions
and the latest push CI result. REVIEW and UNKNOWN require investigation. Check the actual
branch rules separately, including required reviews, checks, deletion and force pushes.
A private staging repository may lack features available on the public destination.

GitHub CLI にログインし、公開先を指定して上のコマンドを実行します。
設定は変更しません。REVIEW は要確認、UNKNOWN は取得不能です。
main のレビュー要件、必須検査、削除と強制更新の制限も別途確認してください。

For a reviewed checkout with `npm ci` complete, set `STATEPROVE_CODE` to the absolute
path of the VS Code executable (Code.exe on Windows) and run
`node scripts/run-vscode-smoke.cjs`. Linux requires a display. The test uses fresh
profiles for Restricted Mode and a trusted run, enabling project code only in the latter.
The Windows workflow runs the editor test on pushes to main.

VS Code 実行ファイルの絶対パスを STATEPROVE_CODE に設定し、上記の試験を実行します。
信頼済みの作業コピーでのみ実行してください。制限モードでコマンドを実行できないことと、
信頼した場合に反例の診断が表示されることを確認します。

## npm releases / npm 公開

After CI passes on main, manually run npm-publish.yml on main with the exact
version shared by all five workspaces. Start with dry-run. For the first release,
bootstrap uses a short-lived NPM_TOKEN Actions secret scoped to @stateprove
packages with write and publishing rights. Revoke it and remove the secret
after use. For later releases configure npm Trusted Publishing for each package
with hakura040/stateprove and npm-publish.yml (no environment), then use oidc.
After publication the job waits up to ten minutes across all packages for npm to show
the expected integrity. Only registry reads are retried. If verification times out,
check the pending versions on npm before rerunning the job.
Retry a partial release with the same commit and version. Published versions
with different integrity stop the run. Check the public install step.

main の CI 成功後、Actions の Publish npm packages を main で手動実行します。
全5件の共通バージョンを v なしで入力し、dry-run で検査してください。
初回の bootstrap は @stateprove に限定した短期の NPM_TOKEN を使います。
公開後にトークンを失効し Secret を削除してください。以降は各パッケージで
上記の Trusted Publishing を設定して oidc を選びます。
公開後は全5件の配布物のハッシュを照合し、全体で最長10分間、読み取りだけを再試行します。
時間切れの場合はログに残ったパッケージの反映状況をnpmで確認してから、
同じコミットとバージョンで再実行し、公開後の導入試験まで確認してください。

## Change review / 変更点レビュー

For changes to proof results, replay, conversions or tool execution, use
[DRBFM](docs/drbfm.md) to identify failure modes and select regression tests.
PRs that include a review get an additional check in the existing CI test job.

証明結果・反例再生・変換・外部ツール実行に影響する変更では、
[変更点レビューの手順](docs/drbfm.md#日本語)に沿って不具合の起こり方と試験を記録します。

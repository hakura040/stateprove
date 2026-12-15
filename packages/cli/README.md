# @stateprove/cli

Verify XState and DPP state machines, find counterexamples and replay bugs with the Stateprove CLI and MCP server. [Try the inventory demo](https://raw.githack.com/hakura040/stateprove/4280c8bc9c699aab784fe4c55f25800fc2b854c6/packages/playground/index.html?lang=en#demo=stock)

Check state machines from Node.js 20+ (22 recommended). [日本語](#日本語)

## Start in a trusted npm project

Install with `npm install -D -E @stateprove/cli`.
Use `npx stateprove xstate --help` for exploration, proofs and actor replay.
See the [MCP guide](https://github.com/hakura040/stateprove/blob/main/docs/mcp.en.md) for v6 tools.
Run the following commands individually. The first proof intentionally exits 1.

~~~sh
npx stateprove init
npx stateprove doctor
npx stateprove ts stateprove/stock-bug.ts.txt
npx stateprove ts stateprove/stock.ts.txt > current.json
npx stateprove compare stateprove/baseline.json current.json
~~~

The invariant requires units >= 0. Starting at three, the fourth TAKE reaches −1.
Inspect replay, change the guard from `context.units >= 0` to `context.units > 0`
in a copy of stock-bug.ts.txt and rerun ts on that copy. stock.ts.txt contains the fix.
Expect PROVED and overflow NONE. Keep the original violation as a regression test.
init refuses to overwrite stateprove/. The .ts.txt suffix keeps examples out of
TypeScript project builds. To type-check the examples, install the exact v6 alias
below and use `npx stateprove init demo --typed` for demo/*.ts. The optional
directory is a new folder name (letters, digits, underscore or hyphen).
Existing .ts files remain supported. Static analysis reads the TS source without
running it or type-checking it. For actual execution install the v6 alias below.

| Input | Command | Requirements |
|---|---|---|
| Static DPP | `npx stateprove model.dpp --strict-ci --json` | Requires proof, no overflow and verified certificate for success |
| Trusted XState v5 TS default export | `npx stateprove verify src/machine.ts` | `npm i -D -E xstate@5.33.5`, then `npx stateprove doctor v5` |
| v6 subset, named machine + invariant | `npx stateprove ts stateprove/stock.ts.txt` | TypeScript 5.9, supported pure integer expressions only |
| Trusted v6 CJS config exporting runtime, model, options | `npx stateprove v6 payment.cjs --junit` | `npm i -D -E xstate-v6@npm:xstate@6.0.0-beta.12`, then `npx stateprove doctor v6` |

TS2613 usually means verify could not find a default export. Check the table before changing your model.
Never run verify or v6 on untrusted modules. They can run project code.
Other entry points include `stateprove --mcp`, `stateprove model.dpp --sarif`
and `stateprove model.dpp --to-svg > model.svg`.

## Prevent silent changes in CI

~~~sh
npx stateprove verify src/machines --strict-ci --json > actual.json
npx stateprove compare reviewed.json actual.json
~~~

Create reviewed.json from a reviewed successful run of the same command and
commit it. Preserve the exit code of each step. With verify, --strict-ci rejects
unchecked machine candidates. Without it, inspect stderr and attention.
Ordinary helper modules are skipped. Review the candidate list with
`npx stateprove inspect src/machines`. Use --junit or --sarif for per-file findings.
With v6, zero transitions return UNKNOWN unless --initial-only explicitly requests
an initial-state check. Timers that cause transitions still count.

compare reports reasons and changes, including MACHINE_ADDED and MACHINE_REMOVED.
It compares inferred event domains, assumptions and the supplied --property digest.
Static TS reports fingerprint the machine and invariant separately. Even a change
to a stronger condition requires review. A literal true invariant produces a
TRIVIAL_INVARIANT warning and blocks comparison. DPP JSON fingerprints source text.
For old reports without scope metadata, regenerate from the reviewed revision
first. Do not replace the baseline with an unreviewed candidate.

## CI and upgrades

Review stateprove/stateprove.yml and copy it to .github/workflows/stateprove.yml
if that path is unused. Commit package.json, package-lock.json and the starter files.
The template verifies both stock models. Add your own checks and include their
outputs in the artifact list. Use npm ci in CI. Preserve the producer's exit code.
For proof/exploration, 0 means success in scope, 1 a violation, 2 an error or
inconclusive result. EXHAUSTED covers the configured exploration domain only.
UNKNOWN, no targets and skipped candidate machines require investigation.
Inspect skipped files against your intended list. Use --strict-ci for static DPP.

Save single-command JSON with shell redirection. Compare only like-for-like JSON
from ts, verify, v6 or DPP --json. compare checks stable verdict, trace, scope and
counts where present. Runtime and solver details are ignored. It returns 1 for
current FAILS and 2 for changed, invalid or incomplete results. It cannot authenticate
reports or detect a changed specification that produces identical metrics.
Review the model and baseline together before replacing a baseline.

Upgrade on a branch. Save the old JSON, install the exact new version, run npm ci
and doctor, repeat both the passing and failing checks, compare results and inspect
any changed trace. Restore the previous manifests, archives and baseline together
and rerun npm ci to roll back. Keep v5 and the tested v6 alias separate.
For help, provide the distributor or repository issue tracker with OS, Node version,
`stateprove --version`, redacted `stateprove doctor --json`, the command, exit status
and a minimal example. Remove private paths, credentials and business data first.

## 日本語

Node.js 20以上（推奨22）の信頼できる npm プロジェクトで使用します。
`npm install -D -E @stateprove/cli` で導入します。
探索・証明・実アクター再生は `npx stateprove xstate --help --lang ja`、
v6 の MCP ツールは [MCP ガイド](https://github.com/hakura040/stateprove/blob/main/docs/mcp.md)を参照してください。
E404 の場合は `npm view @stateprove/cli version` で公開先とアクセス権を確認してください。

~~~sh
npx stateprove init --lang ja
npx stateprove doctor --lang ja
npx stateprove ts stateprove/stock-bug.ts.txt
npx stateprove ts stateprove/stock.ts.txt > current.json
npx stateprove compare stateprove/baseline.json current.json
~~~

1行ずつ実行してください。既存の stateprove フォルダは上書きしません。
既定は既存プロジェクトの型検査に混ざらない .ts.txt です。通常の .ts も引き続き読み込めます。
型検査する場合は下記の v6 別名を固定版で導入し、`npx stateprove init demo --typed` で demo に生成します。
在庫3から TAKE を4回実行すると −1 になり、非負の不変条件に違反します。
3行目は意図的に終了1です。replay を確認し、stock-bug.ts.txt のコピーで
`context.units >= 0` を `context.units > 0` に変えて再検証します。
修正版 stock.ts.txt は PROVED、overflow は NONE になります。違反例も回帰試験に残します。

- DPP は `npx stateprove model.dpp --strict-ci --json`。証明、オーバーフローなし、証明書の検査成功を要求します。
- v5 は `npm i -D -E xstate@5.33.5` → `npx stateprove doctor v5` → `npx stateprove verify src/machine.ts`。TS2613 なら default export を確認します。
- v6 の名前付き machine と invariant は上記の ts で静的解析します。対象は純粋な整数演算等のサブセットです。型検査と実行は別途行います。
- v6 の実行には `npm i -D -E xstate-v6@npm:xstate@6.0.0-beta.12` → `npx stateprove doctor v6` → `npx stateprove v6 payment.cjs --junit`。runtime、model、options を公開する設定が必要です。verify と v6 は信頼できる入力に限定してください。

ディレクトリの検査には `npx stateprove verify src/machines --strict-ci --json > actual.json` を使い、
各コマンドの終了値を確認します。通常モードは未検証候補を警告し、厳格モードは失敗させます。
`npx stateprove inspect src/machines` と予定一覧を照合し、レビュー済みの正常結果を reviewed.json として保存します。
`npx stateprove compare reviewed.json actual.json` はファイルの追加・削除、イベント値、探索前提、
指定条件の変更を検出します。JUnit と SARIF はファイル別に出力します。
v6 の遷移0件は UNKNOWN です。初期状態だけを調べる場合に限り --initial-only を指定します。

TS はモデルと不変条件を個別に識別し、条件が直接 true を返す場合は比較を保留します。
条件の強化も要確認です。DPP はソース全体を比較します。旧版の基準はレビュー済みの旧ソースを
新CLIで再検証して移行してください。未確認の結果で基準を自動更新しないでください。

CI は生成した stateprove/stateprove.yml を確認して未使用の .github/workflows/stateprove.yml にコピーし、
自分のモデルと成果物も追加します。package.json、ロックファイル、サンプル、使用した配布物を一緒に管理し、
npm ci で復元します。検証コマンドの終了0は対象範囲で成功、1は違反、2は判定不能またはエラーです。
EXHAUSTED は設定した範囲の探索完了です。UNKNOWN、対象0件、attention は調査し、skipped と対象一覧も照合します。

更新は別ブランチで版を固定し、更新前後に同一コマンドの単一結果を JSON で保存します。
doctor、正常例、違反例を再実行し、compare で比較します。現在の違反は1、差分・不完全な結果は2です。
比較対象は判定、反例、探索範囲、件数などです。時間は除外します。同じ結果になる仕様変更や改ざんは検知できません。
基準の更新前に仕様と差分を確認し、問題時は依存定義・ロック・配布物・基準を旧版に戻して npm ci を実行します。
問い合わせは配布元またはアクセス可能な GitHub Issues に、OS、Node と CLI の版、
doctor --json、実行コマンド、終了値、最小再現例を添えてください。秘密情報や社内パスは削除します。

MIT OR Apache-2.0

## Batch status / 複数ファイルの終了値

For multiple input files, a file error (2) takes precedence over a violation (1)
in either order. Inspect each result before investigating the violation.
複数入力ではファイルエラー（2）を違反（1）より優先します。個別結果も確認してください。
[Command reference](https://github.com/hakura040/stateprove/blob/main/docs/cli.en.md) · [コマンド一覧](https://github.com/hakura040/stateprove/blob/main/docs/cli.md)

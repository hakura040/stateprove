# Stateprove 0.2.2 · Model size / モデル規模

[Measurements](https://hakura040.github.io/stateprove/capacity.html) · [日本語の測定表](https://hakura040.github.io/stateprove/capacity-ja.html) · [Raw data](samples.jsonl)

## Reproduce / 再現手順

Use Node 24.22.3 on Linux. Run from the repository root. The nested lockfile installs the published CLI independently of the workspace. The complete run takes several minutes. Use a separate file to keep the published results intact.

リポジトリ直下から実行します。計測対象はローカルの開発版ではなく、専用ロックファイルで固定した npm 配布版です。全件で数分かかります。公開値を上書きしないよう、再計測値は別ファイルに保存します。

~~~sh
cd benchmarks/capacity
npm ci --ignore-scripts --workspaces=false
node run.cjs --smoke
node run.cjs > local.jsonl
node summary.cjs local.jsonl
node summary.cjs samples.jsonl
~~~

## Scope / 条件

- Linux x64, AMD EPYC 9V74, cgroup CPU quota 2, 8 GiB. Node 24.22.3, TypeScript 5.9.3, XState 5.33.5 and 6.0.0-beta.12. Three sequential trials per case with rotating format order. No warm process. Host load and CPU scheduling vary.
- Ring and bug cases have N control states, N edges, one event and one integer. Start in s0 with x = 0. Each NEXT stores the destination index. In the bug case the last edge stores −1. Assert x ≥ 0 everywhere. CLI inputs use xstate FILE --prove for v5 JSON or v6 TypeScript, and FILE --json for DPP. A concrete search may supply the failure. Every successful bug run must report N NEXT events. This checks the model trace, without actor replay.
- Flags use xstate FILE on trusted generated CommonJS. One control state, b events toggling bits in one integer. Every bit pattern is reachable. Assert 0 ≤ x < 2ᵇ. Require 2ᵇ snapshots and b × 2ᵇ transitions for EXHAUSTED. maxStates is explicitly raised to 32,768. The last sample intentionally exceeds it. v5 uses its default 5 s timeout, v6 its default depth 100. The DPP proof command has no equivalent XState runtime to explore.
- An external 10 s per-process deadline includes CLI startup, input loading and JSON output but excludes fixture generation. Internal limits still apply. In particular the v6 TypeScript proof path requests a 5 s solver budget, not a wall-clock deadline. PROVED, FAILS and EXHAUSTED are different tasks. UNKNOWN and TIMEOUT never count as success. Median and maximum include unsuccessful attempts. peakKiB is the main CLI process high-water RSS, excluding child processes. SIGKILL leaves no peak sample.
- These synthetic inputs do not measure all guard shapes, context sizes, parallel actors or asynchronous IO. Use the numbers for sizing a first experiment, not as a capacity guarantee. This is not a language speed ranking.

正常・バグの両モデルで状態数と遷移数は同数です。バグ版では最後の遷移で不変条件に違反し、反例長も検査します。実アクター再生は含みません。ビット反転は有限探索専用です。結果一覧では、3回すべてと測定済みの小さい全サイズが時間内に正しく完了した場合だけ目安に採用します。中央値・最大値は未判定や時間切れも含みます。各形式のフロントエンドと内部予算は異なり、v6 の TypeScript 証明はソルバーに5秒の予算を要求します。これはプロセス全体の上限とは異なります。並行アクターや非同期処理、ガードの複雑さによる差は別途測定してください。

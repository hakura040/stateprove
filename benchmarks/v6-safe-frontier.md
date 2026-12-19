# Exhaustive safety search / 安全なモデルの全探索

The original and optimized searches completed every reachable subset
(EXHAUSTED). This checks the given inputs, not unbounded safety. The
refund handler accepts duplicates but credits at most once. Inventory
receives distinct line IDs. The clients each send once to a shared ledger
which must agree with the remaining ready clients.

全入力の部分集合を探索し、両版で状態数、遷移数、待ち行列の最大件数が一致しました。
返金は重複しても残高を一度だけ更新し、在庫は明細IDごとに減算します。子が
個別に送信する例では台帳残数と未送信の子の数の一致を検査します。

| Case | Inputs | States | Edges | Queue peak | Runtime calls before → after | ms before → after | Peak RSS MiB before → after |
|---|---:|---:|---:|---:|---:|---:|---:|
| refund | 13 | 8192 | 53248 | 1912 | 53248 → 169 | 2432.59 → 58.10 | 284.6 → 49.0 |
| inventory | 13 | 8192 | 53248 | 1912 | 53248 → 169 | 2343.41 → 60.10 | 284.2 → 49.0 |
| clients | 9 | 512 | 2304 | 148 | 2304 → 2304 | 870.67 → 705.83 | 224.1 → 228.4 |

Linux, Node 24.22.3, XState 6.0.0-beta.12. Medians of five separate
processes per version, alternating order. Baseline is the implementation
before this change. Time covers search only. RSS includes process startup.
The clients have distinct snapshots at the same depth, giving zero hits
and a small increase in peak RSS. Their time ranges overlap (732–1144 ms
before, 616–964 ms after). No consistent speedup is implied for that case.

各版で別プロセスを5回起動し、実行順を交互にした中央値です。RSSは起動を含みます。
子ごとの状態が異なる例では再利用は0件で、メモリが約1.9%増えました。
時間のばらつきも大きく、この例での高速化は確認できません。

Run from the repository root. Use `off` to disable both optimizations in
the current version for comparison. The harness checks exact subset and
edge counts. 現行版で最適化を切り替えて比較できます。

~~~sh
node benchmarks/v6-safe-frontier.cjs refund 13 off
node benchmarks/v6-safe-frontier.cjs refund 13
node benchmarks/v6-safe-frontier.cjs inventory 13 off
node benchmarks/v6-safe-frontier.cjs inventory 13
node benchmarks/v6-safe-frontier.cjs clients 9 off
node benchmarks/v6-safe-frontier.cjs clients 9
~~~

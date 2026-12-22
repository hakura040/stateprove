# Children that notify a parent

[Script](v6-population.cjs). The clients case of [the memory benchmark](v6-safe-frontier.md): n children each send TAKE once to a ledger, and the ledger count must equal the number of children still ready. Each child holds its own state, so step reuse finds no hit.

| n | Mode | States | Edges | Queue peak | Runtime calls | ms median (min–max) | Peak RSS MiB |
|---:|---|---:|---:|---:|---:|---:|---:|
| 9 | exploreSystem | 512 | 2304 | 148 | 2304 | 630.80 (574.23–699.21) | 123.6 |
| 9 | exploreReplicas, symmetry:false | 512 | 2304 | 148 | 2304 | 700.44 (597.98–753.44) | 122.1 |
| 9 | exploreReplicas with parent | 10 | 9 | 1 | 9 | 24.88 (18.69–27.06) | 45.9 |
| 12 | exploreSystem | 4096 | 24576 | 988 | 24576 | 5419.53 (4905.80–5901.65) | 135.0 |
| 12 | exploreReplicas, symmetry:false | 4096 | 24576 | 988 | 24576 | 5378.35 (5060.36–5595.79) | 135.6 |
| 12 | exploreReplicas with parent | 13 | 12 | 1 | 12 | 27.00 (20.39–29.74) | 46.3 |
| 16 | exploreReplicas with parent | 17 | 16 | 1 | 16 | 31.69 (26.92–41.85) | 47.7 |
| 18 | exploreReplicas with parent | 19 | 18 | 1 | 18 | 24.79 (21.64–26.60) | 47.5 |

Linux, Node 22.23.5, XState 6.0.0-beta.12. Five separate processes per cell, run in turn. Time covers search only; replicas time includes building the population and calling each parent handler twice. RSS includes process startup. The reduced times are close to process noise, so they show only that the cost no longer grows with 2^n.

各セルを別プロセスで5回実行した中央値です。通常探索は 2^n 状態、親を持つ集団は n+1 状態です。縮約側の時間は誤差に近く、2^n で増えなくなったことだけを示します。

## Scope

- The parent sees its own data context and the message type. The invariant sees counts and that context. No condition can observe a child name or incarnation, so a permutation of children maps every run onto a run of the same model.
- A key without the parent context, or without the unsent parent inputs, merges states that differ (tests/v6-population.test.cjs fails on both).
- Conditions that name children use exploreSystem. Its reductions keep each recipient and incarnation distinct.
- Not covered: children with context, guards, timers, messages from the parent to the children, spawn and restarts.

~~~sh
node benchmarks/v6-population.cjs system 12
node benchmarks/v6-population.cjs full 12
node benchmarks/v6-population.cjs replicas 12
~~~

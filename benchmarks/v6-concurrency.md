# XState v6 concurrency checks / 並行探索の測定

Run `node benchmarks/v6-concurrency.cjs` from the repository root. Each
[synthetic fixture](v6-concurrency.cjs) has one coordinator and N clients.
We inject a missing safety check in each coordinator. Both methods found
35/35 violations and replayed each on live actors. These are early-failure
searches with a 256-state limit, so timings do not estimate exhaustive proof
costs. One fresh Linux Node process per cell, one sample, no warm-up.
Time covers search only. RSS is the process peak through replay. DPOR
uses a first-level probe on wide batches. Transition counts cover search
edges and exclude speculative comparisons and separate probes.

各行は子N体と親1体を持つ合成例です。返金、在庫、充電開始、ACK、ロック、
緊急停止、権限確認の不具合を検出します。充電器と通信は時計を1ms進めた直後に
配送可能になります。全ケースで両方式とも実アクターでの反例再生に成功しました。
各セルは別プロセスで1回測定した探索時間と再生までの最大RSSです。
反例の早期発見を測っており、安全なモデルの全探索性能は示しません。

| Case | N | BFS states | DPOR states | BFS ms | DPOR ms | BFS MiB | DPOR MiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| refund | 2 | 4 | 3 | 14.33 | 15.01 | 34.8 | 34.9 |
| refund | 4 | 11 | 3 | 18.08 | 13.19 | 37.2 | 34.9 |
| refund | 8 | 37 | 3 | 63.71 | 13.08 | 47.6 | 37.3 |
| refund | 16 | 137 | 3 | 252.81 | 21.9 | 81.1 | 38.3 |
| refund | 32 | 256 | 3 | 1061.41 | 17.96 | 264.3 | 41.7 |
| inventory | 2 | 4 | 3 | 9.87 | 11.22 | 34.9 | 35.0 |
| inventory | 4 | 11 | 3 | 19.31 | 9.43 | 37.1 | 34.9 |
| inventory | 8 | 37 | 3 | 43.32 | 15.71 | 47.4 | 37.3 |
| inventory | 16 | 137 | 3 | 178.42 | 13.19 | 83.5 | 38.2 |
| inventory | 32 | 256 | 3 | 981.51 | 16.64 | 249.4 | 41.5 |
| charger | 2 | 4 | 3 | 8.38 | 12.42 | 34.8 | 34.9 |
| charger | 4 | 6 | 3 | 8.93 | 9.14 | 35.7 | 34.9 |
| charger | 8 | 10 | 3 | 11.07 | 11.01 | 37.8 | 36.6 |
| charger | 16 | 18 | 3 | 21.65 | 11.52 | 42.9 | 37.8 |
| charger | 32 | 34 | 3 | 43.24 | 13.06 | 52.0 | 39.9 |
| protocol | 2 | 4 | 3 | 7.02 | 12.76 | 34.8 | 34.8 |
| protocol | 4 | 6 | 3 | 9.24 | 8.36 | 35.8 | 34.8 |
| protocol | 8 | 10 | 3 | 14.87 | 8.43 | 37.4 | 36.4 |
| protocol | 16 | 18 | 3 | 19.16 | 10.43 | 43.2 | 37.7 |
| protocol | 32 | 34 | 3 | 38.3 | 15.59 | 52.2 | 40.1 |
| lock | 2 | 4 | 3 | 8.45 | 9.62 | 34.9 | 34.9 |
| lock | 4 | 11 | 3 | 13.72 | 8.58 | 37.0 | 34.9 |
| lock | 8 | 37 | 3 | 38.26 | 12.61 | 47.2 | 37.3 |
| lock | 16 | 137 | 3 | 146.66 | 15.91 | 82.1 | 38.4 |
| lock | 32 | 256 | 3 | 735.5 | 27.92 | 267.7 | 41.3 |
| stop | 2 | 5 | 3 | 8.96 | 9.9 | 34.9 | 34.9 |
| stop | 4 | 14 | 3 | 14.31 | 9.3 | 37.3 | 35.1 |
| stop | 8 | 44 | 3 | 33.55 | 15.05 | 47.3 | 37.4 |
| stop | 16 | 152 | 3 | 158.6 | 15.44 | 81.8 | 38.2 |
| stop | 32 | 256 | 3 | 719.25 | 18.49 | 248.6 | 41.3 |
| agent | 2 | 4 | 4 | 6.98 | 11.06 | 34.8 | 34.9 |
| agent | 4 | 8 | 10 | 12.5 | 17.53 | 35.9 | 38.1 |
| agent | 8 | 16 | 3 | 17.85 | 9.11 | 37.6 | 35.5 |
| agent | 16 | 32 | 3 | 28.46 | 8.5 | 46.3 | 36.9 |
| agent | 32 | 64 | 3 | 153.02 | 10.5 | 62.0 | 39.1 |

# XState v6 delivery pair reuse / 配送ペアの再利用

Run `node benchmarks/v6-pairs.cjs` after npm ci. To include an older checkout,
pass its trusted packages/xstate/v6.cjs path. Node 24.22.3 on Linux, one warm-up
and seven timed runs with rotating execution order. Times are medians in ms.
The invariant is checked after every prefix. Replay of the failing variant
(one unit over the limit) is checked outside the timed runs.

初期化後に同じ計測を7回行い、実行順を順送りして中央値を採用しました。
一つの宛先に8件を配送し、在庫数だけを更新します。SKU が違っても同じ状態に到達する例です。
全件で上限違反の反例も別途再生しています。

|Input / 入力|Previous sleep (7d549a5)|Sleep|DPOR|BFS|Auto|Auto states|
|---|---:|---:|---:|---:|---:|---:|
|Identical / 同一|125.34|13.50|16.85|40.21|0.95|9|
|Distinct SKU / 異なるSKU|104.32|17.58|29.70|37.71|37.90|256|

Sleep and DPOR each reused 629 of 769 comparisons. At most 4096 decisions are
stored per search. Once full, the table still serves hits and evaluates misses.
The key retains all actor snapshots and delivery indices. Pending indices and
sleep sets are checked separately. No result is shared between searches.

状態数が減らない入力でも同じ状態での可換性判定を再利用できます。上限は探索ごとに4096組です。
異なる配送順で別々の状態に到達する場合、再利用の効果は小さくなります。
auto は常に最速とは限りません。単一の合成例での結果です。

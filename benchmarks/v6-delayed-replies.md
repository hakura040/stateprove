# Answers that arrive late

[Script](v6-delayed-replies.cjs). n buyers may each ASK once and CANCEL once. The parent holds two units. A cancelled buyer returns a late GRANT. Held units, remaining units and waiting GRANT answers must total two.

| n | replyDelivery | Search | States | Edges | Queue peak | ms median (min–max) | Peak RSS MiB |
|---:|---|---|---:|---:|---:|---:|---:|
| 4 | ordered | symmetry:false | 16401 | 58976 | 3863 | 6045 (5902–6111) | 177.6 |
| 4 | ordered | reduced | 785 | 2510 | 178 | 276 (262–286) | 113.8 |
| 6 | immediate | reduced | 124 | 364 | 29 | 68 (60–73) | 63.4 |
| 6 | ordered | reduced | 6973 | 30198 | 1163 | 2244 (2153–2269) | 158.7 |
| 6 | unordered | reduced | 6973 | 30198 | 1163 | 2183 (2120–2260) | 158.0 |
| 8 | ordered | reduced | 36093 | 184726 | 4705 | 15072 (14892–15253) | 463.6 |

Linux, Node 22.23.5, XState 6.0.0-beta.12. Separate processes, run one at a time. Five runs per cell, two for n = 8. RSS includes process startup.

Delay multiplies the states even after reduction: 56 times more than immediate answers at n = 6. Start with few children and set maxStates. ordered and unordered agree here because each buyer has at most one waiting answer.

遅延を入れると、縮約しても状態数は大きく増えます（6台で即時の56倍）。少ない台数から始め、maxStates を指定してください。この例では1台あたりの配送中の応答が最大1件なので、ordered と unordered は同じ結果です。

## Scope

- Waiting answers are part of the parent state. Delivering one is a step of the search, so a trace replays on live actors.
- The key holds, for each child, its state, remaining inputs and waiting answers. Sorting these rows is the only merging. The condition sees totals by type.
- Duplicate answers and delayed messages from child to parent are not explored. A child that waits forever is not reported as such.
- symmetry:false also keys the runtime message counter. An endless exchange therefore never repeats a state there and ends at a limit.

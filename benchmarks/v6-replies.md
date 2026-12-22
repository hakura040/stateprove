# A parent that answers

[Script](v6-replies.cjs). n buyers each ASK once. The parent holds two units and answers GRANT or DENY to the sender. The number of holders plus remaining units must stay two.

| n | Mode | States | Edges | Queue peak | ms median (min–max) | Peak RSS MiB |
|---:|---|---:|---:|---:|---:|---:|
| 5 | symmetry:false | 86 | 145 | 31 | 64.03 (54.89–68.99) | 56.5 |
| 5 | reduced | 6 | 5 | 1 | 18.26 (17.46–21.64) | 45.0 |
| 8 | symmetry:false | 1801 | 5440 | 563 | 1068.57 (1056.09–1168.27) | 129.5 |
| 8 | reduced | 9 | 8 | 1 | 17.74 (15.64–22.03) | 45.9 |
| 32 | reduced | 33 | 32 | 1 | 40.19 (34.14–41.76) | 53.5 |

Linux, Node 22.23.5, XState 6.0.0-beta.12. Five separate processes per cell, run one at a time. Time includes building the population. RSS includes process startup. The small reduced cases are dominated by startup noise.

各セルを別プロセスで1つずつ、5回実行した中央値です。小さい縮約例の時間は起動直後のばらつきが主です。

## Scope

- An answer goes to the sender or to every child. A callback never sees the sender, so permuting children maps runs onto runs of the same model. An answer to one child selected by name is not equivariant and is not offered.
- The runtime drains a message and its answer within one input. Delayed, lost or overtaken answers are not explored.
- Ordinary BFS also keys the runtime message counter, so it can report more states than the model has. Verdicts agree.
- tests/v6-replies.test.cjs compares verdict, shortest witness length and orbit count with a reference that does not use XState or the replica builder.

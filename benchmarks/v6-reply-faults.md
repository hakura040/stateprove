# Answers that arrive twice or never

[Script](v6-reply-faults.cjs). n buyers may each ASK once and CANCEL once. The parent holds two units. A cancelled buyer gives a late GRANT back once. No unit may be created, and no buyer may stay in `waiting`.

| n | Duplicates | Losses | Search | States | Edges | ms median (min–max) | Peak RSS MiB |
|---:|---:|---:|---|---:|---:|---:|---:|
| 3 | 1 | 1 | full | 1956 | 5886 | 1008 (980–1155) | 131.8 |
| 3 | 1 | 1 | reduced | 376 | 1030 | 237 (167–286) | 89.3 |
| 4 | 0 | 0 | reduced | 215 | 500 | 146 (103–161) | 69.5 |
| 4 | 1 | 0 | reduced | 735 | 2160 | 471 (342–489) | 123.2 |
| 4 | 0 | 1 | reduced | 505 | 1479 | 307 (254–346) | 102.3 |
| 4 | 1 | 1 | reduced | 1635 | 5626 | 698 (598–909) | 127.7 |
| 5 | 1 | 1 | reduced | 5089 | 20227 | 2381 (1954–2683) | 144.5 |
| 6 | 1 | 1 | reduced | 12810 | 56169 | 6406 (6406–6406) | 172.1 |

Linux, Node 22.23.5, XState 6.0.0-beta.12, unordered delivery. Separate processes, run one at a time. Five runs per cell, one for n = 6. RSS includes process startup.

One duplicate and one loss multiply the states by 7.6 at n = 4. Start with one of each.

重複と消失を1回ずつ許すと、4台で状態数は7.6倍になります。まず1回ずつで試してください。

## Scope

- Budgets are totals for the population. EXHAUSTED says nothing about more duplicates or losses than given.
- A repeated delivery leaves a copy in the parent state, so traces replay on live actors.
- STUCK is judged only where nothing can happen any more. If the reduced graph has a cycle, the result is UNKNOWN with ENDLESS_EXCHANGE, because a waiting child could be missed.
- Remaining inputs are assumed to arrive eventually. A child that depends on an input that a user may never give is not reported.
- With symmetry:false the runtime message counter is part of the key, so an endless exchange ends at a limit instead.
- Duplicate or lost messages from child to parent are not explored.

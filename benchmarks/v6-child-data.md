# Children with their own data

[Script](v6-child-data.cjs). n buyers each PAY once and may send the charge again after a timeout, up to the given number of tries. The parent charges each order once. No order may be charged more than its amount.

- distinct: each child has its own order number.
- same: every child has the same order number.
- none: no data. The number of the try is part of the state name, and the parent records nothing.

| n | Tries | Data | Search | States | Edges | ms median (min–max) | Peak RSS MiB |
|---:|---:|---|---|---:|---:|---:|---:|
| 2 | 2 | distinct | full | 576 | 1632 | 377 (308–386) | 92.2 |
| 2 | 2 | distinct | reduced | 324 | 756 | 168 (161–186) | 79.6 |
| 2 | 2 | same | reduced | 171 | 378 | 91 (85–134) | 64.0 |
| 2 | 2 | none | reduced | 136 | 320 | 71 (68–110) | 59.2 |
| 2 | 3 | distinct | reduced | 1089 | 2772 | 441 (380–494) | 112.9 |
| 3 | 2 | distinct | reduced | 5832 | 20412 | 2197 (2000–2603) | 261.0 |
| 3 | 2 | same | reduced | 1140 | 3591 | 567 (522–713) | 125.8 |
| 3 | 2 | none | reduced | 816 | 2720 | 378 (363–391) | 119.1 |

Linux, Node 22.23.5, XState 6.0.0-beta.12, ordered delivery. Separate processes, run one at a time, five runs per cell. RSS includes process startup.

Children with different data cannot be merged, so the states of independent orders multiply: 18 for one child, 324 for two, 5832 for three. Give every child the same data when its values do not matter.

違うデータを持つ子はまとめられず、独立した注文の状態数は掛け算で増えます（1台18、2台324、3台5832）。値を区別する必要がなければ、全員に同じデータを渡してください。

## Scope

- The key holds each child's data next to its state, remaining inputs and waiting answers. Rows are sorted, so data moves together with its child.
- Keys of data are stored in name order, for the search and for callbacks. Equal remaining inputs count as one kind. In the prototype these two changes took three children from 58624 to 5832 states.
- The condition receives a list sorted by content, never an index or a name.
- There is no fixed bound on values. Limits end a growing search as UNKNOWN.
- Answers carry no data. Messages from child to parent are immediate.

Searches without child data keep their state counts. Their time stayed within the spread of seven alternating runs against the previous version.

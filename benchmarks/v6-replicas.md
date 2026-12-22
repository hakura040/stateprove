# XState v6 replica comparison

Node v24.22.3 linux x64. Median ms of three runs after warmup, including model construction.

| Children | Full states | Reduced states | Full edges | Reduced edges | Full ms | Reduced ms |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 64 | 7 | 192 | 6 | 30.31 | 1.18 |
| 8 | 256 | 9 | 1024 | 8 | 152.76 | 1.27 |
| 10 | 1024 | 11 | 5120 | 10 | 925.21 | 1.46 |
| 16 | — | 17 | — | 16 | — | 1.79 |
| 32 | — | 33 | — | 32 | — | 3.80 |
| 64 | — | 65 | — | 64 | — | 14.02 |

Run `node benchmarks/v6-replicas.cjs` from the repository root. Each child
can receive one ACK. Full BFS distinguishes all subsets of recipients. The
reduced search distinguishes how many received ACK, so this particular model
has n + 1 classes. Dashes indicate unmeasured full runs. The timing includes
both fewer expansions and the cheaper population key. Results do not predict
speedups for arbitrary interacting actors.

The API builds a passive root and flat independent replicas using XState v6.
A permutation preserves the invariant because only counts are visible. It
also preserves successors because each child follows the same local table,
and the key pairs every local state with its remaining delivery slots. For
each equivalent choice the search retains one concrete address for replay.

Run `node benchmarks/v6-replicas-differential.cjs` for the 16 total transition
tables with two states and two event types, one to three children, and all
target counts including one unreachable count. All 192 cases agreed on the
verdict and shortest witness length. Both searches replayed all 120 failures
on live actors.

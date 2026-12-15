# Proof worker B, B-2 (math/SML_B_Prune_Size.lean, cover_contains). The bounded jumps of OP-88 with k counters in a chain
# 0 <= x1 <= ... <= xk <= M (x_k jumps to any value up to M, x_i to any value up to x_{i+1}). A forward search that drops the states
# dominated (gaps) by a kept state keeps every reachable state: C(M + k, k) of them, growing with M (asserted, k = 2, 3).
# The backward search from the bad set "every gap x1 - 0, x2 - x1, ... is at least K" (closed upwards), over the gaps with M left free,
# has a basis of minimal elements computed without M (so its size does not depend on M), and answers for every M at once: the start (gaps 0, ..., 0, M)
# reaches the bad set iff it is above an element of the basis. That answer agrees with the forward search for M = 0 .. 14 (asserted).
# Written and run by the same AI as the proof (not an independent check). Not V53. Not run on Windows.
import itertools, math
def dom(s, t):  # gaps of s at most those of t, the order kept (as Dom in SML_B_Gap_Order.lean), values 0, x1, .., xk, M
    for i, j in itertools.product(range(len(s)), repeat=2):
        if s[i] <= s[j] and not (s[j] - s[i] <= t[j] - t[i]): return False
    return True
def succ(x, M):
    k = len(x); out = []
    for i in range(k):
        hi = M if i == k - 1 else x[i + 1]
        for v in range(x[i], hi + 1):
            y = list(x); y[i] = v; out.append(tuple(y))
    return out
def pruned_forward(k, M):
    vec = lambda x: (0,) + x + (M,)
    kept = [tuple([0] * k)]; todo = list(kept)
    while todo:
        x = todo.pop()
        for y in succ(x, M):
            if any(dom(vec(y), vec(z)) for z in kept): continue
            kept = [z for z in kept if not dom(vec(z), vec(y))] + [y]; todo.append(y)
    return kept
def basis(k, K):  # backward over gaps (g1 .. gk, g_{k+1} = M - xk), componentwise order (a simulation here: no strict guards)
    B = {tuple([K] * k + [0])}; changed = True
    le = lambda a, b: all(p <= q for p, q in zip(a, b))
    while changed:
        changed = False
        for b in list(B):
            for i in range(k):  # x_i := x_i + d moves d from gap i + 1 to gap i
                for d in range(0, b[i] + 1):
                    s = list(b); s[i] -= d; s[i + 1] += d; s = tuple(s)
                    if not any(le(c, s) for c in B):
                        B = {c for c in B if not le(s, c)} | {s}; changed = True
    return B
for k in (2, 3):
    for M in range(0, 9 if k == 2 else 6):
        kept = pruned_forward(k, M)
        assert len(kept) == math.comb(M + k, k), (k, M, len(kept))
    print(f'{k} counters: the pruned forward search keeps C(M + {k}, {k}) states for M = 0 .. {8 if k == 2 else 5} (no state is dropped)')
for k in (2, 3):
    for K in (1, 2, 3):
        B = basis(k, K)
        for M in range(0, 15):
            start = tuple([0] * k + [M])
            back = any(all(p <= q for p, q in zip(b, start)) for b in B)
            # forward: is some reachable state bad?
            seen = {tuple([0] * k)}; todo = list(seen)
            while todo:
                for y in succ(todo.pop(), M):
                    if y not in seen: seen.add(y); todo.append(y)
            fwd = any(all(g >= K for g in [x[0]] + [x[i + 1] - x[i] for i in range(k - 1)]) for x in seen)
            assert back == fwd, (k, K, M)
        print(f'{k} counters, K = {K}: the backward basis (computed without M) has {len(B)} elements, and agrees with the forward search for M = 0 .. 14')

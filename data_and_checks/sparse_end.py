import numpy as np
def allsums_distinct(a, A, B):
    n = len(a); P = np.concatenate(([0], np.cumsum(np.array(a, dtype=np.int64))))
    i, j = np.triu_indices(n + 1, k=1); V = A * (P[j] - P[i]) + B * (j - i)
    return len(np.unique(V)) == len(V)
def spread(a, c):
    n = len(a); P = np.concatenate(([0], np.cumsum(np.array(a, dtype=np.int64)))); z = 2 * P - c * np.arange(n + 1); return z.max() - z.min()
def E(a):
    n = len(a); P = np.concatenate(([0], np.cumsum(np.array(a, dtype=np.int64)))); e = 0
    for L in range(1, n + 1): e += len(np.unique(P[L:] - P[:-L]))
    return e
# increasing arrangement
for n in (10, 50, 200):
    a = list(range(1, n + 1)); W = spread(a, n + 1)
    fails = [A for A in range(2, n + 1) if not allsums_distinct(a, A, 1)]
    least = next(A for A in range(2, n + 1) if allsums_distinct(a, A, 1))
    print('increasing, n=%d: W = %d (floor(n^2/4) = %d); E = all runs: %s; least A with A*id+1 perfect: %d; largest A that fails: %s; n/2 = %d' % (n, W, n * n // 4, E(a) == n * (n + 1) // 2, least, max(fails) if fails else None, n // 2))
# Welch permutation g^k mod p, k = 0..p-2
def prim_roots(p, how_many=6):
    out = []
    for g in range(2, p):
        x = 1; ok = True
        for k in range(1, p - 1):
            x = x * g % p
            if x == 1: ok = False; break
        if ok: out.append(g)
        if len(out) == how_many: break
    return out
for p in (101, 503):
    n = p - 1; res = []
    for g in prim_roots(p):
        a = [pow(g, k, p) for k in range(n)]; assert sorted(a) == list(range(1, p))
        assert E(a) == n * (n + 1) // 2
        Wmin = min(spread(a, c) for c in (n + 1 - 0.5, n + 1, n + 1.5, p, p + 1))
        fails = [A for A in range(2, 3 * int(n ** 0.5) + 40) if not allsums_distinct(a, A, 1)]
        res.append((max(fails) if fails else 1, g, spread(a, n + 1)))
    print('Welch, p=%d (n=%d): E = all runs for each root; largest A (B = 1) with a repeated sum, by root: %s; sqrt n = %.1f; (largest failing A, root, spread W) for the best root: %s; lemma threshold 2W/(n+1) = %.1f' % (p, n, sorted(x[0] for x in res), n ** 0.5, min(res), 2 * min(res)[2] / (n + 1)))

import numpy as np, random, math
def stats(a, cells):
    n = len(a); P = np.concatenate(([0], np.cumsum(np.array(a, dtype=np.int64)))); T = int(P[-1])
    i, j = np.triu_indices(n + 1, k=1); S = P[j] - P[i]
    width = T / cells; c = np.minimum(((S - 1) / width).astype(np.int64), cells - 1) * 2 + (S % 2)
    r = np.bincount(c, minlength=2 * cells).astype(float)
    edges = [int(math.floor(k * width)) for k in range(cells + 1)]; edges[-1] = T
    t = np.zeros(2 * cells)
    for k in range(cells):
        lo, hi = edges[k] + 1, edges[k + 1]
        ev = hi // 2 - (lo - 1) // 2; t[2 * k] = ev; t[2 * k + 1] = (hi - lo + 1) - ev
    pois = float(np.sum(np.where(t > 0, t * (1 - np.exp(-r / np.maximum(t, 1))), 0)))
    cap = float(np.sum(np.minimum(r, t)))
    return pois / n / n, cap / n / n
n = 1152
for seed in (7, 11):
    random.seed(seed); perms = []
    for _ in range(40):
        b = list(range(1, n + 1)); random.shuffle(b); perms.append(b)
    for cells in (16, 32, 64, 128):
        R = np.array([stats(b, cells) for b in perms])
        print('seed %d, %3d intervals x 2 parities: formula %.4f, bound %.4f (sd %.4f)' % (seed, cells, R[:,0].mean(), R[:,1].mean(), R[:,1].std()))

import numpy as np, random, math, sys
def stats(a, cells=64):
    n = len(a); P = np.concatenate(([0], np.cumsum(np.array(a, dtype=np.int64)))); T = int(P[-1])
    i, j = np.triu_indices(n + 1, k=1); S = P[j] - P[i]
    count = len(np.unique(S))
    width = T / cells; c = np.minimum(((S - 1) / width).astype(np.int64), cells - 1) * 2 + (S % 2)
    r = np.bincount(c, minlength=2 * cells).astype(float)
    edges = [int(math.floor(k * width)) for k in range(cells + 1)]; edges[-1] = T
    t = np.zeros(2 * cells)
    for k in range(cells):
        lo, hi = edges[k] + 1, edges[k + 1]
        ev = hi // 2 - (lo - 1) // 2; t[2 * k] = ev; t[2 * k + 1] = (hi - lo + 1) - ev
    pois = float(np.sum(np.where(t > 0, t * (1 - np.exp(-r / np.maximum(t, 1))), 0)))
    cap = float(np.sum(np.minimum(r, t)))
    return count / n / n, pois / n / n, cap / n / n
random.seed(7); n = 1152; res = []
for _ in range(40):
    b = list(range(1, n + 1)); random.shuffle(b); res.append(stats(b))
R = np.array(res)
print('40 uniformly random permutations of 1..%d: count %.4f (sd %.4f), formula %.4f, bound %.4f (sd %.4f); largest |count-formula| %.4f' % (n, R[:,0].mean(), R[:,0].std(), R[:,1].mean(), R[:,2].mean(), R[:,2].std(), np.abs(R[:,0]-R[:,1]).max()))
# box fill for ceil(pi/2), ceil(pi/4)
def fill(a, d):
    v = np.array([-(-x // d) for x in a], dtype=np.int64); P = np.concatenate(([0], np.cumsum(v))); T = int(P[-1])
    i, j = np.triu_indices(len(a) + 1, k=1); return len(np.unique(P[j] - P[i])) / T
n = 1024
for d in (2, 4):
    f = []
    for _ in range(10):
        b = list(range(1, n + 1)); random.shuffle(b); f.append(fill(b, d))
    print('ceil(pi/%d), n=%d: uniformly random permutation fills %.3f of the box (10 samples, %.3f to %.3f); increasing %.3f' % (d, n, np.mean(f), min(f), max(f), fill(list(range(1, n + 1)), d)))

# Coordinator's test of "every shape has its own random level": shuffle an arrangement inside 16 equal stretches of
# positions (the shape is kept, the fine order is random), count the distinct run sums, and compare with the
# occupancy formula sum over cells of t (1 - exp(-r/t)), cells = 64 equal intervals of [1,T] split by parity,
# r = runs with sum in the cell, t = integers in the cell.
import numpy as np, random, math, sys
D = sys.argv[1].rstrip('/') + '/'
def load(f): return [int(x) for x in open(D + f).read().split()]
def stats(a, cells=64):
    n = len(a); P = np.concatenate(([0], np.cumsum(np.array(a, dtype=np.int64)))); T = int(P[-1])
    i, j = np.triu_indices(n + 1, k=1); S = P[j] - P[i]
    count = len(np.unique(S))
    width = T / cells; c = np.minimum(((S - 1) / width).astype(np.int64), cells - 1) * 2 + (S % 2)
    r = np.bincount(c, minlength=2 * cells).astype(float)
    # integers of each parity in each interval
    edges = [int(math.floor(k * width)) for k in range(cells + 1)]; edges[-1] = T
    t = np.zeros(2 * cells)
    for k in range(cells):
        lo, hi = edges[k] + 1, edges[k + 1]                     # integers lo..hi
        ev = hi // 2 - (lo - 1) // 2; t[2 * k] = ev; t[2 * k + 1] = (hi - lo + 1) - ev
    pois = float(np.sum(np.where(t > 0, t * (1 - np.exp(-r / np.maximum(t, 1))), 0)))
    cap = float(np.sum(np.minimum(r, t)))
    return count / n / n, pois / n / n, cap / n / n
def shuffled(a, stretches=16, pairs=False, rng=random):
    n = len(a); out = []
    for s in range(stretches):
        blk = a[s * n // stretches:(s + 1) * n // stretches]
        if pairs:
            pr = [blk[k:k + 2] for k in range(0, len(blk), 2)]; rng.shuffle(pr); blk = [x for p in pr for x in p]
        else:
            blk = blk[:]; rng.shuffle(blk)
        out += blk
    return out
random.seed(2)
k8 = load('graft_cells_t8_g36_res_8twosided_t1.perm'); n = len(k8); odd = [x for x in k8 if x % 2 == 1]
def blocks(K):
    W = n // K; ev = []
    for j in range(K):
        for i in range(W // 4): ev += [j * W + W - 2 - 4 * i, j * W + 4 + 4 * i]
    return ev + odd
shapes = [('straight line (a uniformly random permutation)', None), ('one block of even entries, then the odd block', blocks(1)),
          ('two blocks, then the odd block', blocks(2)), ('eight levels, level 2 behind the odd block', k8)]
print('n = %d; each line: the arrangement itself | shuffled inside 16 stretches, mean of 6: counted, occupancy formula, box cap by cells' % n)
for name, a in shapes:
    if a is None:
        res = []
        for _ in range(6):
            b = list(range(1, n + 1)); random.shuffle(b); res.append(stats(b))
        print('%-48s: itself   -    | counted %.4f, formula %.4f, cap %.4f' % (name, np.mean([x[0] for x in res]), np.mean([x[1] for x in res]), np.mean([x[2] for x in res])))
    else:
        own = stats(a)
        for label, pairs in (('entries free', False), ('pairs kept', True)):
            res = [stats(shuffled(a, pairs=pairs)) for _ in range(6)]
            print('%-48s: itself %.4f | %s: counted %.4f, formula %.4f, cap %.4f' % (name, own[0], label, np.mean([x[0] for x in res]), np.mean([x[1] for x in res]), np.mean([x[2] for x in res])))
print('(1 + e^-2)/4 = %.4f' % ((1 + math.exp(-2)) / 4))

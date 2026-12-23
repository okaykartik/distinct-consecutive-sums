# Pairs of runs with equal sums between the two classes of prefix sums (Section 6.1 of the paper).
# For a sequence of positive integers let A and B be the sets of its even and of its odd prefix sums.
# "links" = sum over d > 0 of r_A(d) r_B(d): pairs of a run between two points of A and a run between two points
# of B with the same sum.  Identity (6.1) of the paper: the number of pairs of runs with equal odd sums equals
# links + M.  For the values 2 pi(i) + 1 the class A consists of the prefix sums at even positions.
# usage: python3 -I links_between_classes.py > links_between_classes.log
import numpy as np, os
HERE = os.path.dirname(os.path.abspath(__file__))
def is_primitive(g, p):
    x = 1
    for k in range(1, p - 1):
        x = x * g % p
        if x == 1: return False
    return True
def chain(p, cut=0):
    assert is_primitive(p - 2, p)
    m = p - 1; w = [pow(-2, u, p) for u in range(m)]
    arr = []
    for t in range(m): arr += [m + w[t], m + 1 - w[(t - 1) % m]]
    assert sorted(arr) == list(range(1, 2 * m + 1))
    return arr[cut:] + arr[:cut]
def second(p):
    assert is_primitive(p - 2, p)
    mm = (p - 1) // 2; x = [pow(-2, t, p) for t in range(mm)]
    arr = []
    for t in range(mm): arr += [x[t], p - x[(t - 1) % mm]]
    arr.append(p); assert sorted(arr) == list(range(1, p + 1))
    return arr
def analyse(name, vals):
    n = len(vals); Q = np.concatenate([[0], np.cumsum(np.array(vals, dtype=np.int64))])
    A = Q[Q % 2 == 0]; B = Q[Q % 2 == 1]
    def diffs(X):
        d = X[None, :] - X[:, None]; return d[d > 0]
    dA, dB = diffs(A), diffs(B)
    uA, cA = np.unique(dA, return_counts=True); uB, cB = np.unique(dB, return_counts=True)
    _, iA, iB = np.intersect1d(uA, uB, return_indices=True)
    links = int((cA[iA] * cB[iB]).sum())
    D = np.abs((A[None, :] - B[:, None]).ravel())
    uo, co = np.unique(D, return_counts=True)
    pairs_odd = int((co * (co - 1) // 2).sum()); lost_odd = int((co - 1).sum())
    ue, ce = np.unique(np.concatenate([dA, dB]), return_counts=True); lost_even = int((ce - 1).sum())
    h = n // 4
    print('%s: n = %d, |A| = %d, |B| = %d' % (name, n, len(A), len(B)))
    print('   links = %d = %.5f n^2;  binom(n/4, 2) = %d;  binom(|B|, 2) = %d' % (links, links / n ** 2, h * (h - 1) // 2, len(B) * (len(B) - 1) // 2))
    print('   pairs of runs with equal odd sums = %d = %.5f n^2, so M = %d = %.5f n^2' % (pairs_odd, pairs_odd / n ** 2, pairs_odd - links, (pairs_odd - links) / n ** 2))
    print('   odd sums lost = %d = %.5f n^2;  even sums lost = %d = %.5f n^2' % (lost_odd, lost_odd / n ** 2, lost_even, lost_even / n ** 2))
    big = co[co > 2]
    print('   odd sums taken by 2 runs: %d; by more than 2: %d (largest multiplicity %d; these account for %d pairs)'
          % (int((co == 2).sum()), len(big), int(co.max()), int((big * (big - 1) // 2).sum())))
for p in (557, 1109):
    c = chain(p); analyse('chain, p = %d, cut before position 0, values 2 pi + 1' % p, [2 * v + 1 for v in c])
analyse('second arrangement, p = 1109, values 2 pi + 1', [2 * v + 1 for v in second(1109)])
for f in ('two_blocks_n1152.perm', 'fixed_parity_searched_n1280.perm'):
    p = [int(x) for x in open(os.path.join(HERE, 'arrangements', f)).read().split()]
    analyse('%s, values pi' % f, p)

# the heavy odd sums of the chain: which runs carry them
from collections import Counter, defaultdict
c = chain(557); vals = [2 * v + 1 for v in c]; n = len(vals)
Q = np.concatenate([[0], np.cumsum(np.array(vals, dtype=np.int64))])
runs = defaultdict(list)
for i in range(n + 1):
    for j in range(i + 1, n + 1, 2):
        runs[int(Q[j] - Q[i])].append((i, j - i))
heavy = {s: v for s, v in runs.items() if len(v) > 2}
print('chain, p = 557: the odd sums taken by more than two runs')
for s, v in sorted(heavy.items()):
    L = Counter(l for _, l in v); par = Counter(i % 2 for i, _ in v)
    print('   sum %d: %d runs; lengths %s; starting at even / odd positions (counted from 0): %d / %d; pairs %d'
          % (s, len(v), dict(L), par[0], par[1], len(v) * (len(v) - 1) // 2))
print('   pairs among them: %d' % sum(len(v) * (len(v) - 1) // 2 for v in heavy.values()))

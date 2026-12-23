import numpy as np, sys
from collections import Counter
def order(a, p):
    k = 1; x = a % p
    while x != 1: x = x * a % p; k += 1
    return k
def second(p):
    m = (p - 1) // 2; x = [pow(-2, t, p) for t in range(m)]; out = []
    for t in range(m): out += [x[t], p - x[(t - 1) % m]]
    return out + [p]
def chain(p):
    m = p - 1; w = [pow(-2, u, p) for u in range(m)]; ch = [0] * (2 * m)
    for t in range(m):
        ch[2 * t] = m + w[t]; ch[2 * t + 1] = m + 1 - w[(t - 1) % m]
    return ch
def by_length_difference(a, A, B):
    n = len(a); P = np.concatenate(([0], np.cumsum(np.array(a, dtype=np.int64))))
    i, j = np.triu_indices(n + 1, k=1); L = (j - i).astype(np.int64); V = A * (P[j] - P[i]) + B * L
    o = np.argsort(V, kind='stable'); V = V[o]; L = L[o]
    c = Counter(); k = 0; N = len(V)
    while k < N:
        e = k + 1
        while e < N and V[e] == V[k]: e += 1
        if e - k > 1:
            ls = L[k:e]
            for x in range(len(ls)):
                for y in range(x + 1, len(ls)): c[abs(int(ls[x]) - int(ls[y]))] += 1
        k = e
    return dict(sorted(c.items()))
for p in (317, 557):
    assert order(-2, p) == p - 1
    a = second(p); n = len(a); P = np.concatenate(([0], np.cumsum(a)))
    zp = 2 * P - p * np.arange(n + 1); z1 = 2 * P - (p + 1) * np.arange(n + 1)
    print('second arrangement p=%d: spread with slope p: %d (2p-1 = %d); with slope n+1: %.3f n' % (p, zp.max() - zp.min(), 2 * p - 1, (z1.max() - z1.min()) / n))
    for (A, B) in ((2, 1), (3, 1), (4, 1), (6, 17)):
        print('    %d pi + %d: pairs of runs with equal sums, by difference of lengths: %s' % (A, B, by_length_difference(a, A, B)))
    # loss among equal even lengths
    ev = 0
    for Lh in range(2, n + 1, 2):
        s = P[Lh:] - P[:-Lh]; ev += len(s) - len(np.unique(s))
    print('    lost among runs of equal even length: %d (2n = %d)' % (ev, 2 * n))
for p in (317,):
    a = chain(p); print('chain p=%d, 2 pi + 1: by difference of lengths: %s' % (p, by_length_difference(a, 2, 1)))

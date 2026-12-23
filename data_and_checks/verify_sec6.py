# Coordinator's own check of the computed claims in Section 6 of draft v2.  Exact.
import numpy as np, sys
from fractions import Fraction as F
def order_mod(a, p):
    k, x = 1, a % p
    while x != 1: x = x * a % p; k += 1
    return k
def primes(lo, hi): return [p for p in range(max(lo, 2), hi) if all(p % d for d in range(2, int(p ** .5) + 1))]
def chain(p):
    m = p - 1; w = [pow(-2, u, p) for u in range(m)]; ch = [0] * (2 * m)
    for t in range(m):
        ch[2 * t] = m + w[t]; ch[2 * t + 1] = m + 1 - w[(t - 1) % m]
    return w, ch
def nodd(perm):
    v = np.array([2 * x + 1 for x in perm], dtype=np.int64); P = np.concatenate(([0], np.cumsum(v)))
    T = int(P[-1]); seen = np.zeros(T + 1, dtype=bool)
    for i in range(len(v)): seen[P[i + 1:] - P[i]] = True
    return int(seen.sum())
cp = [p for p in primes(5, 3000) if order_mod(-2 % p, p) == p - 1]
# balance: max over s of | #{u in [s, s+h] : w(u) < p/2} - (h+1)/2 |  against sqrt(p)
worst = 0.0; worstp = None
for p in cp:
    w, _ = chain(p); m = p - 1; h = m // 2
    ind = np.array([1 if 2 * x < p else 0 for x in w] * 2, dtype=np.int64); cs = np.concatenate(([0], np.cumsum(ind)))
    cnt = cs[h + 1: h + 1 + m] - cs[0:m]                      # windows [s, s+h], s = 0..m-1
    dev = float(np.abs(cnt - (h + 1) / 2).max()) / p ** .5
    if dev > worst: worst, worstp = dev, p
print('primes p < 3000 with -2 a primitive root:', len(cp), '; of these below 1500:', len([p for p in cp if p < 1500]), '; below 200:', len([p for p in cp if p < 200]))
print('balance: the largest deviation is %.4f sqrt(p), at p = %d' % (worst, worstp), flush=True)
# the count of the chain against (127/288) n^2: cut before 0 for p < 1500, every cut for p < 200
worst1 = F(0); w1p = None
for p in [q for q in cp if q < 1500]:
    _, ch = chain(p); n = 2 * (p - 1)
    d = abs(nodd(ch) - F(127 * n * n, 288)) / n
    if d > worst1: worst1, w1p = d, p
print('cut before 0, the %d primes below 1500: largest | |Sodd| - (127/288) n^2 | / n = %.4f at p = %d' % (len([q for q in cp if q < 1500]), float(worst1), w1p), flush=True)
worst2 = F(0); w2 = None
for p in [q for q in cp if q < 200]:
    _, ch = chain(p); n = 2 * (p - 1)
    for cut in range(n):
        d = abs(nodd(ch[cut:] + ch[:cut]) - F(127 * n * n, 288)) / n
        if d > worst2: worst2, w2 = d, (p, cut)
print('every cut, primes below 200: largest ratio %.4f at (p, cut) = %s' % (float(worst2), w2), flush=True)

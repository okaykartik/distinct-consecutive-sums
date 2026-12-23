# Coordinator's count: the chain of Definition "chain" and the second arrangement (half of the orbit of -2 with its
# complements) in the readings 2pi+1, 3pi+1, 4pi+1, 6pi+17, split by the parity of the length; the snake; the spreads.
# usage: python3 two_chains_in_readings.py
import numpy as np
def chain(p):
    m = p - 1; w = [pow(-2, u, p) for u in range(m)]; ch = [0] * (2 * m)
    for t in range(m):
        ch[2 * t] = m + w[t]; ch[2 * t + 1] = m + 1 - w[(t - 1) % m]
    return ch
def second(p):
    m = (p - 1) // 2; x = [pow(-2, t, p) for t in range(m)]; out = []
    for t in range(m): out += [x[t], p - x[(t - 1) % m]]
    return out + [p]
def analyse(a, name):
    n = len(a); assert sorted(a) == list(range(1, n + 1))
    P = np.concatenate(([0], np.cumsum(np.array(a, dtype=np.int64))))
    i, j = np.triu_indices(n + 1, k=1); L = (j - i).astype(np.int64); S = P[j] - P[i]; T = int(P[-1]); ev = (L % 2 == 0)
    E_even = len(np.unique(L[ev] * (T + 1) + S[ev])); E_odd = len(np.unique(L[~ev] * (T + 1) + S[~ev]))
    z = 2 * P - np.arange(n + 1) * (n + 1)
    print('%s: n = %d; runs of even length %.4f n^2, of odd length %.4f n^2; lost among equal even lengths %.4f, equal odd lengths %.4f; spread of P_k - k(n+1)/2: %.4f n'
          % (name, n, ev.sum() / n / n, (~ev).sum() / n / n, (ev.sum() - E_even) / n / n, ((~ev).sum() - E_odd) / n / n, (z.max() - z.min()) / 2 / n))
    for A, B in ((2, 1), (3, 1), (4, 1), (6, 17)):
        V = A * S + B * L
        print('   %d pi + %d: even lengths %.4f, odd lengths %.4f, all %.4f' % (A, B, len(np.unique(V[ev])) / n / n, len(np.unique(V[~ev])) / n / n, len(np.unique(V)) / n / n))
analyse(chain(557), 'chain, p = 557'); analyse(second(1109), 'second arrangement, p = 1109')
for n in (8, 10, 12, 54, 200, 800):
    a = []; lo, hi = 1, n
    while lo <= hi:
        a.append(lo); lo += 1
        if lo <= hi: a.append(hi); hi -= 1
    P = np.concatenate(([0], np.cumsum(np.array(a, dtype=np.int64)))); i, j = np.triu_indices(n + 1, k=1)
    print('snake n = %d: %d sums; n^2/4 + 3n/2 - 1 = %d' % (n, len(np.unique(P[j] - P[i])), n * n // 4 + 3 * n // 2 - 1))

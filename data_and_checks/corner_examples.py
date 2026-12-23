import numpy as np, math, random
def stats(a, name):
    n = len(a); assert sorted(a) == list(range(1, n + 1))
    P = np.concatenate(([0], np.cumsum(np.array(a, dtype=np.int64)))); T = int(P[-1])
    th = math.pi / (157 / 200 * T)
    G1 = np.exp(1j * th * (P - T / 2)).sum(); G2 = np.exp(2j * th * (P - T / 2)).sum()
    i, j = np.triu_indices(n + 1, k=1); S = P[j] - P[i]
    u, c = np.unique(S, return_counts=True)
    up = (u >= T / 2); excess = int((c[up] - 1).sum())
    par = P[:-1] % 2; ev = (np.array(a) % 2 == 0)
    e0 = int((ev & (par == 0)).sum()); e1 = int((ev & (par == 1)).sum())
    inwin = (0.145 <= G1.real / n <= 0.295) and abs(G1.imag / n) <= 0.117 and (-0.597 <= G2.real / n <= -0.186)
    print('%-44s n=%d  G1/n=(%.3f,%.3f)  ReG2/n=%.3f  window:%s  e0/n=%.3f e1/n=%.3f  |S|/n^2=%.4f  sum(iii)/n^2=%.4f'
          % (name, n, G1.real / n, G1.imag / n, G2.real / n, inwin, e0 / n, e1 / n, len(u) / n / n, excess / n / n))
random.seed(1)
for n in (2000, 4000):
    odd = list(range(1, n + 1, 2)); even = list(range(n, 0, -2))
    stats(odd + even, 'odd increasing, then even decreasing')
    small = list(range(1, n // 2 + 1)); large = list(range(n // 2 + 1, n + 1)); random.shuffle(small); random.shuffle(large)
    stats(small[:n // 4] + large + small[n // 4:], 'smaller half at the two ends, random order')
    a = list(range(1, n + 1)); random.shuffle(a); stats(a, 'uniformly random')
    stats(list(range(1, n + 1)), 'increasing')

# distinct run sums of pi + B for one arrangement (exact count), B = 0, 1, 2
import numpy as np, sys
a = np.array([int(t) for t in open(sys.argv[1]).read().split()], dtype=np.int64); n = len(a)
assert sorted(a.tolist()) == list(range(1, n + 1))
for B in (0, 1, 2):
    b = a + B; P = np.concatenate(([0], np.cumsum(b))); T = int(P[-1])
    seen = np.zeros(T + 1, dtype=bool)
    for L in range(1, n + 1):
        seen[P[L:] - P[:-L]] = True
    c = int(seen.sum())
    print('n = %d, values pi + %d: %d distinct run sums = %.4f n^2' % (n, B, c, c / n / n))

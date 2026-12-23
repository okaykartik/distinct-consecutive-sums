import numpy as np, sys, glob, re
def meas(a):
    n = len(a); assert sorted(a) == list(range(1, n + 1))
    P = np.concatenate(([0], np.cumsum(np.array(a, dtype=np.int64)))); T = int(P[-1])
    S_all = []; E = 0; chunk = 400
    seen = np.zeros(T + 1, dtype=bool)
    for L in range(1, n + 1):
        s = P[L:] - P[:-L]
        E += len(np.unique(s)); seen[s] = True
    cnt = int(seen.sum())
    x = (n * (n + 1) / 2 - E) / n / n
    return n, cnt, E, x
for f in sorted(glob.glob(sys.argv[1]), key=lambda s: int(re.findall(r'_(\d+)\.txt', s)[0])):
    a = [int(t) for t in open(f).read().split()]
    n, cnt, E, x = meas(a)
    print('%s n=%d  |S|/n^2=%.5f  x=%.5f  35/96-(4/3)x^2-|S|/n^2=%.5f' % (f.split('/')[-1], n, cnt / n / n, x, 35 / 96 - 4 / 3 * x * x - cnt / n / n))

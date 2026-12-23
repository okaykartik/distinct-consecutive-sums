# The fixed-parity arrangement with n = 1280 quoted after Question 1: number of runs with odd sum, number of
# distinct odd run sums, their difference l_odd, and the number of pairs of odd prefix sums.  Exact count.
import numpy as np, sys
a = np.array([int(t) for t in open(sys.argv[1]).read().split()], dtype=np.int64); n = len(a)
assert sorted(a.tolist()) == list(range(1, n + 1))
P = np.concatenate(([0], np.cumsum(a))); T = int(P[-1])
i, j = np.triu_indices(n + 1, k=1); S = P[j] - P[i]
odd = S[S % 2 == 1]
z1 = int((P % 2 == 1).sum()); z0 = n + 1 - z1
# fixed parity: every even entry is preceded by an odd (or by an even) number of odd entries
par = np.concatenate(([0], np.cumsum(a % 2)))[:-1] % 2
fp = len(set(par[a % 2 == 0].tolist())) == 1
print('n = %d, fixed parity: %s, |S| = %d = %.6f n^2' % (n, fp, len(np.unique(S)), len(np.unique(S)) / n / n))
print('prefix sums: %d even, %d odd; runs with odd sum: %d = z0 z1 = %d' % (z0, z1, len(odd), z0 * z1))
lodd = len(odd) - len(np.unique(odd))
print('l_odd = %d = n^2/32 - %d = %.6f n^2; pairs of odd prefix sums: %d' % (lodd, n * n // 32 - lodd, lodd / n / n, z1 * (z1 - 1) // 2))

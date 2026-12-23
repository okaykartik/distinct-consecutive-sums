# Distinct run sums of A pi + 1 (and of pi) for uniformly random permutations of 1..n: exact counts, mean of 5.
import numpy as np, random
random.seed(5); n = 2000; rows = {}
i, j = np.triu_indices(n + 1, k=1)
for _ in range(5):
    a = list(range(1, n + 1)); random.shuffle(a); a = np.array(a, dtype=np.int64)
    for (A, B) in ((1, 0), (2, 1), (4, 1), (8, 1), (16, 1)):
        P = np.concatenate(([0], np.cumsum(A * a + B)))
        rows.setdefault((A, B), []).append(len(np.unique(P[j] - P[i])) / n / n)
for (A, B), v in rows.items():
    print('n = %d, values %d pi + %d: mean %.4f n^2 over 5 random permutations (least %.4f, largest %.4f)' % (n, A, B, np.mean(v), min(v), max(v)))

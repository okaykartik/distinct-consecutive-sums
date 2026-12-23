# Definitions shared by the tests of paper/normal/min_new.tex.
# Notation of Definition def:digit and of the proof of Theorem thm:digit (sections/04_minimum.tex):
#   pattern (rho, e) in base b, level k, B = b^k, n = 2B, K = 2B - b + 1,
#   p(d) = sum_{u<d} (rho(u) + e(u)),  q(d) = p(d) + rho(d),
#   F(j) = P_{2j},  G(j) = P_{2j+1}   (prefix sums of the digit-additive sequence).
# Difference tables T_1, T_2, T_3 (the paper) and sum tables Sigma_1, Sigma_2, Sigma_3 (min_new.tex).
import itertools
import numpy as np


def digits(j, b, k):
    return [(j // b ** i) % b for i in range(k)]


def sequence(b, k, rho, e):
    """The digit-additive sequence (x_0, y_0, ..., x_{B-1}, y_{B-1}) of Definition def:digit, by its formulas."""
    B = b ** k
    out = []
    for j in range(B):
        dg = digits(j, b, k)
        t = 0
        while t < k and dg[t] == b - 1:
            t += 1
        x = 1 + sum(rho[dg[i]] * b ** i for i in range(k))
        if t == k:
            y = 2 * B
        else:
            y = 2 * B - b ** (t + 1) + e[dg[t]] * b ** t - sum(rho[dg[i]] * b ** i for i in range(t + 1, k))
        out += [x, y]
    return out


def prefix(seq):
    P = [0]
    for v in seq:
        P.append(P[-1] + v)
    return P


def pq(b, rho, e):
    p = [0] * b
    for d in range(1, b):
        p[d] = p[d - 1] + rho[d - 1] + e[d - 1]
    q = [p[d] + rho[d] for d in range(b)]
    return p, q


def diff_tables(b, rho, e):
    p, q = pq(b, rho, e)
    R = range(b)
    T1 = {(d2 - d, p[d2] - p[d]) for d in R for d2 in R}
    T2 = {(d2 - d, q[d2] - q[d]) for d in R for d2 in R}
    T3 = {(d2 - d, q[d2] - p[d]) for d in R for d2 in R}
    return T1, T2, T3


def sum_tables(b, rho, e):
    """Sigma_1 = {(d+d', p(d)+p(d'))}, Sigma_2 = {(d+d', q(d)+q(d'))}, Sigma_3 = {(d+d', p(d)+q(d'))}."""
    p, q = pq(b, rho, e)
    R = range(b)
    S1 = {(d + d2, p[d] + p[d2]) for d in R for d2 in R}
    S2 = {(d + d2, q[d] + q[d2]) for d in R for d2 in R}
    S3 = {(d + d2, p[d] + q[d2]) for d in R for d2 in R}
    return S1, S2, S3


def product_set(b, table, k):
    """Y = table + b*table + ... + b^(k-1)*table in Z^2, as a Python set (small cases)."""
    cur = {(0, 0)}
    for _ in range(k):
        cur = {(t[0] + b * z[0], t[1] + b * z[1]) for t in table for z in cur}
    return cur


def product_set_sizes(b, table, kmax, M=1 << 40):
    """|table + b*table + ... + b^(k-1)*table| for k = 1..kmax, with numpy.
    A point (c, eps) is coded as c*M + eps; all coordinates are non-negative and below M (asserted)."""
    tab = np.array(sorted(table), dtype=np.int64)
    assert tab.min() >= 0
    cur = np.zeros(1, dtype=np.int64)       # the point (0, 0)
    curc = np.zeros(1, dtype=np.int64)
    cure = np.zeros(1, dtype=np.int64)
    sizes = []
    for _ in range(kmax):
        c = (tab[:, 0][:, None] + b * curc[None, :]).ravel()
        ee = (tab[:, 1][:, None] + b * cure[None, :]).ravel()
        assert int(ee.max()) < M and int(c.max()) < (1 << 22)
        code = np.unique(c * M + ee)
        curc = code // M
        cure = code % M
        sizes.append(int(code.size))
    return sizes


def all_patterns(b):
    for rho in itertools.permutations(range(b)):
        for e in itertools.permutations(range(1, b)):
            yield rho, e


def sumset_size(P):
    """|A + A| for the set A of the integers in the list P (non-negative), exact, one row at a time."""
    A = np.array(sorted(set(P)), dtype=np.int64)
    top = int(A[-1])
    seen = np.zeros(2 * top + 1, dtype=bool)
    for a in A:
        seen[A + a] = True
    return int(seen.sum())


def positive_differences(P):
    """Number of positive elements of A - A (= number of distinct run sums when P are prefix sums)."""
    A = np.array(sorted(set(P)), dtype=np.int64)
    top = int(A[-1])
    seen = np.zeros(top + 1, dtype=bool)
    for a in A:
        d = A - a
        seen[d[d > 0]] = True
    return int(seen.sum())


RHO3, E3 = (2, 0, 1), (1, 2)
RHO16 = (8, 9, 11, 10, 12, 13, 15, 14, 6, 7, 5, 4, 2, 3, 1, 0)
E16 = (7, 6, 5, 4, 3, 2, 1, 8, 9, 10, 11, 12, 13, 14, 15)

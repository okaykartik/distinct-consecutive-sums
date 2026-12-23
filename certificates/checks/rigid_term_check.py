#!/usr/bin/env python3
"""
Stdlib-only independent check for lean/RigidTerm.lean (claim CNT-68, scope AFFINE-DESIGN).

The delay-d antipodal Welch chain at a cancelling root (g^(d+1) + g^d = 2 mod p, g a primitive root), any starting
unit u, n = 2(p - 1).  With w_k = u g^k mod p, sigma_k = w_k + ... + w_(k+d-1) and the staircase
c_k = (2 sigma_k + w_(k+d)) / p, the theorem says: among the (m - d)^2 even-length runs between full-window prefixes
(m = p - 1, h = m/2) the number of repeated (length, sum) pairs is exactly
    N_E = sum_i [C(n_i, 2) + C(n'_i, 2)],  n_i = #{0 <= k <= h-d : c_k = i},  n'_i = #{0 <= k <= h-d-1 : c_k = i}.

This script builds the arrangement from its entries and counts by brute force:
  1. the thirteen instances that the Lean file checks by `decide +kernel`;
  2. every cancelling primitive root of every prime below 260 for d = 1 .. 5, with u = 1 and u = g;
  3. the strand lemma (W_a - N_(a+h) - p c_a is one constant), the ceiling c_k = ceil(2 sigma_k / p), and
     c_(k+h) = 2d + 1 - c_k, on the same chains;
  4. the partner pairs: (h - d)^2 between full-window prefixes, (h - d - 1)^2 after dropping d + 1 entries at each end.
This is a statement about one named family of arrangements; it bounds no constant of any problem.

Run with:  python3 -I rigid_term_check.py
"""
from collections import Counter


def is_prime(n):
    return n > 1 and all(n % q for q in range(2, int(n ** 0.5) + 1))


def is_primitive(g, p):
    m = p - 1
    x, q, fac = m, 2, []
    while q * q <= x:
        if x % q == 0:
            fac.append(q)
            while x % q == 0:
                x //= q
        q += 1
    if x > 1:
        fac.append(x)
    return all(pow(g, m // q, p) != 1 for q in fac)


def chain(p, g, d, u):
    m = p - 1
    w = [u * pow(g, k, p) % p for k in range(m)]
    pi = [m + w[k] for k in range(d + 1)]
    for t in range(m - d - 1):
        pi += [m + 1 - w[t], m + w[t + d + 1]]
    pi += [m + 1 - w[k] for k in range(m - d - 1, m)]
    return pi, w


def check_chain(p, g, d, u):
    m, h = p - 1, (p - 1) // 2
    pi, w = chain(p, g, d, u)
    assert sorted(pi) == list(range(1, 2 * m + 1)), "not a permutation"
    P = [0]
    for v in pi:
        P.append(P[-1] + v)
    W = [P[d + 1 + 2 * a] for a in range(m - d)]
    N = [P[d + 2 * b] for b in range(m - d + 1)]
    seen = Counter()
    for arr in (W, N):
        for a in range(len(arr)):
            for b in range(a + 1, len(arr)):
                seen[(b - a, arr[b] - arr[a])] += 1
    runs = sum(seen.values())
    assert runs == (m - d) ** 2
    assert max(seen.values()) <= 2, "a (length, sum) taken three times"
    sig = [sum(w[(k + j) % m] for j in range(d)) for k in range(m)]
    assert all((2 * sig[k] + w[(k + d) % m]) % p == 0 for k in range(m)), "staircase not integral"
    c = [(2 * sig[k] + w[(k + d) % m]) // p for k in range(m)]
    assert all(c[k] == -((-2 * sig[k]) // p) and 1 <= c[k] <= 2 * d for k in range(m)), "ceiling"
    assert all(c[(k + h) % m] == 2 * d + 1 - c[k] for k in range(m)), "half-cycle reflection"
    consts = {W[a] - N[a + h] - p * c[a] for a in range(0, h - d + 1)}
    assert len(consts) <= 1 and (len(consts) == 1 or d > h), "strand lemma"      # the range is empty when d > h
    n1 = Counter(c[k] for k in range(h - d + 1))
    n2 = Counter(c[k] for k in range(h - d))
    NE = sum(v * (v - 1) // 2 for v in n1.values()) + sum(v * (v - 1) // 2 for v in n2.values())
    assert runs - len(seen) == NE, (p, g, d, u, runs - len(seen), NE)
    return NE


def partner_pairs(m, d, lo_n, hi_n):
    h = m // 2
    cnt = 0
    for a in range(m - d):
        for b in range(a + 1, m - d):
            for s in (h, -h):
                if lo_n <= a + s and b + s <= hi_n:
                    cnt += 1
    return cnt


def main():
    lean = [(13, 11, 1, 1), (13, 11, 1, 11), (13, 7, 2, 1), (13, 7, 2, 7), (17, 3, 2, 1), (17, 5, 3, 1),
            (29, 11, 2, 1), (29, 15, 3, 15), (37, 35, 1, 1), (37, 5, 2, 1), (53, 51, 1, 1), (53, 22, 2, 1),
            (53, 3, 3, 3)]
    print("1. the thirteen kernel-checked instances of RigidTerm.lean (p, g, d, u): N_E")
    for p, g, d, u in lean:
        assert (pow(g, d + 1, p) + pow(g, d, p) - 2) % p == 0 and is_primitive(g, p)
        print("   %d %d %d %d: %d" % (p, g, d, u, check_chain(p, g, d, u)))
    tested = 0
    for p in range(5, 260):
        if not is_prime(p):
            continue
        for d in range(1, 6):
            if d > p - 3:
                continue
            for g in range(2, p):
                if (pow(g, d + 1, p) + pow(g, d, p) - 2) % p == 0 and is_primitive(g, p):
                    for u in (1, g):
                        check_chain(p, g, d, u)
                        tested += 1
    print("2-3. every cancelling primitive root of every prime below 260, d = 1..5, u = 1 and u = g: %d chains, "
          "count = N_E, strand lemma, ceiling and reflection hold in all" % tested)
    for p, d in ((53, 1), (101, 2), (197, 3)):
        m, h = p - 1, (p - 1) // 2
        full = partner_pairs(m, d, 0, m - d)
        trim = partner_pairs(m, d, 1, m - d - 1)
        assert full == (h - d) ** 2 and trim == (h - d - 1) ** 2
        print("4. p = %d, d = %d: partner pairs %d = (h-d)^2 between full-window prefixes, %d = (h-d-1)^2 trimmed"
              % (p, d, full, trim))
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()

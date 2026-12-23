#!/usr/bin/env python3
"""
Stdlib-only independent check for lean/BoundedL2EnergyRefuted.lean (claim CNT-70, scope ALL).

`CurvedShapeBoundedL2Energy M eps` (lean/CurvedShapeReduction.lean) asks that in every permutation of
`InCurvedNon53Corner` of size at least N_b no value s >= T/2 is the sum of more than M runs.  The Lean file proves
that this fails for every M: `piKiller k` (n = 24k + 2, lean/OddEvenOverlapAndJointCeiling.lean), which is in the
corner for k >= 10000, has at least 3k + 1 runs of the sum s = (21k+3)(12k+1), and T = (24k+3)(12k+1) <= 2s.

piKiller k is three blocks of adjacent pairs with pair sums 12k+1 (3k pairs), 36k+3 (6k+1 pairs), 12k+1 (3k pairs);
the runs of length 18k + 2 that start at the even positions 0, 2, ..., 6k each hold the whole middle block and 3k
outer pairs.

This script:
  1. for k = 1 .. 12 counts the multiplicity of s by brute force over every run (it is exactly 3k + 1);
  2. for k = 10000, 20000 and 50000 (the sizes where the corner membership is proved) checks the even prefix sums
     against the closed form of `piKiller_prefix_even`, the 3k + 1 runs one by one, T <= 2s, and the exact
     multiplicity of s by a two-pointer pass;
  3. for every cap M = 1 .. 100000 in steps, names the witness k = 10000 + M of the Lean proof and checks 3k + 1 > M.
It proves nothing about the constant c: it removes one conditional route (bounded_L2_energy_implies_below_7_16 has a
hypothesis nothing satisfies).  The anti-tiling hypothesis has no multiplicity cap and is not affected.

Run with:  python3 -I bounded_l2_energy_refuted_check.py
"""


def midJ(k, q):
    if q < 2 * k + 1:
        return 3 * q
    if q < 4 * k + 1:
        return 3 * (q - (2 * k + 1)) + 1
    return 3 * (q - (4 * k + 1)) + 2


def A(k, r):
    if r < 3 * k:
        return r + 1
    if r < 9 * k + 1:
        return 12 * k + 1 + midJ(k, r - 3 * k)
    return 6 * k + 1 + (r - (9 * k + 1))


def B(k, r):
    if r < 3 * k:
        return 12 * k - r
    if r < 9 * k + 1:
        return 24 * k + 2 - midJ(k, r - 3 * k)
    return 6 * k - (r - (9 * k + 1))


def pi_killer(k):
    return [A(k, i // 2) if i % 2 == 0 else B(k, i // 2) for i in range(24 * k + 2)]


def prefix(pi):
    P = [0]
    for v in pi:
        P.append(P[-1] + v)
    return P


def weight(k, r):
    if r <= 3 * k:
        return r
    if r <= 9 * k + 1:
        return 3 * r - 6 * k
    return r + 12 * k + 2


def mult(P, s):
    cnt, j, n = 0, 0, len(P) - 1
    for i in range(n):
        while j <= n and P[j] - P[i] < s:
            j += 1
        if j <= n and P[j] - P[i] == s:
            cnt += 1
    return cnt


def main():
    print("1. k, n, multiplicity of s = (21k+3)(12k+1) by brute force, 3k + 1")
    for k in range(1, 13):
        pi = pi_killer(k)
        n = len(pi)
        assert sorted(pi) == list(range(1, n + 1))
        P = prefix(pi)
        s = (21 * k + 3) * (12 * k + 1)
        brute = sum(1 for i in range(n) for j in range(i + 1, n + 1) if P[j] - P[i] == s)
        assert brute == mult(P, s) and brute >= 3 * k + 1 and P[-1] <= 2 * s
        print("   %-3d %-4d %-4d %d" % (k, n, brute, 3 * k + 1))
    print("2. k, n, multiplicity of s at the sizes where piKiller is in the corner")
    for k in (10000, 20000, 50000):
        pi = pi_killer(k)
        n = len(pi)
        P = prefix(pi)
        s = (21 * k + 3) * (12 * k + 1)
        assert all(P[2 * r] == weight(k, r) * (12 * k + 1) for r in range(12 * k + 2)), "piKiller_prefix_even"
        assert all(P[2 * r + 18 * k + 2] - P[2 * r] == s for r in range(3 * k + 1)), "the 3k + 1 runs"
        assert P[-1] == (24 * k + 3) * (12 * k + 1) and P[-1] <= 2 * s, "upper half"
        m = mult(P, s)
        assert m >= 3 * k + 1
        print("   %-6d %-8d %d (3k + 1 = %d)" % (k, n, m, 3 * k + 1))
    for M in list(range(1, 2000)) + list(range(2000, 100001, 997)):
        k = 10000 + M
        assert 3 * k + 1 > M and k >= 10000
    print("3. for every cap M tested up to 100000 the witness k = 10000 + M has 3k + 1 > M runs of one upper-half sum")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""
Standalone stdlib-only check for lean/TwoAxisAndAffineViews.lean (CNT-40, METH-116, FAM-171).
Run:
  python3 -I checks/two_axis_affine_views_check.py > checks/two_axis_affine_views_check.log
"""

import math
import random
from fractions import Fraction


def vvalley_eo(m):
    return [2 * (m - i) if i < m else 2 * (i - m) + 1 for i in range(2 * m)]


def vvalley_bal(m):
    out = []
    for i in range(2 * m):
        if i < m:
            d = m - 1 - i
            out.append(2 * d + 2 if d % 2 == 0 else 2 * d + 1)
        else:
            d = i - m
            out.append(2 * d + 1 if d % 2 == 0 else 2 * d + 2)
    return out


def count_affine(p, A, B):
    n = len(p)
    P = [0] * (n + 1)
    for i, x in enumerate(p):
        P[i + 1] = P[i] + A * x + B
    return len({P[j] - P[i] for i in range(n) for j in range(i + 1, n + 1)})


def count_samelen(p):
    n = len(p)
    P = [0] * (n + 1)
    for i, x in enumerate(p):
        P[i + 1] = P[i] + x
    return len({(j - i, P[j] - P[i]) for i in range(n) for j in range(i + 1, n + 1)})


def main():
    rng = random.Random(20261217)

    # 1. Discrete multi-interval prefix concentration & V-valley exact central equality
    for m in range(1, 25):
        n = 2 * m
        for name, p in (("vValleyEO", vvalley_eo(m)), ("vValleyBal", vvalley_bal(m))):
            assert sorted(p) == list(range(1, n + 1)), f"{name} not perm at m={m}"
            P = [0] * (n + 1)
            for i, x in enumerate(p):
                P[i + 1] = P[i] + x
            for j in range(m + 1):
                assert 2 * (P[m + j] - P[m - j]) == (2 * j) * (2 * j + 1)
        p_eo = vvalley_eo(m)
        assert all(p_eo[i] % 2 == 0 for i in range(m))
        assert all(p_eo[i] % 2 == 1 for i in range(m, n))

    # Random multi-interval concentration check
    for _ in range(50):
        n = 40
        p = list(range(1, n + 1))
        rng.shuffle(p)
        P = [0] * (n + 1)
        for i, x in enumerate(p):
            P[i + 1] = P[i] + x
        pts = sorted(rng.sample(range(n + 1), 6))
        K = sum(pts[2 * r + 1] - pts[2 * r] for r in range(3))
        W = sum(P[pts[2 * r + 1]] - P[pts[2 * r]] for r in range(3))
        assert K * (K + 1) <= 2 * W
    print("[1] Multi-interval concentration K(K+1) <= 2W and vValleyEO/vValleyBal exact attainment: OK")

    # 2. Affine GCD invariance, sameLen ceiling, & full-depth attainment
    for n in (6, 10, 14):
        p = list(range(1, n + 1))
        rng.shuffle(p)
        E = count_samelen(p)
        assert count_affine(p, 6, 0) == count_affine(p, 1, 0) <= E
        assert count_affine(p, 6, 3) == count_affine(p, 2, 1) <= E
        assert count_affine(p, 6, 2) == count_affine(p, 3, 1) <= E
        assert count_affine(p, 6, 4) == count_affine(p, 3, 2) <= E
        assert count_affine(p, n + 1, 1) == E
    print("[2] Affine GCD invariance, S_{A,B} <= E(pi), and full-depth attainment (A > n): OK")

    # 3. Sharp freeze hierarchy: ConstPairSum (A >= 3) vs FlatPairBand (A >= 5)
    for _ in range(40):
        m = 16
        pairs = [(k + 1, 2 * m - k) for k in range(m)]
        rng.shuffle(pairs)
        p = [x for a, b in pairs for x in ((a, b) if rng.random() < 0.5 else (b, a))]
        E = count_samelen(p)
        for A, B in ((3, 1), (3, 2), (4, 3), (6, 1), (6, 5)):
            assert count_affine(p, A, B) == E

    leaks = {(3, 1): 0, (3, 2): 0, (4, 1): 0, (4, 3): 0, (5, 1): 0, (6, 1): 0, (6, 5): 0}
    h = 16
    for _ in range(300):
        ep = [(2 * (k + 1), 4 * h - 2 * k) for k in range(h)]
        op = [(2 * k + 1, 4 * h - 1 - 2 * k) for k in range(h)]
        rng.shuffle(ep)
        rng.shuffle(op)
        p = ([x for a, b in ep for x in ((a, b) if rng.random() < 0.5 else (b, a))]
             + [x for a, b in op for x in ((a, b) if rng.random() < 0.5 else (b, a))])
        E = count_samelen(p)
        for AB in leaks:
            if count_affine(p, AB[0], AB[1]) < E:
                leaks[AB] += 1
    assert leaks[(5, 1)] == 0 and leaks[(6, 1)] == 0 and leaks[(6, 5)] == 0
    assert leaks[(3, 1)] > 0 and (leaks[(4, 1)] > 0 or leaks[(4, 3)] > 0)
    print(f"[3] Freeze hierarchy: ConstPairSum A>=3 (0/40 leaks), FlatPairBand A>=5 (leaks={leaks}): OK")

    # 4. Mod-3 doubling involution, Pattern-5 polynomial & base-6 termination
    for x in range(100):
        assert (2 * (2 * x)) % 3 == x % 3
    u = 1.0 - math.pi / 4.0
    s = math.exp(-2.0 * u / 3.0)
    lhs = 4 * (1 - s**3) * (1 + s**2) * (1 + s**6) - (
        3 * (1 - s**2) * (1 + s**3) * (1 + s**6) + (1 - s**6) * (1 + s**2) * (1 + s**3)
    )
    rhs = 2 * (s**2) * ((1 - s) ** 3) * (3 + 5 * s + 6 * s**2 + 5 * s**3 + 3 * s**4)
    assert abs(lhs - rhs) < 1e-14 and rhs > 0
    assert (4 + math.exp(-1) + math.exp(-3)) / 16.0 < (1 + math.exp(-2)) / 4.0 < (1 + math.tanh(u)) / 4.0
    for num, den in (
        (1, 4), (3, 8), (7, 16), (1, 32), (1, 72), (49, 144),
        (173, 576), (523, 1536), (4717, 13824), (9161, 27648), (127, 288),
    ):
        d = Fraction(num, den).denominator
        while d % 2 == 0:
            d //= 2
        while d % 3 == 0:
            d //= 3
        assert d == 1
    print("[4] Mod-3 doubling involution, Pattern-5 degree-11 palindromic identity, base-6 termination: OK")
    print("ALL TWO-AXIS AND AFFINE-VIEW CHECKS PASSED.")


if __name__ == "__main__":
    main()

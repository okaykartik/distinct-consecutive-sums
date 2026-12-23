#!/usr/bin/env python3
"""
Stdlib-only companion check for `ArithmeticCollisions.lean` (CNT-38 in the research archive's ledger;
note `erdos34_research/synthesis/arithmetic_collisions.md`).  Run: python3 -I checks/arithmetic_collisions_check.py

Scope: `DESIGN` (#34, the snake read as v), `ODD-DESIGN` (read as 2v + 1) and every affine reading A*v + B, A >= 1.
It says nothing about the best permutations (METH-30 (2) stays open).

  1. The definition (`distinct_le_windowIdeal`, `windowIdeal_ge_cells`): for random arrangements, readings and
     partitions of the sum range into windows, S <= ideal = sum_w min(|w|, N_w), and removing one cut (merging two
     windows) never lowers the ideal.
  2. Theorem 1 (`snake_run_in_cell`, `snake_cellCount`, `snake_cellDistinct`, `snake_arith`): for the snake
     1, 2m, 2, 2m - 1, ... read as A*v + B, every run from position u to t lies in cell floor(t/2) - floor(u/2) of
     the cuts c_0 = 0, c_d = (d - 1)W + A(m + d) + B (1 <= d <= m), c_{m+1} = mW + 1, W = A(2m + 1) + 2B; cell d
     (1 <= d <= m - 1) holds 4(m - d) + 2 runs and at most 2(m - d) + 3 distinct sums; and every partition into whole
     cells has ideal - S >= sum_{d=1}^{m-1} min(W + A - (2(m - d) + 3), 2(m - d) - 1).
  3. The corollaries (`snake_arith_two`, `snake_arith_one`): that sum is >= (m - 1)^2 for A >= 2 and
     >= (m - 1)^2 / 2 for A = 1.
"""

import random


def prefix(p, A, B):
    Q = [0]
    for x in p:
        Q.append(Q[-1] + A * x + B)
    return Q


def snake(m):
    return [(i // 2 + 1) if i % 2 == 0 else (2 * m - i // 2) for i in range(2 * m)]


def check_definition():
    print("=== Section 1: S <= ideal, and merging two windows never lowers the ideal ===")
    rng = random.Random(20261217)
    cases = 0
    for _ in range(400):
        n = rng.randint(2, 18)
        p = list(range(1, n + 1))
        rng.shuffle(p)
        A, B = rng.randint(1, 4), rng.randint(0, 4)
        Q = prefix(p, A, B)
        sums = [Q[t] - Q[s] for s in range(n) for t in range(s + 1, n + 1)]
        top = max(sums) + 1
        S = len(set(sums))
        inner = [rng.randint(1, top - 1) for _ in range(rng.randint(0, 12))] if top > 1 else []
        cuts = sorted(set([0, top] + inner))

        def ideal(cs):
            return sum(min(cs[i + 1] - cs[i], sum(1 for v in sums if cs[i] <= v < cs[i + 1]))
                       for i in range(len(cs) - 1))

        I = ideal(cuts)
        assert S <= I, (p, A, B, cuts)
        if len(cuts) > 2:
            k = rng.randint(1, len(cuts) - 2)
            assert ideal(cuts[:k] + cuts[k + 1:]) >= I, (p, A, B, cuts, k)
        cases += 1
    print(f"  {cases} random cases (n <= 18, A <= 4, B <= 4, up to 13 windows): no violation")


def check_snake():
    print("=== Sections 2-3: Theorem 1 for the snake, every step, and its corollaries ===")
    tested = 0
    for A in (1, 2, 3, 4, 7):
        for B in (0, 1, 2, 3, 5, 11):
            for m in range(1, 41):
                n = 2 * m
                W = A * (2 * m + 1) + 2 * B
                Q = prefix(snake(m), A, B)
                c = [0] + [(d - 1) * W + A * (m + d) + B for d in range(1, m + 1)] + [m * W + 1]
                assert all(c[d] < c[d + 1] for d in range(m + 1))
                N = [0] * (m + 1)
                dist = [set() for _ in range(m + 1)]
                for u in range(n):
                    for t in range(u + 1, n + 1):
                        v = Q[t] - Q[u]
                        d = t // 2 - u // 2
                        assert c[d] <= v < c[d + 1], (A, B, m, u, t)
                        N[d] += 1
                        dist[d].add(v)
                S = len(set().union(*dist))
                for d in range(1, m):
                    assert N[d] == 4 * (m - d) + 2, (A, B, m, d)
                    assert len(dist[d]) <= 2 * (m - d) + 3, (A, B, m, d)
                    assert c[d + 1] - c[d] == W + A, (A, B, m, d)
                bound = sum(min(W + A - (2 * (m - d) + 3), 2 * (m - d) - 1) for d in range(1, m))
                if A >= 2:
                    assert bound >= (m - 1) ** 2, (A, B, m)
                else:
                    assert 2 * bound >= (m - 1) ** 2, (A, B, m)
                for q in (1, 2, 3, 5, 17, m + 1):
                    cuts = list(range(0, m + 1, q)) + [m + 1]
                    I = sum(min(c[cuts[j + 1]] - c[cuts[j]], sum(N[cuts[j]:cuts[j + 1]]))
                            for j in range(len(cuts) - 1))
                    assert I - S >= bound, (A, B, m, q)
                    tested += 1
    print(f"  A in (1, 2, 3, 4, 7), B in (0, 1, 2, 3, 5, 11), m = 1..40, six coarsenings each:")
    print(f"  {tested} partitions into whole cells checked; every step and both corollaries hold")


if __name__ == "__main__":
    check_definition()
    check_snake()
    print()
    print("ALL ARITHMETIC COLLISIONS CHECKS PASSED.")

#!/usr/bin/env python3
"""
Stdlib-only independent check for lean/GoodRunCount.lean (claim CNT-71; scope AFFINE-DESIGN, the parity identity
ALL-AFFINE).

The open chain is H_0, H_1, L_0, H_2, L_1, ..., H_(m-1), L_(m-2), L_(m-1) (n = 2m).  A state keeps m - j high ranks
in the chain's order and puts the j moved ranks after them in an order rho_0, ..., rho_(j-1).  A run of the state is
good when its set of values is the set of values of a run of the chain.  Under
  (H1) rho_(j-1) = 0;  (H2) the ranks 1, m-2, m-1 are kept;  (H3) no two moved ranks differ by 1;
  (H4) rho_i - rho_(i-1) != 2 for 1 <= i <= j-2 and rho_i - rho_(i-2) != 2 for 2 <= i <= j-2,
the number of good runs is N = 2 (g_1^2 + ... + g_j^2) - 3m + 9j, the g_i being the gaps between moved ranks.

This script checks by brute force over every run:
  1. the count on 1500 random states under (H1)-(H4), and that it fails when (H3) or (H4) is dropped;
  2. Corollary 2 at the nine primes of the Lean file (p = 5, 7, 13, 23, 29, 37, 47, 53, 61): the states K = n - j of
     the warp from the snake to the -2 open chain, 1 <= j < p/4, and its failure at p = 13, j = 4;
  3. the cost of one more cut, 4 g' g'' + 4 (g' + g'') - 7;
  4. the parity-luck identity: for a permutation of 1..n read as A v + B with A even and B odd,
     n^2 l(2,0) = (N1/N0) Loss0 - Loss1 + R1 - (N1/N0) R0, and for even n, l(2,0) = (Loss0 - Loss1)/n^2 + 1/(2n).
The theorem counts runs, not distinct values; nothing here bounds a constant of any problem.

Run with:  python3 -I good_run_count_check.py
"""
import random
from fractions import Fraction


def layout(psi):
    m = len(psi)
    out = [('H', psi[0])]
    for r in range(1, m):
        out += [('H', psi[r]), ('L', psi[r - 1])]
    return out + [('L', psi[m - 1])]


def good_runs(psi):
    m = len(psi)
    pos = {s: i for i, s in enumerate(layout(list(range(m))))}
    st = [pos[s] for s in layout(psi)]
    n = len(st)
    cnt = 0
    for i in range(n):
        lo = hi = st[i]
        for j in range(i, n):
            v = st[j]
            lo = min(lo, v)
            hi = max(hi, v)
            if hi - lo == j - i:
                cnt += 1
    return cnt


def gaps(m, moved):
    t = sorted(moved) + [m]
    return [t[i + 1] - t[i] - 1 for i in range(len(moved))]


def formula(m, moved):
    return 2 * sum(x * x for x in gaps(m, moved)) - 3 * m + 9 * len(moved)


def hyp(m, rho):
    j = len(rho)
    tau = set(rho)
    if len(tau) < j or rho[-1] != 0 or 1 in tau or m - 2 in tau or m - 1 in tau:
        return False
    if any(t + 1 in tau for t in tau):
        return False
    if any(rho[i] - rho[i - 1] == 2 for i in range(1, j - 1)):
        return False
    if any(rho[i] - rho[i - 2] == 2 for i in range(2, j - 1)):
        return False
    return True


def state(m, rho):
    return [t for t in range(m) if t not in set(rho)] + list(rho)


def is_primitive(g, p):
    x, q, fac = p - 1, 2, []
    while q * q <= x:
        if x % q == 0:
            fac.append(q)
            while x % q == 0:
                x //= q
        q += 1
    if x > 1:
        fac.append(x)
    return all(pow(g, (p - 1) // q, p) != 1 for q in fac)


def main():
    rng = random.Random(71)
    tested = 0
    while tested < 1500:
        m = rng.randint(6, 40)
        j = rng.randint(1, max(1, m // 3))
        rho = (rng.sample(range(2, m - 2), j - 1) if j > 1 else []) + [0]
        if not hyp(m, rho):
            continue
        assert good_runs(state(m, rho)) == formula(m, rho), (m, rho)
        tested += 1
    bad = tot = 0
    for _ in range(600):
        m = rng.randint(8, 28)
        j = rng.randint(2, m // 3 + 1)
        rho = rng.sample(range(2, m - 2), j - 1) + [0]
        if hyp(m, rho):
            continue
        tot += 1
        bad += good_runs(state(m, rho)) != formula(m, rho)
    print("1. Theorem 1: %d random states under (H1)-(H4), brute force = 2 sum g^2 - 3m + 9j in all; "
          "without (H3) or (H4) it fails in %d of %d" % (tested, bad, tot))
    assert bad > 0
    print("2. Corollary 2 (the warp from the snake to the -2 open chain), p: states 1 <= j < p/4, equal")
    for p in (5, 7, 13, 23, 29, 37, 47, 53, 61):
        assert is_primitive(p - 2, p)
        m = p - 1
        T, x = {}, 1
        for t in range(m):
            T[x] = t
            x = x * (p - 2) % p
        cnt = 0
        j = 1
        while 4 * j < p:
            rho = [T[r] for r in range(j, 0, -1)]
            assert good_runs(state(m, rho)) == formula(m, rho), (p, j)
            cnt += 1
            j += 1
        print("   p = %-3d %d states" % (p, cnt))
    m, T, x = 12, {}, 1
    for t in range(12):
        T[x] = t
        x = x * 11 % 13
    rho = [T[r] for r in range(4, 0, -1)]
    assert good_runs(state(12, rho)) != formula(12, rho)
    print("   p = 13, j = 4 (4j > p): the formula fails, as corollary2_fails_p13_j4 says")
    cuts = 0
    for _ in range(300):
        m = rng.randint(12, 36)
        j = rng.randint(1, m // 4)
        rho = (rng.sample(range(2, m - 2), j - 1) if j > 1 else []) + [0]
        if not hyp(m, rho):
            continue
        t = rng.randint(2, m - 3)
        rho2 = [t] + rho
        if t in rho or not hyp(m, rho2):
            continue
        srt = sorted(rho) + [m]
        k = max(i for i in range(len(rho)) if srt[i] < t)
        g1, g2 = t - srt[k] - 1, srt[k + 1] - t - 1
        assert formula(m, rho) - formula(m, rho2) == 4 * g1 * g2 + 4 * (g1 + g2) - 7
        assert good_runs(state(m, rho)) - good_runs(state(m, rho2)) == 4 * g1 * g2 + 4 * (g1 + g2) - 7
        cuts += 1
    print("3. the cost of one more cut is 4 g' g'' + 4 (g' + g'') - 7: %d cases" % cuts)
    cases = 0
    for _ in range(400):
        n = rng.randint(3, 14)
        A = 2 * rng.randint(1, 4)
        B = 2 * rng.randint(0, 3) + 1
        pi = list(range(1, n + 1))
        rng.shuffle(pi)
        P = [0]
        for v in pi:
            P.append(P[-1] + v)
        Tt = A * n * (n + 1) // 2 + B * n
        vals = [set(), set()]
        R = [0, 0]
        for i in range(n):
            for jj in range(i + 1, n + 1):
                e = (jj - i) % 2
                R[e] += 1
                v = A * (P[jj] - P[i]) + B * (jj - i)
                assert v % 2 == e
                vals[e].add(v)
        Nn = [Tt // 2, Tt - Tt // 2]                      # integers of parity 0, 1 in 1..T
        D = [len(vals[0]), len(vals[1])]
        Loss = [R[0] - D[0], R[1] - D[1]]
        M = [Nn[0] - D[0], Nn[1] - D[1]]
        luck0 = (Fraction(M[0]) - Fraction(M[0] + M[1], Tt) * Nn[0]) * Fraction(Tt, Nn[0])      # n^2 l(2, 0)
        r = Fraction(Nn[1], Nn[0])
        assert luck0 == r * M[0] - M[1] == r * Loss[0] - Loss[1] + R[1] - r * R[0]
        if n % 2 == 0:
            assert Nn[0] == Nn[1] and R[1] - R[0] == n // 2
            assert luck0 / (n * n) == Fraction(Loss[0] - Loss[1], n * n) + Fraction(1, 2 * n)
        cases += 1
    print("4. the parity-luck identity: %d random permutations (n = 3..14, A even, B odd), exact in all" % cases)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()

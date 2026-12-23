#!/usr/bin/env python3
"""Check of the written proof that a permutation whose plain prefix sums are far from
equidistributed loses a positive proportion of the run sums of the values 2 pi(i) + 1.

Notation of the paper.  pi is a permutation of 1..n, P_j its prefix sums, T = n(n+1)/2,
Q_j = 2 P_j + j the prefix sums of the values 2 pi(i)+1, N = n^2 + 2n = Q_n, and
L_odd = n(n+1)/2 - |S_odd(pi)| = sum_d (r(d) - 1)^+ .

For an integer w >= 2 let c(t) be the number of j with t <= Q_j < t + w, for t in
I = {-w+1, ..., N}, cbar = (n+1) w / (N + w) its mean and V = sum_t (c(t) - cbar)^2.

Step 1 (window count):   L_odd >= V/(2w) - w^2/(2(N+w)) - n.
Step 2 (Cauchy-Schwarz with phi(t) = cos(beta (t + (w-1)/2 - N/2))):
        sum_t c(t) phi(t) = D R,  D = sin(beta w/2)/sin(beta/2),  R = sum_j cos(beta (Q_j - N/2)),
        V >= (D R - cbar D1)^2 / (Phi2 - D1^2/(N+w)),
        D1 = sin(beta (N+w)/2)/sin(beta/2),  Phi2 = (N+w)/2 + sin(beta (N+w))/(2 sin beta).
Step 3 (the constants, n -> infinity, beta N -> 2 alpha, w/N -> vartheta):
        L_odd >= n^2 (vartheta rho - vartheta^2)/(2 (1 + vartheta)) - O(n),
        rho = (m1 - x)^2/(m2 - m1^2) if R <= x n,
        m1 = sin(alpha (1+vartheta))/(alpha (1+vartheta)),  m2 = (1 + sin(2 alpha (1+vartheta))/(2 alpha (1+vartheta)))/2.

The program checks Step 1 and Step 2 exactly (integers and floating point with a margin) on a list
of permutations, prints the constants of Step 3 to 30 digits, and compares.
Usage: python3 joint_bound_check.py
"""
import math
import random
from fractions import Fraction

import mpmath as mp

mp.mp.dps = 40
TAU = mp.mpf(3816632135) / mp.mpf(10) ** 15
ALPHA = mp.mpf(2) ** 19 * TAU          # limit of theta_n T / 2


def theta_n(n):
    T = n * (n + 1) // 2
    q = T // 2 ** 18
    assert q > 0, "theta_n is defined for T >= 2^18, that is n >= 724"
    return 4 * mp.atan(TAU / q)


def analyse(pi, vartheta=Fraction(1, 32), theta=None):
    n = len(pi)
    T = n * (n + 1) // 2
    N = n * n + 2 * n
    P = [0]
    for a in pi:
        P.append(P[-1] + a)
    Q = [2 * P[j] + j for j in range(n + 1)]
    assert Q[-1] == N
    # exact loss of the odd problem
    seen = set()
    for i in range(n + 1):
        qi = Q[i]
        for j in range(i + 1, n + 1):
            seen.add(Q[j] - qi)
    L_odd = n * (n + 1) // 2 - len(seen)
    seen_plain = set()
    for i in range(n + 1):
        pi_ = P[i]
        for j in range(i + 1, n + 1):
            seen_plain.add(P[j] - pi_)
    S_plain = len(seen_plain)
    # window counts
    w = max(2, int(vartheta * N))
    diff = [0] * (N + w + 2)             # index t + w - 1 for t in -w+1..N
    for q in Q:
        # c(t) counts q for t in [q-w+1, q]
        diff[q] += 1                      # t = q - w + 1  -> index q
        diff[q + w] -= 1                  # t = q + 1      -> index q + w
    c = []
    run = 0
    for idx in range(N + w):
        run += diff[idx]
        c.append(run)
    assert sum(c) == (n + 1) * w
    sum_c2 = sum(x * x for x in c)
    V = Fraction(sum_c2) - Fraction(((n + 1) * w) ** 2, N + w)
    step1 = V / (2 * w) - Fraction(w * w, 2 * (N + w)) - n
    assert L_odd >= step1, "window count fails"
    # Cauchy-Schwarz
    if theta is None:
        theta = theta_n(n) if T >= 2 ** 18 else 2 * ALPHA / T
    beta = theta / 2
    R = mp.fsum(mp.cos(beta * (q - mp.mpf(N) / 2)) for q in Q)
    ReG1 = mp.fsum(mp.cos(theta * (p - mp.mpf(T) / 2)) for p in P)
    D = mp.sin(beta * w / 2) / mp.sin(beta / 2)
    D1 = mp.sin(beta * (N + w) / 2) / mp.sin(beta / 2)
    Phi2 = mp.mpf(N + w) / 2 + mp.sin(beta * (N + w)) / (2 * mp.sin(beta))
    cbar = mp.mpf((n + 1) * w) / (N + w)
    # check the identity sum_t c(t) phi(t) = D R directly
    lhs = mp.fsum(c[idx] * mp.cos(beta * ((idx - w + 1) + mp.mpf(w - 1) / 2 - mp.mpf(N) / 2))
                  for idx in range(N + w) if c[idx])
    assert abs(lhs - D * R) < mp.mpf(10) ** -20 * max(1, abs(lhs)), "identity fails"
    Vlow = (D * R - cbar * D1) ** 2 / (Phi2 - D1 ** 2 / (N + w))
    assert mp.mpf(V.numerator) / V.denominator >= Vlow * (1 - mp.mpf(10) ** -25), "Cauchy-Schwarz fails"
    step2 = Vlow / (2 * w) - mp.mpf(w * w) / (2 * (N + w)) - n
    return dict(n=n, S=S_plain, L_odd=L_odd, ReG1=float(ReG1 / n), R=float(R / n),
                step1=float(step1), step2=float(step2), V=float(V), Vlow=float(Vlow), w=w)


def constants(vartheta, x):
    a = ALPHA * (1 + vartheta)
    m1 = mp.sin(a) / a
    m2 = (1 + mp.sin(2 * a) / (2 * a)) / 2
    rho = (m1 - x) ** 2 / (m2 - m1 ** 2)
    return m1, m2, rho, (vartheta * rho - vartheta ** 2) / (2 * (1 + vartheta))


def tent(n):
    odd = list(range(1, n + 1, 2))
    even = list(range(2, n + 1, 2))
    return odd + even[::-1]


def valley(n):
    return tent(n)[n // 2:] + tent(n)[:n // 2]


def killer(k):
    """kappa_k of the paper (Lean piKiller), a permutation of 1..24k+2."""
    seq = []
    for j in range(1, 3 * k + 1):
        seq += [j, 12 * k + 1 - j]
    for start in (0, 1, 2):
        for j in range(start, 6 * k + 1, 3):
            if start == 0 or j <= 6 * k - 1:
                seq += [12 * k + 1 + j, 24 * k + 2 - j]
    for j in range(1, 3 * k + 1):
        seq += [6 * k + j, 6 * k + 1 - j]
    return seq


def main():
    print("limit of theta_n T / 2:  alpha =", mp.nstr(ALPHA, 20))
    print("\nStep 3, constants (x = 0.295, the upper bound for Re G_1 / n in property (i)):")
    print(" vartheta      m1          m2          rho        coefficient of n^2")
    best = None
    for num in (1, 2, 3, 4, 5, 6, 8):
        th = mp.mpf(num) / 64
        m1, m2, rho, coef = constants(th, mp.mpf("0.295"))
        print(f"  {num:2d}/64   {mp.nstr(m1, 9):>10}  {mp.nstr(m2, 9):>10}  {mp.nstr(rho, 9):>10}   {mp.nstr(coef, 9):>10}")
        if best is None or coef > best[1]:
            best = (num, coef)
    m1, m2, rho, coef = constants(mp.mpf(1) / 32, mp.mpf("0.295"))
    print("\nwith vartheta = 1/32:")
    print("  m1 =", mp.nstr(m1, 30))
    print("  m2 =", mp.nstr(m2, 30))
    print("  m2 - m1^2 =", mp.nstr(m2 - m1 ** 2, 30))
    print("  rho =", mp.nstr(rho, 30))
    print("  coefficient =", mp.nstr(coef, 30), "   (the theorem needs more than 0.0006)")
    assert coef > mp.mpf("0.0007")
    assert m1 > mp.mpf("0.4269") and m2 - m1 ** 2 < mp.mpf("0.2168")

    random.seed(20261222)
    tests = []
    for n in (200, 400, 800):
        tests.append((f"tent n={n}", tent(n)))
        tests.append((f"valley n={n}", valley(n)))
        tests.append((f"identity n={n}", list(range(1, n + 1))))
        r = list(range(1, n + 1)); random.shuffle(r)
        tests.append((f"random n={n}", r))
    for k in (10, 30):
        tests.append((f"kappa_{k} n={24 * k + 2}", killer(k)))
    for name, pi in tests:
        assert sorted(pi) == list(range(1, len(pi) + 1)), name
    print("\nSteps 1 and 2 on permutations (w = N/32, theta = theta_n if n >= 724, else 2 alpha/T):")
    print(f"{'permutation':<20} {'|S|/n^2':>8} {'ReG1/n':>8} {'R/n':>8} {'L_odd/n^2':>10} {'step1/n^2':>10} {'step2/n^2':>10}")
    for name, pi in tests:
        r = analyse(pi)
        n = r["n"]
        print(f"{name:<20} {r['S'] / n**2:8.4f} {r['ReG1']:8.4f} {r['R']:8.4f} {r['L_odd'] / n**2:10.5f} "
              f"{r['step1'] / n**2:10.5f} {r['step2'] / n**2:10.5f}")
    print("\nIn every row L_odd >= step1 >= step2 was checked (exactly for step 1).")


if __name__ == "__main__":
    main()

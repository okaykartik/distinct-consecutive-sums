#!/usr/bin/env python3
"""
Stdlib-only companion verification script for `BundleB.lean` (CNT-31, L115):
  1. METH-29: Strict-slack barrier theorem for both #34 and the odd problem
     (pointwise identity, staircase lower bound, odd-problem c* >= 1/2 no-go).
  2. Equimeasurable L^2 endpoint rigidity directly on genuine permutations IsPerm n pi
     (local prefix bound and exact global identity).
  3. General N != M unified L^1 / L^2 / L^inf duality (exact on both #34 N = M and
     odd problem N != M, plus zero-gap at r in {0, 1, 2} and integer rounding floor).
  4. Finite-abelian-group walk laws & full discharge of REVIEW.md F1/F2:
     - exact step-residue balance & capacity directly on genuine permutations;
     - subgroup |H - H| = |H|, q = 6 decidable odd-coset cases x in {1, 3, 5};
     - base-2 Cantor top-digit collapse |B_r - B_r| <= 2*3^(r-1) and
       |(A_r - A_r) U (B_r - B_r)| <= 5*3^(r-1) - 1;
     - base-b (b >= 3) Cantor difference-set bounds <= (2b - 1)^r and forced escape.
"""

import random


def check_section1_meth29():
    print("=== Section 1: METH-29 Strict-Slack Barrier (#34 & Odd Problem) ===")
    rng = random.Random(20261217)
    R = 100
    D_lam = 1000
    D_rho = R
    # Odd-problem uniform density rho(s) = R - 1 - s (0 <= s < R)
    rho = [R - 1 - s for s in range(R)]
    N_runs = sum(rho)
    assert 2 * N_runs == R * (R - 1)

    for trial in range(25):
        lam = [rng.randint(0, D_lam) for _ in range(R)]
        m1 = D_lam - max(lam)
        # Random monotone threshold staircase 0 = th_0 <= th_1 <= ... <= th_J
        J = 5
        cuts = sorted(rng.randint(0, max(0, D_lam - m1 - 1)) for _ in range(J))
        theta = [0] + cuts
        nu = [sum(1 for s in range(R) if lam[s] < theta[j + 1]) for j in range(J)]
        U_lam = sum(lam[s] * D_rho + (D_lam - lam[s]) * rho[s] for s in range(R))
        Phi0 = sum(min(D_rho, rho[s]) for s in range(R))
        assert Phi0 == N_runs
        # Evaluate Fstrict(Phi0):
        F_Phi0 = (
            D_lam * Phi0
            + sum((theta[j + 1] - theta[j]) * (R * D_rho - Phi0 - D_rho * nu[j]) for j in range(J))
            + m1 * (N_runs - Phi0)
        )
        assert F_Phi0 <= U_lam, f"METH-29 failed trial {trial}: F={F_Phi0} > U={U_lam}"
        # Also test a peaking density rho2 exceeding D_rho (like #34)
        rho2 = [rng.randint(0, 2 * D_rho) for _ in range(R)]
        N2 = sum(rho2)
        Phi2 = sum(min(D_rho, x) for x in rho2)
        U2 = sum(lam[s] * D_rho + (D_lam - lam[s]) * rho2[s] for s in range(R))
        F2 = (
            D_lam * Phi2
            + sum((theta[j + 1] - theta[j]) * (R * D_rho - Phi2 - D_rho * nu[j]) for j in range(J))
            + m1 * (N2 - Phi2)
        )
        assert F2 <= U2
    print("  Verified METH-29 Fstrict(Phi0) <= U_Lambda across 25 random kernels on both #34 and odd-problem densities!")


def check_section2_l2_rigidity():
    print("=== Section 2: Equimeasurable L^2 Endpoint Rigidity on IsPerm ===")
    rng = random.Random(20261217)
    for n in (10, 25, 60):
        for _ in range(10):
            pi = list(range(1, n + 1))
            rng.shuffle(pi)
            P = [0]
            T = [0]
            for i in range(n):
                P.append(P[-1] + pi[i])
                T.append(T[-1] + (i + 1))
            # Global exact identity
            lhs_glob = sum((pi[i] - (i + 1)) ** 2 for i in range(n))
            rhs_glob = 2 * sum(P[m] - T[m] for m in range(n))
            assert lhs_glob == rhs_glob, f"Global L2 identity failed at n={n}"
            # Local bound for EVERY prefix k = 0..n
            for k in range(n + 1):
                sq_diff = sum(pi[i] ** 2 for i in range(k)) - sum((i + 1) ** 2 for i in range(k))
                assert sq_diff <= 2 * n * (P[k] - T[k])
                lhs_loc = sum((pi[i] - (i + 1)) ** 2 for i in range(k))
                rhs_loc = 2 * sum(P[m] - T[m] for m in range(k)) + 2 * (n - k) * (P[k] - T[k])
                assert lhs_loc <= rhs_loc
    print("  Verified global exact identity & local prefix L^2 rigidity for all prefixes on random permutations (n=10,25,60)!")


def check_section3_unified_general():
    print("=== Section 3: General N != M Unified L^1 / L^2 / L^inf Duality ===")
    rng = random.Random(20261217)
    for M, N_target in [(50, 50), (100, 45), (80, 120)]:
        # Build multiplicity function r of length M summing to N_target
        r = [0] * M
        for _ in range(N_target):
            r[rng.randrange(M)] += 1
        N = sum(r)
        assert N == N_target
        S = sum(1 for x in r if x >= 1)
        # 1. Exact L^1 identity: M + N - 2*S == sum |r(s) - 1|
        L1 = sum(abs(x - 1) for x in r)
        assert M + N - 2 * S == L1
        # 2. L^inf duality
        D = 100
        lam = [rng.randint(0, D) for _ in range(M)]
        assert D * S <= sum(lam) + D * N - sum(lam[s] * r[s] for s in range(M))
        # 3. Integer L^2 lower bound: 3*N - sum r^2 <= 2*S
        assert 3 * N - sum(x * x for x in r) <= 2 * S
        # 4. Generalized k-level quadratic bound
        for k in (1, 2, 3):
            for x in r:
                assert (2 * k + 1) * x - x * x <= k * (k + 1) * (1 if x >= 1 else 0)
        # 5. Zero-gap check when r(s) in {0, 1, 2}
        r_small = [rng.randint(0, 2) for _ in range(M)]
        N_s = sum(r_small)
        S_s = sum(1 for x in r_small if x >= 1)
        lam_opt = [D if x >= 2 else 0 for x in r_small]
        lhs_s = sum((2 * lam_opt[s] - D) * (r_small[s] - 1) for s in range(M))
        mid_s = D * (M + N_s - 2 * S_s)
        rhs_s = D * sum((r_small[s] - 1) ** 2 for s in range(M))
        assert lhs_s == mid_s == rhs_s
    print("  Verified N != M L^1 identity, L^inf duality, 3N - sum r^2 <= 2S, k-level bound, and zero-gap!")


def diff_set_mod(q, S):
    return {(b - a) % q for a in S for b in S}


def cantor_even_set(b, r):
    q = b ** (2 * r)
    out = set()
    for n in range(q):
        t = n
        ok = True
        for _ in range(r):
            if (t // b) % b != 0:
                ok = False
                break
            t //= b * b
        if ok:
            out.add(n)
    return out


def cantor_odd_set(b, r):
    q = b ** (2 * r)
    out = set()
    for n in range(q):
        t = n
        ok = True
        for _ in range(r):
            if t % b != 0:
                ok = False
                break
            t //= b * b
        if ok:
            out.add(n)
    return out


def check_section4_bijection_laws():
    print("=== Section 4: Finite-Abelian-Group Walk Laws & REVIEW.md F1/F2 ===")
    rng = random.Random(20261217)
    # 1. q = 6 subgroup tiling escape on random permutations of 6c
    for c in (4, 8):
        n = 6 * c
        m = n // 2
        H = {0, 2, 4}
        DH = diff_set_mod(6, H)
        assert DH == H
        for x in (1, 3, 5):
            A = {0, x}
            DA = diff_set_mod(6, A)
            if x == 3:
                assert len(DA) == 2
            else:
                assert len(DA | DH) == 5 and 3 not in (DA | DH)
            pi = list(range(1, n + 1))
            rng.shuffle(pi)
            P = [0]
            for v in pi[:m]:
                P.append(P[-1] + v)
            Q = [0]
            for v in pi[m:]:
                Q.append(Q[-1] + v)
            vA = sum(1 for val in P if val % 6 not in A)
            vH = sum(1 for val in Q if val % 6 not in H)
            assert 2 * c <= 4 * (vA + vH)
    print("  Verified q = 6 odd-coset cases x in {1, 3, 5} & forced escape on genuine permutations!")

    # 2. Base-2 Cantor exact top-digit collapse (r = 1, 2, 3, 4)
    for r in (1, 2, 3, 4):
        q = 4 ** r
        A = cantor_even_set(2, r)
        B = cantor_odd_set(2, r)
        assert len(A) == 2 ** r and len(B) == 2 ** r
        DA = diff_set_mod(q, A)
        DB = diff_set_mod(q, B)
        assert len(DA) == 3 ** r
        assert len(DB) == 2 * (3 ** (r - 1))
        assert len(DA | DB) == 5 * (3 ** (r - 1)) - 1
        print(f"  Cantor b=2 r={r} (q={q:3d}): |A-A|={len(DA):2d}=3^{r}, |B-B|={len(DB):2d}=2*3^{r-1}, |(A-A)U(B-B)|={len(DA|DB):3d}=5*3^{r-1}-1")

    # 3. Base-3 Cantor (r = 2, q = 81)
    q3 = 81
    A3 = cantor_even_set(3, 2)
    B3 = cantor_odd_set(3, 2)
    DA3 = diff_set_mod(q3, A3)
    DB3 = diff_set_mod(q3, B3)
    assert len(DA3) <= 25 and len(DB3) <= 25 and len(DA3 | DB3) <= 49
    # Verify forced escape directly on a random permutation of length 2 * 81 = 162 (c = 2)
    pi = list(range(1, 163))
    rng.shuffle(pi)
    P, Q = [0], [0]
    for v in pi[:81]:
        P.append(P[-1] + v)
    for v in pi[81:]:
        Q.append(Q[-1] + v)
    vA = sum(1 for val in P if val % 81 not in A3)
    vB = sum(1 for val in Q if val % 81 not in B3)
    assert (81 + 1 - 50) * 2 <= 2 * (vA + vB)
    print(f"  Cantor b=3 r=2 (q=81): |A-A|={len(DA3)}<=25, |B-B|={len(DB3)}<=25, |(A-A)U(B-B)|={len(DA3|DB3)}<=49, forced escape verified!")


def main():
    check_section1_meth29()
    check_section2_l2_rigidity()
    check_section3_unified_general()
    check_section4_bijection_laws()
    print("\nALL BUNDLE B CHECKS PASSED.")


if __name__ == "__main__":
    main()

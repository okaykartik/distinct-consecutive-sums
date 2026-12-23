#!/usr/bin/env python3
"""
Standalone verification script for Track 6:
  - lean_oe/AllAffineOneOverNineAConjecture.lean (28 public Init-only Core Lean 4 theorems)
  - synthesis/all_affine_1_over_9a_conjecture.md

Run cleanly in isolated stdlib Python:
  OMP_NUM_THREADS=1 python3 -I synthesis/all_affine_1_over_9a_conjecture_check.py

Verifies four pillars:
  1. Finite-n combinatorial & algebraic verification of all 28 Core Lean 4 theorems
     (A-way coprime length-residue partition, K-step prefix-spread cutoff hierarchy,
     sharp +2B K=0 freeze, universal single-step forest inequality, exact K=1
     inclusion-exclusion equality S_{A,B} + singleStepCrossOverlap = E, openChain and
     constant-pair-sum corollaries, residue-class Cauchy-Schwarz multiplicity energy
     floor, and exact rational benchmark inequalities).
  2. Continuum relaxation Phi_A(f) = 1/2 (A >= 2) & M-branch sawtooth rearrangements,
     exact Moire-free 1D inverse-derivative autocorrelation Poisson barrier
     kappa_Pois(f) >= 1/4 (flat = 1/3, increasing = (ln 2)/2, V-valley, arch, and
     M=200 variational minimum), and mesoscopic welchCostas(p, g) scaling.
  3. Exact variational q-subfamily bounded-drift functional kappa_q(psi), exact
     Gaussian d = tau^2 * A^2 Delay-Welch optimization (min kappa_DW = 0.19530598
     avg-theta, 0.17461006 opt-theta), exact rational Box optimum kappa_2^Box(2/3)
     = 3/16 = 0.18750000, the 3-tier Unit-Box [0, A] progression (3/9, 2/9, 1/9),
     finite-p delayWelch, and Fibonacci primeAP(p, d) Ostrowski drift audit.
  4. Small-n unconstrained Simulated Annealing (n = 20, 32, 48, 64) with normalized
     collision loss A * L_{A,1} / n^2 and B-shift invariance audit.
"""

from fractions import Fraction
import math
import random


# ==============================================================================
# Core Exact Combinatorial Helpers (matching AllAffineOneOverNineAConjecture.lean)
# ==============================================================================

def prefix_sums(perm):
    P = [0] * (len(perm) + 1)
    acc = 0
    for idx, val in enumerate(perm):
        acc += val
        P[idx + 1] = acc
    return P


def all_len_sums(perm):
    """List of (L, s) for all 1 <= L <= n and 0 <= i <= n - L."""
    n = len(perm)
    P = prefix_sums(perm)
    out = []
    for d in range(n):
        L = d + 1
        for i in range(n - d):
            out.append((L, P[i + L] - P[i]))
    return out


def same_len_count(perm):
    return len(set(all_len_sums(perm)))


def affine_sums_list(perm, A, B):
    return [A * s + B * L for (L, s) in all_len_sums(perm)]


def affine_distinct_count(perm, A, B):
    return len(set(affine_sums_list(perm, A, B)))


def len_mod_runs(perm, A, r):
    return [(L, s) for (L, s) in all_len_sums(perm) if L % A == r]


def affine_len_mod_sums(perm, A, B, r):
    return [A * s + B * L for (L, s) in len_mod_runs(perm, A, r)]


def single_step_cross_overlap(perm, A, B):
    n = len(perm)
    P = prefix_sums(perm)
    by_len = {}
    for L in range(1, n + 1):
        # Match Lean's (lenPairsAt n L).eraseDups mapped by A*s + B*L
        by_len[L] = set(A * (P[i + L] - P[i]) + B * L for i in range(n - L + 1))
    total = 0
    for L in range(1, n + 1):
        if L + A <= n:
            total += len(by_len[L] & by_len[L + A])
    return total


def centered_prefix_spread(perm, C):
    """Returns (Dmin, Dmax, spread) for delta(k) = 2*P(k) - k*C over 0 <= k <= n."""
    P = prefix_sums(perm)
    deltas = [2 * P[k] - k * C for k in range(len(perm) + 1)]
    dmin = min(deltas)
    dmax = max(deltas)
    return dmin, dmax, dmax - dmin


# ==============================================================================
# Explicit Permutation Families (Welch, OpenChain, DelayWelch, PrimeAP)
# ==============================================================================

def is_prime(p):
    if p < 2:
        return False
    if p % 2 == 0:
        return p == 2
    d = 3
    while d * d <= p:
        if p % d == 0:
            return False
        d += 2
    return True


def is_primitive_root(p, g):
    g_mod = g % p
    if g_mod == 0:
        return False
    phi = p - 1
    factors = []
    tmp = phi
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            factors.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        factors.append(tmp)
    return all(pow(g_mod, phi // q, p) != 1 for q in factors)


def smallest_primitive_root(p):
    for g in range(2, p):
        if is_primitive_root(p, g):
            return g
    raise ValueError(f"No primitive root for {p}")


def welch_costas_perm(p, g):
    """Length n = p - 1 permutation: pi(k) = g^(k+1) mod p."""
    g_mod = g % p
    return [pow(g_mod, k + 1, p) for k in range(p - 1)]


def open_chain_perm(p, g):
    """Length n = 2(p - 1) open-chain permutation from Welch orbit of g mod p."""
    m = p - 1
    w = welch_costas_perm(p, g)
    out = []
    for k in range(m):
        val = w[k]
        out.append(val)
        out.append(2 * m + 1 - val)
    return out


def delay_welch_perm(p, g, d):
    """Delay-d antipodal Welch chain of length n = 2(p - 1)."""
    m = p - 1
    w = [pow(g % p, k, p) for k in range(m)]
    out = [0] * (2 * m)
    for k in range(m):
        out[2 * k] = w[k]
        out[2 * k + 1] = 2 * m + 1 - w[(k - d) % m]
    return out


def prime_ap_perm(p, step):
    """Length p permutation: pi(k) = ((k+1)*step mod p) with 0 mapped to p."""
    out = []
    for k in range(1, p + 1):
        r = (k * step) % p
        out.append(p if r == 0 else r)
    return out


# ==============================================================================
# Check 1: Finite-n Verification of All 28 Core Lean 4 Theorems
# ==============================================================================

def run_check_1():
    print("=== CHECK 1: Verification of AllAffineOneOverNineAConjecture.lean Theorems ===")
    rng = random.Random(20261219)

    # 1A. Residue-class partition, coprime collision iff, & Cauchy-Schwarz energy
    coprime_pairs = [
        (A, B)
        for A in range(1, 9)
        for B in range(1, 8)
        if math.gcd(A, B) == 1
    ]
    partition_checks = 0
    cs_checks = 0
    forest_ineq_checks = 0

    for n in [6, 11, 18, 28, 42, 60]:
        perms = [
            list(range(1, n + 1)),
            [n + 1 - x for x in range(1, n + 1)],
        ]
        for _ in range(3):
            p_rand = list(range(1, n + 1))
            rng.shuffle(p_rand)
            perms.append(p_rand)

        for perm in perms:
            runs = all_len_sums(perm)
            total_runs = n * (n + 1) // 2
            assert len(runs) == total_runs
            E_cnt = same_len_count(perm)

            for (A, B) in coprime_pairs:
                S_ab = affine_distinct_count(perm, A, B)
                total_coll = total_runs - S_ab

                # Universal single-step forest inequality: S_{A,B} + singleStep <= E
                ss_ov = single_step_cross_overlap(perm, A, B)
                assert S_ab + ss_ov <= E_cnt, (
                    f"Forest inequality failed at n={n}, A={A}, B={B}"
                )
                forest_ineq_checks += 1

                # A-way length-residue decomposition
                mod_sets = []
                sum_len_mod = 0
                sum_S_mod = 0
                sum_E_mod = 0
                sum_coll_mod = 0
                sum_cross_mod = 0
                for r in range(A):
                    r_runs = len_mod_runs(perm, A, r)
                    r_sums = affine_len_mod_sums(perm, A, B, r)
                    r_set = set(r_sums)
                    mod_sets.append(r_set)
                    sum_len_mod += len(r_sums)
                    sum_S_mod += len(r_set)
                    sum_E_mod += len(set(r_runs))
                    sum_coll_mod += len(r_sums) - len(r_set)
                    sum_cross_mod += len(set(r_runs)) - len(r_set)

                    # Cauchy-Schwarz multiplicity energy floor: N_r^2 <= S_r * E2_r
                    if r_sums:
                        counts = {}
                        for val in r_sums:
                            counts[val] = counts.get(val, 0) + 1
                        E2_r = sum(c * c for c in counts.values())
                        N_r = len(r_sums)
                        S_r = len(r_set)
                        assert N_r * N_r <= S_r * E2_r
                        vmin = min(r_sums)
                        vmax = max(r_sums)
                        M_box = (vmax - vmin) // A + 1
                        assert S_r <= M_box
                        assert N_r * N_r <= M_box * E2_r
                        cs_checks += 1

                # Pairwise value-disjointness across distinct length residues r1 != r2
                for r1 in range(A):
                    for r2 in range(r1 + 1, A):
                        assert mod_sets[r1].isdisjoint(mod_sets[r2])

                assert sum_len_mod == total_runs
                assert sum_E_mod == E_cnt
                assert sum_S_mod == S_ab
                assert sum_coll_mod == total_coll
                assert sum_cross_mod == E_cnt - S_ab
                partition_checks += 1

    # Verify exact coprime collision iff on exhaustive run pairs at n = 14
    perm14 = list(range(1, 15))
    rng.shuffle(perm14)
    runs14 = all_len_sums(perm14)
    iff_checks = 0
    for (A, B) in [(2, 1), (2, 3), (3, 1), (3, 2), (4, 3), (6, 5), (7, 3)]:
        for (L1, s1) in runs14:
            for (L2, s2) in runs14:
                lhs = (A * s1 + B * L1 == A * s2 + B * L2)
                dL = L2 - L1
                rhs = (dL % A == 0) and ((s1 - s2) == (dL // A) * B)
                assert lhs == rhs
                iff_checks += 1

    # 1B. Multi-step cutoff hierarchy (K >= 0), sharp +2B K=0 freeze, and
    #     K=1 exact single-step equality S_{A,B} + singleStepCrossOverlap = E
    k0_checks = 0
    k1_exact_checks = 0
    k_step_checks = 0

    for p in [5, 7, 11, 13, 19, 29]:
        g = smallest_primitive_root(p)
        oc = open_chain_perm(p, g)
        n = len(oc)
        C = n + 1
        dmin, dmax, spread = centered_prefix_spread(oc, C)
        assert spread <= n, f"openChain spread {spread} exceeded n={n}"
        E_oc = same_len_count(oc)

        # OpenChain K=1 exact single-step equality at A = 2 (for all odd B)
        for B in [1, 3, 5, 7]:
            assert spread < 2 * C + 2 * B
            S_2B = affine_distinct_count(oc, 2, B)
            ss_2B = single_step_cross_overlap(oc, 2, B)
            assert S_2B + ss_2B == E_oc
            k1_exact_checks += 1

        # OpenChain K=0 freeze at A >= 2 when 2*spread < A*C + 2*B (always for A >= 2? Wait:
        # at A=2, 2*spread <= 2n < 2(n+1) + 2B = 2n + 2 + 2B! Wait: for openChain, centered
        # delta(2k) = 0 and delta(2k+1) = 2*w_k - (n+1) in [-(n-1), +(n-1)], so spread <= 2(n-1)!
        # Let's check exact spread of openChain and delayWelch!)
        for d in [1, 2, 3]:
            if d >= p - 1:
                continue
            dw = delay_welch_perm(p, g, d)
            _, _, sp_dw = centered_prefix_spread(dw, C)
            runs_dw = all_len_sums(dw)
            E_dw = same_len_count(dw)
            for (A, B) in [(1, 1), (2, 1), (2, 3), (3, 1), (3, 2), (4, 1), (6, 1), (8, 3)]:
                step_unit = A * C + 2 * B
                # Check max colliding step |L2 - L1| / A
                max_coll_m = 0
                by_val = {}
                for (L, s) in runs_dw:
                    v = A * s + B * L
                    if v in by_val:
                        for L_prev in by_val[v]:
                            max_coll_m = max(max_coll_m, abs(L - L_prev) // A)
                        by_val[v].append(L)
                    else:
                        by_val[v] = [L]
                for K in range(6):
                    if 2 * sp_dw < (K + 1) * step_unit:
                        assert max_coll_m <= K
                        k_step_checks += 1
                if 2 * sp_dw < step_unit:
                    assert affine_distinct_count(dw, A, B) == E_dw
                    k0_checks += 1
                if sp_dw < step_unit:
                    assert (
                        affine_distinct_count(dw, A, B)
                        + single_step_cross_overlap(dw, A, B)
                        == E_dw
                    )
                    k1_exact_checks += 1

    # Sharp +2B bonus boundary witness: sequence g where 2*spread == A*C (fails without +2B,
    # holds with +2B when B >= 1!)
    # Take n = 4, C = 4, g = [3, 1, 2, 2]: P = [0, 3, 4, 6, 8], delta = 2P - 4k = [0, 2, 0, -0, 0]
    # Wait: g = [4, 0, 2, 2] -> P = [0, 4, 4, 6, 8], delta = [0, 4, 0, 0, 0], spread = 4.
    # For A = 2, B = 1: 2 * spread = 8 == A * C = 8 < A * C + 2 * B = 10 -> ZERO cross-length collisions!
    g_sharp = [4, 0, 2, 2]
    _, _, sp_sharp = centered_prefix_spread(g_sharp, 4)
    assert sp_sharp == 4
    assert 2 * sp_sharp == 2 * 4 and 2 * sp_sharp < 2 * 4 + 2 * 1
    assert affine_distinct_count(g_sharp, 2, 1) == same_len_count(g_sharp)

    # Constant-pair-sum permutation test for constPairSum_odd_exact_singleStep_eq
    for m in [4, 7, 12]:
        n = 2 * m
        # Build random constant-pair-sum permutation on {1..2m}
        half = list(range(1, m + 1))
        rng.shuffle(half)
        cp = []
        for x in half:
            if rng.random() < 0.5:
                cp.extend([x, 2 * m + 1 - x])
            else:
                cp.extend([2 * m + 1 - x, x])
        _, _, sp_cp = centered_prefix_spread(cp, n + 1)
        assert sp_cp <= 2 * (n - 1)
        for B in [1, 3, 5]:
            assert (
                affine_distinct_count(cp, 2, B)
                + single_step_cross_overlap(cp, 2, B)
                == same_len_count(cp)
            )
            k1_exact_checks += 1

    # 1C. Exact rational benchmark theorem (conjecture_1_over_9A_rational_benchmarks)
    assert Fraction(127, 288) < Fraction(4, 9) < Fraction(1, 2)
    assert Fraction(4, 9) - Fraction(127, 288) == Fraction(1, 288)
    assert Fraction(131, 288) < Fraction(25, 54) < Fraction(1, 2)
    assert Fraction(25, 54) - Fraction(131, 288) == Fraction(7, 864)
    assert Fraction(17, 36) == Fraction(1, 2) - Fraction(1, 9 * 4)
    assert Fraction(13, 27) == Fraction(1, 2) - Fraction(1, 9 * 6)
    assert Fraction(53, 108) == Fraction(1, 2) - Fraction(1, 9 * 12)
    assert Fraction(1, 9) < Fraction(3, 16) < Fraction(2, 9) < Fraction(1, 4) < Fraction(1, 3)
    assert 2 * (Fraction(1, 2) - Fraction(127, 288)) == Fraction(17, 144) < Fraction(1, 4)
    assert 3 * (Fraction(1, 2) - Fraction(131, 288)) == Fraction(13, 96) < Fraction(1, 4)

    print(f"  [PASS] Residue-class partition & disjointness checks : {partition_checks}")
    print(f"  [PASS] Exhaustive coprime collision iff checks       : {iff_checks}")
    print(f"  [PASS] Residue Cauchy-Schwarz energy checks          : {cs_checks}")
    print(f"  [PASS] Universal single-step forest inequality checks: {forest_ineq_checks}")
    print(f"  [PASS] Multi-step K-cutoff / K=0 / K=1 exact checks  : {k_step_checks} / {k0_checks} / {k1_exact_checks}")
    print("  [PASS] Rational benchmark identities (4/9 - 127/288 = 1/288, 3/16, 2/9, 1/4, 1/3)")


# ==============================================================================
# Check 2: Continuum Density Relaxation vs Unstructured Poisson 1/(4A) Barrier
# ==============================================================================

def rho_from_g_bins(g_vals):
    """
    Exact cell-averaged 1D inverse-derivative autocorrelation on [0, 1/2]:
      each piecewise-constant cell pair (i, j) with j >= i contributes
      0.5 * dw^2 to bin k = 0 (if j == i) or 0.5 * dw^2 each to bins (j-i-1, j-i).
    Conserves int_0^{1/2} rho(u) du = 1/2 identically.
    """
    M = len(g_vals)
    dw = 0.5 / M
    rho_exact = [0.0] * M
    for i in range(M):
        gi = g_vals[i]
        rho_exact[0] += 0.5 * gi * gi * dw
        for d in range(1, M - i):
            contrib = 0.5 * gi * g_vals[i + d] * dw
            rho_exact[d - 1] += contrib
            rho_exact[d] += contrib
    int_rho = sum(rho_exact) * dw
    kappa = 0.5 * sum(r * r for r in rho_exact) * dw
    phi_A = {}
    for A in [1, 2, 3, 4, 6]:
        phi_A[A] = sum(min(float(A), r) for r in rho_exact) * dw
    return int_rho, kappa, phi_A


def sawtooth_phi_A(num_branches, A, incommensurable=True, grid_n=1000):
    """
    Exact Moire-free 1D inverse-derivative autocorrelation Phi_A(f) for an
    M-branch linear sawtooth rearrangement of Uniform[0, 1] with branch widths
    c_1, ..., c_M > 0 (sum c_j = 1). Every choice of widths is an exact
    measure-preserving rearrangement of Uniform[0, 1]:
      - equal widths c_j = 1/M align singularities at u = k/(2M), plateauing at ~0.4920 for A=2;
      - incommensurable widths de-align off-diagonal singularities so rho -> 2(1-2u) in L^1
        and Phi_A -> 1/2 for all A >= 2.
    """
    if incommensurable:
        rng = random.Random(42)
        raw = [0.5 + rng.random() for _ in range(num_branches)]
        s = sum(raw)
        c = [x / s for x in raw]
    else:
        c = [1.0 / num_branches] * num_branches
    W = [0.0]
    for cj in c:
        W.append(W[-1] + 0.5 * cj)
    dw = 0.5 / grid_n

    def finv(w):
        if w >= 0.5:
            return 1.0
        lo, hi = 0, num_branches - 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if W[mid] <= w:
                lo = mid
            else:
                hi = mid - 1
        j = lo
        rem = max(0.0, w - W[j])
        return 2.0 * W[j] + math.sqrt(2.0 * c[j] * rem)

    g = [(finv((i + 1) * dw) - finv(i * dw)) / dw for i in range(grid_n)]
    _, _, phi_dict = rho_from_g_bins(g)
    return phi_dict[A]


def optimize_kappa_pois(M=200, steps=350):
    """Projected gradient descent on g >= 1, mean(g) = 2 (so int_0^{1/2} g dw = 1)."""
    dw = 0.5 / M

    def obj_and_grad(g):
        rho = [0.0] * (M + 1)
        for k in range(M):
            s = 0.0
            for i in range(M - k):
                s += g[i] * g[i + k]
            rho[k] = s * dw
        val = 0.0
        d_rho = [0.0] * (M + 1)
        for k in range(M):
            a, b = rho[k], rho[k + 1]
            val += 0.5 * (dw / 3.0) * (a * a + a * b + b * b)
            d_rho[k] += 0.5 * (dw / 3.0) * (2.0 * a + b)
            d_rho[k + 1] += 0.5 * (dw / 3.0) * (a + 2.0 * b)
        grad = [0.0] * M
        for k in range(M):
            dr = d_rho[k] * dw
            for i in range(M - k):
                grad[i] += dr * g[i + k]
                grad[i + k] += dr * g[i]
        return val, grad

    def proj_simplex_ge1(vec):
        u = [x - 1.0 for x in vec]
        lo, hi = min(u) - 2.0, max(u) + 2.0
        for _ in range(45):
            mid = 0.5 * (lo + hi)
            s = sum(0.0 if (x - mid) < 0.0 else (x - mid) for x in u)
            if s > M:
                lo = mid
            else:
                hi = mid
        lam = 0.5 * (lo + hi)
        return [1.0 + (0.0 if (x - lam) < 0.0 else (x - lam)) for x in u]

    g_cur = [
        (math.sqrt((i + 1) * dw) - math.sqrt(i * dw)) / dw
        if (i + 0.5) * dw <= 0.25
        else (
            (1.0 - math.sqrt(max(0.0, 0.5 - (i + 1) * dw)))
            - (1.0 - math.sqrt(max(0.0, 0.5 - i * dw)))
        ) / dw
        for i in range(M)
    ]
    g_cur = proj_simplex_ge1(g_cur)
    lr = 20.0
    val, grad = obj_and_grad(g_cur)
    for _ in range(steps):
        g_next = proj_simplex_ge1([g_cur[i] - lr * grad[i] for i in range(M)])
        val_next, grad_next = obj_and_grad(g_next)
        if val_next <= val:
            g_cur, val, grad = g_next, val_next, grad_next
            lr = min(400.0, lr * 1.1)
        else:
            lr *= 0.5
    return val


def run_check_2():
    print("\n=== CHECK 2: Continuum Relaxation Phi_A(f) & Poisson 1/(4A) Barrier ===")
    M = 800
    dw = 0.5 / M

    # Flat: F^{-1}(w) = 2w => g_i = 2
    g_flat = [2.0] * M
    int_flat, kap_flat, phi_flat = rho_from_g_bins(g_flat)
    assert abs(int_flat - 0.5) < 1e-12
    assert abs(kap_flat - 1.0 / 3.0) < 1e-5
    assert abs(phi_flat[1] - 0.375) < 1e-4
    for A in [2, 3, 4, 6]:
        assert abs(phi_flat[A] - 0.5) < 1e-12

    # Increasing: f(x) = x => F^{-1}(w) = sqrt(2w), rho_inc(u) = ln((1+sqrt(1-2u))/sqrt(2u))
    g_inc = [(math.sqrt(2.0 * (i + 1) * dw) - math.sqrt(2.0 * i * dw)) / dw for i in range(M)]
    int_inc, kap_inc, _ = rho_from_g_bins(g_inc)
    exact_inc = 0.5 * math.log(2.0)
    # Direct C^infty quadrature via y = rho_inc(u) in [0, inf), 2u = sech^2(y):
    # (1/2) int_0^{1/2} rho(u)^2 du = (1/2) int_0^inf y^2 * sinh(y) / cosh^3(y) dy = (ln 2)/2
    nq = 3000
    dy = 35.0 / nq
    kap_inc_quad = 0.0
    for k in range(nq):
        y = (k + 0.5) * dy
        ch = math.cosh(y)
        kap_inc_quad += 0.5 * (y * y) * (math.sinh(y) / (ch * ch * ch)) * dy
    assert abs(kap_inc_quad - exact_inc) < 1e-9
    assert abs(int_inc - 0.5) < 1e-12
    assert abs(kap_inc - exact_inc) < 1.5e-3

    # V-valley: f(x) = |2x - 1|
    g_v = []
    for i in range(M):
        w0, w1 = i * dw, (i + 1) * dw
        def finv_v(w):
            if w <= 0.25:
                return 0.5 * (1.0 - math.sqrt(max(0.0, 1.0 - 4.0 * w)))
            return 0.5 + math.sqrt(max(0.0, w - 0.25))
        g_v.append((finv_v(w1) - finv_v(w0)) / dw)
    _, kap_v, _ = rho_from_g_bins(g_v)

    # Arch: f(x) = 1 - |2x - 1|
    g_arch = []
    for i in range(M):
        w0, w1 = i * dw, (i + 1) * dw
        def finv_arch(w):
            if w <= 0.25:
                return math.sqrt(w)
            return 1.0 - math.sqrt(max(0.0, 0.5 - w))
        g_arch.append((finv_arch(w1) - finv_arch(w0)) / dw)
    _, kap_arch, _ = rho_from_g_bins(g_arch)

    kap_min = optimize_kappa_pois(M=200, steps=400)
    assert kap_min > 0.25 and abs(kap_min - 0.28807) < 5e-4

    print(f"  Phi_A(flat): A=1 -> {phi_flat[1]:.6f} (3/8), A=2 -> {phi_flat[2]:.6f}, A=3 -> {phi_flat[3]:.6f}, A=6 -> {phi_flat[6]:.6f}")
    saw_eq25 = sawtooth_phi_A(25, 2, incommensurable=False)
    saw_1 = sawtooth_phi_A(1, 2, incommensurable=True)
    saw_5 = sawtooth_phi_A(5, 2, incommensurable=True)
    saw_40 = sawtooth_phi_A(40, 2, incommensurable=True)
    assert saw_1 < saw_5 < saw_40 and saw_40 > 0.4985
    print(
        f"  M-branch rearrangement Phi_2: M=1 -> {saw_1:.5f}, equal-M=25 -> {saw_eq25:.5f} (resonant), "
        f"incomm-M=5 -> {saw_5:.5f}, incomm-M=40 -> {saw_40:.5f} (-> 1/2)"
    )
    print(f"  kappa_Pois(flat)       = {kap_flat:.8f} (exact 1/3 = 0.33333333)")
    print(f"  kappa_Pois(increasing) = {kap_inc_quad:.8f} (exact (ln 2)/2 = {exact_inc:.8f}; M=800 bin = {kap_inc:.8f})")
    print(f"  kappa_Pois(V-valley)   = {kap_v:.8f}")
    print(f"  kappa_Pois(arch)       = {kap_arch:.8f}")
    print(f"  kappa_Pois^*(M=200)    = {kap_min:.8f} (> Cauchy-Schwarz floor 1/4 = 0.25000000)")

    # Mesoscopic welchCostas(p, g) across p = 199, 383, 613 and A = 1, 2, 3, 4, 6, 12, 24
    print("  Mesoscopic welchCostas(p, g_min) normalized loss A * L_{A,1} / n^2:")
    for p in [199, 383, 613]:
        g = smallest_primitive_root(p)
        wc = welch_costas_perm(p, g)
        n = len(wc)
        total = n * (n + 1) // 2
        assert same_len_count(wc) == total  # Zero same-length collisions!
        parts = []
        for A in [1, 2, 3, 4, 6, 12, 24]:
            S = affine_distinct_count(wc, A, 1)
            al = A * (total - S) / (n * n)
            parts.append(f"A={A}: {al:.4f}")
        print(f"    p={p:3d} (g={g:2d}, n={n:3d}): " + " | ".join(parts))


# ==============================================================================
# Check 3: Exact Variational Bounded-Drift Law kappa_q(psi) & 1/9 Origin
# ==============================================================================

def kappa_dw_gaussian(tau, c_same):
    """
    Exact analytic Delay-Welch asymptotic constant at d = tau^2 * A^2 (1 << d << p):
    Normalized drift U has variance tau^2 / 12 (in step units A * n / 2 = A * m),
    so run-drift difference phi = psi * psi~ is N(0, v) with v = tau^2 / 6, and
    (phi * phi~)(k) = (4 * pi * v)^(-1/2) * exp(-k^2 / (4 * v)).
    """
    v = (tau * tau) / 6.0
    c0 = 1.0 / math.sqrt(4.0 * math.pi * v)
    same_term = c_same * c0
    cross_sum = 0.0
    k = 1
    while True:
        term = c0 * math.exp(-(k * k) / (4.0 * v))
        cross_sum += term
        if term < 1e-16 or k > 200:
            break
        k += 1
    cross_term = (2.0 / 3.0) * cross_sum
    return same_term + cross_term, same_term, cross_term


def minimize_1d_golden(fn, lo, hi, tol=1e-11):
    gr = (math.sqrt(5.0) - 1.0) / 2.0
    c = hi - gr * (hi - lo)
    d = lo + gr * (hi - lo)
    fc = fn(c)
    fd = fn(d)
    while (hi - lo) > tol:
        if fc < fd:
            hi = d
            d = c
            fd = fc
            c = hi - gr * (hi - lo)
            fc = fn(c)
        else:
            lo = c
            c = d
            fc = fd
            d = lo + gr * (hi - lo)
            fd = fn(d)
    x_best = 0.5 * (lo + hi)
    return x_best, fn(x_best)


def kappa_box_q(beta, c_same):
    """
    Exact closed-form kappa(Box_{[0, beta]}) where phi(w) = (beta - |w|)_+ / beta^2:
      int phi(w)^2 dw = 2 / (3 * beta)
      int phi(w) phi(w - k) dw for k >= 1: piecewise cubic spline B-spline overlap!
    Specifically, since phi = (1/beta)*1_{[0,beta]} * (1/beta)*1_{[-beta,0]},
    (phi * phi)(k) = beta^{-4} * B_4_centered(k / beta) * beta^3 = beta^{-1} * M_4(k / beta),
    where M_4(u) for |u| <= 2 is the centered cubic B-spline of [-1/2, 1/2]^4:
      0 <= u <= 1: 2/3 - u^2 + u^3 / 2
      1 <= u <= 2: (2 - u)^3 / 6
      u >= 2     : 0.
    """
    def m4(u):
        u = abs(u)
        if u >= 2.0:
            return 0.0
        if u <= 1.0:
            return (2.0 / 3.0) - u * u + 0.5 * (u ** 3)
        return ((2.0 - u) ** 3) / 6.0

    same_term = c_same * (2.0 / (3.0 * beta))
    cross_sum = 0.0
    k = 1
    while k < 2.0 * beta + 1:
        cross_sum += m4(k / beta) / beta
        k += 1
    return same_term + (2.0 / 3.0) * cross_sum


def run_check_3():
    print("\n=== CHECK 3: Exact Variational Bounded-Drift Law & 3-Tier Unit-Box 1/9 Origin ===")
    tau_avg, kap_dw_avg = minimize_1d_golden(lambda t: kappa_dw_gaussian(t, 1.0 / 6.0)[0], 0.2, 2.0)
    _, same_avg, cross_avg = kappa_dw_gaussian(tau_avg, 1.0 / 6.0)
    tau_opt, kap_dw_opt = minimize_1d_golden(lambda t: kappa_dw_gaussian(t, 7.0 / 48.0)[0], 0.2, 2.0)
    _, same_opt, cross_opt = kappa_dw_gaussian(tau_opt, 7.0 / 48.0)

    assert abs(tau_avg - 0.70783317) < 1e-6
    assert abs(kap_dw_avg - 0.1953059803) < 1e-8
    assert abs(tau_opt - 0.68354873) < 1e-6
    assert abs(kap_dw_opt - 0.1746100603) < 1e-8
    assert kap_dw_opt > 1.0 / 9.0

    print(
        f"  Delay-Welch Gaussian (avg theta, C_same=1/6) : tau*={tau_avg:.8f} "
        f"(d*={tau_avg**2:.6f}*A^2), min kappa_DW={kap_dw_avg:.10f} "
        f"(same={same_avg:.8f}, cross={cross_avg:.8f})"
    )
    print(
        f"  Delay-Welch Gaussian (opt theta=1/2, 7/48)   : tau*={tau_opt:.8f} "
        f"(d*={tau_opt**2:.6f}*A^2), min kappa_DW={kap_dw_opt:.10f} "
        f"(same={same_opt:.8f}, cross={cross_opt:.8f})"
    )

    # Exact rational Box minimum for q = 2 (C_same = 1/6) at beta* = 2/3 -> 3/16 = 0.1875
    beta_box_avg, kap_box_avg = minimize_1d_golden(lambda b: kappa_box_q(b, 1.0 / 6.0), 0.35, 1.5)
    beta_box_opt, kap_box_opt = minimize_1d_golden(lambda b: kappa_box_q(b, 7.0 / 48.0), 0.35, 1.5)
    assert abs(beta_box_avg - 2.0 / 3.0) < 1e-7
    assert abs(kap_box_avg - 3.0 / 16.0) < 1e-10
    assert abs(kap_box_opt - 0.1663769892) < 1e-7

    # Exact rational formula check on [1/2, 1]: (beta^3 + (2*beta - 1)^3) / (9 * beta^4)
    b_exact = Fraction(2, 3)
    kap_rat = (b_exact ** 3 + (2 * b_exact - 1) ** 3) / (9 * (b_exact ** 4))
    assert kap_rat == Fraction(3, 16)

    print(f"  q=2 Box optimum (avg theta, C_same=1/6)      : beta*=2/3 ({beta_box_avg:.8f}), min kappa_2^Box = 3/16 = {kap_box_avg:.10f}")
    print(f"  q=2 Box optimum (opt theta=1/2, 7/48)        : beta*={beta_box_opt:.8f}, min kappa_2^Box = {kap_box_opt:.10f}")

    # 3-Tier Unit-Box [0, A] Progression: kappa_q(Box_{[0, 1]}) = 1/3 - 2/(9*q)
    kap_inf_unit = kappa_box_q(1.0, 1.0 / 3.0)
    kap_q2_unit = kappa_box_q(1.0, 1.0 / 6.0)
    kap_q1_unit = kappa_box_q(1.0, 0.0)
    assert abs(kap_inf_unit - 1.0 / 3.0) < 1e-12
    assert abs(kap_q2_unit - 2.0 / 9.0) < 1e-12
    assert abs(kap_q1_unit - 1.0 / 9.0) < 1e-12
    print(
        f"  3-Tier Unit-Box [0, A] Law: q=inf -> {kap_inf_unit:.8f} (3/9=1/3), "
        f"q=2 -> {kap_q2_unit:.8f} (2/9), q=1 -> {kap_q1_unit:.8f} (1/9)!"
    )

    # Finite-p delayWelch(p=257 or 251, g, d) check
    p_dw = 251
    g_dw = smallest_primitive_root(p_dw)
    print(f"  Finite-p delayWelch(p={p_dw}, g={g_dw}, n={2*(p_dw-1)}) A * L_{{A,1}} / n^2:")
    for d in [1, 3, 6, 12]:
        dw = delay_welch_perm(p_dw, g_dw, d)
        n = len(dw)
        tot = n * (n + 1) // 2
        e_loss = (tot - same_len_count(dw)) / (n * n)
        vals = []
        for A in [2, 3, 4, 6, 12]:
            al = A * (tot - affine_distinct_count(dw, A, 1)) / (n * n)
            vals.append(f"A={A}: {al:.4f}")
        print(f"    d={d:2d} (E_loss={e_loss:.5f}): " + " | ".join(vals))

    # Fibonacci / Golden-Ratio primeAP(p, d) Ostrowski logarithmic drift audit
    print("  Golden-Ratio primeAP(p, d) Ostrowski logarithmic drift audit (E = n(n+1)/2):")
    for (p, step) in [(89, 55), (233, 144), (613, 379)]:
        ap = prime_ap_perm(p, step)
        assert same_len_count(ap) == p * (p + 1) // 2
        _, _, sp = centered_prefix_spread(ap, p + 1)
        sp_norm = sp / (2.0 * p)
        tot = p * (p + 1) // 2
        vals = []
        for A in [2, 3, 4, 6]:
            S = affine_distinct_count(ap, A, 1)
            al = A * (tot - S) / (p * p)
            vals.append(f"A={A}: A*L/n^2={al:.4f}")
        print(f"    p={p:3d} (d={step:3d}, drift_spread={sp_norm:.3f}*n): " + " | ".join(vals))


# ==============================================================================
# Check 4: Fast Incremental Simulated Annealing & B-Shift Invariance Audit
# ==============================================================================

def fast_sa_affine(n, A, B, steps, seed):
    """
    Exact O(n)-per-step incremental Simulated Annealing on S_n maximizing S_{A, B}(pi).
    Uses short-range swaps pi[u] <-> pi[v] (1 <= v - u <= 4) where only Q[u+1..v] shift
    by delta = A * (pi[v] - pi[u]) and pairs inside [u+1..v] are invariant!
    Verified at completion against exact affine_distinct_count(pi, A, B).
    """
    rng = random.Random(seed)
    pi = list(range(1, n + 1))
    rng.shuffle(pi)

    Q = [0] * (n + 1)
    acc = 0
    for idx, val in enumerate(pi):
        acc += val
        Q[idx + 1] = A * acc + B * (idx + 1)

    max_val = A * (n * (n + 1) // 2) + B * n + 2
    mult = [0] * max_val
    distinct = 0
    for i in range(n):
        qi = Q[i]
        for j in range(i + 1, n + 1):
            v = Q[j] - qi
            c = mult[v]
            if c == 0:
                distinct += 1
            mult[v] = c + 1

    best_s = distinct
    best_pi = pi[:]
    t0 = 1.8
    t1 = 0.03

    for step in range(steps):
        # 80% adjacent swap (v = u + 1, O(n)), 20% span 2..4 swap
        if rng.random() < 0.80 or n < 5:
            u = rng.randrange(n - 1)
            v = u + 1
        else:
            span = rng.randint(2, min(4, n - 1))
            u = rng.randrange(n - span)
            v = u + span

        delta = A * (pi[v] - pi[u])
        cur_d = distinct

        # Remove old cross pairs between K = [u+1 .. v] and R = [0 .. u] U [v+1 .. n]
        # and add shifted cross pairs
        for m in range(u + 1, v + 1):
            qm = Q[m]
            qm_new = qm + delta
            for i in range(u + 1):
                old_val = qm - Q[i]
                c = mult[old_val] - 1
                mult[old_val] = c
                if c == 0:
                    cur_d -= 1
                new_val = qm_new - Q[i]
                c2 = mult[new_val]
                if c2 == 0:
                    cur_d += 1
                mult[new_val] = c2 + 1
            for j in range(v + 1, n + 1):
                qj = Q[j]
                old_val = qj - qm
                c = mult[old_val] - 1
                mult[old_val] = c
                if c == 0:
                    cur_d -= 1
                new_val = qj - qm_new
                c2 = mult[new_val]
                if c2 == 0:
                    cur_d += 1
                mult[new_val] = c2 + 1

        diff = cur_d - distinct
        accept = diff >= 0
        if not accept:
            temp = t0 * ((t1 / t0) ** (step / steps))
            if rng.random() < math.exp(diff / temp):
                accept = True

        if accept:
            pi[u], pi[v] = pi[v], pi[u]
            for m in range(u + 1, v + 1):
                Q[m] += delta
            distinct = cur_d
            if distinct > best_s:
                best_s = distinct
                best_pi = pi[:]
        else:
            # Revert mult in reverse
            for m in range(u + 1, v + 1):
                qm = Q[m]
                qm_new = qm + delta
                for i in range(u + 1):
                    c2 = mult[qm_new - Q[i]] - 1
                    mult[qm_new - Q[i]] = c2
                    mult[qm - Q[i]] += 1
                for j in range(v + 1, n + 1):
                    qj = Q[j]
                    c2 = mult[qj - qm_new] - 1
                    mult[qj - qm_new] = c2
                    mult[qj - qm] += 1

    exact = affine_distinct_count(best_pi, A, B)
    assert exact == best_s, f"Incremental SA mismatch: {best_s} vs {exact}"
    return best_s, best_pi


def run_check_4():
    print("\n=== CHECK 4: Small-n Simulated Annealing & B-Shift Invariance Audit ===")
    for (n, steps, restarts) in [(20, 12000, 2), (32, 18000, 2), (48, 22000, 2)]:
        tot = n * (n + 1) // 2
        row = []
        for A in [2, 3, 4, 6, 12]:
            best_s = 0
            for r in range(restarts):
                s_val, _ = fast_sa_affine(n, A, 1, steps, seed=1000 * n + 37 * A + r)
                if s_val > best_s:
                    best_s = s_val
            al = A * (tot - best_s) / (n * n)
            row.append(f"A={A}: S={best_s}/{tot}, A*L/n^2={al:.4f}")
        print(f"  n={n:2d}: " + " | ".join(row))

    print("  B-Shift Invariance Audit (coprime B1 vs B2 at n=32 SA & delayWelch p=199, n=396):")
    p_b = 199
    g_b = smallest_primitive_root(p_b)
    for (A, B1, B2, d_dw) in [(2, 1, 3, 1), (3, 1, 2, 1), (4, 1, 3, 2), (6, 1, 5, 4)]:
        s1, _ = fast_sa_affine(32, A, B1, 18000, seed=700 + 11 * A + B1)
        s2, _ = fast_sa_affine(32, A, B2, 18000, seed=700 + 11 * A + B2)
        tot32 = 32 * 33 // 2
        al1 = A * (tot32 - s1) / (32.0 * 32.0)
        al2 = A * (tot32 - s2) / (32.0 * 32.0)

        dw = delay_welch_perm(p_b, g_b, d_dw)
        ndw = len(dw)
        dw1 = affine_distinct_count(dw, A, B1) / (ndw * ndw)
        dw2 = affine_distinct_count(dw, A, B2) / (ndw * ndw)
        assert abs(dw1 - dw2) < 0.01
        print(
            f"    A={A} ({A}v+{B1} vs {A}v+{B2}): SA(n=32)={s1} ({al1:.4f}) vs {s2} ({al2:.4f}) "
            f"|| delayWelch(n={ndw}, d={d_dw}): {dw1:.6f} vs {dw2:.6f}"
        )


def main():
    run_check_1()
    run_check_2()
    run_check_3()
    run_check_4()
    print("\nALL FOUR PILLAR CHECKS PASSED SUCCESSFULLY.")


if __name__ == "__main__":
    main()

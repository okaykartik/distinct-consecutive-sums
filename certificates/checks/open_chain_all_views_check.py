#!/usr/bin/env python3
"""Standalone stdlib-only companion verification script for lean/OpenChainAllViews.lean (PR #16, CNT-41).

Independently checks every theorem family in E34OpenChain:
  1. Colour-resolved affine algebra (sum partition, same-length ceiling, residue-length lock,
     parity-colour separation, GCD invariance, unsupported-colour vanishing).
  2. Master Prefix-Deviation Spread Theorem and construction-independent openChainPerm freeze
     (universal A >= 4 on 200 random permutations with sharpness at A = 3; SawtoothBand A >= 3
     with 1-unit sharpness 6p + 2 < 6p + 3; exhaustive negTwo_step_satisfies_sawtooth for odd p <= 201).
  3. 3-Prefix Lipschitz stability (200 single-coordinate edits <= 3 prefixes; 200 swaps <= 6 prefixes).
  4. Exact Fraction 2D Simpson integrals (1945/6144, 127/288, 131/288), colour-target sum identity,
     base-6 termination (denominators | 6^11), and prime open-chain all-view / all-colour convergence.
"""

from fractions import Fraction
import math
import random


def prefix_sums(seq):
    P = [0]
    for x in seq:
        P.append(P[-1] + x)
    return P


def affine_runs_by_colour(seq, A, B, q):
    n = len(seq)
    P = prefix_sums(seq)
    seen_all = set()
    seen_mod = [set() for _ in range(q)]
    same_len_all = set()
    same_len_mod = [set() for _ in range(q)]
    for l in range(n):
        pl = P[l]
        for r in range(l + 1, n + 1):
            L = r - l
            S = P[r] - pl
            val = A * S + B * L
            res = val % q
            seen_all.add(val)
            seen_mod[res].add(val)
            same_len_all.add((L, S))
            same_len_mod[res].add((L, S))
    return (
        len(seen_all),
        [len(s) for s in seen_mod],
        len(same_len_all),
        [len(s) for s in same_len_mod],
    )


def abstract_open_chain(idx, check_perm=True):
    m = len(idx)
    seq = [m + idx[0]]
    for t in range(1, m):
        seq.append(m + idx[t])
        seq.append(m + 1 - idx[t - 1])
    seq.append(m + 1 - idx[m - 1])
    assert len(seq) == 2 * m
    if check_perm:
        assert sorted(seq) == list(range(1, 2 * m + 1))
    return seq


def true_open_chain(p, g=None):
    if g is None:
        g = p - 2
    x, idx = 1, []
    for _ in range(p - 1):
        x = (x * g) % p
        idx.append(x + 1)
    idx.append(1)
    return abstract_open_chain(idx, check_perm=True), idx


def colour_target(A, B, q, r):
    g0 = math.gcd(A, B)
    Ap = A // g0
    d = math.gcd(g0, q)
    if r % d != 0:
        return Fraction(0, 1)
    qp = q // d
    rp = r // d
    if Ap == 1:
        return Fraction(1945, 6144 * qp)
    if Ap == 2:
        if qp % 2 == 1:
            return Fraction(127, 288 * qp)
        return Fraction(7, 16 * qp) if rp % 2 == 0 else Fraction(4, 9 * qp)
    if math.gcd(Ap, qp) % 2 == 1:
        return Fraction(131, 288 * qp)
    return Fraction(7, 16 * qp) if rp % 2 == 0 else Fraction(17, 36 * qp)


def section1_colour_algebra():
    print("=== Section 1: Colour-Resolved Affine Algebra ===")
    rng = random.Random(20261217)
    checked = 0
    for _ in range(30):
        n = rng.randint(6, 18)
        seq = list(range(1, n + 1))
        rng.shuffle(seq)
        for A, B in [(1, 0), (2, 1), (3, 1), (4, 3), (6, 2), (6, 3), (6, 5)]:
            for q in (2, 3, 4, 5, 6):
                tot, cols, sl_tot, sl_cols = affine_runs_by_colour(seq, A, B, q)
                assert sum(cols) == tot
                assert sum(sl_cols) == sl_tot
                assert tot <= sl_tot
                for r in range(q):
                    assert cols[r] <= sl_cols[r]
                # GCD scaling & unsupported residues
                g = math.gcd(A, B)
                if g > 1:
                    Ap, Bp = A // g, B // g
                    d = math.gcd(g, q)
                    qp = q // d
                    gp = g // d
                    inv_gp = pow(gp, -1, qp)
                    _, cols_p, _, _ = affine_runs_by_colour(seq, Ap, Bp, qp)
                    for r in range(q):
                        if r % d != 0:
                            assert cols[r] == 0
                        else:
                            assert cols[r] == cols_p[(inv_gp * (r // d)) % qp]
                # Residue-length lock & parity split
                P = prefix_sums(seq)
                gd = math.gcd(A, q)
                for l in range(n):
                    for r_idx in range(l + 1, n + 1):
                        L = r_idx - l
                        S = P[r_idx] - P[l]
                        res = (A * S + B * L) % q
                        assert (B * L) % gd == res % gd
                        if gd % 2 == 0 and B % 2 == 1:
                            assert (L % 2) == (res % 2)
                checked += 1
    print(f"  Verified {checked} (perm, view, modulus) triples: partition, ceiling, length-lock, parity-split, GCD scaling OK")


def section2_spread_and_open_chain_freeze():
    print("\n=== Section 2: Master Spread Theorem, openChainPerm (A >= 4), & SawtoothBand (A >= 3) ===")
    rng = random.Random(42)
    leaks = {3: 0, 4: 0, 5: 0, 6: 0}
    for _ in range(200):
        m = 30
        idx = list(range(1, m + 1))
        rng.shuffle(idx)
        seq = abstract_open_chain(idx, check_perm=True)
        P = prefix_sums(seq)
        deltas = [2 * P[k] - k * (2 * m + 1) for k in range(2 * m + 1)]
        assert min(deltas) >= 0 and max(deltas) <= 4 * m - 2
        for A, B in [(3, 1), (4, 3), (5, 1), (6, 1)]:
            tot, cols, sl_tot, sl_cols = affine_runs_by_colour(seq, A, B, 6)
            if tot != sl_tot:
                leaks[A] += 1
            if A >= 4:
                assert tot == sl_tot and cols == sl_cols
    assert leaks[3] > 0 and leaks[4] == 0 and leaks[5] == 0 and leaks[6] == 0
    print(f"  200 random openChainPerm (m=30, ZERO primes/lanes): leaks by A = {leaks} (A>=4 universal & sharp!) OK")

    # Exhaustive negTwo_step_satisfies_sawtooth for all odd p in [3..201]
    step_checks = 0
    for p in range(3, 202, 2):
        for i in range(1, p):
            j = (2 * p - 2 * i) % p
            assert 2 * (i + j) <= 3 * p - 1
            assert 2 * ((i + 1) + (j + 1)) <= 3 * p + 3
            step_checks += 1
    print(f"  Exhaustive negTwo_step_satisfies_sawtooth (odd p=3..201, {step_checks} pairs): <= 3p-1 & <= 3p+3 OK")

    # Exact SawtoothBand spread [0, 3p+1] (6p+2 = 3(2p+1)-1) and full mod-6 colour freeze
    for p in (13, 29, 47, 101):
        seq, idx = true_open_chain(p)
        assert all(2 * (idx[t] + idx[t + 1]) <= 3 * p + 3 for t in range(p - 1))
        P = prefix_sums(seq)
        deltas = [2 * P[k] - k * (2 * p + 1) for k in range(2 * p + 1)]
        assert min(deltas) == 0 and max(deltas) == 3 * p + 1
        assert 2 * (max(deltas) - min(deltas)) == 6 * p + 2 == 3 * (2 * p + 1) - 1
        for A, B in [(6, 2), (6, 4), (4, 3), (6, 1), (6, 5)]:
            tot, cols, sl_tot, sl_cols = affine_runs_by_colour(seq, A, B, 6)
            assert tot == sl_tot and cols == sl_cols
    print("  SawtoothBand spread [0, 3p+1] (1-unit sharp 6p+2 < 6p+3) & mod-6 global+colour freeze (p=13,29,47,101) OK")


def section3_lipschitz():
    print("\n=== Section 3: 3-Prefix Lipschitz Invariance ===")
    rng = random.Random(1337)
    max_pt, max_sw = 0, 0
    for _ in range(200):
        m = 35
        idx1 = list(range(1, m + 1))
        rng.shuffle(idx1)
        u = rng.randrange(m)
        idx2 = list(idx1)
        idx2[u] = rng.randint(1, m)
        P1 = prefix_sums(abstract_open_chain(idx1, check_perm=True))
        P2 = prefix_sums(abstract_open_chain(idx2, check_perm=False))
        changed = [k for k in range(2 * m + 1) if P1[k] != P2[k]]
        assert all(2 * u <= k < 2 * u + 3 for k in changed)
        max_pt = max(max_pt, len(changed))

        v = rng.randrange(m)
        idx3 = list(idx1)
        idx3[u], idx3[v] = idx3[v], idx3[u]
        P3 = prefix_sums(abstract_open_chain(idx3, check_perm=True))
        changed_sw = [k for k in range(2 * m + 1) if P1[k] != P3[k]]
        assert all((2 * u <= k < 2 * u + 3) or (2 * v <= k < 2 * v + 3) for k in changed_sw)
        max_sw = max(max_sw, len(changed_sw))
    print(f"  200 point edits / 200 perm swaps (m=35): max changed prefixes = {max_pt} (<=3) / {max_sw} (<=6) OK")


def section4_exact_integrals_and_colours():
    print("\n=== Section 4: Exact 8-Rectangle 2D Simpson Integrals & All-Colour Convergence ===")

    def pAA(d, u):
        t = u if u <= Fraction(1, 2) else 1 - u
        return (1 - d) * (1 - 2 * t)

    def pE(d, u):
        t = u if u <= Fraction(1, 2) else 1 - u
        return (1 - 2 * d) * (1 - 4 * t) if d < Fraction(1, 2) and t < Fraction(1, 4) else Fraction(0)

    def pEven(d, u):
        return 2 * pAA(d, u) - pE(d, u)

    def pAB(d, u):
        if u <= Fraction(1, 4):
            w = Fraction(1, 2) - 2 * u
        elif u <= Fraction(3, 4):
            w = 2 * u - Fraction(1, 2)
        else:
            w = Fraction(5, 2) - 2 * u
        return (1 - d) * w

    def pBA(d, u):
        return pAB(d, 1 - u)

    def simpson_all8(fn):
        total = Fraction(0)
        for d0, d1 in [(Fraction(0), Fraction(1, 2)), (Fraction(1, 2), Fraction(1))]:
            dm = (d0 + d1) / 2
            for u0, u1 in [
                (Fraction(0), Fraction(1, 4)),
                (Fraction(1, 4), Fraction(1, 2)),
                (Fraction(1, 2), Fraction(3, 4)),
                (Fraction(3, 4), Fraction(1)),
            ]:
                um = (u0 + u1) / 2
                row = lambda dd: fn(dd, u0) + 4 * fn(dd, um) + fn(dd, u1)
                total += (d1 - d0) * (u1 - u0) * (row(d0) + 4 * row(dm) + row(d1)) / 36
        return total / 2

    assert simpson_all8(pAA) == Fraction(1, 8)
    assert simpson_all8(pE) == Fraction(1, 32)
    assert simpson_all8(pEven) == Fraction(7, 32)
    assert simpson_all8(pAB) == Fraction(1, 8)
    assert simpson_all8(pBA) == Fraction(1, 8)
    assert simpson_all8(lambda d, u: pAB(d, u) * pBA(d, u)) == Fraction(1, 36)
    assert simpson_all8(lambda d, u: pAA(d, u) * pAB(d, u)) == Fraction(1, 24)
    assert simpson_all8(lambda d, u: pEven(d, u) * pAB(d, u)) == Fraction(9, 128)
    assert simpson_all8(lambda d, u: pEven(d, u) * pBA(d, u)) == Fraction(9, 128)
    assert simpson_all8(lambda d, u: pEven(d, u) * pAB(d, u) * pBA(d, u)) == Fraction(299, 18432)
    c_v = simpson_all8(lambda d, u: 1 - (1 - pEven(d, u)) * (1 - pAB(d, u)) * (1 - pBA(d, u)))
    assert c_v == Fraction(1945, 6144)
    assert Fraction(7, 32) + Fraction(2, 9) == Fraction(127, 288)
    assert Fraction(7, 32) + Fraction(17, 72) == Fraction(131, 288)
    for den in (6144, 288, 32, 36, 72, 128, 18432, 1728, 4608, 1536, 576, 3072):
        assert (6 ** 11) % den == 0
    print("  Exact 2D Simpson IE integrals verified: c_v = 1945/6144, c_{2v+1} = 127/288, c_{A'>=3} = 131/288 (all den | 6^11) OK")

    # Verify sum_r colour_target(A, B, q, r) == view target across all (A, B, q)
    for A in range(1, 13):
        for B in range(0, 12):
            Ap = A // math.gcd(A, B)
            want = Fraction(1945, 6144) if Ap == 1 else Fraction(127, 288) if Ap == 2 else Fraction(131, 288)
            for q in range(1, 13):
                assert sum(colour_target(A, B, q, r) for r in range(q)) == want
    print("  Verified openChain_colour_targets_sum_to_view for all A in 1..12, B in 0..11, q in 1..12 OK")

    # Prime open-chain all-view & all-colour check at p = 263 (n = 526)
    p = 263
    seq, _ = true_open_chain(p)
    n = len(seq)
    max_err = 0.0
    for A, B in [(1, 0), (2, 1), (3, 1), (4, 3), (6, 1), (6, 2), (6, 3), (6, 5)]:
        for q in (2, 3, 5, 6, 7):
            _, cols, _, _ = affine_runs_by_colour(seq, A, B, q)
            for r in range(q):
                got = cols[r] / (n * n)
                tgt = float(colour_target(A, B, q, r))
                max_err = max(max_err, abs(got - tgt))
    assert max_err < 0.0025, f"colour error too large: {max_err}"
    print(f"  Prime open_chain (p={p}, n={n}) across 8 views x 23 colour classes: max error = {max_err:.6f} (< 0.0025) OK")


def main():
    section1_colour_algebra()
    section2_spread_and_open_chain_freeze()
    section3_lipschitz()
    section4_exact_integrals_and_colours()
    print("\nALL OPEN_CHAIN_ALL_VIEWS CHECKS PASSED.")


if __name__ == "__main__":
    main()

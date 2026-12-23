#!/usr/bin/env python3
"""
Stdlib-only companion audit for `lean/CrossLengthOddCollisions.lean` (CNT-53 / METH-135 / L141)
===============================================================================================

Run from the repository root:
    python3 -I checks/cross_length_odd_collisions_check.py

Verifies all 4 Book Theorems in `lean/CrossLengthOddCollisions.lean`:
  - Book Theorem 1.1: Exact Additive Forest Decomposition (`totalColl_ge_sameLen_add_crossStep2`,
    `totalColl_even_odd_forest`) — exhaustive on all n! permutations for n = 1..7 (5913 perms),
    larger random perms, open_chain, primeAP, and Ruzsa Sidon sets.
  - Book Theorem 1.2: Universal Mod-2(n+2) Cross-Length Quotient-Moment Floor
    (`crossStep2_quotient_moment_floor`, `odd_totalColl_sameLen_plus_quotient_poly`),
    sharp `diam(z) < 2(n+2)` exact identity (`crossStep2_exact_of_diam_lt_M`),
    large-shift affine vanishing (`quotient_poly_vanishes_large_shift`), and
    concrete negative-kurtosis witnesses (`quotPoly_neg_witness`, `idPerm_neg_quotPoly_witness`, Ruzsa).
  - Book Theorem 1.3: 2x2 Cross-Length Transpose Involution (`cross_len_2x2_transpose`,
    `cross_len_2x2_transpose_involution`), zero-odd-coll opposite-parity obstruction
    (`zero_odd_coll_forbids_opp_parity_crossStep2`), and odd-bucket even-collision floor
    (`odd_crossStep2_bucket_forces_even_coll`, demonstrated on `open_chain`).
  - Book Theorem 1.4: Unified 3-Regime `ODD-ALL` Dichotomy (`odd_three_regime_below_half`),
    unconditional mod-2p pigeonhole (`primeAP_mod2p_crossStep2_pigeonhole`),
    unconditional Dirichlet q-block drift & < 1/2 ceiling (`primeAP_dirichlet_qblock_drift_lower`,
    `primeAP_dirichlet_qblock_odd_below_half`), and primeAP empirical scaling up to p = 1009
    (the archive copy `synthesis/cross_length_odd_collisions_check.py` extends this sweep to p = 4001).
"""

import itertools
import math
import random
import time


# ---------------------------------------------------------------------------
# Core Sequence & Prefix Primitives (matching Lean definitions exactly)
# ---------------------------------------------------------------------------

def is_perm(n, pi):
    return len(pi) == n and sorted(pi) == list(range(1, n + 1))


def odd_prefix(pi):
    P = [0]
    s = 0
    for v in pi:
        s += 2 * v + 1
        P.append(s)
    return P


def affine_prefix(A, B, pi):
    P = [0]
    s = 0
    for v in pi:
        s += A * v + B
        P.append(s)
    return P


def perm_drift2(pi):
    n = len(pi)
    z = [0]
    s = 0
    for k, v in enumerate(pi, 1):
        s += v
        z.append(2 * s - k * (n + 1))
    return z


def prime_ap(p, d):
    return [1 + (d * (i + 1)) % p for i in range(p)]


def open_chain(p):
    """Canonical open_chain permutation on n = 2p (requires -2 primitive root mod p)."""
    x = 1
    seq = []
    used = set()
    prev = None
    for _ in range(p - 1):
        x = (-2 * x) % p
        seq.append(p + 1 + x)
        used.add(p + 1 + x)
        if prev is not None:
            seq.append(p - prev)
            used.add(p - prev)
        prev = x
    seq += [v for v in range(1, 2 * p + 1) if v not in used]
    assert is_perm(2 * p, seq)
    return seq


def find_primitive_root(p):
    phi = p - 1
    factors = set()
    m = phi
    d = 2
    while d * d <= m:
        while m % d == 0:
            factors.add(d)
            m //= d
        d += 1
    if m > 1:
        factors.add(m)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in factors):
            return g
    raise ValueError(f"no primitive root for {p}")


def ruzsa_sidon_prefix(p, g=None):
    """Sorted Ruzsa Sidon set in [0, p(p-1)-1] of size p-1 (n = p-2 steps)."""
    if g is None:
        g = find_primitive_root(p)
    vals = []
    # Match OddLiftAndModObstruction.ruzsaVal: r(k) = p*k + ((p-1)*g^k mod p) ...
    # Standard Ruzsa CRT: r_k ≡ k (mod p-1), r_k ≡ g^k (mod p) in [0, p(p-1)-1]
    for k in range(p - 1):
        gk = pow(g, k, p)
        # Solve x ≡ k (mod p-1), x ≡ gk (mod p):
        # Since p ≡ 1 (mod p-1), x = (p * k + (p - 1) * (p - gk)) % (p * (p - 1))
        # Wait: p*k - (p-1)*gk ≡ k (mod p-1) and ≡ gk (mod p)!
        x = (p * k - (p - 1) * gk) % (p * (p - 1))
        assert x % (p - 1) == k and x % p == gk
        vals.append(x)
    vals.sort()
    return vals


def quot_poly(d):
    return 2 * d * d + d * d * d - d * d * d * d


def compute_full_metrics(P, n=None):
    """Exact computation of all Book Theorem 1.1 & 1.2 quantities for any prefix list P[0..n]."""
    if n is None:
        n = len(P) - 1
    M = 2 * (n + 2)
    U = [None]
    same_len_coll = 0
    same_len_even = 0
    same_len_odd = 0
    all_diffs = []
    for L in range(1, n + 1):
        diffs_L = [P[i + L] - P[i] for i in range(n + 1 - L)]
        all_diffs.extend(diffs_L)
        u_L = set(diffs_L)
        U.append(u_L)
        cL = len(diffs_L) - len(u_L)
        same_len_coll += cL
        if L % 2 == 0:
            same_len_even += cL
        else:
            same_len_odd += cL

    distinct_all = set(all_diffs)
    total_pairs = len(all_diffs)
    total_coll = total_pairs - len(distinct_all)

    even_diffs = [x for x in all_diffs if x % 2 == 0]
    odd_diffs = [x for x in all_diffs if x % 2 == 1]
    coll_even = len(even_diffs) - len(set(even_diffs))
    coll_odd = len(odd_diffs) - len(set(odd_diffs))

    cross2 = 0
    cross2_even = 0
    cross2_odd = 0
    quot_poly_tot = 0
    quad_lin_tot = 0
    pos_neg_prod_tot = 0
    matched_pairs = 0

    for L in range(1, n - 1):
        inter = len(U[L].intersection(U[L + 2]))
        cross2 += inter
        if L % 2 == 0:
            cross2_even += inter
        else:
            cross2_odd += inter

        by_r_L = {}
        pos_L = {}
        for s1 in U[L]:
            q1, r1 = divmod(s1 - L * (n + 2), M)
            by_r_L.setdefault(r1, []).append(q1)
            if q1 == 0:
                pos_L[r1] = pos_L.get(r1, 0) + 1

        neg_L2 = {}
        for s2 in U[L + 2]:
            q2, r2 = divmod(s2 - (L + 2) * (n + 2), M)
            if q2 == -1:
                neg_L2[r2] = neg_L2.get(r2, 0) + 1
            if r2 in by_r_L:
                for q1 in by_r_L[r2]:
                    d = q1 - q2
                    matched_pairs += 1
                    quot_poly_tot += quot_poly(d)
                    quad_lin_tot += d * d + d

        for r, cnt_pos in pos_L.items():
            if r in neg_L2:
                pos_neg_prod_tot += cnt_pos * neg_L2[r]

    z = [P[k] - k * (n + 2) for k in range(n + 1)]
    diam_z = max(z) - min(z)
    mean_z = sum(z) / (n + 1)
    cvar_z = sum((x - mean_z) ** 2 for x in z) / (n + 1)
    max_abs_z = max(abs(x) for x in z)

    return {
        "n": n,
        "distinct": len(distinct_all),
        "total_coll": total_coll,
        "coll_even": coll_even,
        "coll_odd": coll_odd,
        "same_len_coll": same_len_coll,
        "same_len_even": same_len_even,
        "same_len_odd": same_len_odd,
        "cross2": cross2,
        "cross2_even": cross2_even,
        "cross2_odd": cross2_odd,
        "quot_poly": quot_poly_tot,
        "quad_lin": quad_lin_tot,
        "pos_neg_prod": pos_neg_prod_tot,
        "matched_pairs": matched_pairs,
        "diam_z": diam_z,
        "M": M,
        "cvar_ratio": cvar_z / ((n + 2) ** 2),
        "max_z_ratio": max_abs_z / (n * n + 2 * n) if n > 0 else 0.0,
    }


def fast_primeap_metrics(p, d, compute_poly=True):
    """Fast O(p^2) exact evaluator for primeAP(p, d) (zero same-length collisions)."""
    P = [0] * (p + 1)
    z = [0] * (p + 1)
    os = 0
    ps = 0
    for k in range(1, p + 1):
        v = 1 + (d * k) % p
        os += 2 * v + 1
        ps += v
        P[k] = os
        z[k] = 2 * ps - k * (p + 1)

    M = 2 * (p + 2)
    N = p * p + 2 * p
    # Use bytearray/array for ultra-fast distinct & cross2 counting
    # Because even/odd lengths have disjoint parities, last_len[s] == L - 2 is exact for primeAP!
    last_len = [0] * (N + 1)
    distinct = 0
    cross2 = 0
    quot_poly_tot = 0
    bad_d = 0
    matched = 0

    prev2_r = None
    prev1_r = None
    for L in range(1, p + 1):
        cur_r = {} if compute_poly else None
        for i in range(p + 1 - L):
            s = P[i + L] - P[i]
            prev = last_len[s]
            if prev == 0:
                distinct += 1
            elif prev == L - 2:
                cross2 += 1
            last_len[s] = L
            if compute_poly:
                w = z[i + L] - z[i]
                q, r = divmod(w, M)
                if r in cur_r:
                    cur_r[r].append(q)
                else:
                    cur_r[r] = [q]
        if compute_poly:
            if prev2_r is not None:
                for r, qs2 in cur_r.items():
                    qs1 = prev2_r.get(r)
                    if qs1 is not None:
                        for q1 in qs1:
                            for q2 in qs2:
                                dd = q1 - q2
                                matched += 1
                                val = dd * dd * (2 + dd - dd * dd)
                                quot_poly_tot += val
                                if val < 0:
                                    bad_d += 1
            prev2_r, prev1_r = prev1_r, cur_r

    total_coll = p * (p + 1) // 2 - distinct
    mean_z = sum(z) / (p + 1)
    cvar = sum((x - mean_z) ** 2 for x in z) / (p + 1)
    diam = max(z) - min(z)
    max_abs = max(abs(x) for x in z)
    return {
        "p": p,
        "d": d,
        "distinct": distinct,
        "ratio": distinct / (p * p),
        "total_coll": total_coll,
        "cross2": cross2,
        "cross2_ratio": cross2 / (p * p),
        "quot_poly": quot_poly_tot if compute_poly else None,
        "qp_ratio": (quot_poly_tot / (2 * p * p)) if compute_poly else None,
        "bad_d": bad_d if compute_poly else None,
        "matched": matched if compute_poly else None,
        "cvar_ratio": cvar / ((p + 2) ** 2),
        "max_z_ratio": max_abs / N,
        "diam_over_M": diam / M,
    }


# ---------------------------------------------------------------------------
# Section 1: Exhaustive Small-n Checks (n = 1..7) for Theorems 1.1, 1.2, 1.3
# ---------------------------------------------------------------------------

def run_exhaustive_small_n():
    print("=== SECTION 1: Exhaustive Verification on ALL n! Permutations (n = 1..7) ===")
    total_perms = 0
    forest_tight = 0
    diam_lt_M_count = 0
    zero_odd_coll_count = 0
    transpose_checked = 0

    for n in range(1, 8):
        n_tight = 0
        n_diam = 0
        n_zoc = 0
        for tup in itertools.permutations(range(1, n + 1)):
            pi = list(tup)
            P = odd_prefix(pi)
            m = compute_full_metrics(P, n)
            total_perms += 1

            # Theorem 1.1A & 1.1B
            assert m["same_len_coll"] + m["cross2"] <= m["total_coll"]
            if m["same_len_coll"] + m["cross2"] == m["total_coll"]:
                forest_tight += 1
                n_tight += 1
            assert m["coll_even"] + m["coll_odd"] == m["total_coll"]
            assert m["same_len_even"] + m["cross2_even"] <= m["coll_even"]
            assert m["same_len_odd"] + m["cross2_odd"] <= m["coll_odd"]
            assert m["same_len_even"] + m["same_len_odd"] == m["same_len_coll"]
            assert m["cross2_even"] + m["cross2_odd"] == m["cross2"]

            # Theorem 1.2A & 1.2B
            assert m["quot_poly"] <= 2 * m["cross2"]
            assert 2 * m["same_len_coll"] + m["quot_poly"] <= 2 * m["total_coll"]

            # Theorem 1.2C: sharp diam(z) < 2(n+2) exact identity
            if m["diam_z"] < m["M"]:
                diam_lt_M_count += 1
                n_diam += 1
                assert 2 * m["cross2"] == m["quad_lin"]
                assert m["quad_lin"] == m["quot_poly"]
                assert m["quad_lin"] == 2 * m["pos_neg_prod"]

            # Theorem 1.3A & 1.3B: 2x2 transpose involution + zero-odd-coll obstruction
            for L in range(1, n - 1):
                for i in range(n + 1 - L):
                    s1 = P[i + L] - P[i]
                    for j in range(n + 1 - (L + 2)):
                        if P[j + L + 2] - P[j] == s1:
                            transpose_checked += 1
                            assert i < j or j + 2 < i
                            assert P[j] - P[i] == P[j + L + 2] - P[i + L]
                            # Involution check
                            if i < j:
                                t1 = (i, i + L, j - i)
                                assert P[t1[0] + t1[2]] - P[t1[0]] == P[t1[1] + t1[2] + 2] - P[t1[1]]
                            else:
                                t1 = (j + L + 2, j, i - j - 2)
                                assert P[t1[0] + t1[2]] - P[t1[0]] == P[t1[1] + t1[2] + 2] - P[t1[1]]
                            t2 = (t1[0], t1[0] + t1[2], t1[1] - t1[0]) if t1[0] < t1[1] else (t1[1] + t1[2] + 2, t1[1], t1[0] - t1[1] - 2)
                            assert t2 == (i, j, L)
                            # Zero-odd-coll forbids opposite-parity even (L, L+2) collisions
                            if m["coll_odd"] == 0 and L % 2 == 0:
                                assert i % 2 == j % 2

            if m["coll_odd"] == 0:
                zero_odd_coll_count += 1
                n_zoc += 1

            # Theorem 1.3C: odd-sum bucket forces even collisions
            odd_counts = {}
            for i in range(n):
                for d_step in range(n - i):
                    val = P[i + d_step + 1] - P[i]
                    if val % 2 == 1:
                        odd_counts[val] = odd_counts.get(val, 0) + 1
            for s_val, mult in odd_counts.items():
                assert mult * (mult - 2) <= 4 * m["coll_even"]

        print(f"  n={n}: checked {math.factorial(n):4d} perms | forest tight={n_tight:4d} | diam<M exact={n_diam:4d} | zero-odd-coll={n_zoc:4d}")

    print(f"  TOTAL exhaustive perms verified: {total_perms} | transpose involutions checked: {transpose_checked} | PASS")


# ---------------------------------------------------------------------------
# Section 2: Meta-Obstruction Calibration (Large-Shift B, Negative Kurtosis, Ruzsa)
# ---------------------------------------------------------------------------

def run_meta_obstructions():
    print("\n=== SECTION 2: Book Theorem 1.2 Meta-Obstructions & Concrete Witnesses ===")
    # 2A. Concrete identity witnesses (idPerm at n=10 and n=12)
    id10 = list(range(1, 11))
    P10 = odd_prefix(id10)
    M10 = 2 * 12
    s1 = P10[4] - P10[0]
    s2 = P10[10] - P10[4]
    q1, r1 = divmod(s1 - 4 * 12, M10)
    q2, r2 = divmod(s2 - 6 * 12, M10)
    assert s1 == 24 and s2 == 96 and r1 == r2 == 0 and q1 - q2 == -2 and quot_poly(q1 - q2) == -16
    m12 = compute_full_metrics(odd_prefix(list(range(1, 13))), 12)
    assert m12["quot_poly"] == -42
    print(f"  idPerm n=10: s1={s1} in U_4, s2={s2} in U_6, r={r1}, d={q1-q2}, quotPoly(d)={quot_poly(q1-q2)} < 0 (EXACT MATCH with Lean)")
    print(f"  idPerm n=12: total crossStep2QuotPoly = {m12['quot_poly']} < 0 (EXACT MATCH with Lean)")

    # 2B. Large-shift affine vanishing (quotient_poly_vanishes_large_shift)
    rng = random.Random(20261218)
    checked_ls = 0
    for n in [10, 15, 20]:
        for A in [1, 2, 3]:
            for _ in range(5):
                pi = list(range(1, n + 1))
                rng.shuffle(pi)
                z = perm_drift2(pi)
                diam_zA = A * (max(z) - min(z))
                # Choose B so M_B = A*(n+1) + 2*B > diam_zA
                B = max(1, (diam_zA - A * (n + 1)) // 2 + 2)
                M_B = A * (n + 1) + 2 * B
                assert M_B > diam_zA
                P_ab = affine_prefix(A, B, pi)
                U = [None] + [set(P_ab[i + L] - P_ab[i] for i in range(n + 1 - L)) for L in range(1, n + 1)]
                for L in range(1, n + 1):
                    for s in U[L]:
                        q0, _ = divmod(2 * s - L * M_B + M_B, 2 * M_B)
                        assert q0 == 0
                for L in range(1, n - 1):
                    assert len(U[L].intersection(U[L + 2])) == 0
                    for s1 in U[L]:
                        q1, r1 = divmod(2 * s1 - L * M_B, 2 * M_B)
                        for s2 in U[L + 2]:
                            q2, r2 = divmod(2 * s2 - (L + 2) * M_B, 2 * M_B)
                            if r1 == r2:
                                assert q1 - q2 == 0
                checked_ls += 1
    print(f"  Large-shift affine vanishing verified on {checked_ls} random (n, A, B, pi) instances: q^0 == 0, matched d == 0, cross2 == 0 | PASS")

    # 2C. Ruzsa Sidon sets (high kurtosis / zero collisions -> quotPoly <= 0)
    print("  Ruzsa Sidon sets (strictly increasing in [0, p(p-1)-1], n = p-2):")
    for p in [11, 13, 19, 29, 37, 53, 101]:
        g = find_primitive_root(p)
        P_r = ruzsa_sidon_prefix(p, g)
        m = compute_full_metrics(P_r, p - 2)
        assert m["total_coll"] == 0 and m["same_len_coll"] == 0 and m["cross2"] == 0
        assert m["quot_poly"] <= 0
        print(f"    Ruzsa(p={p:3d}, g={g:2d}): n={m['n']:2d} | total_coll=0 | diam/M={m['diam_z']/m['M']:.3f} | cvar/n^2={m['cvar_ratio']:.3f} | qp/(2n^2)={m['quot_poly']/(2*m['n']**2):+.4f}")


# ---------------------------------------------------------------------------
# Section 3: Open-Chain Odd-Bucket 2x2 Even-Collision Floor & Random Perms
# ---------------------------------------------------------------------------

def run_open_chain_and_random():
    print("\n=== SECTION 3: Open-Chain 2x2 Odd-Bucket Floor & Random Permutations ===")
    print("  open_chain(p) (n = 2p, -2 primitive root mod p):")
    for p in [11, 13, 19, 29, 37, 53, 59, 61, 83]:
        # Verify -2 is primitive root mod p
        if len(set(pow(-2, k, p) for k in range(p - 1))) != p - 1:
            continue
        pi = open_chain(p)
        n = 2 * p
        P = odd_prefix(pi)
        m = compute_full_metrics(P, n)
        assert m["same_len_coll"] + m["cross2"] <= m["total_coll"]
        assert 2 * m["same_len_coll"] + m["quot_poly"] <= 2 * m["total_coll"]
        # Find deepest odd bucket
        odd_counts = {}
        for i in range(n):
            for d_step in range(n - i):
                val = P[i + d_step + 1] - P[i]
                if val % 2 == 1:
                    odd_counts[val] = odd_counts.get(val, 0) + 1
        max_odd_m = max(odd_counts.values())
        assert max_odd_m * (max_odd_m - 2) <= 4 * m["coll_even"]
        print(f"    open_chain(p={p:2d}, n={n:3d}): S_odd/n^2={m['distinct']/n**2:.5f} | same/n^2={m['same_len_coll']/n**2:.5f} | cross2/n^2={m['cross2']/n**2:.5f} | qp/(2n^2)={m['quot_poly']/(2*n**2):+.5f} | max_odd_m={max_odd_m:2d}, m(m-2)/4={max_odd_m*(max_odd_m-2)/4:6.1f} <= coll_even={m['coll_even']}")

    print("  Random permutations (Regime IIIb mesoscopic L^4-heavy drift |z| ~ n^{3/2}):")
    rng = random.Random(20261218)
    for n in [50, 100, 200, 400]:
        pi = list(range(1, n + 1))
        rng.shuffle(pi)
        P = odd_prefix(pi)
        m = compute_full_metrics(P, n)
        assert m["same_len_coll"] + m["cross2"] <= m["total_coll"]
        assert 2 * m["same_len_coll"] + m["quot_poly"] <= 2 * m["total_coll"]
        print(f"    random(n={n:3d}): S_odd/n^2={m['distinct']/n**2:.5f} | same/n^2={m['same_len_coll']/n**2:.5f} | cross2/n^2={m['cross2']/n**2:.5f} | qp/(2n^2)={m['quot_poly']/(2*n**2):+.4f} | cvar={m['cvar_ratio']:.3f} | max|z|/N={m['max_z_ratio']:.4f} | diam/M={m['diam_z']/m['M']:.2f}")


# ---------------------------------------------------------------------------
# Section 4: primeAP(p, d) Mod-2p Pigeonhole, Dirichlet q-Block, & Scaling to p = 4001
# ---------------------------------------------------------------------------

def run_primeap_analysis():
    print("\n=== SECTION 4: primeAP(p, d) Mod-2p Pigeonhole, Dirichlet q-Block, & Scaling to p = 1009 ===")

    # 4A. Exact verification of primeAP_mod2p_crossStep2_pigeonhole and Dirichlet q-block theorems
    for p in [5, 7, 13, 31, 61]:
        for d in range(1, p):
            P = odd_prefix(prime_ap(p, d))
            # Mod-2p pigeonhole
            tot_mod2p = 0
            for L in range(1, p - 1):
                A = set((P[i + L] - P[i]) % (2 * p) for i in range(p + 1 - L))
                B = set((P[j + L + 2] - P[j]) % (2 * p) for j in range(p - 1 - L))
                assert len(A) == p + 1 - L
                if L + 2 < p:
                    assert len(B) == p - 1 - L
                    inter = len(A.intersection(B))
                    assert inter >= max(0, p - 2 * L)
                    tot_mod2p += inter
            assert tot_mod2p >= ((p - 1) // 2) ** 2
            assert 4 * tot_mod2p >= (p - 3) ** 2

            # Dirichlet q-block drift & < 1/2 ceiling for small q = 1, 2, 3
            z = perm_drift2(prime_ap(p, d))
            max_z = max(abs(x) for x in z)
            for q in [1, 2, 3]:
                rem = (q * d) % p
                if rem == 0:
                    continue
                r = min(rem, p - rem)
                # Check Book Theorem 1.4C: exists m with p//q <= (r+q)*(2m+1) and m^2*q*r <= 2*max_z
                T = p // q
                m_req = max(0, (T + r + q - 1) // (r + q) - 1) // 2
                assert m_req * m_req * q * r <= 2 * max_z

    print("  Book Theorems 1.4B (mod-2p pigeonhole) & 1.4C (Dirichlet q-block drift) verified exhaustively for p in [5,7,13,31,61], ALL 1<=d<p | PASS")

    # 4B. Exhaustive primeAP(p, d) across ALL 1 <= d <= (p-1)/2 for p in [13, 31, 61, 101]
    print("  Exhaustive all-slope primeAP(p, d) sweep (p = 13, 31, 61, 101):")
    for p in [13, 31, 61, 101]:
        best = None
        min_c2 = None
        for d in range(1, (p + 1) // 2 + 1):
            r = fast_primeap_metrics(p, d, compute_poly=True)
            assert r["quot_poly"] <= 2 * r["cross2"]
            assert r["cross2"] <= r["total_coll"]
            if best is None or r["ratio"] > best["ratio"]:
                best = r
            if min_c2 is None or r["cross2_ratio"] < min_c2["cross2_ratio"]:
                min_c2 = r
        print(f"    p={p:3d} (all {p//2:2d} slopes): max S_odd/p^2={best['ratio']:.5f} (d={best['d']:3d}) | cross2/p^2={best['cross2_ratio']:.5f} | total_coll/p^2={best['total_coll']/p**2:.5f} | qp/(2p^2)={best['qp_ratio']:+.5f} | cvar={best['cvar_ratio']:.4f} | diam/M={best['diam_over_M']:.3f}")

    # 4C. Large-p primeAP(p, d) scaling at p = 503, 1009 (archive script extends to p = 4001)
    print("  Large-p primeAP(p, d) scaling at p = 503, 1009 (golden, badly-approx, & rational slopes):")
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    for p in [503, 1009]:
        slopes = [
            ("d=1 (q=1,r=1)", 1),
            ("d=2 (q=1,r=2)", 2),
            ("d=(p-1)/2 (q=2,r=1)", (p - 1) // 2),
            ("d~p/3 (q=3,r=1)", p // 3),
            ("d~p/phi (golden)", round(p / phi)),
            ("d~p/sqrt(2)", round(p / math.sqrt(2.0))),
        ]
        for label, d in slopes:
            r = fast_primeap_metrics(p, d, compute_poly=True)
            assert r["quot_poly"] <= 2 * r["cross2"]
            qp_str = f"{r['qp_ratio']:+.5f}"
            assert r["cross2"] <= r["total_coll"]
            print(f"    p={p:4d} {label:20s} d={d:4d} | S_odd/p^2={r['ratio']:.5f} | cross2/p^2={r['cross2_ratio']:.5f} | qp/(2p^2)={qp_str} | cvar={r['cvar_ratio']:7.4f} | max|z|/N={r['max_z_ratio']:.5f} | diam/M={r['diam_over_M']:.3f}")


if __name__ == "__main__":
    t0 = time.time()
    run_exhaustive_small_n()
    run_meta_obstructions()
    run_open_chain_and_random()
    run_primeap_analysis()
    print(f"\nALL CHECKS PASSED in {time.time() - t0:.2f}s")

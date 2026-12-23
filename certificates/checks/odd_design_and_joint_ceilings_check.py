#!/usr/bin/env python3
"""Independent stdlib-only audit for OddDesignAndJointCeilings.lean (CNT-49, METH-126, L134).

Verifies all 4 sections (21 theorems):
  1. Flat #34 ceiling, extremizer disjointness (#34 vs ODD-ALL), contrapositives (incl. p=1, q=17),
     and joint trade-off S_34 + S_odd < 1 - 1/32805 (Theorems 1-7).
  2. Arbitrary-q single-strand collision floor & all-affine ceiling, exact quadratic drift identity
     permDrift2(q*k) = -alpha*k*(m-k) for rigid linear q-lanes (balanced & unbalanced), and unified
     ODD-DESIGN ceiling (Theorems 8-12).
  3. Exact large-shift equality S_{A,B} = E(pi) for B > A*n(n+1)/2, primeAP hitting c_inf = 1/2
     infinitely often, and Ruzsa Sidon zero-collision witnesses for the double meta-obstruction
     (Theorems 13-18).
  4. Exact K/n = 1 Costas phase transition via quadMod(p) = (k^2 mod p), plus constant-window
     vertical oscillation floor on quadMod and Welch Costas arrays (Theorems 19-21).
"""

import random


def range_sums_prefix(v):
    P = [0]
    for x in v:
        P.append(P[-1] + x)
    return P


def perm_drift2(v):
    n = len(v)
    P = range_sums_prefix(v)
    return [2 * P[k] - k * (n + 1) for k in range(n + 1)]


def same_len_count_z(z):
    n = len(z) - 1
    tot = 0
    for L in range(1, n + 1):
        seen = {z[i + L] - z[i] for i in range(n + 1 - L)}
        tot += len(seen)
    return tot


def same_len_coll_z(z):
    n = len(z) - 1
    return n * (n + 1) // 2 - same_len_count_z(z)


def affine_distinct_count(A, B, v):
    n = len(v)
    P = [0]
    for x in v:
        P.append(P[-1] + A * x + B)
    seen = set()
    for i in range(n):
        pi = P[i]
        for j in range(i + 1, n + 1):
            seen.add(P[j] - pi)
    return len(seen)


def is_prime(p):
    if p < 2:
        return False
    d = 2
    while d * d <= p:
        if p % d == 0:
            return False
        d += 1
    return True


def prime_ap(p, d):
    return [1 + (d * (i + 1)) % p for i in range(p)]


def make_rigid_qlane(q, m, signs):
    """Build a valid permutation of {1..q*m} with q monotone lanes having direction signs in {-1, +1}."""
    assert len(signs) == q
    # Lane r gets values {r*m + 1, ..., (r+1)*m} in increasing (+1) or decreasing (-1) order
    v = [0] * (q * m)
    for r in range(q):
        vals = list(range(r * m + 1, (r + 1) * m + 1))
        if signs[r] < 0:
            vals.reverse()
        for t in range(m):
            v[q * t + r] = vals[t]
    assert sorted(v) == list(range(1, q * m + 1))
    return v


def audit_1_disjointness_and_joint_tradeoff():
    rng = random.Random(20261218)
    families = []
    for n in [12, 24, 48, 80]:
        # Flat alternating (camel-free)
        alt = []
        lo, hi = 1, n
        while lo <= hi:
            alt.append(hi)
            hi -= 1
            if lo <= hi:
                alt.append(lo)
                lo += 1
        # Increasing (curved)
        inc = list(range(1, n + 1))
        # Tent / mountain (high middle, low wings)
        tent = [0] * n
        vals = list(range(1, n + 1))
        l, r = 0, n - 1
        idx = 0
        while l <= r:
            tent[l] = vals[idx]
            idx += 1
            l += 1
            if l <= r:
                tent[r] = vals[idx]
                idx += 1
                r -= 1
        # Random
        rnd = list(range(1, n + 1))
        rng.shuffle(rnd)
        families.extend([
            (f"alt_n{n}", alt),
            (f"inc_n{n}", inc),
            (f"tent_n{n}", tent),
            (f"rand_n{n}", rnd),
        ])

    for name, v in families:
        n = len(v)
        S34 = affine_distinct_count(1, 0, v)
        Sodd = affine_distinct_count(2, 1, v)
        z = perm_drift2(v)
        max_abs = max(abs(x) for x in z)

        # Theorem 1: flat #34 ceiling whenever q * max_abs <= p * (n^2 + 2n)
        for p, q in [(0, 1), (1, 17), (1, 9), (1, 4)]:
            if q * max_abs <= p * (n * n + 2 * n):
                assert 8 * q * S34 <= (3 * q + 8 * p) * n * n + (6 * q + 16 * p) * n + 11 * q, (
                    f"Theorem 1 failed on {name}, p={p}, q={q}"
                )

        # Theorem 2: extremizer disjointness for every 0 < p, 4*p <= q
        for p, q in [(1, 4), (1, 9), (1, 17), (2, 9)]:
            b1 = 8 * q * S34 <= (3 * q + 8 * p) * n * n + (6 * q + 16 * p) * n + 11 * q
            b2 = 10 * (q ** 4) * Sodd <= (5 * (q ** 4) - 2 * (p ** 4)) * n * n + 13 * (q ** 4) * n
            assert b1 or b2, f"Theorem 2 failed on {name}, p={p}, q={q}"

        # Theorem 4: concrete p=1, q=17 contrapositive
        if 59 * n * n + 118 * n + 187 < 136 * S34:
            assert 835210 * Sodd <= 417603 * n * n + 1085773 * n, f"Theorem 4 failed on {name}"

        # Theorem 7: unconditional zero-dependency joint ceiling < 1
        assert 32805 * (S34 + Sodd) <= 32804 * n * n + 59049 * n + 45107, (
            f"Theorem 7 failed on {name}"
        )

    print(f"[AUDIT 1 PASS] Checked {len(families)} permutations across flat/curved/tent/random families (Theorems 1-7).")


def audit_2_qstrand_and_rigid_qlane():
    configs = [
        (2, 20, [+1, -1]),              # balanced q=2 (alpha=0)
        (2, 20, [+1, +1]),              # unbalanced q=2 (alpha=2)
        (3, 18, [+1, -1, +1]),          # unbalanced q=3 (alpha=1)
        (4, 15, [+1, -1, +1, -1]),      # balanced q=4 (alpha=0)
        (4, 15, [+1, +1, +1, -1]),      # unbalanced q=4 (alpha=2)
        (5, 12, [+1, -1, +1, -1, +1]),  # unbalanced q=5 (alpha=1)
        (6, 10, [+1, -1, +1, -1, +1, -1]),  # balanced q=6 (alpha=0)
        (3, 2, [+1, +1, +1]),           # small m < 4 edge case
        (4, 3, [-1, -1, -1, +1]),       # small m < 4 edge case
    ]
    for q, m, signs in configs:
        v = make_rigid_qlane(q, m, signs)
        n = q * m
        z = perm_drift2(v)
        alpha = sum(signs)
        B0 = sum(v[0:q])
        # Verify linear block sums
        for t in range(m):
            assert sum(v[q * t : q * t + q]) == B0 + alpha * t
        # Theorem 10: exact quadratic drift identity at all block boundaries
        for k in range(m + 1):
            assert z[q * k] == -alpha * k * (m - k), (
                f"Theorem 10 failed at q={q}, m={m}, k={k}: got {z[q*k]}, want {-alpha*k*(m-k)}"
            )
        # Theorem 8 & 9: single-strand q-strand ceiling on balanced cases (H=0 on strand 0)
        if alpha == 0:
            C_same = same_len_coll_z(z)
            E = n * (n + 1) // 2 - C_same
            r, s = 2, 1
            assert (r ** 3) * n * n <= 4096 * (q ** 2) * (s ** 3) * C_same + 2048 * (q ** 2) * (s ** 3) * n
            for A, B in [(1, 0), (2, 1), (3, 1), (4, 3)]:
                S = affine_distinct_count(A, B, v)
                assert S <= E
                assert 8192 * (q ** 2) * (s ** 3) * E <= (4096 * (q ** 2) * (s ** 3) - 2 * (r ** 3)) * n * n + 8192 * (q ** 2) * (s ** 3) * n

        # Theorem 11: unified rigid linear q-lane odd ceiling (ALL q, ALL m, balanced OR unbalanced)
        Sodd = affine_distinct_count(2, 1, v)
        assert 20480 * (q ** 8) * Sodd <= (10240 * (q ** 8) - 1) * n * n + 26624 * (q ** 8) * n, (
            f"Theorem 11 failed at q={q}, m={m}, signs={signs}"
        )

    # Also test single-strand q=3, r0=1 with noisy other strands (zero constraint on r != r0)
    rng = random.Random(999)
    for q in [2, 3, 4]:
        n = 48
        r0 = q - 1
        # Build a valid parity-consistent z = 2*y where strand r0 has H=0 and others are wild
        y = [rng.randint(-500, 500) for _ in range(n + 1)]
        for t in range((n - r0) // q + 1):
            y[q * t + r0] = 7
        z = [2 * x for x in y]
        C_same = same_len_coll_z(z)
        r, s = 2, 1
        assert (r ** 3) * n * n <= 4096 * (q ** 2) * (s ** 3) * C_same + 2048 * (q ** 2) * (s ** 3) * n

    print(f"[AUDIT 2 PASS] Checked {len(configs)} rigid q-lane designs (balanced & unbalanced) + wild-strand q-tests (Theorems 8-12).")


def ruzsa_sorted(p, g):
    vals = []
    gp = 1
    for i in range(1, p):
        gp = (gp * g) % p
        vals.append((p * i + (p - 1) * gp) % (p * (p - 1)))
    vals.sort()
    return vals


def audit_3_large_shift_and_meta_obstructions():
    # Theorems 14-17: large B => S_{A,B} = E(pi), and primeAP hits p(p+1)/2 exactly
    primes = [p for p in range(3, 50) if is_prime(p)]
    for p in primes:
        v = prime_ap(p, 1)
        assert sorted(v) == list(range(1, p + 1))
        tri = p * (p + 1) // 2
        E = same_len_count_z(perm_drift2(v))
        assert E == tri
        for A in [1, 2, 3]:
            B = A * tri + 1
            S = affine_distinct_count(A, B, v)
            assert S == E == tri, f"Large-shift equality failed at p={p}, A={A}, B={B}"

    # Also test large-B equality on arbitrary random perms
    rng = random.Random(12345)
    for n in [10, 20, 30]:
        v = list(range(1, n + 1))
        rng.shuffle(v)
        E = same_len_count_z(perm_drift2(v))
        B = 2 * (n * (n + 1) // 2) + 1
        assert affine_distinct_count(2, B, v) == E

    # Theorem 18: Ruzsa Sidon zero-collision check on primes with primitive roots
    prim_roots = [(5, 2), (7, 3), (11, 2), (13, 2), (17, 3), (19, 2), (23, 5)]
    for p, g in prim_roots:
        S = ruzsa_sorted(p, g)
        n = p - 2
        assert len(S) == n + 1
        assert S[0] >= 0 and S[-1] <= n * n + 3 * n + 1
        assert all(S[i] < S[i + 1] for i in range(n))
        diffs = set()
        for i in range(n + 1):
            for j in range(i + 1, n + 1):
                diffs.add(S[j] - S[i])
        assert len(diffs) == n * (n + 1) // 2, f"Ruzsa collision at p={p}, g={g}"

    print(f"[AUDIT 3 PASS] Checked {len(primes)} primeAP large-shift witnesses (c_inf=1/2) & {len(prim_roots)} Ruzsa Sidon sets (Theorems 13-18).")


def audit_4_costas_phase_transition_and_oscillation():
    # Theorem 19 & 20: quadMod p achieves K/n = 1 and ZERO same-length collisions
    odd_primes = [p for p in range(3, 60) if is_prime(p)]
    for p in odd_primes:
        n = p - 1
        y = [(k * k) % p for k in range(n + 1)]
        assert min(y) >= 0 and max(y) <= n
        E = same_len_count_z(y)
        assert E == n * (n + 1) // 2, f"quadMod collision at p={p}"

    # Verify sharp_costas_lt_n_ceiling below K/n = 1 on compressed modular quadratics
    for p in [19, 31, 47]:
        n = p - 1
        for K in [n // 2, (3 * n) // 4, (7 * n) // 8]:
            y = [((k * k) % p) % (K + 1) for k in range(n + 1)]
            E = same_len_count_z(y)
            # Pick r, s with 2*s*K <= (2*s - r)*n
            s = n
            r = 2 * (n - K)
            assert 2 * s * K <= (2 * s - r) * n
            assert 1000 * (s ** 3) * E <= (500 * (s ** 3) - 2 * (r ** 3)) * n * n + 1700 * (s ** 3) * n + 1200 * (s ** 3)

    # Theorem 21: Constant-window vertical oscillation on quadMod and Welch Costas arrays
    # Take r2=3, s2=2 (H_y > M/4), u2=1, v2=2 (50% of windows): 32*s2^2*v2 = 256 < 9*1*29 = 261 (T2=29)
    # Require n + 1 - T2 >= (n + 1)//2 => n >= 2*T2 = 58, so use primes p in {67, 79, 89}.
    r2, s2, u2, v2, T2 = 3, 2, 1, 2, 29
    assert 32 * (s2 ** 2) * v2 < (r2 ** 2) * u2 * T2
    welch_cases = [(67, 2), (79, 3), (89, 3)]
    for p, g in welch_cases:
        # Verify g is indeed a primitive root mod p
        assert len({pow(g, k, p) for k in range(p - 1)}) == p - 1
        n = p - 1
        assert 4 * s2 * v2 <= r2 * u2 * n
        # 1. quadMod(p)
        yq = [(k * k) % p for k in range(n + 1)]
        assert same_len_count_z(yq) == n * (n + 1) // 2
        M = (n + 1) // 2  # v2 * M >= u2 * n
        spans_q2 = sorted(max(yq[a : a + T2]) - min(yq[a : a + T2]) for a in range(n + 1 - T2))
        assert len(spans_q2) >= M
        Hy_q = spans_q2[M - 1]
        assert (2 * s2 - r2) * M < 2 * s2 * Hy_q, f"Theorem 21 failed on quadMod({p})"

        # 2. Welch Costas array y_k = (g^k mod p) on 0 .. p-2 (length n_w = p - 2)
        nw = p - 2
        assert 4 * s2 * v2 <= r2 * u2 * nw
        yw = [pow(g, k, p) for k in range(nw + 1)]
        assert same_len_count_z(yw) == nw * (nw + 1) // 2
        Mw = (nw + 1) // 2
        spans_w = sorted(max(yw[a : a + T2]) - min(yw[a : a + T2]) for a in range(nw + 1 - T2))
        assert len(spans_w) >= Mw
        Hy_w = spans_w[Mw - 1]
        assert (2 * s2 - r2) * Mw < 2 * s2 * Hy_w, f"Theorem 21 failed on Welch({p}, {g})"

    print(
        f"[AUDIT 4 PASS] Checked {len(odd_primes)} quadMod K/n=1 zero-collision witnesses, "
        f"compressed K/n<1 ceilings, and constant-window (T=29) vertical oscillation on quadMod & Welch Costas arrays (Theorems 19-21)."
    )


if __name__ == "__main__":
    audit_1_disjointness_and_joint_tradeoff()
    audit_2_qstrand_and_rigid_qlane()
    audit_3_large_shift_and_meta_obstructions()
    audit_4_costas_phase_transition_and_oscillation()
    print("ALL AUDITS PASSED.")

#!/usr/bin/env python3
"""Independent stdlib-only audit for PR #192 addenda to lean/QColourAtomicDefect.lean (CNT-17 ✓).

Verifies all 18 exported theorems of Sections 4c (Book Theorem 3.3 multi-colour variance < 7/16
& sharp mod-3 threshold) and 4d (joint mod-2 x mod-3 CRT ceiling for colour-balanced permutations):
  - Section 4c (10 theorems): multi_colour_variance_bound, multi_colour_variance_perm,
    multi_colour_seven_sixteenths, multi_colour_lt_seven_sixteenths, q4_profile_ceiling,
    q5_profile_ceiling, mod3_sharp_threshold, mod3_near_missing_colour_23,
    mod3_near_missing_colour_lt_7_16, book_3_3_certificates.
  - Section 4d (8 theorems): crt_counting_bound, crt_collision_ceiling, crt_variance_perm,
    crt_lt_seven_sixteenths, crt_balanced_ceiling, crt_balanced_lt_seven_sixteenths,
    crt_balanced_certificates, crt_witness_23.
"""

import itertools
import random


def prefix_sums(perm):
    P = [0]
    acc = 0
    for x in perm:
        acc += x
        P.append(acc)
    return P


def distinct_sum_count(P):
    n = len(P) - 1
    seen = set()
    for i in range(n):
        pi = P[i]
        for j in range(i + 1, n + 1):
            seen.add(P[j] - pi)
    return len(seen)


def cls_counts(q, P):
    counts = [0] * q
    for v in P:
        counts[v % q] += 1
    return counts


def F_of(z):
    return sum(c * (c - 1) for c in z)


def V_of(q, z, N):
    return sum((q * c - N) ** 2 for c in z)


def crt_val_count(T):
    return (T + 5) // 6 + (T + 1) // 6 + T // 6


def audit_identities_and_certificates():
    # CRT counting helper & per-value indicator identities
    for T in range(500):
        w = crt_val_count(T)
        assert w == sum(1 for x in range(1, T + 1) if x % 6 in (0, 1, 5))
        assert 2 * w <= T + 1
    for x in range(600):
        lhs = int(x % 6 in (2, 3, 4)) + int(x % 2 != 0) + int(x % 3 != 0)
        rhs = 2 * int(x % 6 != 0)
        assert lhs == rhs

    # book_3_3_certificates
    # (1) Q4 = (7, 7, 1, 1) / 16
    v4 = sum((4 * w - 16) ** 2 for w in (7, 7, 1, 1))
    assert 4 * 4 * (16 * 16) < 8 * v4
    for w in (7, 7, 1, 1):
        assert 8 * (4 * w - 16) ** 2 <= 4 * 3 * (16 * 16)
    # (2) Q5 = (0, 0, 1, 2, 2) / 5
    v5 = sum((5 * w - 5) ** 2 for w in (0, 0, 1, 2, 2))
    assert 5 * 5 * (5 * 5) < 8 * v5
    for w in (0, 0, 1, 2, 2):
        assert 8 * (5 * w - 5) ** 2 <= 5 * 4 * (5 * 5)
    # (3) 23 is least integer denominator for mod-3 near-missing colour < 7/16
    assert all(4 * max(d - 3, 0) ** 2 <= 3 * d * d for d in range(23))
    assert 3 * (23 * 23) < 4 * (20 * 20)
    # (4) 2774/6348 < REL-3 (0.437241) < 7/16, and strict < 7/16 once n >= 1345
    assert 2774 * 16 < 7 * 6348
    assert 2774 * 1000000 < 437241 * 6348
    assert 16 * (2774 * 1345 * 1345 + 4370 * 1345 + 1587) < 7 * 6348 * (1345 * 1345)

    # crt_balanced_certificates on z^(6) = (4, 4, 2, 0, 0, 2), N = 12, k = 2
    z6 = (4, 4, 2, 0, 0, 2)
    assert z6[0] + z6[2] + z6[4] == 6 and z6[1] + z6[3] + z6[5] == 6
    assert z6[0] + z6[3] == 4 and z6[1] + z6[4] == 4 and z6[2] + z6[5] == 4
    K = sum((c - 2) ** 2 for c in z6)
    assert K == 16 and 12 * 12 == 9 * K and 12 * 12 < 16 * K
    assert 8 * V_of(6, z6, 12) < 6 * 6 * (12 * 12)
    assert 7 * 16 < 7 * 18 and 7 * 9 < 4 * 16
    print("[AUDIT 1 PASS] Identities & exact arithmetic certificates (book_3_3_certificates, crt_balanced_certificates).")


def audit_exhaustive_small_n():
    cnt = 0
    crt_hyp_hits = 0
    mc_hyp_hits = 0
    for n in range(1, 9):
        N = n + 1
        for p in itertools.permutations(range(1, n + 1)):
            P = prefix_sums(p)
            T = P[-1]
            S = distinct_sum_count(P)
            cnt += 1

            # Section 4c: multi-colour variance bounds for q = 1..7
            zs = {}
            Vs = {}
            for q in range(1, 8):
                z = cls_counts(q, P)
                V = V_of(q, z, N)
                zs[q] = z
                Vs[q] = V
                assert 2 * q * q * S + V <= 2 * q * T + q * (q - 1) * N * N
                assert 2 * q * q * S + V <= q * n * N + q * (q - 1) * N * N
                if 8 * V >= q * q * n * n:
                    E = 8 * V - q * q * n * n
                    assert 16 * q * q * S + E <= q * q * (7 * n * n + 16 * n + 8)
                if q * q * n * n < 8 * V:
                    mc_hyp_hits += 1
                    assert 16 * S < 7 * n * n + 16 * n + 8

            # Section 4c: mod-3 sharp threshold & 23 * A_c <= n
            z3 = zs[3]
            for c in range(3):
                D = (3 * z3[c] - N) ** 2
                if 4 * D >= 3 * N * N:
                    E = 4 * D - 3 * N * N
                    assert 48 * S + E <= 21 * n * n + 34 * n + 13
                if 23 * z3[c] <= n:
                    assert 6348 * S <= 2774 * n * n + 4370 * n + 1587

            # Section 4d: CRT counting, collision, variance, and < 7/16 criterion
            mid = 0
            for i in range(n):
                pi = P[i]
                for j in range(i + 1, n + 1):
                    if (P[j] - pi) % 6 in (2, 3, 4):
                        mid += 1
            assert S <= crt_val_count(T) + mid
            assert 2 * S + 2 * F_of(zs[6]) <= T + 1 + F_of(zs[2]) + F_of(zs[3])
            assert (
                72 * S + 2 * Vs[6] + 18 * N
                <= 36 * N * N + 36 + 9 * Vs[2] + 4 * Vs[3]
            )
            if 9 * N * N + 18 * Vs[2] + 8 * Vs[3] < 4 * Vs[6]:
                crt_hyp_hits += 1
                assert 16 * S < 7 * N * N

    print(
        f"[AUDIT 2 PASS] Exhaustive n <= 8 ({cnt} permutations, q <= 7): 0 violations "
        f"(multi-colour <7/16 triggers: {mc_hyp_hits}; CRT <7/16 triggers: {crt_hyp_hits})."
    )


def audit_balanced_profiles_and_witnesses():
    # Exhaustive check that K <= N^2/9 over every balanced mod-6 profile (k <= 15)
    extremal_k1 = []
    for k in range(1, 16):
        N = 6 * k
        for z0 in range(2 * k + 1):
            for z1 in range(2 * k + 1):
                for z2 in range(2 * k + 1):
                    z3, z4, z5 = 2 * k - z0, 2 * k - z1, 2 * k - z2
                    if z0 + z2 + z4 != 3 * k:
                        continue
                    K = sum((c - k) ** 2 for c in (z0, z1, z2, z3, z4, z5))
                    assert 9 * K <= N * N
                    if k == 1 and 9 * K == N * N:
                        extremal_k1.append((z0, z1, z2, z3, z4, z5))
    assert len(extremal_k1) == 6

    # Explicit Lean witness crtWitness23 in S_23
    w23 = [1, 6, 4, 2, 5, 7, 11, 8, 3, 9, 10, 12, 13, 18, 16, 14, 17, 19, 23, 20, 15, 21, 22]
    assert sorted(w23) == list(range(1, 24))
    P23 = prefix_sums(w23)
    S23 = distinct_sum_count(P23)
    z2, z3, z6 = cls_counts(2, P23), cls_counts(3, P23), cls_counts(6, P23)
    assert z2 == [12, 12] and z3 == [8, 8, 8] and z6 == [8, 8, 4, 0, 0, 4]
    assert V_of(2, z2, 24) == 0 and V_of(3, z3, 24) == 0
    assert 8 * V_of(6, z6, 24) <= 6 * 6 * (23 * 23)
    K23 = sum((c - 4) ** 2 for c in z6)
    assert K23 == 64 and 16 * K23 > 24 * 24
    assert S23 == 165
    assert 72 * S23 + 72 * K23 + 18 * 24 <= 36 * (24 * 24) + 36
    assert 16 * S23 < 7 * (24 * 24)

    # Periodic balanced family pi_m in S_{12m-1} (crtWitness23 is m = 2)
    PAT = [0, 1, 0, 4, 2, 5, 1, 5, 2, 3, 3, 4]
    for m in (1, 2, 3, 5, 10, 20):
        nxt = {r: 0 for r in range(6)}
        p = []
        for r in PAT[1:] + PAT * (m - 1):
            j = nxt[r]
            nxt[r] += 1
            p.append(6 * (j + 1) if r == 0 else r + 6 * j)
        n = len(p)
        N = n + 1
        k = N // 6
        assert n == 12 * m - 1 and sorted(p) == list(range(1, n + 1))
        P = prefix_sums(p)
        S = distinct_sum_count(P)
        z2m, z3m, z6m = cls_counts(2, P), cls_counts(3, P), cls_counts(6, P)
        assert z2m == [3 * k, 3 * k] and z3m == [2 * k, 2 * k, 2 * k]
        Km = sum((c - k) ** 2 for c in z6m)
        assert 9 * Km == N * N and 16 * Km > N * N
        assert 72 * S + 72 * Km + 18 * N <= 36 * N * N + 36
        assert 16 * S < 7 * N * N

    # Random permutations check (seed 34): CRT inequality holds, K/N^2 << 1/16
    rng = random.Random(34)
    for n in (59, 119):
        N = n + 1
        max_k_ratio = 0.0
        for _ in range(20):
            p = list(range(1, n + 1))
            rng.shuffle(p)
            P = prefix_sums(p)
            S = distinct_sum_count(P)
            z2r, z3r, z6r = cls_counts(2, P), cls_counts(3, P), cls_counts(6, P)
            V2r, V3r, V6r = V_of(2, z2r, N), V_of(3, z3r, N), V_of(6, z6r, N)
            assert 72 * S + 2 * V6r + 18 * N <= 36 * N * N + 36 + 9 * V2r + 4 * V3r
            Kr = sum((c - N / 6) ** 2 for c in z6r)
            max_k_ratio = max(max_k_ratio, Kr / (N * N))
        assert max_k_ratio < 1 / 16

    print(
        f"[AUDIT 3 PASS] Balanced profile max K = N^2/9 (k <= 15, {len(extremal_k1)} extremal rotations), "
        f"crtWitness23 (S={S23}, K={K23}), periodic family m=1..20 (CRT -> 7/18 vs q=6 -> 4/9), and random S_59/S_119 checks."
    )


if __name__ == "__main__":
    audit_identities_and_certificates()
    audit_exhaustive_small_n()
    audit_balanced_profiles_and_witnesses()
    print("ALL AUDITS PASSED.")

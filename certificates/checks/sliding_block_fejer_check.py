#!/usr/bin/env python3
"""Independent stdlib-only audit of SlidingBlockFejer.lean (CNT-46, METH-123, L131).

Checks every major identity, inequality, sharpness boundary, and witness family in
erdos34_research/lean_oe/SlidingBlockFejer.lean:
  A. Single-block Fejér split, CS, odd-only Fejér sum, fixed-length parity ceiling (zero remainder)
  B. Master local-block q-strand Sliding-Block Fejér inequality (q = 1, 2, 3, 4)
  C. Exact sharp H < 2n (K/n < 1) all-affine & Costas ceilings + quadratic-U^3 sharpness
  D. Single-strand < n ceiling & asymmetric two-strand harmonic-mean < 2n ceiling (H_global > 2n!)
  E. Universal prime-AP / zero-same-length discrepancy floor (H/n > 2 - r/s)
  F. Sharp dual-end mesoscopic flat trap (odd_sharp_mesoscopic_flat_trap)
"""
from __future__ import annotations

import math
import random
from fractions import Fraction


def prefix_sums(seq: list[int]) -> list[int]:
    p = [0]
    for x in seq:
        p.append(p[-1] + x)
    return p


def perm_drift2(perm: list[int]) -> list[int]:
    n = len(perm)
    p = prefix_sums(perm)
    return [2 * p[k] - k * (n + 1) for k in range(n + 1)]


def affine_distinct_count(A: int, B: int, perm: list[int]) -> int:
    n = len(perm)
    p = prefix_sums([A * v + B for v in perm])
    seen: set[int] = set()
    for i in range(n):
        pi = p[i]
        for j in range(i + 1, n + 1):
            seen.add(p[j] - pi)
    return len(seen)


def same_len_count_z(z: list[int]) -> int:
    n = len(z) - 1
    tot = 0
    for L in range(1, n + 1):
        tot += len({z[i + L] - z[i] for i in range(n + 1 - L)})
    return tot


def len_coll_at(z: list[int], L: int) -> int:
    n = len(z) - 1
    return (n + 1 - L) - len({z[i + L] - z[i] for i in range(n + 1 - L)})


def same_len_coll_z(z: list[int]) -> int:
    n = len(z) - 1
    return n * (n + 1) // 2 - same_len_count_z(z)


def fejer_ker(Wz: int, d: int) -> int:
    ad = abs(d)
    return (Wz - ad) if ad < Wz else 0


def bin_sq_sum(vals: list[int], H: int, Wz: int) -> int:
    counts = [0] * (H + Wz)
    for v in vals:
        assert 0 <= v <= H, f"out of range: {v} not in [0, {H}]"
        for u in range(Wz):
            counts[v + u] += 1
    return sum(c * c for c in counts)


def build_open_chain(p: int) -> list[int]:
    """Open chain of size 2p for prime p with -2 a primitive root mod p (1-indexed values 1..2p)."""
    # i_t = (-2)^(t+1) mod p for t = 0..p-2
    seq_i = [pow(-2, t + 1, p) for t in range(p - 1)]
    assert len(set(seq_i)) == p - 1, f"-2 not primitive root mod {p}"
    H = lambda i: p + 1 + i
    out = [H(seq_i[0])]
    for t in range(1, p - 1):
        out.append(H(seq_i[t]))
        out.append(p - seq_i[t - 1])
    out.append(p - 1)
    out.append(p)
    out.append(p + 1)
    # Verify permutation of 1..2p:
    # Note: p - i_{p-2} = p - 1 is already appended! Check set:
    if len(out) == 2 * p and sorted(out) == list(range(1, 2 * p + 1)):
        return out
    # Exact BND-21 formula from CLAIMS.md: H(i_0), H(i_1), p - i_0, H(i_2), p - i_1, ..., H(i_{p-2}), p - i_{p-3}, p - 1, p, p + 1
    # Note i_{p-2} = (-2)^{p-1} = 1 mod p, so p - i_{p-2} = p - 1!
    raise AssertionError(f"open_chain construction mismatch at p={p}: len={len(out)}")


def build_snake(n: int) -> list[int]:
    assert n % 2 == 0
    out = []
    for k in range(1, n // 2 + 1):
        out.append(k)
        out.append(n + 1 - k)
    return out


def build_welch_pairs(p: int) -> list[int]:
    """Welch pairs of size 2(p-1) using smallest primitive root g mod p."""
    g = 2
    while len({pow(g, k, p) for k in range(p - 1)}) < p - 1:
        g += 1
    n = 2 * (p - 1)
    out = []
    for k in range(p - 1):
        r = pow(g, k, p)
        out.append(r)
        out.append(n + 1 - r)
    assert sorted(out) == list(range(1, n + 1))
    return out


def build_prime_ap(p: int, d: int) -> list[int]:
    out = [1 + (d * i) % p for i in range(p)]
    assert sorted(out) == list(range(1, p + 1))
    return out


def build_asymmetric_strand_perm(m: int, shift_frac: float = 0.0) -> list[int]:
    """Build a permutation of size n = 2*m where Strand 0 (even positions 2t) has tiny drift
    (pairs summing to n+1 => permDrift2(2t) == 0!) while Strand 1 (odd positions 2t+1) sweeps
    linearly across [-m, +m], OR where Strand 0 has small drift < 0.8n and Strand 1 has huge drift > 2.2n!
    Wait: in permDrift2, step 2t -> 2t+1 adds 2*v_{2t} - (n+1) in [-n+1, +n-1], so
    |z(2t+1) - z(2t)| ≤ n - 1 always! To get H_1 > 2.2n while H_0 < 0.9n:
    Wait: |z(2t+1) - z(2t)| ≤ n - 1 ⇒ H_1 ≤ H_0 + 2(n-1) can reach 2.8 n!
    Let's build it explicitly:
      - Even steps keep z(2t) oscillating inside [0, 0.75 n] (actually z(2t) ∈ [-0.35n, +0.35n], H_0 = 0.70 n),
      - At the high peaks of z(2t) (~ +0.35 n) we pick a huge v_{2t} ≈ n (so z(2t+1) ≈ +1.35 n),
      - At the low valleys of z(2t) (~ -0.35 n) we pick a tiny v_{2t} ≈ 1 (so z(2t+1) ≈ -1.35 n)!
    Then H_1 ≈ 2.70 n > 2.0 n (completely invisible to q = 1!), while H_0 ≈ 0.70 n < 1.0 n!
    """
    n = 2 * m
    # First half: push z(2t) UP gently from 0 to +0.35 n, then DOWN to -0.35 n, then back to 0!
    # We have m pairs (a_t, b_t) summing to S_t = a_t + b_t, with Δ_pair(t) = 2*S_t - 2*(n+1).
    # Choose pairs from {1..n} grouped into:
    #   - "high-odd" pairs: a_t near n (big!), b_t chosen to control S_t
    #   - "low-odd" pairs:  a_t near 1 (small!), b_t chosen to control S_t
    # Even simpler: split {1..n} into 4 quarters Q1=[1..q], Q2=[q+1..2q], Q3=[2q+1..3q], Q4=[3q+1..4q] where n = 4q!
    assert m % 2 == 0
    q = m // 2
    assert n == 4 * q
    # Pairs:
    #   Phase 1 (q/2 pairs, climb z(2t) up by +0.5*n? Wait: each pair from Q3,Q4 has a+b ≈ 6q => 2(a+b)-2(4q+1) ≈ +4q = +n!
    #   Too fast — we only want climb by +0.35 n, i.e., ~q/3 pairs of (Q4, Q3) or q pairs of (Q4, Q2)!
    #   WAIT: Look at (Q4, Q2) vs (Q1, Q3):
    #     - A pair (a in Q4, b in Q2) has a ≈ 3.5q, b ≈ 1.5q => a+b ≈ 5q => Δz(2t) = 2(5q - 4q) = +2q!
    #       Over t = 0..q/3: z(2t) climbs from 0 to +0.67 q^2 — wait that's O(n^2) unless balanced!
    #   AHA! We want O(n) drift on Strand 0:
    #   Take pairs summing to 4q + 1 (exact zero net drift!) EXCEPT a few steps, OR take:
    #     pair t = (4q - t, 1 + t) for t = 0..q-1 -> sum = 4q + 1 (z(2t) = 0 identically!),
    #       AND z(2t+1) = z(2t) + 2*(4q - t) - (4q + 1) = 4q - 1 - 2t (reaches +4q - 1 ≈ +n!)
    #     pair t = (1 + q + t, 3q - t) for t = 0..q-1 -> sum = 4q + 1 (z(2t) = 0 identically!),
    #       WAIT: swap order to (1 + q + t, ...) -> a_t = q+1+t -> 2a - (4q+1) = -2q + 1 + 2t!
    #   To push z(2t) UP by +0.35 n (which is ONLY O(n), i.e., O(1) pairs of excess +n!),
    #   literally 1 single pair of (4q, 4q-1) jumps z(2t) by +2*(8q-1 - 4q-1) ≈ +8q = +2n!
    #   So to push z(2t) to +0.35 n takes literally ONE pair with a+b ≈ 4q + 1 + 0.7q!
    #   Let's do it cleanly by pairing 1..n into exact balanced pairs EXCEPT one +0.35n bump and one -0.35n dip!
    #   Specifically, with 0-indexed t = 0..m-1, start with balanced pairs (n - t, 1 + t) for t = 0..m-1.
    #   Swap the second element of pair 0 (value 1) with the first element of pair k (value n - k):
    #     actually even cleaner: put pair 0 = (n - 1, n/2 + int(0.35*n))? Wait let's just shift ONE pair's b!
    pairs = [(n - t, 1 + t) for t in range(m)]
    # Currently every pair sums to n + 1, so z(2t) = 0 for all t, and z(2t+1) = 2(n - t) - (n + 1) ∈ [1, n - 1].
    # Flip half the pairs so z(2t+1) spans [-(n-1), +(n-1)] (already H_1 = 2n - 2!).
    for t in range(m // 2, m):
        a, b = pairs[t]
        pairs[t] = (b, a)  # now first entry is small (1 + t), second is large (n - t)!
    # Now swap pair 0's b (= 1) with pair (m//2 - 1)'s b (= m//2), and swap... wait:
    # Even simpler! Take pair A = (n, 1) and pair B = (n//2, n//2 + 1) -> swap their second elements!
    #Wait: pair 0 is (n, 1) [sum n+1], pair (m-1) is (m, m+1) [sum n+1].
    # Swap b of pair 0 (= 1) with b of pair (m - 1) (= m + 1):
    #   pair 0 becomes (n, m + 1) -> sum = n + m + 1 -> Δz(2) = 2*(m) = +n! Wait that gives H_0 = n.
    # Instead swap b of pair 0 (= 1) with b of pair k (where k = int(0.35 * m)):
    #   wait pair k has (n - k, 1 + k) for k < m//2!
    #   Swap b of pair 0 (= 1) with b of pair k (= 1 + k):
    #     pair 0: (n, 1 + k) -> Δz = +2k
    #     pair 1..k-1: unchanged -> z(2t) stays at +2k!
    #     At t = 1, pair 1 = (n - 1, 2) -> z(3) = 2k + 2(n-1) - (n+1) = n + 2k - 3!
    #     pair k: (n - k, 1) -> Δz = -2k -> z(2t) returns to 0!
    #   AND similarly in the second half (t ≥ m//2, where pairs are (1+t, n-t)):
    #     pair m//2 is (1 + m//2, n - m//2), pair m//2 + k is (1 + m//2 + k, n - m//2 - k).
    #     Swap b of pair m//2 (= n - m//2) with b of pair (m//2 + k) (= n - m//2 - k):
    #       pair m//2 has Δz = -2k -> z(2t) drops to -2k!
    #       At t = m//2 + 1, pair is (2 + m//2, ...) — wait to make first entry TINY (near 1!),
    #       put the flipped pair (1, n) right after pair m//2!
    # Let's do that directly on a clean list of pairs!
    k = max(2, int(0.35 * m))
    assert k + 4 < m // 2
    # Build m balanced pairs:
    #   Group H (first m//2 pairs): (n - j, 1 + j) for j = 0, 2, 4, ... (even j < m)
    #   Group L (last  m//2 pairs): (1 + j, n - j) for j = 1, 3, 5, ... (odd  j < m)
    # Every pair sums to n + 1! Group H has a_t near n (up to n), Group L has a_t near 1 (down to 2)!
    groupH = [(n - 2 * i, 1 + 2 * i) for i in range(m // 2)]
    groupL = [(2 + 2 * i, n - 1 - 2 * i) for i in range(m // 2)]
    # Bump Group H up by +2*(2*k) = +4k? Wait 4k ≈ 1.4m = 0.70 n -> keep bump to +0.35 n, i.e., +0.70 m => Δ = 2*j_shift ≈ 0.35 n!
    # In groupH, b_i = 1 + 2*i. Swapping b_0 (= 1) with b_s (= 1 + 2*s) changes pair 0 sum by +2*s, so Δz = +4*s!
    # Pick s = max(1, int(0.16 * m)): then +4*s ≈ +0.64 m = +0.32 n!
    # In groupL, b_i = n - 1 - 2*i. Swapping b_0 (= n - 1) with b_s (= n - 1 - 2*s) changes pair 0 sum by -2*s, so Δz = -4*s!
    s = max(1, int(0.16 * m))
    assert s + 2 < m // 2
    # Swap b_0 and b_s in groupH:
    a0, b0 = groupH[0]
    as_, bs = groupH[s]
    groupH[0] = (a0, bs)
    groupH[s] = (as_, b0)
    # Swap b_0 and b_s in groupL:
    a0, b0 = groupL[0]
    as_, bs = groupL[s]
    groupL[0] = (a0, bs)
    groupL[s] = (as_, b0)
    out = []
    for a, b in groupH + groupL:
        out.append(a)
        out.append(b)
    assert sorted(out) == list(range(1, n + 1))
    return out


def build_asymmetric_harmonic_perm(m: int) -> list[int]:
    """Build a permutation of size n = 2*m where Strand 0 has H_0 ≈ 1.20 n and Strand 1 has H_1 ≈ 2.80 n
    (so BOTH strands have H ≥ n, escaping single_strand_lt_n AND escaping q=1, YET 1/1.20 + 1/2.80 = 1.19 > 1,
    so two_strand_harmonic_all_affine_ceiling STILL kills it unconditionally!)."""
    n = 2 * m
    assert m % 2 == 0 and m >= 40
    # Same construction as above, with larger s = int(0.30 * m):
    # Then Strand 0 visits [-4s, +4s] => H_0 = 8s ≈ 2.4 m = 1.20 n (> n!),
    # while Strand 1 visits [-4s - (n - 3), +4s + (n - 3)] => H_1 ≈ 1.20 n + 2.00 n = 3.20 n!
    # Check harmonic condition: 1/1.20 + 1/3.20 = 0.8333 + 0.3125 = 1.1458 > 1.0000 !!
    groupH = [(n - 2 * i, 1 + 2 * i) for i in range(m // 2)]
    groupL = [(2 + 2 * i, n - 1 - 2 * i) for i in range(m // 2)]
    s = int(0.28 * m)
    assert s + 2 < m // 2
    a0, b0 = groupH[0]
    as_, bs = groupH[s]
    groupH[0] = (a0, bs)
    groupH[s] = (as_, b0)
    a0, b0 = groupL[0]
    as_, bs = groupL[s]
    groupL[0] = (a0, bs)
    groupL[s] = (as_, b0)
    out = []
    for a, b in groupH + groupL:
        out.append(a)
        out.append(b)
    assert sorted(out) == list(range(1, n + 1))
    return out


def main() -> None:
    rng = random.Random(20261218)

    print("=== Section A: Single-Block Fejer Split, CS, Odd Sum, Fixed-Length Parity Ceiling ===")
    for W in [1, 2, 5, 13, 25]:
        Wz = 2 * W
        odd_sum = sum(
            fejer_ker(Wz, u - (Wz - 1))
            for u in range(2 * Wz - 1)
            if (u - (Wz - 1)) % 2 == 1
        )
        assert 2 * odd_sum == Wz * Wz, f"sumI_fejer_odd failed at W={W}"

    for trial in range(15):
        n = 24 + 2 * trial
        perm = list(range(1, n + 1))
        rng.shuffle(perm)
        z = perm_drift2(perm)
        # Single-block CS & split on random subblock:
        T = 8 + (trial % 7)
        W = 3 + (trial % 5)
        Wz = 2 * W
        a = rng.randint(0, n - T)
        s = z[a : a + T]
        lo = min(s)
        H = max(s) - lo
        bsq = bin_sq_sum([x - lo for x in s], H, Wz)
        assert (T * Wz) ** 2 <= (H + Wz) * bsq, "single_block_cs failed"
        pair_rhs = T * Wz + 2 * sum(
            fejer_ker(Wz, s[t + d + 1] - s[t])
            for d in range(T - 1)
            for t in range(T - 1 - d)
        )
        assert bsq == pair_rhs, f"single_block_fejer_split mismatch: {bsq} vs {pair_rhs}"
        # Fixed-length parity ceiling across all L:
        for L in range(1, n + 1):
            lhs = 2 * sum(fejer_ker(Wz, z[i + L] - z[i]) for i in range(n + 1 - L))
            rhs = Wz * Wz + 2 * Wz * len_coll_at(z, L)
            assert lhs <= rhs, f"fixed_len_fejer_parity_upper failed at L={L}"
    print("  PASS: odd-Fejer sum, single_block_cs, single_block_fejer_split, fixed_len_fejer_parity_upper (0 remainder!)")

    print("\n=== Section B: Master Local-Block q-Strand Sliding-Block Fejer Inequality ===")
    for q in [1, 2, 3, 4]:
        n = 48
        perm = list(range(1, n + 1))
        rng.shuffle(perm)
        z = perm_drift2(perm)
        T = 6
        W = 5
        Wz = 2 * W
        nb = [n // q + 1 - T for _ in range(q)]
        lhs = 0
        cs_lhs = 0
        for r in range(q):
            for a in range(nb[r]):
                blk = [z[q * (a + t) + r] for t in range(T)]
                lo = min(blk)
                H_loc = max(blk) - lo
                bsq = bin_sq_sum([x - lo for x in blk], H_loc, Wz)
                lhs += bsq
                assert (T * Wz) ** 2 <= (H_loc + Wz) * bsq
                cs_lhs += (T * Wz) ** 2 / (H_loc + Wz)
        coll_step = sum(len_coll_at(z, q * (d + 1)) for d in range(T - 1))
        assert coll_step <= same_len_coll_z(z)
        rhs = 2 * sum(nb) * T * Wz + T * (T - 1) * Wz * Wz + 4 * (T - 1) * Wz * coll_step
        assert 2 * lhs <= rhs, f"qstrand_sliding_fejer_master failed at q={q}: {2*lhs} > {rhs}"
        print(f"  q={q}: 2*sum(blkSq)={2*lhs} <= RHS={rhs} (coll_step={coll_step}, total_coll={same_len_coll_z(z)})")

    print("\n=== Section C: Sharp H < 2n (K/n < 1) All-Affine & Costas Ceilings + Sharpness ===")
    families = [
        ("open_chain_p53", build_open_chain(53)),
        ("open_chain_p101", build_open_chain(101)),
        ("snake_n120", build_snake(120)),
        ("welch_p61", build_welch_pairs(61)),
    ]
    for name, perm in families:
        n = len(perm)
        z = perm_drift2(perm)
        H = max(z) - min(z)
        # Rational gap r/s = 2 - H/n > 0:
        assert H < 2 * n, f"{name} expected H < 2n, got {H}/{n}"
        s = n
        r = 2 * n - H
        E = same_len_count_z(z)
        C = same_len_coll_z(z)
        assert r**3 * (n * n) <= 500 * s**3 * C + 600 * s**3 * (n + 1), f"q=1 coll floor failed on {name}"
        rhs_E = (500 * s**3 - 2 * r**3) * (n * n) + 1700 * s**3 * n + 1200 * s**3
        assert 1000 * s**3 * E <= rhs_E, f"sharp_drift_lt_2n failed on {name}"
        for A, B in [(1, 0), (2, 1), (4, 3), (6, 1)]:
            S_ab = affine_distinct_count(A, B, perm)
            assert S_ab <= E
        gap_frac = 2 * (r / s) ** 3 / 1000
        print(
            f"  {name:16s} n={n:3d} H/n={H/n:.4f} (gap r/s={r/s:.4f}): "
            f"E/n^2={E/n**2:.4f} <= 0.5 - {gap_frac:.6f} + O(1/n)  PASS"
        )

    # Costas integer sequences y_k in [0, K] for K/n = 0.50, 0.70, 0.85, 0.95:
    for K_num, K_den in [(1, 2), (7, 10), (17, 20), (19, 20)]:
        n = 160
        K = (K_num * n) // K_den
        y = [rng.randint(0, K) for _ in range(n + 1)]
        s = K_den
        r = 2 * (K_den - K_num)
        assert 2 * s * K <= (2 * s - r) * n
        E_y = same_len_count_z(y)
        rhs_y = (500 * s**3 - 2 * r**3) * (n * n) + 1700 * s**3 * n + 1200 * s**3
        assert 1000 * s**3 * E_y <= rhs_y
        print(f"  costas K/n={K_num/K_den:.2f} (n={n}): E(y)/n^2={E_y/n**2:.4f}  PASS")

    # Sharpness witness y_k = (k^2 mod p):
    for p in [53, 101, 251]:
        n = p - 1
        y = [(k * k) % p for k in range(n + 1)]
        K = max(y)
        C = same_len_coll_z(y)
        assert C == 0, f"quad_c1 expected 0 collisions at p={p}, got {C}"
        print(f"  sharpness quad_c1 p={p}: K/n={K/n:.4f} (2K/n={2*K/n:.4f}), C_same={C} (EXACT BOUNDARY!)")

    print("\n=== Section D: Single-Strand < n & Two-Strand Harmonic-Mean < 2n Ceilings ===")
    # 1. Single-strand < n with global H > 2n!
    perm_asym = build_asymmetric_strand_perm(120)
    n = len(perm_asym)
    z = perm_drift2(perm_asym)
    H_glob = max(z) - min(z)
    z0 = [z[2 * t] for t in range(n // 2 + 1)]
    z1 = [z[2 * t + 1] for t in range((n + 1) // 2)]
    H0 = max(z0) - min(z0)
    H1 = max(z1) - min(z1)
    assert H_glob > 2.2 * n, f"Expected H_glob > 2.2 n, got {H_glob/n:.4f}"
    assert H0 < 0.85 * n, f"Expected H0 < 0.85 n, got {H0/n:.4f}"
    r, s = n - H0, n
    E = same_len_count_z(z)
    C = same_len_coll_z(z)
    assert r**3 * (n * n) <= 250 * s**3 * C + 300 * s**3 * (n + 1)
    assert 500 * s**3 * E <= (250 * s**3 - 2 * r**3) * (n * n) + 850 * s**3 * n + 600 * s**3
    for A, B in [(1, 0), (2, 1), (4, 3), (6, 1)]:
        assert affine_distinct_count(A, B, perm_asym) <= E
    print(
        f"  asymmetric single-strand n={n}: H_glob/n={H_glob/n:.4f} (> 2!), H0/n={H0/n:.4f} (< 1!), "
        f"H1/n={H1/n:.4f}: E/n^2={E/n**2:.4f}  PASS"
    )

    # 2. Two-strand harmonic mean < 2n where BOTH H0 > n and H1 > 2n (so q=1 AND single-strand BOTH fail!):
    perm_harm = build_asymmetric_harmonic_perm(120)
    n = len(perm_harm)
    z = perm_drift2(perm_harm)
    H_glob = max(z) - min(z)
    z0 = [z[2 * t] for t in range(n // 2 + 1)]
    z1 = [z[2 * t + 1] for t in range((n + 1) // 2)]
    H0 = max(z0) - min(z0)
    H1 = max(z1) - min(z1)
    inv_sum = n / H0 + n / H1
    assert H0 > n and H1 > 2 * n and inv_sum > 1.0, (
        f"Expected H0>n, H1>2n, n/H0+n/H1>1, got {H0/n:.3f}, {H1/n:.3f}, {inv_sum:.3f}"
    )
    # Check exact Lean theorem witnesses (p0, p1, s):
    s = 100
    p0 = math.ceil(100 * H0 / n)
    p1 = math.ceil(100 * H1 / n)
    assert p0 * p1 < s * (p0 + p1), f"harmonic condition failed: {p0}*{p1} >= {s}*({p0}+{p1})"
    E = same_len_count_z(z)
    print(
        f"  two-strand harmonic n={n}: H_glob/n={H_glob/n:.4f}, H0/n={H0/n:.4f} (> 1!), "
        f"H1/n={H1/n:.4f} (> 2!), n/H0+n/H1={inv_sum:.4f} (> 1!): E/n^2={E/n**2:.4f}  PASS"
    )
    # Also check open_chain_p101 two-strand profile:
    oc = build_open_chain(101)
    n_oc = len(oc)
    z_oc = perm_drift2(oc)
    H0_oc = max(z_oc[0::2]) - min(z_oc[0::2])
    H1_oc = max(z_oc[1::2]) - min(z_oc[1::2])
    print(
        f"  open_chain p=101 (n={n_oc}): H0/n={H0_oc/n_oc:.4f}, H1/n={H1_oc/n_oc:.4f}, "
        f"n/H0+n/H1={n_oc/H0_oc + n_oc/H1_oc:.4f} (harm_mean={2/(n_oc/H0_oc + n_oc/H1_oc):.4f} n)"
    )

    print("\n=== Section E: Universal Prime-AP / Zero-Same-Length Discrepancy Floor ===")
    for p in [19, 31, 53, 101, 199, 307]:
        # Best golden-ratio step d ≈ p / phi:
        d = max(1, round(p * (math.sqrt(5) - 1) / 2))
        perm_ap = build_prime_ap(p, d)
        z_ap = perm_drift2(perm_ap)
        C_ap = same_len_coll_z(z_ap)
        assert C_ap == 0, f"prime AP expected 0 same-length collisions at p={p}, got {C_ap}"
        H_ap = max(z_ap) - min(z_ap)
        # Check theorem zero_sameLen_forces_drift_ge_2n for every r/s with 600*s^3*(p+1) < r^3*p^2:
        for s_t in [1, 2, 4, 10]:
            for r_t in range(1, 2 * s_t + 1):
                if 600 * (s_t**3) * (p + 1) < (r_t**3) * (p * p):
                    assert (2 * s_t - r_t) * p < s_t * H_ap, (
                        f"zero_sameLen_forces_drift_ge_2n violated at p={p}, r/s={r_t}/{s_t}"
                    )
        print(f"  prime_ap p={p:3d} (d={d:3d}): C_same=0, H/p={H_ap/p:.4f}")

    print("\n=== Section F: Sharp Dual-End Mesoscopic Flat Trap (odd_sharp_mesoscopic_flat_trap) ===")
    p_flat, q_flat = 1, 20
    r_drift, s_drift = 1, 10  # drift wall = 1.90 n
    test_perms = [
        ("increasing_n120", list(range(1, 121))),
        ("snake_n120", build_snake(120)),
        ("open_chain_p53", build_open_chain(53)),
        ("prime_ap_p101", build_prime_ap(101, 62)),
    ]
    for name, perm in test_perms:
        n = len(perm)
        z = perm_drift2(perm)
        H = max(z) - min(z)
        max_abs = max(abs(x) for x in z)
        S_odd = affine_distinct_count(2, 1, perm)
        b1 = (1000 * s_drift**3 * S_odd <= (500 * s_drift**3 - 2 * r_drift**3) * (n * n) + 1700 * s_drift**3 * n + 1200 * s_drift**3)
        b2 = (10 * q_flat**4 * S_odd <= (5 * q_flat**4 - 2 * p_flat**4) * (n * n) + 13 * q_flat**4 * n)
        is_flat = (q_flat * max_abs < p_flat * (n * n + 2 * n))
        is_wide = (s_drift * H > (2 * s_drift - r_drift) * n)
        b3 = is_flat and is_wide
        assert b1 or b2 or b3, f"odd_sharp_mesoscopic_flat_trap failed on {name}"
        if not is_wide:
            assert b1, f"compressed branch failed on {name}"
            regime = "B1(drift<=1.9n)"
        elif not is_flat:
            assert b2, f"non-flat branch failed on {name}"
            regime = "B2(non-flat)"
        else:
            regime = "B3(sharp-mesoscopic-strip)"
        print(
            f"  {name:16s} n={n:3d} H/n={H/n:5.2f} max|z|/N={max_abs/(n*n+2*n):.4f} "
            f"S_odd/n^2={S_odd/n**2:.4f} -> {regime} [disjunction PASS]"
        )

    print("\nALL AUDITS PASSED.")


if __name__ == "__main__":
    main()

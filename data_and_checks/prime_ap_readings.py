#!/usr/bin/env python3
"""prime_ap_readings.py -- independent stdlib-only verification of:
  1. Arithmetic progression pi(i) = ((2171 * i) mod 5623) + 1 across affine readings
     (1,0), (2,1), (3,1), (4,1), (5,1), (6,17), (8,1), (12,1), (16,1), verifying
     permutation validity, E(pi) = T = 15,811,876, exact |S_{A,B}(pi)|, shortfalls,
     and |S_{A,B}(pi)| / p^2 (both 0-indexed i = 0..p-1 from SYNTHESIS.md and
     1-indexed i = 1..p).
  2. All 160 primes 23 <= p <= 997: existence of a slope 1 <= d < p such that
     6*pi + 17 achieves all T = p(p+1)/2 distinct consecutive sums (shortfall 0).
  3. Exact fractions.Fraction arithmetic checks for:
     - Drift-Freeze Phase-Transition constants (Proposition 5 / Corollary 6)
     - 0.93677 continuous joint bound completion-of-squares (UnifyingErdos34Bound)
     - Alternating-parity 2-set window bound (< 0.4786) and PSD rational (< 0.47285)
     - pi vs pi + 2 separation on pi_n (> 0.01455).

Usage:
  python3 -I data_and_checks/prime_ap_readings.py > data_and_checks/prime_ap_readings.log
"""
import gc
import math
import multiprocessing as mp
import time
from fractions import Fraction
from itertools import repeat
from operator import add, sub

READINGS_5623 = [(1, 0), (2, 1), (3, 1), (4, 1), (5, 1), (6, 17), (8, 1), (12, 1), (16, 1)]


def is_prime(n):
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    k = 3
    while k * k <= n:
        if n % k == 0:
            return False
        k += 2
    return True


def make_ap(p, d, one_indexed=False):
    if one_indexed:
        return [((d * i) % p) + 1 for i in range(1, p + 1)]
    return [((d * i) % p) + 1 for i in range(p)]


def prefix_sums(pi):
    P = [0]
    s = 0
    for x in pi:
        s += x
        P.append(s)
    return P


def min_drift_spread(P, n):
    """Return (min_W, best_c, W_{n+1}) over integer centres c near n+1.

    By Lemma 3, W_c >= n * |n + 1 - c|, so any c improving W_{n+1} satisfies
    |n + 1 - c| <= W_{n+1} // n.
    """
    vals_n1 = [2 * P[k] - k * (n + 1) for k in range(n + 1)]
    w_n1 = max(vals_n1) - min(vals_n1)
    r = w_n1 // n + 1
    best_w = w_n1
    best_c = n + 1
    for c in range(n + 1 - r, n + 2 + r):
        mn = mx = 0
        for k in range(1, n + 1):
            z = 2 * P[k] - k * c
            if z < mn:
                mn = z
            elif z > mx:
                mx = z
        w = mx - mn
        if w < best_w:
            best_w = w
            best_c = c
    return best_w, best_c, w_n1


def count_bytearray(P, A, B):
    """Exact direct count of |S_{A,B}(pi)| over all 0 <= i < j <= n using a bytearray."""
    n = len(P) - 1
    Q = [A * P[k] + B * k for k in range(n + 1)]
    seen = bytearray(Q[-1] + 1)
    for i in range(n):
        qi = Q[i]
        for qj in Q[i + 1:]:
            seen[qj - qi] = 1
    return seen.count(1)


def worker_bytearray(args):
    P, A, B = args
    return (A, B), count_bytearray(P, A, B)


def count_E_and_sparse(P, active_readings, zero_overlap_readings):
    """Exact single-pass computation of E(pi) and |S_{A,B}| for readings with k_max <= 1,
    and interval-disjointness verification (k_max == 0) for sparser readings.

    For any reading (A, B) with gcd(A, B) = 1:
      - Same-length runs collide iff their plain sums agree (counted in E(pi)).
      - Different-length runs of lengths L < L' collide iff L' = L + k*A (k >= 1) and
        the plain sums satisfy s_L - s_{L'} = k*B.
      - Whenever max(s_L) - min(s_{L + k*A}) < k*B for all L and all k >= 2 (k_max <= 1),
        no value can occur at three distinct lengths, and only adjacent L and L + A can collide.
      - Whenever max(s_L) - min(s_{L + k*A}) < k*B for all L and all k >= 1 (k_max == 0),
        no cross-length collision is possible and |S_{A,B}| = E(pi).
    """
    n = len(P) - 1
    max_A = max((A for A, _ in active_readings), default=0)
    ring_size = max_A + 1
    ring = [None] * ring_size if active_readings else []
    lo = [0] * (n + 1)
    hi = [0] * (n + 1)
    E = 0
    coll = {AB: 0 for AB in active_readings}
    repeats = {B: repeat(-B) for _, B in active_readings}
    gc_was = gc.isenabled()
    gc.disable()
    try:
        for L in range(1, n + 1):
            s = set(map(sub, P[L:], P))
            E += len(s)
            lmin = min(s)
            lo[L] = lmin
            hi[L] = max(s)
            if active_readings:
                ring[L % ring_size] = s
                for A, B in active_readings:
                    if L > A and hi[L - A] - lmin >= B:
                        coll[(A, B)] += len(s.intersection(map(add, ring[(L - A) % ring_size], repeats[B])))
    finally:
        if gc_was:
            gc.enable()

    k_max_map = {}
    counts = {AB: E - coll[AB] for AB in active_readings}
    for A, B in active_readings:
        k_max = 0
        for k in range(1, n // A + 1):
            kb = k * B
            ka = k * A
            if any(hi[L] - lo[L + ka] >= kb for L in range(1, n + 1 - ka)):
                k_max = k
            else:
                break
        assert k_max <= 1, f"k_max={k_max} > 1 for ({A},{B})"
        k_max_map[(A, B)] = k_max

    for A, B in zero_overlap_readings:
        k_max = 0
        for k in range(1, n // A + 1):
            kb = k * B
            ka = k * A
            if any(hi[L] - lo[L + ka] >= kb for L in range(1, n + 1 - ka)):
                k_max = k
                break
        assert k_max == 0, f"Expected k_max == 0 for ({A},{B}), got {k_max}"
        k_max_map[(A, B)] = 0
        counts[(A, B)] = E

    return E, counts, k_max_map


def worker_E_and_sparse(args):
    P, active_readings, zero_overlap_readings = args
    return count_E_and_sparse(P, active_readings, zero_overlap_readings)


def trunc6(num, den):
    """Exact floor(num * 10^6 / den) formatted as 0.xxxxxx (never rounds upward)."""
    scaled = (num * 10**6) // den
    return f"{scaled // 10**6}.{scaled % 10**6:06d}"


def run_5623_case(pool, label, one_indexed, readings=None):
    p = 5623
    d = 2171
    T = p * (p + 1) // 2
    pi = make_ap(p, d, one_indexed=one_indexed)
    assert len(pi) == p and sorted(pi) == list(range(1, p + 1)), "Not a permutation!"
    P = prefix_sums(pi)
    assert P[-1] == T
    min_w, best_c, w_n1 = min_drift_spread(P, p)

    target_readings = READINGS_5623 if readings is None else readings
    direct_candidates = [(1, 0), (4, 1), (2, 1), (3, 1)]
    active_candidates = [(5, 1), (6, 17)]
    zero_candidates = [(8, 1), (12, 1), (16, 1)]

    if readings is None:
        direct_readings = direct_candidates
        active_readings = active_candidates
        zero_overlap_readings = zero_candidates
    else:
        # Fast 1-wave 4-core cross-check: bytearray for requested <=6 readings, E+lo/hi for >=8
        direct_readings = [ab for ab in target_readings if ab[0] <= 6]
        active_readings = []
        zero_overlap_readings = [ab for ab in target_readings if ab[0] >= 8]

    if pool is not None:
        fut_sparse = pool.apply_async(worker_E_and_sparse, ((P, active_readings, zero_overlap_readings),))
        fut_direct = [pool.apply_async(worker_bytearray, ((P, A, B),)) for A, B in direct_readings]
        E, sparse_counts, k_max_map = fut_sparse.get()
        counts = dict(fut.get() for fut in fut_direct)
        counts.update(sparse_counts)
    else:
        E, counts, k_max_map = count_E_and_sparse(P, active_readings, zero_overlap_readings)
        for A, B in direct_readings:
            counts[(A, B)] = count_bytearray(P, A, B)

    assert E == T, f"Expected E(pi) == T == {T}, got {E}"
    print(f"\n--- p = {p}, d = {d} [{label}] ---")
    print(f"Permutation of 1..{p}: VERIFIED   T = p(p+1)/2 = {T:,}   E(pi) = {E:,} (E == T: {E == T})")
    print(f"Drift spread: W_{{p+1}} = {w_n1}, min_c W_c = {min_w} (at c = {best_c}), min_c W_c / p = {min_w / p:.6f}")
    print(f"{'reading':<10} {'|S_{A,B}|':>12} {'shortfall T-S':>14} {'S/p^2 (trunc6)':>16} {'S/p^2 (exact)':>18}  method")
    p2 = p * p
    for AB in target_readings:
        A, B = AB
        assert math.gcd(A, B) == 1
        S = counts[AB]
        shortfall = T - S
        name = ("v" if A == 1 else f"{A}v") + ("" if B == 0 else f"+{B}")
        if AB in direct_readings:
            method = "direct bytearray"
        elif k_max_map[AB] == 0:
            method = "E=T & k_max=0 (no interval overlap)"
        else:
            method = "E=T & k_max=1 exact set-intersection"
        print(f"{name:<10} {S:>12,} {shortfall:>14,} {trunc6(S, p2):>16} {f'{S}/{p2}':>18}  [{method}]")
    return counts, E, min_w, best_c


def max_pq(a, b):
    mx = 0
    while b:
        q, r = divmod(a, b)
        if q > mx:
            mx = q
        a, b = b, r
    return mx


def count_6_17_bitmask(P):
    """Exact bitmask count of |S_{6,17}(pi)| for medium-size primes p <= 997."""
    n = len(P) - 1
    Q = [6 * P[k] + 17 * k for k in range(n + 1)]
    buf = bytearray((Q[-1] >> 3) + 1)
    for x in Q:
        buf[x >> 3] |= 1 << (x & 7)
    M = int.from_bytes(buf, "little")
    ans = 0
    for x in Q[:-1]:
        ans |= M >> x
    return (ans >> 1).bit_count()


def verify_prime_chunk(primes_chunk):
    results = []
    for p in primes_chunk:
        T = p * (p + 1) // 2
        # Candidate slopes with small partial quotients (fast exact search; falls back to all d if needed)
        cands = []
        for bound in (2, 3, 4, 6, p):
            cands = [d for d in range(1, p // 2 + 1) if max_pq(p, d) <= bound]
            if len(cands) >= 2:
                break
        scored = []
        pm1 = p - 1
        for d in cands:
            s = mn = mx = val = 0
            for _ in range(p):
                s += 2 * val - pm1
                if s < mn:
                    mn = s
                elif s > mx:
                    mx = s
                val = (val + d) % p
            scored.append((mx - mn, d))
        scored.sort()

        best = (10**18, 0, 0, None)
        for _, d_base in scored[:10]:
            for d in ((d_base, p - d_base) if p - d_base != d_base else (d_base,)):
                pi = make_ap(p, d, one_indexed=False)
                P = prefix_sums(pi)
                w, c, _ = min_drift_spread(P, p)
                if w < best[0]:
                    best = (w, d, c, P)
        w, d, c, P = best
        S617 = count_6_17_bitmask(P)

        # Fallback over all slopes 1 <= d < p if the small-pq candidate did not achieve T
        if S617 != T:
            for d in range(1, p):
                pi = make_ap(p, d, one_indexed=False)
                P = prefix_sums(pi)
                S_try = count_6_17_bitmask(P)
                if S_try == T:
                    w, c, _ = min_drift_spread(P, p)
                    S617 = S_try
                    break

        assert S617 == T, f"No 6v+17 perfect AP slope found for p={p}"
        froze = (2 * w < 6 * c + 34)
        results.append((p, d, w, c, T, S617, froze))
    return results


def verify_exact_fractions():
    print("\n--- Exact fractions.Fraction arithmetic checks ---")

    # 1. Drift-Freeze Phase-Transition constants (Proposition 5 / Corollary 6)
    def kappa(omega, alpha, beta):
        return (alpha * beta / 4) * (Fraction(2) / ((1 + alpha) * (omega + beta)) - 1)

    k1 = kappa(Fraction(1), Fraction(1, 4), Fraction(1, 4))
    k2 = kappa(Fraction(3, 2), Fraction(1, 8), Fraction(1, 8))
    assert k1 == Fraction(7, 1600)
    assert k2 == Fraction(11, 29952)
    print(f"1. Drift-Freeze kappa(1, 1/4, 1/4)     = {k1} (= {float(k1):.8f}) == 7/1600: PASS")
    print(f"   Drift-Freeze kappa(3/2, 1/8, 1/8)   = {k2} (= {float(k2):.10f}) == 11/29952: PASS")

    # Also verify Proposition 5 first-certifying threshold at W = n+1 (n = 93, u = 23, v = 14)
    def prop5_rhs(n, W, u, v):
        num = Fraction(2 * u * u * v * v * (n + 1) ** 2, (n + u) * (W + 2 * v))
        return (num - u * v * (n + 1) - u * (u - 1) * v * v) / (2 * v * (u - 1))

    b93 = prop5_rhs(93, 94, 23, 14)
    assert b93 > 0 and math.ceil(b93) >= 1
    max_b92 = max(
        prop5_rhs(92, 93, u, v)
        for u in range(2, 94)
        for v in range(1, 93)
    )
    assert max_b92 <= 0
    print(f"   Prop 5 threshold at W=n+1: n=92 max rhs = {float(max_b92):.6f} <= 0; n=93 (u=23,v=14) rhs = {b93} = {float(b93):.6f} > 0: PASS")

    # 2. 0.93677 continuous joint bound completion-of-squares (UnifyingErdos34Bound.lean)
    P_c = Fraction(58923, 200000)
    Q_c = Fraction(137, 2000)
    delta_1 = Fraction(16745, 100000)
    joint_lhs = Fraction(43785, 100000) + Fraction(1057, 2112) - (P_c * Q_c / (P_c + Q_c)) * (delta_1 ** 2)
    joint_cap = Fraction(93677, 100000)
    assert joint_lhs < joint_cap
    # Also verify Case 4 and Case 1 from UnifyingErdos34Bound.lean
    case4_lhs = Fraction(43785, 100000) + Fraction(1, 2) - P_c * (delta_1 ** 2)
    case1_lhs = Fraction(43785, 100000) + Fraction(1, 2) - P_c * (Fraction(182, 1000) ** 2)
    assert case4_lhs < joint_cap and case1_lhs < joint_cap
    print(f"2. Continuous joint bound (Case 3, CoS) = {joint_lhs} (~{float(joint_lhs):.10f}) < {joint_cap} (margin {float(joint_cap - joint_lhs):.9f}): PASS")
    print(f"   Continuous joint bound (Case 4)      = {case4_lhs} (~{float(case4_lhs):.10f}) < {joint_cap}: PASS")
    print(f"   Continuous joint bound (Case 1)      = {case1_lhs} (~{float(case1_lhs):.10f}) < {joint_cap}: PASS")

    # 3. Alternating-parity 2-set window bound and PSD rational
    #    1/2 - (3 - 2*sqrt(2))/8 = 1/8 + sqrt(2)/4 < 4786/10000  <==>  2 < (4*(4786/10000 - 1/8))^2
    alt_cap = Fraction(4786, 10000)
    s2_bound = 4 * (alt_cap - Fraction(1, 8))
    assert s2_bound > 0 and s2_bound ** 2 > 2
    alt_float = 0.5 - (3.0 - 2.0 * math.sqrt(2.0)) / 8.0
    psd_rat = Fraction(7565533, 16000000)
    psd_cap = Fraction(47285, 100000)
    assert psd_rat < psd_cap < Fraction(79, 160) < Fraction(1, 2)
    print(f"3. Alt-parity 2-set window bound: 1/8 + sqrt(2)/4 < {alt_cap} <==> 2 < ({s2_bound})^2 = {s2_bound**2} (~{float(s2_bound**2):.8f}), val~{alt_float:.10f}: PASS")
    print(f"   PSD rational: {psd_rat} (= {float(psd_rat):.10f}) < {psd_cap} (< 79/160 = {float(Fraction(79, 160))}): PASS")

    # 4. pi vs pi + 2 separation on pi_n
    c_max_low = Fraction(127142465567, 358318080000)
    c_vplus2_up = Fraction(49, 144)
    sep = c_max_low - c_vplus2_up
    sep_thresh = Fraction(1455, 100000)
    assert sep > sep_thresh
    print(f"4. pi vs pi+2 separation: {c_max_low} - {c_vplus2_up} = {sep} (~{float(sep):.10f}) > {sep_thresh}: PASS")


def main():
    t_start = time.time()
    print("prime_ap_readings.py -- stdlib-only exact verification")
    print(f"Started at {time.strftime('%Y-%m-%d %H:%M:%S UTC', time.gmtime())}")

    ctx = mp.get_context("fork") if "fork" in mp.get_all_start_methods() else None
    pool = ctx.Pool(processes=4) if ctx is not None else None
    try:
        # Part 1: p = 5623, d = 2171 across both indexings
        counts0, E0, min_w0, best_c0 = run_5623_case(
            pool, "0-indexed i = 0..p-1 (SYNTHESIS.md convention)", one_indexed=False
        )
        # Verify exact match against SYNTHESIS.md s1(8) and s7 C2
        assert counts0[(2, 1)] == 13_421_665
        assert counts0[(3, 1)] == 15_068_329
        assert counts0[(4, 1)] == 15_669_099
        assert counts0[(5, 1)] == 15_796_717
        assert counts0[(6, 17)] == 15_811_233
        assert counts0[(8, 1)] == 15_811_876
        assert min_w0 == 21_863

        counts1, E1, min_w1, best_c1 = run_5623_case(
            pool,
            "1-indexed i = 1..p (key cross-check)",
            one_indexed=True,
            readings=[(1, 0), (2, 1), (6, 17), (8, 1), (12, 1), (16, 1)],
        )

        # Part 2: all 160 primes 23 <= p <= 997 in 6v+17
        t_p2 = time.time()
        primes = [p for p in range(23, 998) if is_prime(p)]
        assert len(primes) == 160
        if pool is not None:
            chunks = [primes[i::4] for i in range(4)]
            all_res = []
            for part in pool.map(verify_prime_chunk, chunks):
                all_res.extend(part)
            all_res.sort()
        else:
            all_res = verify_prime_chunk(primes)
    finally:
        if pool is not None:
            pool.close()
            pool.join()

    frozen_count = sum(1 for r in all_res if r[6])
    print(f"\n--- Primes 23 <= p <= 997 in 6*pi + 17 (elapsed {time.time() - t_p2:.2f}s) ---")
    print(f"Total primes tested: {len(all_res)}   Achieving |S_{{6,17}}| == T (shortfall 0): {len(all_res)}/{len(all_res)}: PASS")
    print(f"Certified by Lemma 2 integer-c freeze (2*W_c < 6*c + 34): {frozen_count}/{len(all_res)}")
    print("Representative primes (first 5, benchmark primes, last 5):")
    sample_p = {23, 29, 31, 37, 41, 503, 739, 953, 971, 977, 983, 991, 997}
    for p, d, w, c, T, S617, froze in all_res:
        if p in sample_p:
            print(f"  p={p:3d}  d={d:3d}  min_c W_c={w:4d} (c={c:3d})  T={T:6d}  |S_{{6,17}}|={S617:6d}  shortfall={T - S617}  lemma2_freeze={froze}")

    # Part 3: Exact Fractions
    verify_exact_fractions()

    print(f"\nALL CHECKS PASSED in {time.time() - t_start:.2f}s")


if __name__ == "__main__":
    main()

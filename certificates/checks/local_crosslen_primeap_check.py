#!/usr/bin/env python3
"""
Verification script for Track 3 (`LocalCrossLengthAndPrimeAP.lean`):
1. Disjoint-window collision superadditivity & adaptive-slope / positive-clipped
   cross-length `(L, L + 2)` quotient-moment floors (`INT-SEQ`, `ODD-ALL`).
2. Zero-`diam` boundary quotient rigidity at `(1, 3)`, `(n - 3, n - 1)`, `(n - 2, n)`
   on all `n!` permutations (`n = 3..8`) and `n <= 200`, contrasted against odd-gap Sidon
   prefixes (`ODD-ALL` vs `SIDON`).
3. Complete all-slope `primeAP(p, d)` sweep across all 54 primes `2 <= p <= 251` and all
   `1 <= d < p` (6,574 pairs), verifying `primeAP_perfect_iff_le_19`,
   `primeAP_len_mod2p_injective`, `primeAP_len1_len3_outside_q3_band`,
   `dirichlet_mod_approx`, and high-`p` scaling up to `p = 2003` (`ODD-DESIGN`, `FAM-70`).

Run strictly under isolated Python:
  python3 -I synthesis/local_crosslen_primeap_check.py
"""

import itertools
import math
import random
from collections import Counter


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    r = math.isqrt(n)
    for f in range(3, r + 1, 2):
        if n % f == 0:
            return False
    return True


def odd_prefix(pi: list[int]) -> list[int]:
    pref = [0]
    acc = 0
    for v in pi:
        acc += 2 * v + 1
        pref.append(acc)
    return pref


def prime_ap(p: int, d: int) -> list[int]:
    return [1 + (d * (k + 1)) % p for k in range(p)]


def snake_perm(n: int) -> list[int]:
    out = []
    lo, hi = 1, n
    take_lo = True
    while lo <= hi:
        if take_lo:
            out.append(lo)
            lo += 1
        else:
            out.append(hi)
            hi -= 1
        take_lo = not take_lo
    return out


def welch_costas(p: int, g: int) -> list[int]:
    # Length n = p - 1 Welch-Costas permutation: pi[i] = g^(i+1) mod p in {1..p-1}
    n = p - 1
    out = []
    cur = 1
    for _ in range(n):
        cur = (cur * g) % p
        out.append(cur)
    assert sorted(out) == list(range(1, n + 1))
    return out


def odd_gap_sidon_prefix(n: int) -> list[int]:
    """
    Explicit length-n odd-gap Sidon prefix P[0..n] (all steps odd >= 3, totalColl == 0)
    violating the permutation step cap <= 2n + 1 and producing negative (L=1, L'=3) quotPoly:
    Let M = 2*(n + 2). Steps g_0..g_3 = [3, 2M - 1, 2M + 1, 2M + 3] have all 10 subsums
    strictly ordered 3 < 2M-1 < 2M+1 < 2M+2 < 2M+3 < 4M < 4M+3 < 4M+4 < 6M+3 < 6M+6,
    and s_3 = g_1 + g_2 + g_3 = 6M + 3 matches s_1 = 3 (mod M) at quotient shift d = -5
    (quotPoly(-5) = -700 < 0). Remaining steps g_k = 2*P[k] + 3 (odd) double past all
    prior differences while adding zero positive quotPoly terms.
    """
    assert n >= 4
    M = 2 * (n + 2)
    P = [0, 3, 2 * M + 2, 4 * M + 3, 6 * M + 6]
    for _ in range(4, n):
        P.append(P[-1] + (2 * P[-1] + 3))
    return P


def len_diffs(n: int, P: list[int], L: int) -> list[int]:
    if L < 1 or L > n:
        return []
    return [P[i + L] - P[i] for i in range(n + 1 - L)]


def len_diffs_dedup(n: int, P: list[int], L: int) -> list[int]:
    seen = set()
    out = []
    for x in len_diffs(n, P, L):
        if x not in seen:
            seen.add(x)
            out.append(x)
    return out


def all_diffs(n: int, P: list[int]) -> list[int]:
    out = []
    for i in range(n):
        Pi = P[i]
        for j in range(i + 1, n + 1):
            out.append(P[j] - Pi)
    return out


def coll_stats(n: int, P: list[int]) -> dict[str, int]:
    ad = all_diffs(n, P)
    distinct = len(set(ad))
    total_coll = len(ad) - distinct
    ev = [x for x in ad if x % 2 == 0]
    od = [x for x in ad if x % 2 != 0]
    even_coll = len(ev) - len(set(ev))
    odd_coll = len(od) - len(set(od))

    same_even = 0
    same_odd = 0
    dedups = {}
    for L in range(1, n + 1):
        ld = len_diffs(n, P, L)
        u = list(dict.fromkeys(ld))
        dedups[L] = set(u)
        c = len(ld) - len(u)
        if L % 2 == 0:
            same_even += c
        else:
            same_odd += c

    cross_step2 = 0
    for L in range(1, n - 1):
        cross_step2 += len(dedups[L] & dedups[L + 2])

    return {
        "distinct": distinct,
        "totalColl": total_coll,
        "collMod2": even_coll,
        "oddColl": odd_coll,
        "sameLenColl": same_even + same_odd,
        "sameLenCollEven": same_even,
        "sameLenCollOdd": same_odd,
        "crossStep2": cross_step2,
    }


def quot_poly(d: int) -> int:
    return 2 * d * d + d * d * d - d * d * d * d


def slope_quot_poly_at(T: int, n: int, P: list[int], L: int) -> int:
    assert T >= 1
    M = 2 * T
    U1 = len_diffs_dedup(n, P, L)
    U2 = len_diffs_dedup(n, P, L + 2)
    by_rem2: dict[int, list[int]] = {}
    for s2 in U2:
        by_rem2.setdefault(s2 % M, []).append(s2 // M)
    tot = 0
    for s1 in U1:
        r = s1 % M
        q1 = s1 // M
        for q2 in by_rem2.get(r, ()):
            # q_L(s1) - q_{L+2}(s2) = (q1 - L/2) - (q2 - (L+2)/2) = q1 - q2 + 1
            d = q1 - q2 + 1
            tot += quot_poly(d)
    return tot


def slope_quot_poly_totals(T: int, n: int, P: list[int]) -> tuple[int, int]:
    unclipped = 0
    pos_clipped = 0
    for L in range(1, n - 1):
        val = slope_quot_poly_at(T, n, P, L)
        unclipped += val
        if val > 0:
            pos_clipped += val
    return unclipped, pos_clipped


def slope_detrend_diam(T: int, n: int, P: list[int]) -> int:
    zs = [P[k] - k * T for k in range(n + 1)]
    return max(zs) - min(zs)


def dirichlet_approx_bin(p: int, d: int, Q: int) -> tuple[int, int]:
    assert 2 <= p and 1 <= Q < p
    bins: dict[int, int] = {}
    for k in range(Q + 1):
        uk = (k * d) % p
        b = (uk * Q) // p
        if b in bins:
            i = bins[b]
            j = k
            q = j - i
            ui = (i * d) % p
            uj = uk
            r = abs(uj - ui)
            assert 1 <= q <= Q
            assert r * Q < p
            assert (q * d) % p == r or (q * d) % p == p - r
            return q, r
        bins[b] = k
    raise AssertionError("Pigeonhole principle violated")


def run_part1() -> None:
    print("=" * 78)
    print("PART 1: Disjoint-Window Superadditivity & Adaptive-Slope Quotient Floors")
    print("=" * 78)
    rng = random.Random(20261219)

    families = [
        ("idPerm(60)", list(range(1, 61))),
        ("snakePerm(60)", snake_perm(60)),
        ("welchCostas(28)", welch_costas(29, 2)),
        ("primeAP(101,62)", prime_ap(101, 62)),
        ("randPerm(80)", rng.sample(range(1, 81), 80)),
    ]

    checked_partitions = 0
    for name, pi in families:
        n = len(pi)
        P = odd_prefix(pi)
        glob = coll_stats(n, P)
        assert glob["totalColl"] == glob["collMod2"] + glob["oddColl"]
        assert glob["totalColl"] >= glob["sameLenColl"] + glob["crossStep2"]

        for trial in range(10):
            B = rng.randint(2, 6)
            cuts = sorted(rng.sample(range(n + 1), min(2 * B, n + 1)))
            windows = []
            idx = 0
            while idx + 1 < len(cuts):
                a = cuts[idx]
                w = cuts[idx + 1] - a
                windows.append((a, w))
                idx += 2
            sum_stats = Counter()
            for a, w in windows:
                Pw = P[a : a + w + 1]
                st = coll_stats(w, Pw)
                for k, v in st.items():
                    sum_stats[k] += v
                # Local shift parity check on oddPrefix
                sub_pi = pi[a : a + w]
                sub_st = coll_stats(w, odd_prefix(sub_pi))
                assert st == sub_st

            assert sum_stats["totalColl"] <= glob["totalColl"]
            assert sum_stats["sameLenColl"] <= glob["sameLenColl"]
            assert sum_stats["sameLenCollEven"] <= glob["sameLenCollEven"]
            assert sum_stats["sameLenCollOdd"] <= glob["sameLenCollOdd"]
            assert sum_stats["collMod2"] <= glob["collMod2"]
            assert sum_stats["oddColl"] <= glob["oddColl"]
            assert (sum_stats["sameLenColl"] + sum_stats["crossStep2"]) <= glob["totalColl"]
            checked_partitions += 1

    print(f"[PASS] Exact superadditivity verified across {checked_partitions} disjoint window families.")

    # Verify idPerm n=12 witness (Theorems 2.6 & 2.7)
    pi12 = list(range(1, 13))
    P12 = odd_prefix(pi12)
    glob_q12, glob_q12_pos = slope_quot_poly_totals(14, 12, P12)
    w0_q, _ = slope_quot_poly_totals(8, 6, P12[0:7])
    w1_q, _ = slope_quot_poly_totals(20, 6, P12[6:13])
    assert glob_q12 == -42
    assert slope_detrend_diam(8, 6, P12[0:7]) == 9 < 16
    assert slope_detrend_diam(20, 6, P12[6:13]) == 9 < 40
    assert w0_q == 2 and w1_q == 0
    print(
        f"[PASS] idPerm(12): global crossStep2QuotPoly = {glob_q12} (< 0), "
        f"pos-clipped = +{glob_q12_pos}, 2-window adaptive (T=8, 20) = +{w0_q + w1_q} (= 2*crossStep2_loc)."
    )

    # Multi-window adaptive idPerm scaling table:
    # Quadratic-spaced windows a_b = 4*b^2, W_b = 8*b + 4 cover n = 4*B^2 in B = sqrt(n)/2 windows,
    # satisfying Theorem 2.6: W_b^2 = 64*b^2 + 64*b + 16 < 64*b^2 + 64*b + 48 = 16*a_b + 8*W_b + 16!
    print("\nAdaptive-slope idPerm(n) quadratic-window partitioning (a_b = 4b^2, W_b = 8b+4, T_b = 2a_b+W_b+2):")
    print(f"{'n':>5} | {'B':>3} | {'max_W':>5} | {'glob_quotPoly':>14} | {'sum_loc_exact_cs2':>18} | {'true_totalColl':>14}")
    for B in (2, 3, 5, 8):
        n = 4 * B * B
        P = odd_prefix(list(range(1, n + 1)))
        glob_qp, _ = slope_quot_poly_totals(n + 2, n, P)
        loc_cs2 = 0
        max_w = 0
        for b in range(B):
            a = 4 * b * b
            W = 8 * b + 4
            max_w = max(max_w, W)
            assert W * W < 16 * a + 8 * W + 16
            T = 2 * a + W + 2
            Pw = P[a : a + W + 1]
            diam = slope_detrend_diam(T, W, Pw)
            assert diam < 2 * T, f"diam={diam} >= 2*T={2*T}"
            uqp, pqp = slope_quot_poly_totals(T, W, Pw)
            cs2 = coll_stats(W, Pw)["crossStep2"]
            assert uqp == pqp == 2 * cs2
            loc_cs2 += cs2
        tc = coll_stats(n, P)["totalColl"]
        assert loc_cs2 <= tc
        print(f"{n:5d} | {B:3d} | {max_w:5d} | {glob_qp:14d} | {loc_cs2:18d} | {tc:14d}")

    # Verify primeAP(1009, 624) golden-ratio witness from CNT-53
    p_gold, d_gold = 1009, 624
    P_gold = odd_prefix(prime_ap(p_gold, d_gold))
    g_unclip, g_pos = slope_quot_poly_totals(p_gold + 2, p_gold, P_gold)
    w_half = p_gold // 2  # 504
    b0_unclip, _ = slope_quot_poly_totals(p_gold + 2, w_half, P_gold[0 : w_half + 1])
    b1_unclip, _ = slope_quot_poly_totals(p_gold + 2, w_half, P_gold[w_half : 2 * w_half + 1])
    b2_tot = b0_unclip + b1_unclip
    denom = 2.0 * p_gold * p_gold
    assert g_unclip < 0 < b2_tot < g_pos
    print(
        f"\n[PASS] primeAP(1009, 624) golden-ratio witness:\n"
        f"  Global unclipped crossStep2QuotPoly = {g_unclip:9d}  (/ 2p^2 = {g_unclip / denom:+.6f})\n"
        f"  B=2 windows (W=504) unclipped sum   = {b2_tot:+9d}  (/ 2p^2 = {b2_tot / denom:+.6f})\n"
        f"  Global pos-clipped QuotPolyPos      = {g_pos:+9d}  (/ 2p^2 = {g_pos / denom:+.6f})"
    )


def run_part2() -> None:
    print("\n" + "=" * 78)
    print("PART 2: Zero-diam Boundary Quotient Rigidity vs Odd-Gap Sidon Sets")
    print("=" * 78)

    total_perms_checked = 0
    for n in range(3, 9):
        cnt = 0
        min_c13 = n
        max_c13 = 0
        for perm in itertools.permutations(range(1, n + 1)):
            P = odd_prefix(list(perm))
            U1 = len_diffs_dedup(n, P, 1)
            assert len(U1) == n
            assert set(U1) == set(range(3, 2 * n + 2, 2))
            M = 2 * (n + 2)
            assert all(s // M == 0 for s in U1)

            # L = 1: (1, 3)
            U3 = set(len_diffs_dedup(n, P, 3))
            c13 = len(set(U1) & U3)
            q13 = slope_quot_poly_at(n + 2, n, P, 1)
            assert q13 == 2 * c13

            # L = n - 2: (n - 2, n)
            Un2 = set(len_diffs_dedup(n, P, n - 2))
            Un = set(len_diffs_dedup(n, P, n))
            qn2 = slope_quot_poly_at(n + 2, n, P, n - 2)
            assert qn2 == 2 * len(Un2 & Un)

            # L = n - 3: (n - 3, n - 1) for n >= 4
            if n >= 4:
                Un3 = set(len_diffs_dedup(n, P, n - 3))
                Un1 = set(len_diffs_dedup(n, P, n - 1))
                qn3 = slope_quot_poly_at(n + 2, n, P, n - 3)
                assert qn3 == 2 * len(Un3 & Un1)

            min_c13 = min(min_c13, c13)
            max_c13 = max(max_c13, c13)
            cnt += 1
        total_perms_checked += cnt
        print(
            f"  n={n}: all {cnt:6d} permutations verified exact at (1,3), "
            f"(n-3,n-1), (n-2,n); |U_1 cap U_3| in [{min_c13}, {max_c13}]."
        )

    rng = random.Random(3403)
    for n in (50, 100, 200):
        cands = [
            list(range(1, n + 1)),
            list(range(n, 0, -1)),
            snake_perm(n),
        ] + [rng.sample(range(1, n + 1), n) for _ in range(47)]
        for pi in cands:
            P = odd_prefix(pi)
            for L in (1, n - 3, n - 2):
                U_L = set(len_diffs_dedup(n, P, L))
                U_L2 = set(len_diffs_dedup(n, P, L + 2))
                assert slope_quot_poly_at(n + 2, n, P, L) == 2 * len(U_L & U_L2)

    print(
        f"[PASS] Exhaustive boundary exactness verified on {total_perms_checked} permutations (n=3..8) "
        f"and 150 permutations at n in {{50, 100, 200}}."
    )

    # Contrast with oddGapSidon4 (Theorem 3.5) and greedy odd-gap Sidon prefixes
    sidon4 = [0, 3, 26, 51, 80]
    st4 = coll_stats(4, sidon4)
    qp4 = slope_quot_poly_at(4 + 2, 4, sidon4, 1)
    assert st4["totalColl"] == 0 and qp4 == -180
    print(
        f"[PASS] oddGapSidon4 = {sidon4}: steps = {[sidon4[i+1]-sidon4[i] for i in range(4)]} (all odd >= 3), "
        f"totalColl = {st4['totalColl']}, crossStep2QuotPolyAt(L=1) = {qp4} (< 0)."
    )

    for n_sid in (8, 12, 20):
        Psid = odd_gap_sidon_prefix(n_sid)
        st_sid = coll_stats(n_sid, Psid)
        qp_sid = slope_quot_poly_at(n_sid + 2, n_sid, Psid, 1)
        assert st_sid["totalColl"] == 0 and qp_sid < 0
        print(
            f"  Odd-gap Sidon n={n_sid:2d}: max_step = {max(Psid[i+1]-Psid[i] for i in range(n_sid)):4d} "
            f"(vs perm cap {2*n_sid+1:2d}), totalColl = 0, crossStep2QuotPolyAt(L=1) = {qp_sid}"
        )


def run_part3() -> None:
    print("\n" + "=" * 78)
    print("PART 3: Complete primeAP(p, d) All-Slope Sweep (2 <= p <= 251) & High-p Regimes")
    print("=" * 78)

    primes = [p for p in range(2, 252) if is_prime(p)]
    assert len(primes) == 54

    perfect_primes: dict[int, list[int]] = {}
    total_pairs = 0
    summary_rows = []

    for p in primes:
        Q0 = max(1, min(p - 1, math.isqrt(p)))
        min_coll = 10**18
        min_coll_d = -1
        max_sodd_ratio = 0.0
        max_sodd_d = -1
        min_cs2 = 10**18
        max_diam_over_M = 0.0
        min_diam_over_M = 10**18
        perf_ds = []

        for d in range(1, p):
            total_pairs += 1
            pi = prime_ap(p, d)
            P = odd_prefix(pi)

            # Dirichlet pigeonhole check
            q_dir, r_dir = dirichlet_approx_bin(p, d, Q0)
            assert 1 <= q_dir <= Q0 and 1 <= r_dir and r_dir * Q0 < p

            # Fast exact distinct/collision & crossStep2 computation
            M = 2 * (p + 2)
            diam = slope_detrend_diam(p + 2, p, P)
            diam_ratio = diam / M
            max_diam_over_M = max(max_diam_over_M, diam_ratio)
            min_diam_over_M = min(min_diam_over_M, diam_ratio)

            # Verify mod 2p injectivity at all lengths L (for odd primes) and build U_L sets
            all_vals = []
            U_by_L = [set()]
            for L in range(1, p + 1):
                ld = [P[i + L] - P[i] for i in range(p + 1 - L)]
                if p % 2 == 1:
                    rems = [x % (2 * p) for x in ld]
                    assert len(set(rems)) == p + 1 - L, f"mod 2p not injective at p={p}, d={d}, L={L}"
                u_set = set(ld)
                assert len(u_set) == p + 1 - L  # sameLenColl == 0 always!
                U_by_L.append(u_set)
                all_vals.extend(ld)

            distinct = len(set(all_vals))
            tot_runs = p * (p + 1) // 2
            tot_coll = tot_runs - distinct
            cs2 = sum(len(U_by_L[L] & U_by_L[L + 2]) for L in range(1, p - 1))
            assert cs2 <= tot_coll

            if p % 2 == 1:
                c13 = len(U_by_L[1] & U_by_L[3]) if p >= 3 else 0
                rem3 = (3 * d) % p
                r3 = min(rem3, p - rem3)
                # Theorem 4.4 check
                assert r3 <= 3 * c13 + 5, f"Theorem 4.4 failed at p={p}, d={d}: r3={r3}, c13={c13}"
                if p >= 5 and c13 == 0:
                    assert (3 * d) in {
                        p - 1, p + 1, 2 * p - 1, 2 * p + 1,
                        p - 2, p + 2, 2 * p - 2, 2 * p + 2,
                        p - 4, 2 * p - 4, p - 5, 2 * p - 5,
                    }, f"Unexpected c13=0 slope at p={p}, d={d}"
                # Theorem 4.7 growth inequality check
                lhs = p * p
                rhs = (
                    67947724800000 * tot_coll * ((tot_coll + 1) ** 4)
                    + 54358179840288 * ((tot_coll + 1) ** 4) * p
                )
                assert lhs <= rhs

            if tot_coll == 0:
                perf_ds.append(d)
            if tot_coll < min_coll:
                min_coll = tot_coll
                min_coll_d = d
            sodd_ratio = distinct / (p * p)
            if sodd_ratio > max_sodd_ratio:
                max_sodd_ratio = sodd_ratio
                max_sodd_d = d
            min_cs2 = min(min_cs2, cs2)

        if perf_ds:
            perfect_primes[p] = perf_ds
        if p >= 23:
            assert min_cs2 >= 1 and min_coll >= 1

        if p <= 47 or p in (73, 101, 149, 199, 251):
            summary_rows.append(
                (p, len(perf_ds), min_coll, min_coll_d, min_cs2, max_sodd_ratio, max_sodd_d, min_diam_over_M)
            )

    assert sorted(perfect_primes.keys()) == [2, 3, 5, 7, 11, 13, 17, 19]
    print(f"[PASS] Swept all {len(primes)} primes 2 <= p <= 251 and all {total_pairs} (p, d) pairs!")
    print("[PASS] Perfect primeAP classification (Theorem 4.6): totalColl == 0 iff p in {2,3,5,7,11,13,17,19}:")
    for p, ds in sorted(perfect_primes.items()):
        print(f"  p={p:2d}: {len(ds)} perfect slopes d in {ds}")

    print("\nSelected prime summary across ALL 1 <= d < p:")
    print(
        f"{'p':>4} | {'#perf':>5} | {'min_coll':>8} | {'arg_d':>5} | {'min_cs2':>7} | "
        f"{'max S_odd/p^2':>13} | {'min diam/M':>10}"
    )
    for row in summary_rows:
        p, nperf, mcoll, md, mcs2, mrat, _msd, mdiam = row
        print(f"{p:4d} | {nperf:5d} | {mcoll:8d} | {md:5d} | {mcs2:7d} | {mrat:13.6f} | {mdiam:10.4f}")

    # High-p multi-slope comparison at p = 997 and p = 2003
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    print("\nHigh-p slope-regime comparison (d = 1, ~p/3, p^(1/3), sqrt(p), p^(2/3), round(p/phi)):")
    print(
        f"{'p':>5} | {'regime':<12} | {'d':>5} | {'S_odd/p^2':>10} | {'totColl':>9} | "
        f"{'cs2':>8} | {'diam/M':>8} | {'Dir(q,r)@sqrt':>13}"
    )
    for p in (499, 997, 2003):
        Q0 = math.isqrt(p)
        d_q3 = (p - 1) // 3 if (p - 1) % 3 == 0 else (p + 1) // 3
        regimes = [
            ("d=1 (idPerm)", 1),
            ("q=3,r=1", d_q3),
            ("p^(1/3)", max(1, round(p ** (1.0 / 3.0)))),
            ("sqrt(p)", math.isqrt(p)),
            ("p^(2/3)", max(1, round(p ** (2.0 / 3.0)))),
            ("golden p/phi", round(p / phi)),
        ]
        for label, d in regimes:
            P = odd_prefix(prime_ap(p, d))
            M = 2 * (p + 2)
            diam_r = slope_detrend_diam(p + 2, p, P) / M
            U_prevprev = set()
            U_prev = set()
            seen_all = set()
            cs2 = 0
            for L in range(1, p + 1):
                u = {P[i + L] - P[i] for i in range(p + 1 - L)}
                seen_all |= u
                if L >= 3:
                    cs2 += len(U_prevprev & u)
                U_prevprev, U_prev = U_prev, u
            distinct = len(seen_all)
            tcoll = p * (p + 1) // 2 - distinct
            qd, rd = dirichlet_approx_bin(p, d, Q0)
            print(
                f"{p:5d} | {label:<12} | {d:5d} | {distinct / (p * p):10.6f} | {tcoll:9d} | "
                f"{cs2:8d} | {diam_r:8.4f} | ({qd:2d},{rd:2d})"
            )

    # Verify quadratic prefix mod p & secant uniformity mod p (Regime IIIb structural check)
    for p in (23, 101, 251):
        for d in (1, p - 3, round(p / phi)):
            P = odd_prefix(prime_ap(p, d))
            pref_mod_p = [x % p for x in P]
            for k in range(p + 1):
                assert pref_mod_p[k] == (d * k * k + (d + 3) * k) % p
            assert len(set(pref_mod_p)) == (p + 1) // 2
            zero_secants_lt_p = sum(
                1 for i in range(p) for j in range(i + 1, p) if (P[j] - P[i]) % p == 0
            )
            assert zero_secants_lt_p == (p - 1) // 2
            zero_secants_all = sum(
                1 for i in range(p + 1) for j in range(i + 1, p + 1) if (P[j] - P[i]) % p == 0
            )
            expected_all = (p + 1) // 2 if (d + 3) % p == 0 else (p + 3) // 2
            assert zero_secants_all == expected_all

    print("[PASS] Quadratic mod-p prefix identity P[k] ≡ d*k^2 + (d+3)*k (mod p) & secant uniformity verified.")
    print("\nALL CHECKS PASSED SUCCESSFULLY.")


if __name__ == "__main__":
    run_part1()
    run_part2()
    run_part3()

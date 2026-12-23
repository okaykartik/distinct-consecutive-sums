#!/usr/bin/env python3
"""
Exact overlap-automaton audit, direct overlap-optimized search champions (b = 3..20),
all-n mixed-base exponent tightening (O(n^{1.80858})), exact lattice-cell verification
via e34cells, and rational Lyapunov certificate verification matching
`lean_oe/DigitAutomatonBounds.lean` (`BND-35 ✓`, `BND-36 ✓`, `CNT-22 ✓`, `FAM-161`,
`METH-106 ✓`, `METH-108`).

Pure Python (stdlib only; uses `rust_cells/target/release/e34cells` for Part 6 when
built; run with `python3 -I erdos34_research/synthesis/digit_automaton_search.py`).
"""

import itertools
import math
import os
import random
import sys
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from min_digit import PATTERNS, build as build_perm  # noqa: E402
from digit_recurrence import automaton, sequence, berlekamp_massey, largest_root  # noqa: E402


# Overlap-optimized METH-43 patterns found across b = 3..20
# (exhaustive for b <= 7; exact 2-level a2/a1 + 2-block-e SA + 4-block sweep for b = 8..20).
OVERLAP_CHAMPIONS = {
    3:  ("PATTERNS[3] (exh.)",      PATTERNS[3][0],  PATTERNS[3][1]),
    4:  ("PATTERNS[4] (exh.)",      PATTERNS[4][0],  PATTERNS[4][1]),
    5:  ("PATTERNS[5] (exh.)",      PATTERNS[5][0],  PATTERNS[5][1]),
    6:  ("digit_ov6 (exh.)",        [0, 2, 4, 5, 3, 1], [5, 3, 1, 2, 4]),
    7:  ("digit_ov7 (exh.)",        [1, 5, 3, 0, 4, 6, 2], [4, 2, 6, 5, 1, 3]),
    8:  ("digit_ov8 (2-state)",     [3, 2, 0, 1, 5, 4, 6, 7], [5, 6, 7, 4, 3, 2, 1]),
    9:  ("digit_ov9 (a2/a1 SA)",    [2, 3, 5, 8, 7, 6, 4, 1, 0], [6, 4, 3, 1, 2, 5, 7, 8]),
    10: ("digit_ov10 (a2/a1 SA)",   [9, 8, 7, 6, 0, 1, 2, 3, 4, 5], [1, 2, 4, 3, 8, 9, 7, 6, 5]),
    11: ("digit_ov11 (a2/a1 SA)",   [0, 1, 6, 7, 8, 9, 10, 5, 4, 3, 2], [10, 9, 3, 4, 2, 1, 5, 6, 7, 8]),
    12: ("digit_ov12 (4-block)",    [5, 4, 6, 7, 9, 8, 10, 11, 3, 2, 0, 1], [7, 6, 5, 4, 3, 2, 1, 8, 9, 10, 11]),
    13: ("digit_ov13 (a2/a1 SA)",   [12, 11, 9, 10, 8, 1, 0, 2, 3, 4, 6, 5, 7], [1, 2, 3, 4, 5, 12, 11, 10, 9, 8, 7, 6]),
    14: ("PATTERNS[14] (BND-35)",   PATTERNS[14][0], PATTERNS[14][1]),
    15: ("digit_ov15 (a2/a1 SA)",   [8, 7, 6, 9, 10, 12, 11, 13, 14, 5, 4, 3, 0, 1, 2], [7, 8, 6, 5, 4, 3, 2, 1, 9, 10, 11, 12, 14, 13]),
    16: ("digit_ov16 (2-blk-e SA)", [15, 14, 13, 11, 12, 10, 8, 9, 1, 0, 2, 4, 3, 5, 6, 7], [1, 2, 3, 4, 5, 6, 7, 8, 15, 14, 13, 12, 11, 10, 9]),
    18: ("digit_ov18 (4-block)",    [10, 9, 8, 7, 6, 5, 3, 4, 2, 0, 1, 12, 11, 13, 14, 15, 16, 17], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 7, 6, 5, 4, 3, 2, 1]),
    20: ("digit_ov20 (2-blk-e SA)", [0, 10, 9, 8, 7, 5, 6, 3, 4, 1, 2, 12, 11, 14, 13, 15, 16, 17, 18, 19], [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 8, 7, 6, 5, 4, 3, 2, 1]),
}


def check_valid_pattern(b, pi, e):
    assert b >= 2
    assert sorted(pi) == list(range(b)), f"pi not a perm of 0..{b-1}"
    assert sorted(e) == list(range(1, b)), f"e not a perm of 1..{b-1}"
    assert len(pi) == b and len(e) == b - 1


def digit_sets(b, pi, e):
    pref = [0]
    for c in range(b - 1):
        pref.append(pref[-1] + pi[c] + e[c])
    ph = [pref[c] - (b - 1) * c for c in range(b)]
    R = range(b)
    return {
        "GF": sorted({(c - d, (ph[c] + pi[c]) - ph[d]) for c in R for d in R}),
        "FF": sorted({(c - d, ph[c] - ph[d]) for c in R for d in R}),
        "GG": sorted({(c - d, (ph[c] + pi[c]) - (ph[d] + pi[d])) for c in R for d in R}),
    }


def check_step_random(b, D, order, rows, n_trials=8, rng=None):
    if rng is None:
        rng = random.Random(42)
    for _ in range(n_trials):
        X = {(rng.randint(-4, 4), rng.randint(-4, 4)) for _ in range(rng.randint(3, 14))}
        Xp = {(d[0] + b * x[0], d[1] + b * x[1]) for d in D for x in X}
        nX = [sum(1 for x in X if all((x[0] + s[0], x[1] + s[1]) in X for s in S)) for S in order]
        nXp = [sum(1 for x in Xp if all((x[0] + s[0], x[1] + s[1]) in Xp for s in S)) for S in order]
        for i, row in enumerate(rows):
            pred = sum(coeff * nX[j] for j, coeff in row.items())
            assert pred == nXp[i], f"Step mismatch on row {i}: pred={pred} != actual={nXp[i]}"


def direct_expand_sizes(b, D, K_max):
    P = {(0, 0)}
    out = [1]
    for _ in range(K_max):
        P = {(d[0] + b * x[0], d[1] + b * x[1]) for d in D for x in P}
        out.append(len(P))
    return out


def analyze_pattern(b, pi, e, verify_random=True, direct_K=2):
    check_valid_pattern(b, pi, e)
    dsets = digit_sets(b, pi, e)
    rng = random.Random(1000 + b)
    res = {}
    for kind in ("GF", "FF", "GG"):
        D = dsets[kind]
        order, rows = automaton(b, D)
        s = len(order)
        mat = [[rows[i].get(j, 0) for j in range(s)] for i in range(s)]
        seq = sequence(order, rows, max(2 * s + 6, 8))
        rec = berlekamp_massey(seq)
        rho = largest_root(rec)
        if verify_random:
            check_step_random(b, D, order, rows, n_trials=6, rng=rng)
        if direct_K >= 1:
            dk = direct_K if (b <= 12 or direct_K == 1) else 2
            dsz = direct_expand_sizes(b, D, dk)
            assert dsz == seq[:dk + 1], f"Direct expansion mismatch for b={b} {kind}: {dsz} vs {seq[:dk+1]}"
        res[kind] = {
            "D": D, "size": len(D), "order": order, "rows": rows,
            "mat": mat, "states": s, "seq": seq, "rec": rec, "rho": rho,
        }
    return res


def count_distinct_sums(arr):
    P = [0]
    for x in arr:
        P.append(P[-1] + x)
    seen = set()
    n = len(arr)
    for i in range(n):
        pi = P[i]
        for j in range(i + 1, n + 1):
            seen.add(P[j] - pi)
    return len(seen)


def pair_defect_q(arr, q):
    n = len(arr)
    P = [0]
    for x in arr:
        P.append(P[-1] + x)
    keep_out = sum(1 for i in range(n) if P[i] % q != 0 and arr[i] % q == 0)
    mov_total = sum(1 for i in range(n) if arr[i] % q != 0)
    mov_arr = sum(1 for i in range(n) if P[i] % q != 0 and P[i + 1] % q == 0)
    return 2 * keep_out + (mov_total - 2 * mov_arr)


def build_mixed_base_perm(b, k, M, pi, e, r=0):
    """Build mixed-base (b, ..., b, M) digit-additive permutation of length 2*b^k*M + r
    (with bottom snake of base M and r appended tail entries 2*b^k*M + 1 .. n)."""
    B = b ** k
    seq_k = build_perm(b, k, pi, e)
    # seq_k has length 2*B; pair j has (x_j, y_j) with x_j = V(u)+1, y_j = Y(u).
    out = []
    n0 = 2 * B * M
    for j in range(B):
        v = seq_k[2 * j] - 1      # V(u) in 0..B-1
        y_top = seq_k[2 * j + 1]  # Y(u) in B+1..2B
        for d in range(M - 1):
            x = M * v + d + 1
            out.append(x)
            out.append(n0 - x)
        out.append(M * (v + 1))
        out.append(M * y_top)
    for t in range(1, r + 1):
        out.append(n0 + t)
    assert sorted(out) == list(range(1, n0 + r + 1)), "Mixed-base output is not a valid permutation!"
    return out


def solve_linear(A, rhs):
    n = len(A)
    M = [[Fr(A[i][j]) for j in range(n)] + [Fr(rhs[i])] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        div = M[col][col]
        for j in range(col, n + 1):
            M[col][j] /= div
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= f * M[col][j]
    return [M[i][n] for i in range(n)]


def find_lyapunov_cert(mat, rho, Q=10000):
    s = len(mat)
    if s == 1:
        return [1], mat[0][0] * Q, Q, 1
    P0 = math.ceil(rho * Q) + 1
    for bump in (0, 1, 2, 5, 10, 25, 100):
        P = P0 + bump
        lam = Fr(P, Q)
        A = [[(lam if i == j else Fr(0)) - Fr(mat[j][i]) for j in range(s)] for i in range(s)]
        try:
            w_rat = solve_linear(A, [Fr(1)] * s)
        except StopIteration:
            continue
        if w_rat[0] <= 0:
            continue
        w_norm = [x / w_rat[0] for x in w_rat]
        wmin = w_norm[0] - sum((-x for x in w_norm[1:] if x < 0), Fr(0))
        if wmin <= 0 or w_norm[0] > 2 * wmin:
            continue
        for scale in (1000, 10000, 100000, 1000000):
            w_int = [round(float(x) * scale) for x in w_norm]
            wmin_i = w_int[0] - sum(-x for x in w_int[1:] if x < 0)
            if wmin_i <= 0 or w_int[0] > 2 * wmin_i:
                continue
            ok = True
            for j in range(s):
                col = sum(w_int[i] * mat[i][j] for i in range(s))
                if Q * col > P * w_int[j]:
                    ok = False
                    break
            if ok:
                return w_int, P, Q, wmin_i
    raise RuntimeError(f"Could not certify Lyapunov vector for mat={mat}, rho={rho}")


def fmt_rec(rec):
    terms = []
    for idx, c in enumerate(rec, 1):
        if c == 0:
            continue
        sign = "" if not terms else (" + " if c > 0 else " - ")
        if not terms and c < 0:
            sign = "-"
        ac = abs(c)
        coef = "" if ac == 1 else str(ac)
        terms.append(f"{sign}{coef} a_{{K-{idx}}}")
    return "".join(terms) if terms else "0"


def main():
    print("=" * 100)
    print("PART 1: EXACT OVERLAP AUTOMATA FOR PATTERNS[3..14] (METH-106, BND-35)")
    print("=" * 100)
    print(f"{'b':>2s} | {'|D| GF,FF,GG':>13s} | {'st':>7s} | {'rho_GF':>8s} {'rho_FF':>8s} {'rho_GG':>8s} | {'naive':>8s} {'exact':>8s} | {'GF_th':>8s} {'all-n':>8s}")
    print("-" * 100)
    for b in sorted(PATTERNS):
        pi, e = PATTERNS[b]
        info = analyze_pattern(b, pi, e, verify_random=True, direct_K=2)
        sz = (info["GF"]["size"], info["FF"]["size"], info["GG"]["size"])
        st = (info["GF"]["states"], info["FF"]["states"], info["GG"]["states"])
        rh = (info["GF"]["rho"], info["FF"]["rho"], info["GG"]["rho"])
        naive = math.log(max(sz), b)
        exact = math.log(max(rh), b)
        th_gf = math.log(rh[0], b)
        all_n = 1.0 + 1.0 / (3.0 - th_gf)
        print(f"{b:2d} | {sz[0]:3d},{sz[1]:3d},{sz[2]:3d}   | {st[0]},{st[1]},{st[2]:2d} | {rh[0]:8.4f} {rh[1]:8.4f} {rh[2]:8.4f} | {naive:8.6f} {exact:8.6f} | {th_gf:8.6f} {all_n:8.6f}")

    print("\n" + "=" * 100)
    print("PART 2: OVERLAP-OPTIMIZED CHAMPIONS ACROSS b = 3..20 (FAM-161, BND-36)")
    print("=" * 100)
    print(f"{'b':>2s} | {'tag':22s} | {'|D| GF,FF,GG':>11s} | {'st':>7s} | {'rho_max':>8s} {'rho/b^2':>7s} | {'naive':>8s} {'exact':>8s} {'all-n':>8s} | {'D_2':>3s}")
    print("-" * 108)
    champ_info = {}
    for b in sorted(OVERLAP_CHAMPIONS):
        tag, pi, e = OVERLAP_CHAMPIONS[b]
        info = analyze_pattern(b, pi, e, verify_random=True, direct_K=2)
        champ_info[b] = info
        sz = (info["GF"]["size"], info["FF"]["size"], info["GG"]["size"])
        st = (info["GF"]["states"], info["FF"]["states"], info["GG"]["states"])
        rh = (info["GF"]["rho"], info["FF"]["rho"], info["GG"]["rho"])
        rmax = max(rh)
        naive = math.log(max(sz), b)
        exact = math.log(rmax, b)
        th_gf = math.log(rh[0], b)
        all_n = 1.0 + 1.0 / (3.0 - th_gf)
        d2 = pair_defect_q(build_perm(b, 1, pi, e), 2)
        print(f"{b:2d} | {tag:22s} | {sz[0]:3d},{sz[1]:3d},{sz[2]:3d} | {st[0]},{st[1]},{st[2]:2d} | {rmax:8.4f} {rmax/(b*b):7.4f} | {naive:8.6f} {exact:8.6f} {all_n:8.6f} | {d2:3d}")

    print("\nChampion recurrences & patterns for overlap-optimized designs (b = 6, 7, 8, 9, 10, 12):")
    for b in (6, 7, 8, 9, 10, 12):
        tag, pi, e = OVERLAP_CHAMPIONS[b]
        info = champ_info[b]
        print(f"  b={b:2d} ({tag}): pi={pi}, e={e}")
        for k in ("GF", "FF", "GG"):
            d = info[k]
            print(f"       {k}: |D|={d['size']:3d}, st={d['states']}, rho={d['rho']:.6f}, rec: a_K = {fmt_rec(d['rec'])}")

    print("\n" + "=" * 100)
    print("PART 3: EXACT FINITE-n COUNTS (#34 AND ODD PROBLEM 2v+1) VS AUTOMATON BOUND")
    print("=" * 100)
    print(f"{'case':16s} {'b':>2s} {'k':>1s} {'n':>5s} | {'S_34':>7s} {'S_odd':>7s} | {'auto_bd':>8s} {'S34/bd':>7s} {'Sodd/bd':>7s}")
    print("-" * 80)
    finite_cases = [
        ("PATTERNS[3]",  3, 1, PATTERNS[3][0], PATTERNS[3][1]),
        ("PATTERNS[3]",  3, 2, PATTERNS[3][0], PATTERNS[3][1]),
        ("PATTERNS[3]",  3, 3, PATTERNS[3][0], PATTERNS[3][1]),
        ("PATTERNS[3]",  3, 4, PATTERNS[3][0], PATTERNS[3][1]),
        ("digit_ov6",    6, 1, OVERLAP_CHAMPIONS[6][1], OVERLAP_CHAMPIONS[6][2]),
        ("digit_ov6",    6, 2, OVERLAP_CHAMPIONS[6][1], OVERLAP_CHAMPIONS[6][2]),
        ("digit_ov6",    6, 3, OVERLAP_CHAMPIONS[6][1], OVERLAP_CHAMPIONS[6][2]),
        ("digit_ov8",    8, 1, OVERLAP_CHAMPIONS[8][1], OVERLAP_CHAMPIONS[8][2]),
        ("digit_ov8",    8, 2, OVERLAP_CHAMPIONS[8][1], OVERLAP_CHAMPIONS[8][2]),
        ("digit_ov8",    8, 3, OVERLAP_CHAMPIONS[8][1], OVERLAP_CHAMPIONS[8][2]),
        ("digit_ov10",  10, 1, OVERLAP_CHAMPIONS[10][1], OVERLAP_CHAMPIONS[10][2]),
        ("digit_ov10",  10, 2, OVERLAP_CHAMPIONS[10][1], OVERLAP_CHAMPIONS[10][2]),
        ("digit_ov12",  12, 1, OVERLAP_CHAMPIONS[12][1], OVERLAP_CHAMPIONS[12][2]),
        ("digit_ov12",  12, 2, OVERLAP_CHAMPIONS[12][1], OVERLAP_CHAMPIONS[12][2]),
        ("PATTERNS[14]",14, 1, PATTERNS[14][0], PATTERNS[14][1]),
        ("PATTERNS[14]",14, 2, PATTERNS[14][0], PATTERNS[14][1]),
    ]
    for nm, b, k, pi, e in finite_cases:
        arr = build_perm(b, k, pi, e)
        n = len(arr)
        assert n == 2 * (b ** k) and sorted(arr) == list(range(1, n + 1))
        s34 = count_distinct_sums(arr)
        sodd = count_distinct_sums([2 * v + 1 for v in arr])
        info = analyze_pattern(b, pi, e, verify_random=False, direct_K=0)
        bd = (info["FF"]["seq"][k] - 1) // 2 + (info["GG"]["seq"][k] - 1) // 2 + info["GF"]["seq"][k] + n
        assert s34 <= bd and sodd <= bd, f"Bound failed on {nm} k={k}: {s34}, {sodd} > {bd}"
        print(f"{nm:16s} {b:2d} {k:1d} {n:5d} | {s34:7d} {sodd:7d} | {bd:8d} {s34/bd:7.4f} {sodd/bd:7.4f}")

    print("\n" + "=" * 100)
    print("PART 4: ALL-n MIXED-BASE TIGHTENING (|P_k(GF)|*M^2 + r*n => O(n^{1.80858}) FOR EVERY n >= 1)")
    print("=" * 100)
    # Check unconditional mixed-base + r-padding bound across PATTERNS[14], digit_ov12, digit_ov8
    # Bound: |P_k(GF)| * M^2 + ((|P_k(FF)| * (2M - 1) - 1)//2) + ((|P_k(GG)| * (2M - 1) - 1)//2) + 2*b^k*M + r*n
    mixed_checks = [
        ("PATTERNS[3]",  3, 2, 5, 0, PATTERNS[3][0], PATTERNS[3][1]),
        ("PATTERNS[3]",  3, 2, 5, 7, PATTERNS[3][0], PATTERNS[3][1]),
        ("digit_ov8",    8, 1, 6, 0, OVERLAP_CHAMPIONS[8][1], OVERLAP_CHAMPIONS[8][2]),
        ("digit_ov8",    8, 1, 6, 9, OVERLAP_CHAMPIONS[8][1], OVERLAP_CHAMPIONS[8][2]),
        ("digit_ov8",    8, 2, 3, 0, OVERLAP_CHAMPIONS[8][1], OVERLAP_CHAMPIONS[8][2]),
        ("digit_ov8",    8, 2, 3, 5, OVERLAP_CHAMPIONS[8][1], OVERLAP_CHAMPIONS[8][2]),
        ("digit_ov12",  12, 1, 7, 0, OVERLAP_CHAMPIONS[12][1], OVERLAP_CHAMPIONS[12][2]),
        ("digit_ov12",  12, 1, 7, 11, OVERLAP_CHAMPIONS[12][1], OVERLAP_CHAMPIONS[12][2]),
        ("PATTERNS[14]",14, 1, 8, 0, PATTERNS[14][0], PATTERNS[14][1]),
        ("PATTERNS[14]",14, 1, 8, 13, PATTERNS[14][0], PATTERNS[14][1]),
    ]
    print(f"{'case':14s} {'b':>2s} {'k':>1s} {'M':>2s} {'r':>2s} {'n':>4s} | {'S_34':>6s} {'S_odd':>6s} | {'mixed_bd':>8s} | {'status'}")
    print("-" * 76)
    for nm, b, k, M, r, pi, e in mixed_checks:
        arr = build_mixed_base_perm(b, k, M, pi, e, r=r)
        n = len(arr)
        s34 = count_distinct_sums(arr)
        sodd = count_distinct_sums([2 * v + 1 for v in arr])
        info = analyze_pattern(b, pi, e, verify_random=False, direct_K=0)
        pk_gf = info["GF"]["seq"][k]
        pk_ff = info["FF"]["seq"][k]
        pk_gg = info["GG"]["seq"][k]
        mbd = pk_gf * M * M + (pk_ff * (2 * M - 1) - 1) // 2 + (pk_gg * (2 * M - 1) - 1) // 2 + 2 * (b ** k) * M + r * n
        assert s34 <= mbd and sodd <= mbd, f"Mixed bound failed: {s34}, {sodd} > {mbd}"
        print(f"{nm:14s} {b:2d} {k:1d} {M:2d} {r:2d} {n:4d} | {s34:6d} {sodd:6d} | {mbd:8d} | OK")

    # Consecutive integer sweep n = 20..120 with PATTERNS[3] (k=1..2)
    pi3, e3 = PATTERNS[3]
    info3 = analyze_pattern(3, pi3, e3, verify_random=False, direct_K=0)
    for n in range(20, 121):
        k = 2 if n >= 36 else 1
        B = 3 ** k
        M = n // (2 * B)
        r = n - 2 * B * M
        arr = build_mixed_base_perm(3, k, M, pi3, e3, r=r)
        s34 = count_distinct_sums(arr)
        sodd = count_distinct_sums([2 * v + 1 for v in arr])
        mbd = (info3["GF"]["seq"][k] * M * M
               + (info3["FF"]["seq"][k] * (2 * M - 1) - 1) // 2
               + (info3["GG"]["seq"][k] * (2 * M - 1) - 1) // 2
               + 2 * B * M + r * n)
        assert s34 <= mbd and sodd <= mbd
    print("Consecutive all-n check (n = 20..120, #34 and 2v+1, PATTERNS[3]): 101/101 OK")
    print("Tightened all-n exponent (1 + 1/(3 - theta_GF)):")
    for nm, b, pi, e in [
        ("PATTERNS[14] (BND-35)", 14, PATTERNS[14][0], PATTERNS[14][1]),
        ("digit_ov12 (BND-36)",   12, OVERLAP_CHAMPIONS[12][1], OVERLAP_CHAMPIONS[12][2]),
        ("digit_ov8 (2-state)",    8, OVERLAP_CHAMPIONS[8][1], OVERLAP_CHAMPIONS[8][2]),
    ]:
        info = analyze_pattern(b, pi, e, verify_random=False, direct_K=0)
        th_gf = math.log(info["GF"]["rho"], b)
        all_n = 1.0 + 1.0 / (3.0 - th_gf)
        print(f"  {nm:24s}: rho_GF={info['GF']['rho']:8.4f}, theta_GF={th_gf:.6f} => all-n exp = {all_n:.6f} (vs BND-30 1.82499)")

    print("\n" + "=" * 100)
    print("PART 5: EXACT RATIONAL LYAPUNOV CERTIFICATES (MATCHING lean_oe/DigitAutomatonBounds.lean)")
    print("=" * 100)
    lean_targets = [
        ("base3 (CNT-20 end-to-end)",  3, PATTERNS[3][0], PATTERNS[3][1]),
        ("base14_bnd35 (BND-35)",     14, PATTERNS[14][0], PATTERNS[14][1]),
        ("digit_ov8 (2-state)",        8, OVERLAP_CHAMPIONS[8][1], OVERLAP_CHAMPIONS[8][2]),
        ("digit_ov12 (BND-36)",       12, OVERLAP_CHAMPIONS[12][1], OVERLAP_CHAMPIONS[12][2]),
    ]
    for nm, b, pi, e in lean_targets:
        info = analyze_pattern(b, pi, e, verify_random=False, direct_K=0)
        Ps = {}
        print(f"\n[{nm}] b={b}, pi={pi}, e={e}")
        for k in ("FF", "GG", "GF"):
            d = info[k]
            w_int, P, Q, wmin = find_lyapunov_cert(d["mat"], d["rho"], Q=10000)
            Ps[k] = P
            # Double-check all integer Lyapunov inequalities directly
            assert wmin > 0 and w_int[0] <= 2 * wmin
            for j in range(len(w_int)):
                col = sum(w_int[i] * d["mat"][i][j] for i in range(len(w_int)))
                assert Q * col <= P * w_int[j]
            print(f"  {k}: |D|={d['size']:3d} st={d['states']} rho={d['rho']:9.5f} cert P/Q={P}/{Q} w={w_int} w_min={wmin} (w0/wmin={w_int[0]/wmin:.4f} <= 2)")
        P_top = max(Ps.values())
        exact_exp = math.log(max(info[k]["rho"] for k in ("FF", "GG", "GF")), b)
        cert_exp = math.log(P_top / 10000.0, b)
        print(f"  => exact exp = {exact_exp:.6f}, Lean-certified exp = {cert_exp:.6f} (P_top={P_top}, Q=10000)")

    print("\n" + "=" * 100)
    print("PART 6: EXACT LATTICE-CELL LANE CONSTANTS VIA e34cells (MIN-LANES / MIN-DESIGN)")
    print("=" * 100, flush=True)
    e34_bin = HERE.parent / "rust_cells" / "target" / "release" / "e34cells"
    if e34_bin.exists():
        os.environ.setdefault("CELLS_ENGINE", "c")
        os.environ.setdefault("CELLS_ENGINE_BIN", str(e34_bin))
    import multiprocessing as mp  # noqa: E402
    from cells_lanes import Design, run as cells_run  # noqa: E402
    from digit_lanes import digit_lane_design  # noqa: E402

    lane_checks = [
        ("digit_ov8",   8, 1, OVERLAP_CHAMPIONS[8][1],  OVERLAP_CHAMPIONS[8][2]),
        ("digit_ov8",   8, 2, OVERLAP_CHAMPIONS[8][1],  OVERLAP_CHAMPIONS[8][2]),
        ("digit_ov12", 12, 1, OVERLAP_CHAMPIONS[12][1], OVERLAP_CHAMPIONS[12][2]),
    ]
    with mp.Pool(min(16, os.cpu_count() or 1)) as pool:
        for nm, b, Kp, pi, e in lane_checks:
            info = analyze_pattern(b, pi, e, verify_random=False, direct_K=0)
            pred = Fr(info["GF"]["seq"][Kp], 4 * (b ** (2 * Kp)))
            bl, ln = digit_lane_design(b, Kp, pi, e)
            n_lanes = 2 * (b ** Kp)
            for odd in (False, True):
                D0 = Design(bl, m0=1, odd=odd, lengths=ln)
                D = Design(bl, m0=2 * D0.L, L=D0.L, odd=odd, tau_min=1, lengths=ln)
                res, _ = cells_run(D, tests=(), classes=range(1), log=lambda s: None, pool=pool)
                exact = res[0]
                assert exact == pred, f"Lattice-cell mismatch on {nm} Kp={Kp} odd={odd}: {exact} != {pred}"
                prob = "odd" if odd else "#34"
                print(f"  {nm:10s} Kp={Kp} ({n_lanes:3d} lanes, {prob}): exact={str(exact):>7s} ({float(exact):.6f}) == a_{Kp}/(4*{b}^{2*Kp})={pred} [OK]", flush=True)

    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()

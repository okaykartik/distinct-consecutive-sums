#!/usr/bin/env python3
"""
Portable stdlib-only audit script for Package C:
  1. Mod-3 intra-parity collapse (`2v + 1` vs `2v + 3` with `I == 0`):
     - `mod3ClusterRightPerm m` (`increasing + q3_val_cluster-right` on `S_{3m}`):
       IsPerm, `I_{2,1} = I_{2,3} = 0`, exact mod-12 prefix residues `{0,5,11,9}`,
       zero runs `≡ 2 (mod 6)`, `12 * S_{2,3} <= 5 n^2 + 48 n`, exact `2v+1`
       multiplication-table and `X^2 - 2Y^2` norm-form factorizations, and
       finite-n `0.0849` gap at `m = 128 (n = 384)`.
     - `oddFirstCollapsePerm h` on `S_{24h}`:
       IsPerm, `I_{2,1} = I_{2,3} = 0`, `|R_e(2v+3)| <= 504 h + 17`,
       `144 * S_{2,3} <= 31 n^2 + 3222 n`, all 7 pairwise-disjoint injective
       `2v+1` bands (`33 n^2 <= 144 * S_{2,1} + 792 n`), and unconditional
       asymptotic gap `72 * S_{2,3} + n^2 <= 72 * S_{2,1} + 2007 n`.
  2. Q2 Empirical sharpness audit of `InCurvedNon53Corner` & `InNearInjCurvedCorner`:
     - Independent verification of saved SA permutations (`sa_mincoll`, `sa_minI`,
       `sa_minexc` at `n = 48, 96, 192`) against the exact `CurvedMacroShape`
       Fourier window and `parityDefect > n / 500`.
  3. Q4 Exact `2 x 2` cross-wing odd-even / same-parity / total / signed transpose
     identities and `I_hi` / `L^2` / `exc_hi` bridge inequalities across
     `fstar_rand`, `mountain`, `piKiller`, `SA_mincoll`, and `SA_minI`.

Run with: `python3 -I mod3_collapse_and_corner_audit_check.py`
"""

import math
import os
import random
from collections import Counter
from pathlib import Path

ALPHA = 4.0 * 64.0 * 2048.0 * 3.816632135e-6  # exact CurvedShapeReduction.lean phase constant


def is_perm(n, perm):
    return len(perm) == n and sorted(perm) == list(range(1, n + 1))


def prefix_sums(seq):
    P = [0] * (len(seq) + 1)
    acc = 0
    for i, v in enumerate(seq):
        acc += v
        P[i + 1] = acc
    return P


def run_stats(seq):
    """Exact odd-length, even-length, overlap, and upper-half statistics."""
    n = len(seq)
    P = prefix_sums(seq)
    T = P[n]
    cnt_o = Counter()
    cnt_e = Counter()
    for i in range(n):
        pi = P[i]
        for j in range(i + 1, n + 1):
            s = P[j] - pi
            if (j - i) & 1:
                cnt_o[s] += 1
            else:
                cnt_e[s] += 1
    Ro = len(cnt_o)
    Re = len(cnt_e)
    keys_o = set(cnt_o.keys())
    keys_e = set(cnt_e.keys())
    I_all = len(keys_o & keys_e)
    S = Ro + Re - I_all
    assert S == len(keys_o | keys_e)

    coll_o_hi = sum(c - 1 for s, c in cnt_o.items() if 2 * s >= T)
    coll_e_hi = sum(c - 1 for s, c in cnt_e.items() if 2 * s >= T)
    I_hi = sum(1 for s in (keys_o & keys_e) if 2 * s >= T)
    exc_hi = coll_o_hi + coll_e_hi + I_hi
    return {
        "n": n, "T": T, "S": S, "Ro": Ro, "Re": Re, "I": I_all,
        "coll_o_hi": coll_o_hi, "coll_e_hi": coll_e_hi,
        "I_hi": I_hi, "exc_hi": exc_hi,
        "cnt_o": cnt_o, "cnt_e": cnt_e, "P": P,
    }


# ---------------------------------------------------------------------------
# Part 1A: mod3ClusterRightPerm m (`increasing + q3_val_cluster-right`)
# ---------------------------------------------------------------------------

def mod3_cluster_right_perm(m):
    return [3 * (i // 2) + (i % 2) + 1 if i < 2 * m else 3 * (i - 2 * m + 1)
            for i in range(3 * m)]


def verify_part1a():
    print("=== PART 1A: mod3ClusterRightPerm m (increasing + q3_val_cluster-right) ===")
    for m in (16, 32, 64, 128):
        n = 3 * m
        pi = mod3_cluster_right_perm(m)
        assert is_perm(n, pi), f"Not a perm at m={m}"

        seq1 = [2 * v + 1 for v in pi]
        seq3 = [2 * v + 3 for v in pi]
        st1 = run_stats(seq1)
        st3 = run_stats(seq3)

        assert st1["I"] == 0 and st3["I"] == 0, "Expected I == 0 for 2v+1 and 2v+3"
        assert st1["S"] == st1["Ro"] + st1["Re"]
        assert st3["S"] == st3["Ro"] + st3["Re"]

        # Exact mod-12 prefix residue law in 2v+3
        P3 = st3["P"]
        for k in range(m + 1):
            assert P3[2 * k] % 12 == 0
            if k < m:
                assert P3[2 * k + 1] % 12 == (5 if k % 2 == 0 else 11)
        for r in range(m + 1):
            assert P3[2 * m + r] % 12 == (0 if r % 2 == 0 else 9)
        for s in set(st3["cnt_o"]) | set(st3["cnt_e"]):
            assert s % 6 != 2 and s % 12 not in (2, 8), f"Unexpected run s={s} mod 12"

        # Theorem mod3ClusterRight_2v3_upper
        assert 12 * st3["S"] <= 5 * n * n + 48 * n

        # Exact quadratic factorization identities in 2v+1 (for m <= 32 exhaustive)
        if m <= 32:
            P1 = st1["P"]
            for a in range(m + 1):
                for b in range(a + 1, m + 1):
                    assert P1[2 * b] - P1[2 * a] == (b - a) * (6 * (b + a) + 2)
            for r1 in range(m + 1):
                for r2 in range(r1 + 1, m + 1):
                    assert P1[2 * m + r2] - P1[2 * m + r1] == (r2 - r1) * (3 * (r2 + r1) + 4)
            for a in range(m + 1):
                for r in range(m + 1):
                    lhs = 12 * (P1[2 * m + r] - P1[2 * a]) + 14
                    rhs = 12 * (6 * m * m + 2 * m) + (6 * r + 4) ** 2 - 2 * (6 * a + 1) ** 2
                    assert lhs == rhs

        r1 = st1["S"] / (n * n)
        r3 = st3["S"] / (n * n)
        print(f"  m={m:3d} (n={n:3d}): 2v+1={r1:.5f} (Ro={st1['Ro']/n**2:.4f}, Re={st1['Re']/n**2:.4f}), "
              f"2v+3={r3:.5f} (Ro={st3['Ro']/n**2:.4f}, Re={st3['Re']/n**2:.4f}), "
              f"delta={r1-r3:+.5f}, I=0 OK")
        if m == 128:
            assert abs(r1 - 0.33672) < 1e-4
            assert abs(r3 - 0.25185) < 1e-4
            assert abs((r1 - r3) - 0.08487) < 1e-4


# ---------------------------------------------------------------------------
# Part 1B: oddFirstCollapsePerm h (`S_{24h}`, unconditional Omega(n^2) gap)
# ---------------------------------------------------------------------------

def odd_first_collapse_perm(h):
    n = 24 * h
    pi = []
    for i in range(n):
        p, q = i // 2, i % 2
        if i < 12 * h - 2:
            pi.append(2 * p + 1 if q == 0 else 12 * h - 2 - 2 * p)
        elif i < 16 * h - 2:
            r = p - (6 * h - 1)
            pi.append(12 * h + 3 + 6 * r if q == 0 else 24 * h - 6 * r)
        elif i < 20 * h - 2:
            r = p - (8 * h - 1)
            pi.append(12 * h + 5 + 6 * r if q == 0 else 24 * h - 2 - 6 * r)
        elif i < 24 * h - 4:
            r = p - (10 * h - 1)
            pi.append(12 * h + 7 + 6 * r if q == 0 else 24 * h - 4 - 6 * r)
        else:
            pi.append(12 * h - 1 + (i - (24 * h - 4)))
    return pi


def verify_7_bands_2v1(h, st1):
    """Explicitly builds the 7 pairwise-disjoint injective bands from Lean."""
    mL = 6 * h - 1
    H1 = 24 * h
    H3 = 24 * h + 4
    all_sums = set(st1["cnt_o"]) | set(st1["cnt_e"])

    E1 = [(mL - k + 3 * r) * H1 + 8 * r for k in range(mL) for r in range(mL + 1)]
    E2_0 = [(mL - k + 3 * (2 * t + k % 2)) * H3 + (8 * (2 * t + k % 2) + 8)
            for k in range(mL) for t in range(h)]
    E2_2 = [(mL + 6 * h - 1 - k + 3 * (2 * t + (1 - k % 2))) * H3 +
            (16 * h + 8 * (2 * t + (1 - k % 2)) + 16)
            for k in range(mL) for t in range(h)]
    E2_1 = [(mL + 12 * h - 1 - k + 3 * (2 * t + k % 2)) * H3 +
            (8 * h + 8 * (2 * t + k % 2) + 20)
            for k in range(mL) for t in range(h - 1)]
    E2 = E2_0 + E2_2 + E2_1
    O1 = [d * H1 + (4 * (a + d) + 3) for a in range(mL) for d in range(mL - a)]
    O2 = [d * H1 + (H1 - 4 * a - 3) for a in range(mL) for d in range(mL - a)]
    O3 = [(mL - a + 3 * (r0 + 1) - 1) * H1 + (H1 + 8 * (r0 + 1) - 4 * a - 3)
          for r0 in range(mL) for a in range(min(3 * (r0 + 1), mL))]
    O4_2 = [(12 * h - a + 3 * r) * H1 + (16 * h + 20 * r + 11)
            for a in range(mL) for r in range(h)]
    O4_1 = [(18 * h - a + 3 * (h + t)) * H1 + (32 * h + 20 * (h + t) + 15)
            for a in range(mL) for t in range(h - 1)]

    bands = [E1, E2, O1, O2, O3, O4_2, O4_1]
    seen = set()
    for idx, B in enumerate(bands):
        sB = set(B)
        assert len(sB) == len(B), f"Band {idx} not injective at h={h}"
        assert sB <= all_sums, f"Band {idx} not subset of 2v+1 sums at h={h}"
        assert seen.isdisjoint(sB), f"Band {idx} overlaps earlier band at h={h}"
        seen |= sB
    assert len(seen) + 36 * h >= 132 * h * h
    return len(seen)


def verify_part1b():
    print("\n=== PART 1B: oddFirstCollapsePerm h (S_{24h}, Unconditional Omega(n^2) Gap) ===")
    for h in (1, 2, 4, 8, 12):
        n = 24 * h
        pi = odd_first_collapse_perm(h)
        assert is_perm(n, pi), f"Not a perm at h={h}"

        st1 = run_stats([2 * v + 1 for v in pi])
        st3 = run_stats([2 * v + 3 for v in pi])
        assert st1["I"] == 0 and st3["I"] == 0

        # Formal Lean theorems
        assert st3["Re"] <= 504 * h + 17
        assert 144 * st3["S"] <= 31 * n * n + 3222 * n
        assert 33 * n * n <= 144 * st1["S"] + 792 * n
        assert 72 * st3["S"] + n * n <= 72 * st1["S"] + 2007 * n

        band_cnt = verify_7_bands_2v1(h, st1) if h >= 2 else 0
        r1 = st1["S"] / (n * n)
        r3 = st3["S"] / (n * n)
        print(f"  h={h:2d} (n={n:3d}): 2v+1={r1:.5f} (7-band LB={band_cnt/n**2:.4f}), "
              f"2v+3={r3:.5f} (Re={st3['Re']:4d} <= {504*h+17}), "
              f"delta={r1-r3:+.5f}, all Lean bounds OK")


# ---------------------------------------------------------------------------
# Part 2A: Q2 Verification of Saved SA Permutations inside InCurvedNon53Corner
# ---------------------------------------------------------------------------

def curved_macro_metrics(pi):
    n = len(pi)
    P = prefix_sums(pi)
    T = P[n]
    re1 = im1 = re2 = 0.0
    for k in range(n + 1):
        x = (2.0 * P[k] - T) / T
        re1 += math.cos(ALPHA * x)
        im1 += math.sin(ALPHA * x)
        re2 += math.cos(2.0 * ALPHA * x)
    re1 /= n
    im1 /= n
    re2 /= n
    # Exact parityDefect from CurvedShapeReduction.lean:
    # pd[c] = #{i < n : pi[i] % 2 == 0 and P[i] % 2 == c}
    pd0 = sum(1 for i, v in enumerate(pi) if (v & 1) == 0 and (P[i] & 1) == 0)
    pd1 = sum(1 for i, v in enumerate(pi) if (v & 1) == 0 and (P[i] & 1) == 1)
    in_macro = (0.145 <= re1 <= 0.295) and (abs(im1) <= 0.117) and (-0.597 <= re2 <= -0.186)
    in_non53 = in_macro and (500 * pd0 > n) and (500 * pd1 > n)
    return re1, im1, re2, pd0, pd1, in_non53


EMBEDDED_SA_WITNESSES = {
    'sa_mincoll_n48': [22, 3, 8, 20, 13, 33, 11, 17, 44, 14, 28, 31, 46, 12, 47, 42, 48, 21, 40, 29, 39, 19, 10, 9, 26, 34, 38, 27, 35, 36, 45, 24, 43, 37, 32, 23, 41, 16, 15, 4, 30, 7, 25, 5, 2, 18, 6, 1],
    'sa_minI_n48': [6, 24, 5, 15, 8, 33, 14, 23, 18, 4, 35, 26, 37, 39, 20, 44, 42, 28, 48, 30, 21, 17, 12, 41, 32, 47, 46, 13, 34, 45, 22, 27, 7, 43, 31, 40, 36, 38, 11, 19, 10, 3, 29, 2, 25, 16, 9, 1],
    'sa_minexc_n48': [3, 5, 11, 9, 4, 7, 32, 17, 33, 30, 1, 31, 38, 42, 36, 48, 41, 39, 37, 43, 10, 13, 29, 20, 8, 25, 45, 47, 28, 27, 44, 46, 24, 21, 35, 18, 15, 40, 34, 26, 23, 12, 6, 16, 22, 2, 19, 14],
    'sa_mincoll_n96': [14, 17, 23, 28, 50, 9, 38, 5, 60, 36, 11, 81, 21, 48, 71, 54, 67, 2, 57, 73, 75, 59, 79, 96, 94, 84, 39, 43, 93, 89, 56, 74, 88, 90, 72, 86, 77, 62, 47, 65, 18, 49, 52, 37, 58, 40, 82, 53, 83, 95, 12, 44, 87, 92, 78, 51, 20, 85, 64, 68, 76, 45, 70, 35, 66, 10, 46, 27, 63, 69, 91, 42, 3, 32, 34, 55, 80, 19, 4, 24, 7, 31, 26, 22, 61, 29, 25, 16, 6, 33, 8, 1, 15, 13, 30, 41],
    'sa_minI_n96': [10, 6, 28, 25, 14, 33, 30, 18, 55, 2, 1, 3, 16, 20, 12, 54, 4, 50, 17, 35, 36, 11, 47, 66, 64, 65, 48, 96, 85, 21, 82, 76, 90, 24, 75, 67, 58, 91, 39, 77, 62, 83, 63, 84, 69, 72, 49, 74, 60, 19, 22, 44, 15, 40, 57, 56, 78, 86, 79, 73, 61, 37, 42, 80, 94, 92, 93, 51, 71, 89, 59, 68, 53, 81, 87, 31, 95, 41, 8, 7, 88, 38, 5, 27, 29, 70, 43, 13, 45, 52, 46, 32, 9, 34, 26, 23],
    'sa_minexc_n96': [1, 2, 7, 20, 12, 5, 34, 49, 8, 21, 66, 32, 10, 17, 24, 57, 31, 69, 16, 55, 4, 18, 25, 9, 46, 38, 75, 43, 96, 45, 27, 84, 56, 77, 47, 63, 81, 90, 48, 72, 41, 88, 79, 40, 73, 74, 28, 65, 64, 14, 42, 51, 26, 35, 29, 33, 61, 76, 50, 83, 68, 82, 78, 86, 91, 93, 67, 87, 85, 53, 95, 39, 62, 92, 94, 52, 80, 58, 22, 36, 89, 54, 70, 60, 59, 44, 6, 23, 30, 71, 15, 37, 13, 3, 11, 19],
    'sa_mincoll_n192': [8, 27, 45, 40, 52, 16, 18, 22, 58, 136, 6, 21, 47, 14, 108, 55, 89, 157, 53, 3, 32, 1, 35, 17, 68, 121, 111, 12, 99, 13, 28, 107, 60, 80, 118, 175, 49, 102, 9, 79, 36, 124, 100, 90, 64, 149, 156, 122, 26, 184, 82, 144, 29, 148, 20, 54, 134, 7, 165, 25, 98, 177, 173, 84, 130, 142, 135, 168, 182, 126, 65, 163, 86, 92, 113, 192, 119, 171, 85, 81, 106, 155, 160, 137, 129, 181, 123, 96, 152, 169, 178, 70, 48, 125, 78, 166, 75, 138, 39, 115, 2, 57, 101, 127, 105, 109, 191, 154, 179, 161, 66, 103, 186, 146, 132, 153, 188, 140, 145, 95, 183, 67, 150, 185, 174, 110, 180, 87, 189, 158, 172, 72, 164, 128, 77, 170, 151, 133, 159, 50, 120, 139, 147, 114, 190, 73, 131, 187, 88, 116, 76, 117, 63, 167, 83, 176, 162, 42, 11, 69, 62, 44, 141, 91, 24, 43, 34, 74, 143, 41, 94, 93, 30, 38, 31, 71, 37, 97, 104, 15, 5, 46, 51, 33, 61, 10, 112, 59, 19, 4, 56, 23],
    'sa_minI_n192': [100, 96, 2, 95, 3, 94, 4, 93, 5, 92, 6, 91, 7, 90, 8, 89, 9, 88, 10, 87, 11, 86, 12, 85, 13, 84, 14, 83, 15, 82, 16, 81, 17, 80, 18, 79, 19, 78, 20, 77, 21, 76, 22, 75, 23, 74, 24, 73, 97, 192, 1, 189, 103, 186, 106, 183, 109, 180, 112, 177, 115, 174, 118, 171, 121, 168, 124, 165, 127, 162, 130, 159, 133, 150, 136, 153, 139, 156, 142, 147, 98, 191, 101, 188, 104, 185, 107, 182, 110, 179, 125, 176, 116, 173, 119, 137, 122, 167, 113, 164, 128, 161, 131, 158, 134, 155, 170, 152, 140, 149, 143, 146, 99, 190, 102, 117, 105, 184, 108, 181, 111, 178, 114, 175, 187, 172, 120, 169, 123, 166, 126, 163, 129, 160, 132, 157, 135, 154, 138, 151, 141, 148, 144, 145, 49, 48, 50, 47, 51, 46, 52, 45, 53, 44, 54, 43, 55, 42, 56, 41, 57, 40, 58, 39, 59, 38, 60, 37, 61, 36, 62, 35, 63, 34, 64, 33, 65, 32, 66, 31, 67, 30, 68, 29, 69, 28, 70, 27, 71, 26, 72, 25],
    'sa_minexc_n192': [45, 79, 46, 125, 35, 51, 32, 22, 58, 17, 61, 56, 111, 105, 6, 153, 40, 92, 36, 2, 20, 54, 140, 159, 43, 29, 7, 96, 154, 143, 59, 62, 21, 110, 66, 72, 155, 63, 158, 151, 118, 88, 129, 128, 171, 103, 135, 188, 99, 67, 167, 172, 163, 134, 130, 107, 133, 70, 90, 11, 186, 138, 146, 182, 141, 149, 145, 166, 169, 180, 122, 178, 181, 156, 131, 157, 189, 132, 187, 113, 142, 91, 98, 116, 80, 27, 94, 86, 76, 13, 50, 106, 4, 95, 42, 81, 124, 161, 184, 71, 139, 162, 119, 127, 136, 170, 160, 192, 137, 190, 75, 82, 126, 175, 173, 177, 191, 144, 185, 123, 100, 109, 117, 114, 179, 164, 31, 115, 64, 97, 28, 152, 89, 150, 165, 176, 101, 183, 121, 120, 147, 19, 104, 102, 23, 69, 77, 55, 168, 112, 83, 24, 53, 78, 148, 14, 174, 93, 33, 108, 74, 65, 87, 52, 5, 25, 84, 39, 34, 1, 10, 8, 47, 57, 73, 9, 68, 60, 38, 12, 48, 37, 26, 16, 18, 41, 85, 15, 44, 30, 3, 49],
}

def verify_part2a():
    print("\n=== PART 2A: Q2 Independent Audit of Saved SA Permutations (InCurvedNon53Corner) ===")
    thr = 4.0 / 9500.0
    found = 0
    for n in (48, 96, 192):
        for tag in ("mincoll", "minI", "minexc"):
            key = f"sa_{tag}_n{n}"
            pi = EMBEDDED_SA_WITNESSES[key]
            assert is_perm(n, pi), f"{key}: not a valid permutation"
            re1, im1, re2, pd0, pd1, in_non53 = curved_macro_metrics(pi)
            assert in_non53, f"{key}: outside InCurvedNon53Corner (re1={re1}, im1={im1}, re2={re2}, pd=({pd0},{pd1}))"
            st = run_stats(pi)
            coll_n2 = (st["coll_o_hi"] + st["coll_e_hi"]) / (n * n)
            I_n2 = st["I_hi"] / (n * n)
            exc_n2 = st["exc_hi"] / (n * n)
            assert coll_n2 > 10.0 * thr, f"{key}: unexpectedly near corner threshold"
            print(f"  {key:20s}: S/n^2={st['S']/n**2:.4f}, coll/n^2={coll_n2:.5f} ({coll_n2/thr:4.1f}x thr), "
                  f"I_hi/n^2={I_n2:.5f}, exc/n^2={exc_n2:.5f}, re1={re1:+.4f}, re2={re2:+.4f}, pd=({pd0},{pd1}) OK")
            found += 1
    assert found == 9, f"Expected 9 embedded SA witnesses, got {found}"


# ---------------------------------------------------------------------------
# Part 2B: Q4 Exact 2 x 2 Cross-Wing Transpose Identities & Bridge Bounds
# ---------------------------------------------------------------------------

def gen_fstar_rand(n, seed=12345):
    rng = random.Random(seed)
    vals = list(range(1, n + 1))
    left_v = [v for v in vals if v <= n // 2]
    right_v = [v for v in vals if v > n // 2]
    L_half = left_v[0::2]
    R_half = left_v[1::2]
    rng.shuffle(L_half)
    rng.shuffle(R_half)
    rng.shuffle(right_v)
    return L_half + right_v + R_half


def gen_mountain(n):
    odds = list(range(1, n + 1, 2))
    evens = list(range(n if n % 2 == 0 else n - 1, 0, -2))
    return odds + evens


def gen_pi_killer(k):
    """Exact piKiller(k) on n = 24k + 2 from OddEvenOverlapAndJointCeiling.lean."""
    n = 24 * k + 2
    pi = []
    for t in range(3 * k):
        pi.append(t + 1)
        pi.append(12 * k - t)
    for c in range(3):
        for j in range(c, 6 * k + 1, 3):
            pi.append(12 * k + 1 + j)
            pi.append(24 * k + 2 - j)
    for t in range(3 * k):
        pi.append(6 * k + 1 + t)
        pi.append(6 * k - t)
    assert is_perm(n, pi)
    return pi


def verify_cross_wing(name, pi, L, R):
    n = len(pi)
    st = run_stats(pi)
    P = st["P"]
    T = st["T"]
    assert 1 <= L <= R <= n

    No = Counter()
    Ne = Counter()
    for i in range(L):
        for j in range(R, n + 1):
            u = P[j] - P[i]
            if (j - i) & 1:
                No[u] += 1
            else:
                Ne[u] += 1

    woL, weL = Counter(), Counter()
    for i1 in range(L):
        for i2 in range(i1 + 1, L):
            s = P[i2] - P[i1]
            if (i2 - i1) & 1:
                woL[s] += 1
            else:
                weL[s] += 1

    woR, weR = Counter(), Counter()
    for j1 in range(R, n + 1):
        for j2 in range(j1 + 1, n + 1):
            s = P[j2] - P[j1]
            if (j2 - j1) & 1:
                woR[s] += 1
            else:
                weR[s] += 1

    all_u = set(No) | set(Ne)
    all_s = set(woL) | set(weL) | set(woR) | set(weR)

    # 1. Odd-Even transpose
    lhs_oe = sum(No[u] * Ne[u] for u in all_u)
    rhs_oe = sum(woL[s] * weR[s] + weL[s] * woR[s] for s in all_s)
    assert lhs_oe == rhs_oe, f"{name}: OE transpose mismatch {lhs_oe} != {rhs_oe}"

    # 2. Same-Parity L^2 transpose
    lhs_sp = sum(No[u] * (No[u] - 1) + Ne[u] * (Ne[u] - 1) for u in all_u)
    rhs_sp = 2 * sum(woL[s] * woR[s] + weL[s] * weR[s] for s in all_s)
    assert lhs_sp == rhs_sp, f"{name}: Same-Parity transpose mismatch"

    # 3. Total-Energy transpose
    lhs_tot = sum((No[u] + Ne[u]) * (No[u] + Ne[u] - 1) for u in all_u)
    rhs_tot = 2 * sum((woL[s] + weL[s]) * (woR[s] + weR[s]) for s in all_s)
    assert lhs_tot == rhs_tot, f"{name}: Total-Energy transpose mismatch"

    # 4. Signed Parity-Excess transpose
    lhs_sgn = sum((No[u] - Ne[u]) ** 2 - (No[u] + Ne[u]) for u in all_u)
    rhs_sgn = 2 * sum((woL[s] - weL[s]) * (woR[s] - weR[s]) for s in all_s)
    assert lhs_sgn == rhs_sgn, f"{name}: Signed transpose mismatch"

    # 5. Upper-half bridge theorems (whenever gap >= T/2)
    if 2 * (P[R] - P[L - 1]) >= T:
        Mo = max(No.values(), default=0)
        Me = max(Ne.values(), default=0)
        Mtot = max((No[u] + Ne[u] for u in all_u), default=0)
        assert rhs_oe <= Mo * Me * st["I_hi"]
        l2_hi = sum(
            (st["cnt_o"][s] - 1) ** 2 for s in st["cnt_o"] if 2 * s >= T
        ) + sum(
            (st["cnt_e"][s] - 1) ** 2 for s in st["cnt_e"] if 2 * s >= T
        )
        assert 2 * rhs_oe <= 2 * st["I_hi"] + 2 * (st["coll_o_hi"] + st["coll_e_hi"]) + l2_hi
        assert rhs_tot <= Mtot * st["exc_hi"]

    return lhs_oe, lhs_sp, st["I_hi"], max((No[u] + Ne[u] for u in all_u), default=0)


def verify_part2b():
    print("\n=== PART 2B: Q4 Exact 2x2 Cross-Wing Transpose & Bridge Identities ===")
    cases = [
        ("fstar_rand(96)", gen_fstar_rand(96), 24, 72),
        ("mountain(96)", gen_mountain(96), 24, 72),
        ("piKiller(98, qtr)", gen_pi_killer(4), 24, 74),
        ("piKiller(98, hi)", gen_pi_killer(4), 32, 66),
    ]
    for tag, n in (("mincoll", 96), ("minI", 96), ("minI", 192)):
        pi = EMBEDDED_SA_WITNESSES[f"sa_{tag}_n{n}"]
        cases.append((f"SA_{tag}({n}, qtr)", pi, n // 4, 3 * n // 4))

    for name, pi, L, R in cases:
        oe, sp, Ihi, Mtot = verify_cross_wing(name, pi, L, R)
        ratio = oe / Ihi if Ihi > 0 else float("inf")
        print(f"  {name:20s}: OE={oe:5d}, SP_L2={sp:6d}, I_hi={Ihi:4d}, OE/I_hi={ratio:5.2f}, maxN={Mtot:2d}  [4 eqs + 3 bridges OK]")
        if name == "piKiller(98, qtr)" or name == "SA_minI(192, qtr)":
            assert oe == 0, f"Expected literal OE == 0 on {name}, got {oe}"


def main():
    verify_part1a()
    verify_part1b()
    verify_part2a()
    verify_part2b()
    print("\nALL PACKAGE C AUDIT CHECKS PASSED (exit 0).")


if __name__ == "__main__":
    main()

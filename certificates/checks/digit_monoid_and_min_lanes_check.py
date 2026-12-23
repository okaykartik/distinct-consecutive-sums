#!/usr/bin/env python3
"""
Standalone verification script for `lean_oe/DigitMonoidAndMinLanes.lean` and
`synthesis/digit_monoid_and_min_lanes.md` (run with `python3 -I`).

Verifies four parts with zero external or `/tmp` dependencies:
  Part 1: `ValidPattern` tensor-product monoid closure, strict associativity,
          exact 2-periodic and p-periodic alternating-level collapse (`METH-108`),
          right-ideal q-colour / `5:3` (`FixedParityZero`) heredity, non-commutativity
          of finite-k parity vs commutativity of asymptotic spectral radius, and
          exact unification with `digit_lanes.py` mixed-radix lane designs.
  Part 2: Single-level and multi-level `triSqrt` (`16/9`) planar bichromatic floors
          for both `(FF, GF)` and `(GG, GF)`.
  Part 3: Explicit quantitative `MIN-LANES` balanced floors settling `METH-93 (3)`
          (`>= 1/(2 N^2)` for all 1-block and multi-block balanced N-lane designs,
          `>= 1/N^2` when all blocks have width `k_q <= 2`, and sharp `1/4` at `N = 2`
          settling `N = 2` of `minimum_working_theory.md` §6 (4)) across `#34`, `2v+1`,
          and general affine readings `A0 * v + B0`.
  Part 4: Multi-plateau / counter-sloped `(pi, e)` overlap-automaton audit across
          `b = 6..32` and end-to-end Lyapunov + variable-lane every-n audit of the
          new base-16 global champion `digit_ov16c` (`O(n^{1.763454})`, exact
          `log_{16}((133 + sqrt(17617))/2) ~= 1.76345303`, breaking `BND-36` and `CNT-39`).
"""

import math
import random
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from digit_automaton_search import (  # noqa: E402
    PATTERNS,
    analyze_pattern,
    direct_expand_sizes,
    find_lyapunov_cert,
    pair_defect_q,
)


def direct_count(b: int, D: list[tuple[int, int]], k: int) -> int:
    return direct_expand_sizes(b, D, k)[k]


def check_lyapunov(mat: list[list[int]], w: list[int], P: int, Q: int) -> bool:
    m = len(w)
    if m == 0 or len(mat) != m or any(len(row) != m for row in mat):
        return False
    w_min = w[0] - sum(-a for a in w[1:] if a < 0)
    if w_min <= 0 or w[0] > 2 * w_min:
        return False
    for j in range(m):
        col = sum(w[i] * mat[i][j] for i in range(m))
        if Q * col > P * w[j]:
            return False
    return True

# ---------------------------------------------------------------------------
# Embedded multi-plateau / counter-sloped champions across b = 6..32
# ---------------------------------------------------------------------------

CHAMPIONS_BY_B = {
    6: ([1, 3, 5, 4, 2, 0], [4, 2, 1, 3, 5]),
    7: ([3, 4, 5, 6, 2, 1, 0], [3, 2, 1, 4, 5, 6]),
    8: ([0, 1, 3, 2, 6, 7, 5, 4], [7, 6, 5, 4, 1, 2, 3]),
    9: ([2, 3, 5, 8, 7, 6, 4, 1, 0], [6, 4, 3, 1, 2, 5, 7, 8]),
    10: ([9, 8, 7, 6, 0, 1, 2, 3, 4, 5], [1, 2, 4, 3, 8, 9, 7, 6, 5]),
    11: ([5, 6, 8, 7, 10, 9, 3, 4, 2, 1, 0], [5, 4, 3, 2, 1, 6, 7, 8, 9, 10]),
    12: ([5, 4, 6, 7, 9, 8, 10, 11, 3, 2, 0, 1], [7, 6, 5, 4, 3, 2, 1, 8, 9, 10, 11]),
    13: ([7, 8, 9, 10, 11, 12, 6, 5, 4, 3, 2, 1, 0], [5, 4, 3, 1, 2, 7, 6, 9, 8, 10, 11, 12]),
    14: ([8, 7, 6, 9, 10, 11, 13, 12, 5, 4, 3, 0, 1, 2], [6, 7, 5, 4, 3, 2, 1, 8, 9, 10, 11, 13, 12]),
    15: ([6, 7, 9, 8, 10, 11, 13, 12, 14, 5, 4, 2, 3, 1, 0], [8, 7, 6, 5, 4, 3, 2, 1, 9, 10, 11, 12, 13, 14]),
    16: ([8, 9, 11, 10, 12, 13, 15, 14, 6, 7, 5, 4, 2, 3, 1, 0], [7, 6, 5, 4, 3, 2, 1, 8, 9, 10, 11, 12, 13, 14, 15]),
    17: ([9, 10, 11, 12, 14, 13, 16, 15, 7, 8, 5, 6, 4, 3, 2, 1, 0], [7, 6, 5, 4, 3, 2, 1, 8, 9, 10, 11, 12, 13, 14, 15, 16]),
    18: ([9, 8, 10, 11, 13, 12, 14, 15, 17, 16, 7, 6, 4, 5, 3, 2, 0, 1], [9, 8, 7, 6, 5, 4, 3, 2, 1, 10, 11, 12, 13, 14, 15, 16, 17]),
    19: ([10, 9, 11, 12, 14, 13, 15, 16, 18, 17, 8, 7, 5, 6, 4, 3, 1, 2, 0], [9, 8, 7, 6, 5, 4, 3, 2, 1, 10, 11, 12, 13, 14, 15, 16, 17, 18]),
    20: ([8, 9, 11, 10, 12, 13, 15, 14, 16, 17, 19, 18, 6, 7, 5, 4, 2, 3, 1, 0], [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 12, 13, 14, 15, 16, 17, 18, 19]),
    21: ([11, 12, 13, 14, 15, 16, 18, 17, 20, 19, 9, 10, 7, 8, 5, 6, 4, 3, 2, 1, 0], [9, 8, 7, 6, 5, 4, 3, 2, 1, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]),
    22: ([12, 13, 14, 15, 16, 17, 19, 18, 21, 20, 10, 11, 8, 9, 6, 7, 5, 4, 3, 2, 1, 0], [9, 8, 7, 6, 5, 4, 3, 2, 1, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]),
    23: ([11, 12, 14, 13, 15, 16, 18, 17, 19, 20, 22, 21, 9, 10, 8, 7, 5, 6, 4, 3, 1, 2, 0], [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]),
    24: ([12, 13, 15, 14, 16, 17, 19, 18, 20, 21, 23, 22, 10, 11, 9, 8, 6, 7, 5, 4, 2, 3, 1, 0], [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]),
    25: ([11, 12, 13, 14, 16, 15, 17, 18, 20, 19, 21, 22, 24, 23, 10, 9, 7, 8, 6, 5, 3, 4, 2, 1, 0], [13, 12, 11, 10, 9, 8, 6, 7, 5, 4, 3, 2, 1, 14, 15, 16, 17, 19, 18, 20, 21, 22, 23, 24]),
    26: ([13, 12, 14, 15, 17, 16, 18, 19, 21, 20, 22, 23, 25, 24, 11, 10, 8, 9, 7, 6, 4, 5, 3, 2, 0, 1], [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]),
    27: ([14, 13, 15, 16, 18, 17, 19, 20, 22, 21, 23, 24, 26, 25, 12, 11, 9, 10, 8, 7, 5, 6, 4, 3, 1, 2, 0], [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]),
    28: ([12, 13, 15, 14, 16, 17, 19, 18, 20, 21, 23, 22, 24, 25, 27, 26, 10, 11, 9, 8, 6, 7, 5, 4, 2, 3, 1, 0], [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]),
    29: ([16, 15, 17, 18, 20, 19, 21, 22, 24, 23, 25, 26, 28, 27, 13, 14, 12, 11, 9, 10, 8, 7, 5, 6, 4, 3, 1, 2, 0], [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]),
    30: ([14, 15, 17, 16, 18, 19, 21, 20, 22, 23, 25, 24, 26, 27, 29, 28, 12, 13, 11, 10, 8, 9, 7, 6, 4, 5, 3, 2, 0, 1], [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]),
    31: ([15, 16, 18, 17, 19, 20, 22, 21, 23, 24, 26, 25, 27, 28, 30, 29, 13, 14, 12, 11, 9, 10, 8, 7, 5, 6, 4, 3, 1, 2, 0], [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]),
    32: ([16, 17, 19, 18, 20, 21, 23, 22, 24, 25, 27, 26, 28, 29, 31, 30, 14, 15, 13, 12, 10, 11, 9, 8, 6, 7, 5, 4, 2, 3, 1, 0], [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]),
}

BEST53_EXTRA_BY_B = {
    10: ([4, 5, 6, 7, 9, 8, 2, 3, 1, 0], [5, 4, 3, 2, 1, 6, 7, 8, 9]),
    14: ([6, 7, 9, 8, 10, 11, 13, 12, 5, 4, 2, 3, 1, 0], [7, 6, 5, 4, 3, 2, 1, 8, 9, 10, 11, 12, 13]),
}

FAM161_BASELINE = {
    6: 1.7837075,
    7: 1.7900249,
    8: 1.7666533,
    9: 1.7708111,
    10: 1.7695990,
    11: 1.7812957,
    12: 1.7650130,
    13: 1.7722858,
    14: 1.7677206,
    15: 1.7730756,
    16: 1.7698030,
    18: 1.7740940,
    20: 1.7733848,
}


# ---------------------------------------------------------------------------
# Core combinatorics & digit definitions matching DigitMonoidAndMinLanes.lean
# ---------------------------------------------------------------------------

def is_valid_pattern(b: int, pi: list[int], e: list[int]) -> bool:
    return (
        b >= 2
        and len(pi) == b
        and sorted(pi) == list(range(b))
        and len(e) == b - 1
        and sorted(e) == list(range(1, b))
    )


def tensor_pattern(b1: int, pi1: list[int], e1: list[int],
                   b2: int, pi2: list[int], e2: list[int]) -> tuple[int, list[int], list[int]]:
    B = b1 * b2
    pi = [b2 * pi1[u // b2] + pi2[u % b2] for u in range(B)]
    e = []
    for u in range(B - 1):
        u1, u0 = u // b2, u % b2
        if u0 + 1 < b2:
            e.append(b2 * (b1 - 1 - pi1[u1]) + e2[u0])
        else:
            e.append(b2 * e1[u1])
    return B, pi, e


def digit_val(b: int, k: int, pi: list[int], j: int) -> int:
    if k == 0:
        return 0
    return pi[j % b] + b * digit_val(b, k - 1, pi, j // b)


def y_val(b: int, k: int, pi: list[int], e: list[int], j: int) -> int:
    if k == 0:
        return 1
    if (j + 1) % (b ** k) == 0:
        return 2 * (b ** k)
    if (j % b) + 1 < b:
        return (b ** k) + e[j % b] + b * ((b ** (k - 1)) - 1 - digit_val(b, k - 1, pi, j // b))
    return b * y_val(b, k - 1, pi, e, j // b)


def min_digit_seq(b: int, k: int, pi: list[int], e: list[int]) -> list[int]:
    bk = b ** k
    out = []
    for j in range(bk):
        out.append(1 + digit_val(b, k, pi, j))
        out.append(y_val(b, k, pi, e, j))
    return out


def pair_defect_d(b: int, pi: list[int], e: list[int], d: int) -> int:
    """Exact Lean Nat `E34QColourMoment.pairDefect d (2 * b) (minDigitSeq b 1 pi e)`."""
    arr = min_digit_seq(b, 1, pi, e)
    n = len(arr)
    P = [0]
    for x in arr:
        P.append(P[-1] + x)
    keep_out = sum(1 for i in range(n) if P[i] % d != 0 and arr[i] % d == 0)
    mov_total = sum(1 for i in range(n) if arr[i] % d != 0)
    mov_arr = sum(1 for i in range(n) if P[i] % d != 0 and P[i + 1] % d == 0)
    return 2 * keep_out + max(0, mov_total - 2 * mov_arr)


def pattern_exp(b: int, info: dict) -> float:
    return math.log(max(info["GF"]["rho"], info["FF"]["rho"], info["GG"]["rho"])) / math.log(b)


def periodic_digit_val(pats: list[tuple[int, list[int], list[int]]], j: int) -> int:
    if not pats:
        return 0
    *upper, (b0, pi0, _e0) = pats
    return pi0[j % b0] + b0 * periodic_digit_val(upper, j // b0)


def periodic_prod_base(pats: list[tuple[int, list[int], list[int]]]) -> int:
    p = 1
    for b, _, _ in pats:
        p *= b
    return p


def periodic_y_val(pats: list[tuple[int, list[int], list[int]]], j: int) -> int:
    if not pats:
        return 1
    B = periodic_prod_base(pats)
    if (j + 1) % B == 0:
        return 2 * B
    *upper, (b0, _pi0, e0) = pats
    Bu = periodic_prod_base(upper)
    if (j % b0) + 1 < b0:
        return B + e0[j % b0] + b0 * (Bu - 1 - periodic_digit_val(upper, j // b0))
    return b0 * periodic_y_val(upper, j // b0)


def periodic_min_digit_seq(pats_one_period: list[tuple[int, list[int], list[int]]], k: int) -> list[int]:
    full = pats_one_period * k
    Bk = periodic_prod_base(full)
    out = []
    for j in range(Bk):
        out.append(1 + periodic_digit_val(full, j))
        out.append(periodic_y_val(full, j))
    return out


def distinct_sum_count(seq: list[int], a0: int = 1, b0: int = 0) -> int:
    arr = [a0 * x + b0 for x in seq]
    n = len(arr)
    pref = [0] * (n + 1)
    for i, v in enumerate(arr):
        pref[i + 1] = pref[i] + v
    sums = set()
    for i in range(n):
        pi = pref[i]
        for j in range(i + 1, n + 1):
            sums.add(pref[j] - pi)
    return len(sums)


def is_perm(seq: list[int]) -> bool:
    return sorted(seq) == list(range(1, len(seq) + 1))


def is_fixed_parity_zero(seq: list[int]) -> bool:
    """Exact `E34FiveThreeTuples.FixedParityZero`: ∀ i < n, π(i) % 2 = 0 → P(i) % 2 = 0."""
    p = 0
    for v in seq:
        if (v & 1) == 0 and (p & 1) != 0:
            return False
        p = (p + v) & 1
    return True


def count_blocks(arr: list[int]) -> int:
    if not arr:
        return 0
    blks = 1
    for i in range(1, len(arr)):
        if abs(arr[i] - arr[i - 1]) != 1:
            blks += 1
    return blks


def prime_factor_str(n: int) -> str:
    if n <= 1:
        return "1"
    rem = n
    facs = []
    d = 2
    while d * d <= rem:
        if rem % d == 0:
            c = 0
            while rem % d == 0:
                rem //= d
                c += 1
            facs.append(f"{d}^{c}" if c > 1 else f"{d}")
        d += 1
    if rem > 1:
        facs.append(str(rem))
    return " * ".join(facs)


# ---------------------------------------------------------------------------
# Part 1: Tensor Monoid, Alternating-Level Collapse, 5:3 Heredity & digit_lanes
# ---------------------------------------------------------------------------

def verify_part1() -> None:
    print("=" * 100)
    print("PART 1: ValidPattern Tensor Monoid, Alternating-Level Collapse (METH-108), & 5:3 Heredity")
    print("=" * 100)

    p2 = (2, [0, 1], [1])
    p3 = (3, PATTERNS[3][0], PATTERNS[3][1])
    p4 = (4, PATTERNS[4][0], PATTERNS[4][1])
    p6 = (6, CHAMPIONS_BY_B[6][0], CHAMPIONS_BY_B[6][1])
    p8 = (8, CHAMPIONS_BY_B[8][0], CHAMPIONS_BY_B[8][1])
    p12 = (12, CHAMPIONS_BY_B[12][0], CHAMPIONS_BY_B[12][1])
    p16 = (16, CHAMPIONS_BY_B[16][0], CHAMPIONS_BY_B[16][1])

    # 1.1 Strict associativity: (P2 x P3) x P4 == P2 x (P3 x P4)
    b23, pi23, e23 = tensor_pattern(*p2, *p3)
    b_lhs, pi_lhs, e_lhs = tensor_pattern(b23, pi23, e23, *p4)
    b34, pi34, e34 = tensor_pattern(*p3, *p4)
    b_rhs, pi_rhs, e_rhs = tensor_pattern(*p2, b34, pi34, e34)
    assert (b_lhs, pi_lhs, e_lhs) == (b_rhs, pi_rhs, e_rhs)
    assert is_valid_pattern(b_lhs, pi_lhs, e_lhs)
    print(f"[PASS] Associativity (2 x 3) x 4 == 2 x (3 x 4) (B={b_lhs}, valid=True)")

    # 1.2 2-periodic and 3-periodic alternating-level collapse across base pairs & k=1,2
    pairs = [
        ("3 x 4", p3, p4, [1, 2]),
        ("4 x 3", p4, p3, [1, 2]),
        ("4 x 4", p4, p4, [1, 2]),
        ("2 x 6", p2, p6, [1, 2]),
        ("3 x 8", p3, p8, [1, 2]),
        ("8 x 3", p8, p3, [1, 2]),
        ("3 x 12", p3, p12, [1]),
        ("3 x 16", p3, p16, [1]),
    ]
    for label, pa, pb, ks in pairs:
        B, tpi, te = tensor_pattern(*pa, *pb)
        assert is_valid_pattern(B, tpi, te), f"Invalid tensor pattern for {label}"
        for k in ks:
            seq_alt = periodic_min_digit_seq([pa, pb], k)
            seq_hom = min_digit_seq(B, k, tpi, te)
            assert is_perm(seq_alt), f"alt2 not IsPerm for {label} k={k}"
            assert seq_alt == seq_hom, f"Collapse mismatch for {label} k={k}"
        print(
            f"[PASS] alt2 == minDigitSeq({B}) for {label:<7} (ks={ks}, "
            f"pi_blks={count_blocks(tpi)}, e_blks={count_blocks(te)})"
        )

    for k in (1, 2):
        seq_3per = periodic_min_digit_seq([p2, p3, p4], k)
        seq_fold = min_digit_seq(b_lhs, k, pi_lhs, e_lhs)
        assert is_perm(seq_3per) and seq_3per == seq_fold
    print("[PASS] 3-periodic [(2,P2),(3,P3),(4,P4)] == minDigitSeq(24) for k=1, 2")

    # 1.3 Right-ideal q-colour scaling & non-commutative 5:3 heredity vs commutative exponent
    for label, pa, pb in [("3 x 8", p3, p8), ("3 x 12", p3, p12), ("3 x 16", p3, p16)]:
        b1, pi1, e1 = pa
        b2, pi2, e2 = pb
        B, tpi, te = tensor_pattern(*pa, *pb)
        _, rpi, re = tensor_pattern(*pb, *pa)
        for d in range(2, b2 + 1):
            if b2 % d == 0:
                d_sub = pair_defect_d(b2, pi2, e2, d)
                d_ten = pair_defect_d(B, tpi, te, d)
                assert d_ten == b1 * d_sub, f"Right-scale failed for {label} d={d}"
        seq_lr = min_digit_seq(B, 1, tpi, te)
        seq_rl = min_digit_seq(B, 1, rpi, re)
        assert is_fixed_parity_zero(seq_lr), f"{label} must be FixedParityZero"
        assert not is_fixed_parity_zero(seq_rl), f"reversed {label} should NOT be FixedParityZero"
        info_lr = analyze_pattern(B, tpi, te)
        info_rl = analyze_pattern(B, rpi, re)
        exp_lr = pattern_exp(B, info_lr)
        exp_rl = pattern_exp(B, info_rl)
        assert abs(exp_lr - exp_rl) < 1e-12
        print(
            f"[PASS] Right-ideal 5:3 & spectral symmetry {label}: "
            f"D2({b1}x{b2})={pair_defect_d(B, tpi, te, 2)} (5:3=True) vs "
            f"D2({b2}x{b1})={pair_defect_d(B, rpi, re, 2)} (5:3=False), "
            f"shared theta={exp_lr:.10f}"
        )

    # 1.4 Unification with digit_lanes.py mixed-radix designs: (b^{Kp}, V, Y) x (m+1, id, rev)
    for b, pi_b, e_b in [(3, p3[1], p3[2]), (4, p4[1], p4[2])]:
        for m in (1, 2, 3):
            b2 = m + 1
            id_pi = list(range(b2))
            rev_e = list(range(b2 - 1, 0, -1))
            assert is_valid_pattern(b2, id_pi, rev_e)
            B, tpi, te = tensor_pattern(b, pi_b, e_b, b2, id_pi, rev_e)
            seq_ten = min_digit_seq(B, 1, tpi, te)
            # Build digit_lanes Kp=1 sequence of 2*(m+1) lanes directly
            seq_lanes = []
            for j in range(b):
                v = pi_b[j]
                y = y_val(b, 1, pi_b, e_b, j)
                for t in range(b2):
                    seq_lanes.append(1 + b2 * v + t)
                    if t < m:
                        seq_lanes.append(B + b2 * (b - 1 - v) + (m - t))
                    else:
                        seq_lanes.append(b2 * y)
            assert seq_ten == seq_lanes
    print("[PASS] digit_lanes.py mixed-radix (b, Kp=1, m+1) == (b, pi, e) x (m+1, id, rev)")


# ---------------------------------------------------------------------------
# Part 2: Single-Level & Multi-Level Planar Bichromatic triSqrt (16/9) Floors
# ---------------------------------------------------------------------------

def verify_part2() -> None:
    print("\n" + "=" * 100)
    print("PART 2: Single-Level & Multi-Level Planar Bichromatic triSqrt (16/9) Floors")
    print("=" * 100)

    test_pats = [(2, [0, 1], [1]), (3, PATTERNS[3][0], PATTERNS[3][1]),
                 (4, PATTERNS[4][0], PATTERNS[4][1]), (5, PATTERNS[5][0], PATTERNS[5][1])]
    for b in range(6, 17):
        test_pats.append((b, CHAMPIONS_BY_B[b][0], CHAMPIONS_BY_B[b][1]))

    for b, pi, e in test_pats:
        info = analyze_pattern(b, pi, e)
        dff = len(info["FF"]["D"])
        dgg = len(info["GG"]["D"])
        dgf = len(info["GF"]["D"])
        assert 9 * (max(dff, dgf) ** 2) >= 16 * (b ** 3)
        assert 9 * (max(dgg, dgf) ** 2) >= 16 * (b ** 3)
        if b <= 12:
            p2_ff = direct_count(b, info["FF"]["D"], 2)
            p2_gg = direct_count(b, info["GG"]["D"], 2)
            p2_gf = direct_count(b, info["GF"]["D"], 2)
            assert 9 * (max(p2_ff, p2_gf) ** 2) >= 16 * (b ** 6)
            assert 9 * (max(p2_gg, p2_gf) ** 2) >= 16 * (b ** 6)
    print("[PASS] 9 * max(|P_k(FF)|, |P_k(GF)|)^2 >= 16 * b^{3k} and (GG, GF) verified across b=2..16")


# ---------------------------------------------------------------------------
# Part 3: Quantitative MIN-LANES Balanced Floors (METH-93 (3) & N = 2 1/4)
# ---------------------------------------------------------------------------

def build_multiblock_design(blocks: list[tuple[list[int], list[int], int]],
                            prefix: list[int] | None = None,
                            suffix: list[int] | None = None) -> list[int]:
    """Build a concatenation of balanced blocks (a_vec, c_vec, m_steps) with optional N_0 padding."""
    seq = list(prefix or [])
    for a_vec, c_vec, m in blocks:
        assert len(a_vec) == len(c_vec) and sum(c_vec) == 0
        for t in range(m):
            for r in range(len(a_vec)):
                seq.append(a_vec[r] + c_vec[r] * t)
    seq.extend(suffix or [])
    return seq


def verify_part3() -> None:
    print("\n" + "=" * 100)
    print("PART 3: First Explicit Quantitative MIN-LANES Balanced Floors (METH-93 (3) & N = 2 1/4)")
    print("=" * 100)

    readings = [("#34", 1, 0), ("2v+1", 2, 1), ("3v+5", 3, 5)]

    # 3.1 One-block balanced N-lane designs across N = 2, 3, 6
    for m in (6, 11, 16):
        snake = build_multiblock_design([([1, 2 * m], [1, -1], m)])
        assert is_perm(snake)
        lane3 = build_multiblock_design([([1, m + 1, 4 * m], [1, 1, -2], m)])
        assert len(set(lane3)) == len(lane3)
        lane6_1blk = build_multiblock_design([(
            [1, m + 1, 2 * m + 1, 4 * m, 5 * m, 6 * m],
            [1, 1, 1, -1, -1, -1],
            m,
        )])
        assert is_perm(lane6_1blk)

        for name, N, seq in [("the snake", 2, snake), ("1-block N=3", 3, lane3), ("1-block N=6", 6, lane6_1blk)]:
            n = len(seq)
            for rname, a0, b0 in readings:
                S = distinct_sum_count(seq, a0, b0)
                assert 2 * S >= m * (m + 1), f"1-block floor failed on {name} {rname}"
                assert 2 * (N ** 2) * S >= n * n + N * n
                if N == 2:
                    assert S >= m * (m + 1), f"Sharp 1/4 floor failed on {name} {rname}"
                    assert 4 * S >= n * n + 2 * n
    print("[PASS] 1-block balanced floor (2*S >= m(m+1), 2*N^2*S >= n^2 + N*n) & sharp N=2 S >= m(m+1)")

    # 3.2 Known multi-block equal-period & width-<=2 designs:
    #     two snakes (N=4), digit b=3 Kp=1 (N=6), min53_8 (N=8), digit_ov8 (N=16),
    #     digit_ov12 (N=24), digit_ov16c (N=32)
    for m in (5, 9, 14):
        two_snakes = build_multiblock_design([
            ([1, 2 * m], [1, -1], m),
            ([2 * m + 1, 4 * m], [1, -1], m),
        ])
        assert is_perm(two_snakes)

        b3_pi, b3_e = PATTERNS[3]
        B3m, tpi3m, te3m = tensor_pattern(3, b3_pi, b3_e, m, list(range(m)), list(range(m - 1, 0, -1)))
        digit_b3_kp1 = min_digit_seq(B3m, 1, tpi3m, te3m)
        assert is_perm(digit_b3_kp1)

        b4_pi, b4_e = PATTERNS[4]
        B4m, tpi4m, te4m = tensor_pattern(4, b4_pi, b4_e, m, list(range(m)), list(range(m - 1, 0, -1)))
        min53_8_seq = min_digit_seq(B4m, 1, tpi4m, te4m)
        assert is_perm(min53_8_seq)

        # digit_ov8, digit_ov12, digit_ov16c mixed-radix lane versions (N = 16, 24, 32)
        cases = [
            ("two snakes", 4, 0, two_snakes),
            ("digit b=3 Kp=1", 6, 6, digit_b3_kp1),
            ("min53_8 (b=4 Kp=1)", 8, 8, min53_8_seq),
        ]
        if m <= 9:
            for lbl, b0 in [("digit_ov8 lanes", 8), ("digit_ov12 lanes", 12), ("digit_ov16c lanes", 16)]:
                pi0, e0 = CHAMPIONS_BY_B[b0]
                Bm, tpim, tem = tensor_pattern(b0, pi0, e0, m, list(range(m)), list(range(m - 1, 0, -1)))
                seqm = min_digit_seq(Bm, 1, tpim, tem)
                assert is_perm(seqm)
                cases.append((lbl, 2 * b0, 2 * b0, seqm))

        for name, N, N0, seq in cases:
            n = len(seq)
            for rname, a0, b0 in readings:
                S = distinct_sum_count(seq, a0, b0)
                assert 2 * (N ** 2) * S >= (n - N0) * (n - N0 + N), f"Universal 1/(2N^2) failed on {name}"
                assert (N ** 2) * S >= (n - N0) * (n - N0 + N), f"Width-<=2 1/N^2 failed on {name}"
    print("[PASS] Multi-block equal-period & N_0-padded digit_lanes: (n-N0)(n-N0+N) <= N^2*S <= 2*N^2*S verified!")

    # 3.3 Unequal-period multi-block designs (k_1=3 with m_1 steps, k_2=2 with m_2 steps, k_3=4 with m_3 steps; N=9)
    for m1, m2, m3 in [(4, 9, 6), (11, 5, 13), (8, 15, 7)]:
        blk1 = ([10, 10 + m1, 10 + 4 * m1], [1, 1, -2], m1)
        off2 = 10 + 5 * m1
        blk2 = ([off2, off2 + 2 * m2], [1, -1], m2)
        off3 = off2 + 3 * m2
        blk3 = ([off3, off3 + m3, off3 + 3 * m3, off3 + 4 * m3], [1, 1, -1, -1], m3)
        seq = build_multiblock_design([blk1, blk2, blk3], prefix=[1, 2], suffix=[off3 + 5 * m3])
        assert len(set(seq)) == len(seq) and min(seq) >= 1
        N = 3 + 2 + 4
        N0 = 3
        n = len(seq)
        for rname, a0, b0 in readings:
            S = distinct_sum_count(seq, a0, b0)
            assert 2 * (N ** 2) * S >= (n - N0) * (n - N0 + N), f"Unequal-period floor failed ({rname})"
    print("[PASS] General unequal-period multi-block floor (n - N0)*(n - N0 + N) <= 2*N^2*S verified!")

    # 3.4 Random N = 2 injective balanced designs (arbitrary positive intercepts & arbitrary nonzero slope c != 0)
    rng = random.Random(20261219)
    for _ in range(40):
        m = rng.randint(4, 25)
        c = rng.choice([-5, -3, -2, -1, 1, 2, 3, 5])
        shift = abs(c) * m + rng.randint(1, 30)
        a0 = shift + rng.randint(1, 20)
        a1 = a0 + 2 * abs(c) * m + rng.randint(5, 40)
        N0 = rng.randint(0, 4)
        pref = [1 + i for i in range(N0)]
        seq = build_multiblock_design([([a0, a1], [c, -c], m)], prefix=pref)
        assert len(set(seq)) == len(seq) and min(seq) >= 1
        n = len(seq)
        for _rname, A0, B0 in readings:
            S = distinct_sum_count(seq, A0, B0)
            assert S >= m * (m + 1)
            assert 4 * S >= (n - N0) * (n - N0 + 2)
    print("[PASS] 40 random N=2 balanced designs: sharp 1/4 floor (S >= m(m+1), 4*S >= (n-N0)(n-N0+2)) verified!")

    # 3.5 Summary table of prime-factored rational constants vs proved floors
    known_rows = [
        ("the snake", 2, Fraction(1, 4), True),
        ("two snakes", 4, Fraction(1, 4), True),
        ("digit b=3 Kp=1", 6, Fraction(2, 9), True),
        ("min53_8", 8, Fraction(49, 256), True),
        ("min53_16", 16, Fraction(959, 6144), True),
    ]
    print("\n  Known Balanced Design |   N | Exact c (METH-91) | Denom Factors    | Width<=2 Floor 1/N^2 | Universal 1/(2N^2)")
    print("  " + "-" * 96)
    for dname, N, c_ex, w2 in known_rows:
        f_w2 = Fraction(1, N * N)
        f_un = Fraction(1, 2 * N * N)
        assert c_ex >= f_w2 >= f_un
        print(
            f"  {dname:<21} | {N:>3} | {str(c_ex):>17} | {prime_factor_str(c_ex.denominator):<16} | "
            f"{str(f_w2):>20} | {str(f_un):>18}"
        )


# ---------------------------------------------------------------------------
# Part 4: Multi-Plateau / Counter-Sloped Search Audit (b=6..32) & digit_ov16c
# ---------------------------------------------------------------------------

def digit_rev(b: int, k: int, v: int) -> int:
    res = 0
    cur = v
    for _ in range(k):
        res = res * b + (cur % b)
        cur //= b
    return res


def build_var_lane_seq_every_n(b: int, pi: list[int], e: list[int], n: int) -> tuple[int, list[int]]:
    """Construct the exact variable-lane permutation of 1..n from VarLaneCount.base16_every_n_bound."""
    half = n // 2
    k = 0
    while (b ** (k + 1)) <= half:
        k += 1
    assert k >= 1
    bk = b ** k
    M = half // bk
    s = half % bk
    sz = [M + (1 if digit_rev(b, k, v) < s else 0) for v in range(bk)]
    offs = [0] * (bk + 1)
    for v in range(bk):
        offs[v + 1] = offs[v] + sz[v]
    N_pairs = offs[bk]
    assert N_pairs == half
    seq = []
    for u in range(bk):
        vu = digit_val(b, k, pi, u)
        wu = 2 * bk - y_val(b, k, pi, e, u)
        m_len = sz[vu]
        for t in range(m_len):
            x_val = 1 + offs[vu] + t
            if t + 1 < m_len:
                y_pair = 2 * N_pairs - offs[vu] - (m_len - 1) + t
            else:
                y_pair = 2 * N_pairs - offs[wu]
            seq.append(x_val)
            seq.append(y_pair)
    if n % 2 == 1:
        seq.append(n)
    return k, seq


def build_var_lane_seq_five_three(b: int, pi: list[int], e: list[int], n: int) -> tuple[int, list[int]]:
    """Construct the exact 5:3 variable-lane permutation of 1..n (n = 0, 1 mod 4) from VarLaneParity."""
    n0 = 4 * (n // 4)
    half = n0 // 2
    k = 0
    while 2 * (b ** (k + 1)) <= half:
        k += 1
    bk = b ** k
    M_prime = half // bk
    s_prime = half % bk
    if M_prime % 2 == 0:
        M = M_prime
        s = s_prime // 2
    else:
        M = M_prime - 1
        s = (bk + s_prime) // 2
    assert M >= 2 and M % 2 == 0 and M < 2 * b and s < bk
    assert n0 == 2 * (M * bk + 2 * s)

    sz = [M + (2 if digit_rev(b, k, v) < s else 0) for v in range(bk)]
    offs = [0] * (bk + 1)
    for v in range(bk):
        offs[v + 1] = offs[v] + sz[v]
    N_pairs = offs[bk]
    assert 2 * N_pairs == n0
    seq = []
    for u in range(bk):
        vu = digit_val(b, k, pi, u)
        wu = 2 * bk - y_val(b, k, pi, e, u)
        m_len = sz[vu]
        for t in range(m_len):
            x_val = 1 + offs[vu] + t
            if t + 1 < m_len:
                y_pair = 2 * N_pairs - offs[vu] - (m_len - 1) + t
            else:
                y_pair = 2 * N_pairs - offs[wu]
            seq.append(x_val)
            seq.append(y_pair)
    if n % 4 == 1:
        seq.append(n)
    return k, seq


def cx_k(b: int, k: int) -> int:
    return 4 * b * k


def ct_k(b: int, k: int) -> int:
    # Matches VarLaneCount.CTk b k = 4*b^2*k*(k+1) + 4*b*k
    return 4 * (b ** 2) * k * (k + 1) + 4 * b * k


def verify_part4() -> None:
    print("\n" + "=" * 100)
    print("PART 4: Multi-Plateau / Counter-Sloped Search Audit (b = 6..32) & digit_ov16c Certification")
    print("=" * 100)

    print(
        f"  {'b':>2} | {'Exact theta':>12} | {'FAM-161':>10} | {'Delta':>10} | "
        f"{'D2':>3} | {'(pb,eb)':>7} | {'States (GF,FF,GG)':>17} | {'Max rho':>10}"
    )
    print("  " + "-" * 94)

    best_all = (9.0, -1)
    best_53 = (9.0, -1)
    sub_ov8_bases = []

    for b in range(6, 33):
        pi, e = CHAMPIONS_BY_B[b]
        assert is_valid_pattern(b, pi, e), f"Invalid pattern at b={b}"
        info = analyze_pattern(b, pi, e, verify_random=(b <= 20), direct_K=(2 if b <= 12 else 1))
        exp = pattern_exp(b, info)
        d2 = pair_defect_d(b, pi, e, 2) if b % 2 == 0 else -1
        fam_base = FAM161_BASELINE.get(b)
        fam_s = f"{fam_base:.7f}" if fam_base is not None else "   ---   "
        delta_s = f"{exp - fam_base:+.7f}" if fam_base is not None else "   ---   "
        st = (info["GF"]["states"], info["FF"]["states"], info["GG"]["states"])
        max_rho = max(info["GF"]["rho"], info["FF"]["rho"], info["GG"]["rho"])
        pb, eb = count_blocks(pi), count_blocks(e)
        print(
            f"  {b:>2} | {exp:>12.8f} | {fam_s:>10} | {delta_s:>10} | "
            f"{d2:>3} | {f'({pb},{eb})':>7} | {str(st):>17} | {max_rho:>10.4f}"
        )
        if exp < best_all[0]:
            best_all = (exp, b)
        if b % 2 == 0 and d2 == 0 and exp < best_53[0]:
            best_53 = (exp, b)
        if exp < 1.76665334:
            sub_ov8_bases.append((b, exp, d2))

        if b in BEST53_EXTRA_BY_B:
            pi5, e5 = BEST53_EXTRA_BY_B[b]
            assert is_valid_pattern(b, pi5, e5)
            info5 = analyze_pattern(b, pi5, e5)
            assert pair_defect_d(b, pi5, e5, 2) == 0
            st5 = (info5["GF"]["states"], info5["FF"]["states"], info5["GG"]["states"])
            print(f"     └─ best 5:3 (D2=0) at b={b}: theta={pattern_exp(b, info5):.8f}, states={st5}")

    assert best_all[1] == 16 and abs(best_all[0] - 1.76345303) < 1e-7
    assert best_53[1] == 16 and abs(best_53[0] - 1.76345303) < 1e-7
    print("\n  Bases beating digit_ov8 (1.76665335):",
          ", ".join(f"b={b} ({ex:.7f}, D2={d2})" for b, ex, d2 in sorted(sub_ov8_bases, key=lambda x: x[1])))

    # Full audit of digit_ov16c (b = 16)
    b16 = 16
    pi16, e16 = CHAMPIONS_BY_B[16]
    info16 = analyze_pattern(b16, pi16, e16, verify_random=True, direct_K=2)
    assert pair_defect_d(b16, pi16, e16, 2) == 0

    rho_ff_exact = (143.0 + math.sqrt(13681.0)) / 2.0
    rho_gg_exact = (133.0 + math.sqrt(17617.0)) / 2.0
    rho_gf_exact = 70.0 + 5.0 * math.sqrt(157.0)
    assert abs(info16["FF"]["rho"] - rho_ff_exact) < 1e-10
    assert abs(info16["GG"]["rho"] - rho_gg_exact) < 1e-10
    assert abs(info16["GF"]["rho"] - rho_gf_exact) < 1e-10

    # Verify k=2 direct planar counts match 2x2 matrices:
    #   FF: [1, 0] * [[151, -29], [100, -8]]^2 = [151^2 - 2900, ...] -> 22801 - 2900 = 19901? Let's check M^2[0,0] + M^2[0,1]!
    #   Remember initial vector at k=0 is v_0 = [cnt([(0,0)]), cnt([(0,0),(1,1)])] = [1, 0]!
    #   Wait: v_k = M^k * v_0 (column vector!), so |P_k| = (M^k * [1, 0]^T)[0] = (M^k)[0][0]!
    p2_ff = direct_count(16, info16["FF"]["D"], 2)
    p2_gg = direct_count(16, info16["GG"]["D"], 2)
    p2_gf = direct_count(16, info16["GF"]["D"], 2)
    assert p2_ff == 151 * 151 - 29 * 100  # 19901
    assert p2_gg == 135 * 135 - 3 * 96    # 17937
    assert p2_gf == 141 * 141 - 12 * 93   # 18765
    print(
        f"[PASS] digit_ov16c k=2 exact planar expansion counts match 2x2 recurrences: "
        f"|P2_FF|={p2_ff}, |P2_GG|={p2_gg}, |P2_GF|={p2_gf}"
    )

    lean_certs = {
        "FF": (1299831, 10000, [100000, -21017]),
        "GG": (1328647, 10000, [1000000, -22244]),
        "GF": (1326500, 10000, [1000000, -89786]),
    }
    for kind, (P, Q, w) in lean_certs.items():
        mat = info16[kind]["mat"]
        assert check_lyapunov(mat, w, P, Q), f"Lyapunov check failed for {kind}"
        w_auto, P_auto, Q_auto, _ = find_lyapunov_cert(mat, info16[kind]["rho"], Q=10000)
        assert (P_auto, Q_auto, w_auto) == (P, Q, w)
    cert_exp = math.log(1328647 / 10000) / math.log(16)
    exact_exp = math.log(rho_gg_exact) / math.log(16)
    print(
        f"[PASS] digit_ov16c Lyapunov certificates verified: exact theta={exact_exp:.8f}, "
        f"Lean certified P/Q=1328647/10000 -> {cert_exp:.8f} < 1.763454"
    )

    # Verify k=1 sequence S(2*16) = S(32) directly
    seq32 = min_digit_seq(16, 1, pi16, e16)
    assert is_perm(seq32) and is_fixed_parity_zero(seq32)
    s32 = distinct_sum_count(seq32)
    assert s32 * 10000 <= 1299831 + 1328647 + 2 * 1326500 + 32 * 10000
    print(f"[PASS] digit_ov16c k=1 (n=32): IsPerm=True, FixedParityZero=True, S(32)={s32}")

    # Verify finite-n variable-lane constructions matching base16_every_n_bound & base16_fiveThree_every_n_bound
    for n in (32, 33, 50, 64, 100, 101):
        k, seq_n = build_var_lane_seq_every_n(16, pi16, e16, n)
        assert 2 * (16 ** k) <= n < 2 * (16 ** (k + 1))
        assert is_perm(seq_n)
        s_34 = distinct_sum_count(seq_n, 1, 0)
        s_odd = distinct_sum_count(seq_n, 2, 1)
        kb16 = (2 * cx_k(16, k) + 1) * ((2 * ct_k(16, k) + 1) * 256)
        rhs = 8 * (1328647 ** k) * kb16 + 2 * n * (10000 ** k)
        assert s_34 * (10000 ** k) <= rhs
        assert s_odd * (10000 ** k) <= rhs
    print("[PASS] base16_every_n_bound verified at n = 32, 33, 50, 64, 100, 101 in #34 and 2v+1")

    for n in (64, 65, 96, 97, 128, 129):
        k, seq_53 = build_var_lane_seq_five_three(16, pi16, e16, n)
        assert 4 * (16 ** k) <= n < 64 * (16 ** k)
        assert is_perm(seq_53) and is_fixed_parity_zero(seq_53)
        s_53 = distinct_sum_count(seq_53, 1, 0)
        kb16f = (2 * cx_k(16, k) + 1) * ((2 * ct_k(16, k) + 1) * 1024)
        rhs = 8 * (1328647 ** k) * kb16f + 2 * n * (10000 ** k)
        assert s_53 * (10000 ** k) <= rhs
    print("[PASS] base16_fiveThree_every_n_bound verified at n = 64, 65, 96, 97, 128, 129 (IsPerm & FixedParityZero)")


def main() -> None:
    verify_part1()
    verify_part2()
    verify_part3()
    verify_part4()
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()

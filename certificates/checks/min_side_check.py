#!/usr/bin/env python3
"""
Stdlib-only companion check for the minimum-side group of Lean files (Erdos #34's minimum side g(n), the fewest
distinct consecutive run sums of a permutation of 1..n, and the odd problem's g_odd, values 2v + 1), mirrored from
the research archive (`erdos34_research/`, claims in its `CLAIMS.md`):

  Section 1  lean/FlatFloor.lean        CNT-18 (update 2026-12-16), FAM-148   the floor of the flat class
  Section 2  lean/DigitRecurrence.lean  CNT-20                                the base-3 two-state step
  Section 3  lean/LaneConstant.lean     CNT-21 (+ LaneConstantEval.lean)      Theorem 1 in base 3
  Section 4  lean/SnakeRetention.lean   CNT-19                                the snake, its edits, the 1/4 cap
  Section 5  lean/ShapeBlindness.lean   CNT-23                                window blindness, one swap, 523
  Section 6  lean/VarLaneDesign.lean    CNT-35                                lane design with unequal blocks
  Section 7  lean/VarLaneParity.lean    CNT-36                                its 5:3 colour and every size
  Section 8  lean/VarLaneCount.lean     CNT-39, METH-114                      its count at every size
  Section 9  lean/SnakeLowerBound.lean  FAM-65                                agent_13's split snake

Run from the repository root:  python3 -I checks/min_side_check.py

Every statement is rebuilt here from its definitions (copied in Python from the Lean `def`s, not imported) and
rechecked with exact integer arithmetic: the designs are built and checked to be permutations, their distinct sums
are counted and compared with the stated bounds, the recurrences and identities are checked term by term, and the
universal statements are tested exhaustively at the smallest sizes and on random instances. A check of a statement
"for every n" or "for every finite set" at finitely many cases is evidence, not a proof; the proof is the Lean file.

Two kinds of statement cannot be tested in a meaningful way at checkable sizes, and the script says so where they
appear. The count bounds of VarLaneCount.lean (digitRev_design_planar_bound, base12_design_bound,
base12_every_n_bound, base12_fiveThree_bound) carry the factor (2CX + 1)(2CT + 1)(M + c)^2, CX = 4kb,
CT = 4k(k + 1)b^2 + 4kb (Kb12(k) is about 1.6 10^7 k^3), so at every size a script can reach they exceed n(n + 1)/2
and hold trivially; the script asserts them anyway, and checks instead every identity and remainder bound that
their proof is built from. LaneConstantEval.lean is an #eval driver with no theorem; its printed counts are compared
with the values that `erdos34_research/synthesis/lane_constant_check.log` records from Lean.
"""

import itertools
import random
from fractions import Fraction


# ------------------------------------------------------------------------------------------------------------------
# OEUpper.lean: rangeSum, segSum, allConsecSums, distinctSumCount, IsPerm (and Lean's truncated Nat subtraction)
# ------------------------------------------------------------------------------------------------------------------

def natsub(a, b):
    return a - b if a > b else 0


def prefix(seq, A=1, B=0):
    P = [0]
    s = 0
    for x in seq:
        s += A * x + B
        P.append(s)
    return P


def sum_marks(seq, A=1, B=0):
    """bytearray with mark[s] = 1 exactly for the run sums s of A*v + B (entries >= 0)."""
    P = prefix(seq, A, B)
    mark = bytearray(P[-1] + 1)
    for i in range(len(seq)):
        a = P[i]
        for x in P[i + 1:]:
            mark[x - a] = 1
    return mark


def S_count(seq, A=1, B=0):
    """distinctSumCount n (fun i => A * seq i + B)."""
    return sum_marks(seq, A, B).count(1)


def S_set(seq):
    P = prefix(seq)
    n = len(seq)
    return {P[j] - P[i] for i in range(n) for j in range(i + 1, n + 1)}


def is_perm(seq):
    return sorted(seq) == list(range(1, len(seq) + 1))


def fixed_parity_zero(seq):
    """FixedParityZero n seq (FiveThreeTuples.lean): every even value sits at an even prefix sum."""
    s = 0
    for x in seq:
        if x % 2 == 0 and s % 2 == 1:
            return False
        s += x
    return True


def fixed_parity_one(seq):
    """Every even value sits at an odd prefix sum (oddPos parity = prefix-sum parity): `FixedParityOne`."""
    s = 0
    for x in seq:
        if x % 2 == 0 and s % 2 == 0:
            return False
        s += x
    return True


def is_five_three_at(p, lst):
    """IsFiveThreeAt p l (FiveThreeTuples.lean)."""
    for x in lst:
        if x % 2 == 0 and p % 2 != 0:
            return False
        p = (p + x) % 2
    return True


def flat_shape(seq, C):
    """HasFlatMacroShape n C (ShapeBlindness.lean): |2 P(i) - i (n + 1)| <= C n for every i <= n."""
    n = len(seq)
    P = prefix(seq)
    return all(abs(2 * P[i] - i * (n + 1)) <= C * n for i in range(n + 1))


def flat_ratio(seq):
    n = len(seq)
    P = prefix(seq)
    return Fraction(max(abs(2 * P[i] - i * (n + 1)) for i in range(n + 1)), n)


# ------------------------------------------------------------------------------------------------------------------
# DigitAdditiveDefect.lean: patterns, digitVal, yVal, minDigitSeq, digitLaneSeq, prefPE, digitSum, the digit pairs
# ------------------------------------------------------------------------------------------------------------------

PAT3 = ([0, 2, 1], [2, 1])                                                     # pat3_pi, pat3_e (PATTERNS[3])
PAT8 = ([0, 1, 5, 4, 6, 7, 3, 2], [7, 6, 3, 2, 1, 4, 5])                       # pat8_pi, pat8_e
PAT14 = ([8, 7, 6, 9, 10, 11, 13, 12, 5, 4, 3, 0, 1, 2], [6, 7, 5, 4, 3, 2, 1, 8, 9, 10, 11, 13, 12])
OV12 = ([5, 4, 6, 7, 9, 8, 10, 11, 3, 2, 0, 1], [7, 6, 5, 4, 3, 2, 1, 8, 9, 10, 11])  # base12_overlap_pi, _e
LANE3 = ([2, 0, 1], [1, 2])                                                    # LaneConstant.pi3N, e3N


def valid_pattern(b, pi, e):
    return b >= 2 and sorted(pi) == list(range(b)) and sorted(e) == list(range(1, b))


def all_patterns(b):
    for pi in itertools.permutations(range(b)):
        for e in itertools.permutations(range(1, b)):
            yield list(pi), list(e)


def random_pattern(rng, b):
    pi = list(range(b))
    e = list(range(1, b))
    rng.shuffle(pi)
    rng.shuffle(e)
    return pi, e


def digit_sum(b, W, k, j):
    """digitSum b W k j = sum_t b^t W(t-th lowest base-b digit of j), t < k.  digitVal b k pi = digitSum b pi k."""
    out, mul = 0, 1
    for _ in range(k):
        out += W[j % b] * mul
        j //= b
        mul *= b
    return out


def y_val(b, k, pi, e, j):
    if k == 0:
        return 2
    d = j % b
    if d == b - 1:
        return b * y_val(b, k - 1, pi, e, j // b)
    return natsub(natsub(2 * b ** k, natsub(b, e[d])), b * digit_sum(b, pi, k - 1, j // b))


def tables(b, k, pi, e):
    B = b ** k
    return [digit_sum(b, pi, k, u) for u in range(B)], [y_val(b, k, pi, e, u) for u in range(B)]


def valid_upper(B, V, Y):
    """ValidUpperVY B V Y: V a bijection onto [0, B), Y a bijection onto [B + 1, 2B]."""
    return sorted(V) == list(range(B)) and sorted(Y) == list(range(B + 1, 2 * B + 1))


def min_digit_seq(b, k, pi, e):
    V, Y = tables(b, k, pi, e)
    out = []
    for u in range(b ** k):
        out += [1 + V[u], Y[u]]
    return out


def digit_lane_seq(B, M, V, Y):
    out = []
    for idx in range(2 * B * M):
        p = idx // 2
        u, i = p // M, p % M
        if idx % 2 == 0:
            out.append(1 + M * V[u] + i if i < M - 1 else (V[u] + 1) * M)
        else:
            out.append(natsub(natsub(natsub(2 * B * M, 1), M * V[u]), i) if i < M - 1 else Y[u] * M)
    return out


def pref_pe(pi, e, d):
    return sum(pi[u] + e[u] for u in range(d))


def ff_pair(pi, e, d0, d1):
    return (d1 - d0, pref_pe(pi, e, d1) - pref_pe(pi, e, d0))


def gg_pair(pi, e, d0, d1):
    return (d1 - d0, (pref_pe(pi, e, d1) + pi[d1]) - (pref_pe(pi, e, d0) + pi[d0]))


def gf_pair(pi, e, d0, d1):
    return (d1 - d0, (pref_pe(pi, e, d1) + pi[d1]) - pref_pe(pi, e, d0))


def table_pairs(b, f, pi, e):
    return {f(pi, e, d0, d1) for d0 in range(b) for d1 in range(b)}


def shear(b, p):
    """DigitAutomatonBounds.shear: (a, c) -> (a, c - (b - 1) a); ffDigit = shear . ffPair, and so on."""
    return (p[0], p[1] - (b - 1) * p[0])


def digit_sets(b, pi, e):
    return {kind: sorted({shear(b, f(pi, e, d0, d1)) for d0 in range(b) for d1 in range(b)})
            for kind, f in (("FF", ff_pair), ("GG", gg_pair), ("GF", gf_pair))}


def expand(b, D, k):
    """expandP b D k: P_0 = {0}, P_(k+1) = D + b P_k."""
    X = {(0, 0)}
    for _ in range(k):
        X = {(d1 + b * x1, d2 + b * x2) for (x1, x2) in X for (d1, d2) in D}
    return X


def snake_seq(m):
    """SnakeRetention.snakeSeq m: 1, 2m, 2, 2m - 1, ..., m, m + 1."""
    return [(i // 2 + 1) if i % 2 == 0 else (2 * m - i // 2) for i in range(2 * m)]


def digit_rev(b, k, x):
    """VarLaneDesign.digitRev: the k lowest base-b digits of x read backwards."""
    out = 0
    for t in range(k - 1, -1, -1):
        out += (x % b) * b ** t
        x //= b
    return out


def var_lane_list(B, size, V, W):
    """VarLaneDesign.varLaneList B size V W (size: a function of the value index)."""
    top = max([B] + [x + 1 for x in V] + [x + 1 for x in W])
    off = [0]
    for v in range(top):
        off.append(off[-1] + size(v))
    n = 2 * off[B]
    out = []
    for u in range(B):
        O, sz = off[V[u]], size(V[u])
        for i in range(sz - 1):
            out += [O + 1 + i, natsub(natsub(natsub(n, O), 1), i)]
        out += [O + sz, natsub(n, off[W[u]])]
    return out


def digit_rev_design(b, k, pi, e, M, s, c=1):
    """The digit-reversed design: B = b^k blocks, block of value v has M + c [digitRev b k v < s] lower pairs."""
    B = b ** k
    V, Y = tables(b, k, pi, e)
    W = [2 * B - y for y in Y]
    return var_lane_list(B, lambda v: M + (c if digit_rev(b, k, v) < s else 0), V, W)


# ------------------------------------------------------------------------------------------------------------------
# Section 1: FlatFloor.lean
# ------------------------------------------------------------------------------------------------------------------

def section_flat_floor():
    print("=== Section 1: FlatFloor.lean (CNT-18 update 2026-12-16, FAM-148): the floor of the flat class ===")
    # (a) flat_floor_perm and flat_floor for 2v + 1: every arrangement of 1..2m in adjacent pairs of sum 2m + 1
    cases, least = 0, []
    for m in range(1, 7):
        n = 2 * m
        best = None
        for order in itertools.permutations(range(1, m + 1)):
            for flips in range(1 << m):
                seq = []
                for t, x in enumerate(order):
                    seq += [n + 1 - x, x] if (flips >> t) & 1 else [x, n + 1 - x]
                assert is_perm(seq)
                s34, sodd = S_count(seq), S_count(seq, 2, 1)
                assert s34 >= (m + 1) * m and sodd >= (m + 1) * m, seq
                best = s34 if best is None else min(best, s34)
                cases += 1
        least.append(best)
    print(f"  flat_floor_perm: all {cases} arrangements of 1..2m in pairs of sum 2m + 1 (m = 1..6), read as v and"
          f" as 2v + 1, have S >= (m + 1) m")
    print(f"    least S found for m = 1..6: {least}  (m(m + 2) = {[m * (m + 2) for m in range(1, 7)]})")
    # (b) flat_floor: any positive distinct values in pairs of any one sum C, with the proof's (m + 1) m sums
    rng = random.Random(20261217)
    tested = 0
    while tested < 400:
        m = rng.randint(1, 16)
        C = rng.randint(2 * m + 1, 8 * m + 30)
        cand = list(range(1, (C + 1) // 2))
        if len(cand) < m:
            continue
        seq = []
        for x in rng.sample(cand, m):
            pair = [x, C - x]
            rng.shuffle(pair)
            seq += pair
        assert all(v >= 1 for v in seq) and len(set(seq)) == 2 * m
        assert all(seq[2 * t] + seq[2 * t + 1] == C for t in range(m))
        sums = S_set(seq)
        assert (m + 1) * m <= len(sums)
        P = prefix(seq)
        L = []
        for i in range((m + 1) * m):
            a, bb = i // m, i % m
            if a <= bb:                  # seg_even: the run from 2a to 2b
                val, run = (bb - a) * C + seq[2 * bb], P[2 * bb + 1] - P[2 * a]
            else:                        # seg_odd: the run from 2b + 1 to 2a - 1
                val, run = (a - 1 - bb) * C + seq[2 * bb + 1], P[2 * a] - P[2 * bb + 1]
            assert val == run and val in sums
            L.append(val)
        assert len(set(L)) == (m + 1) * m          # the flatSum list is duplicate-free
        tested += 1
    print(f"  flat_floor: {tested} random sequences of positive distinct values in pairs of one sum C (any C, not"
          f" permutations): the (m + 1) m sums flatSum are distinct run sums, so S >= (m + 1) m")
    for m in range(0, 10001):
        assert 4 * ((m + 1) * m) == (2 * m) * (2 * m) + 2 * (2 * m)
    print("  flat_floor_form: 4 (m + 1) m = n^2 + 2n (n = 2m) for m = 0..10000")
    print("  Section 1 passed.")


# ------------------------------------------------------------------------------------------------------------------
# Section 2: DigitRecurrence.lean
# ------------------------------------------------------------------------------------------------------------------

PI3, E3 = [2, 0, 1], [1, 2, 2]
PHI3 = [0, PI3[0] + E3[0] - 2, PI3[0] + E3[0] - 2 + PI3[1] + E3[1] - 2]
D3 = [(c - d, PHI3[c] - PHI3[d] + PI3[c]) for c in range(3) for d in range(3)]


def step3(X):
    return {(d1 + 3 * x1, d2 + 3 * x2) for (x1, x2) in X for (d1, d2) in D3}


def nbr(X):
    return sum(1 for (z1, z2) in X if (z1 + 1, z2) in X)


def step3_lean(X, y1, y2):
    """Lean's `step`: some d in D3 with y - d divisible by 3 and (y - d)/3 in X."""
    return any((y1 - d1) % 3 == 0 and (y2 - d2) % 3 == 0 and ((y1 - d1) // 3, (y2 - d2) // 3) in X for d1, d2 in D3)


def pair_rec(K):
    """DigitRecurrence.pair: (a, N) -> (8a - N, 4a + N) from (1, 0)."""
    a, N = 1, 0
    for _ in range(K):
        a, N = 8 * a - N, 4 * a + N
    return a, N


def section_digit_recurrence():
    print("=== Section 2: DigitRecurrence.lean (CNT-20): the two-state step of the base-3 digit expansion ===")
    assert PHI3 == [0, 1, 1]
    assert D3 == [(0, 2), (-1, 1), (-2, 1), (1, 1), (0, 0), (-1, 0), (2, 2), (1, 1), (0, 1)]
    print("  D3_eq: D = {(c - c', phi(c) - phi(c') + pi(c))} from pi = (2, 0, 1), e = (1, 2) is the stated list")

    def check(X):
        Y = step3(X)
        assert len(Y) + nbr(X) == 8 * len(X), sorted(X)          # card_step
        assert nbr(Y) == 4 * len(X) + nbr(X), sorted(X)          # nbr_step
    box = [(i, j) for i in range(4) for j in range(3)]
    for mask in range(1 << len(box)):
        check({box[t] for t in range(len(box)) if (mask >> t) & 1})
    rng = random.Random(3)
    for _ in range(300):
        w, h, p = rng.randint(1, 12), rng.randint(1, 12), rng.random()
        x0, y0 = rng.randint(-20, 20), rng.randint(-20, 20)
        check({(x0 + i, y0 + j) for i in range(w) for j in range(h) if rng.random() < p})
    for K in range(5):
        check(expand(3, D3, K))
    print(f"  card_step |D + 3X| + N(X) = 8|X| and nbr_step N(D + 3X) = 4|X| + N(X): all {1 << len(box)} subsets of a"
          f" 4 x 3 box, 300 random finite sets, and P_0..P_4")
    expect = {(0, 0): lambda X, z1, z2: (z1, z2) in X, (0, 1): lambda X, z1, z2: (z1, z2) in X,
              (0, 2): lambda X, z1, z2: (z1, z2) in X, (1, 0): lambda X, z1, z2: False,
              (1, 1): lambda X, z1, z2: (z1, z2) in X or (z1 + 1, z2) in X, (1, 2): lambda X, z1, z2: False,
              (2, 0): lambda X, z1, z2: (z1 + 1, z2) in X, (2, 1): lambda X, z1, z2: (z1 + 1, z2) in X,
              (2, 2): lambda X, z1, z2: (z1, z2) in X}
    for _ in range(40):
        X = {(rng.randint(-3, 3), rng.randint(-3, 3)) for _ in range(rng.randint(0, 20))}
        Y = step3(X)
        for y1 in range(-12, 15):
            for y2 in range(-12, 15):
                assert step3_lean(X, y1, y2) == ((y1, y2) in Y)                         # step_iff
        for z1 in range(-5, 6):
            for z2 in range(-5, 6):
                for (r1, r2), f in expect.items():
                    assert step3_lean(X, 3 * z1 + r1, 3 * z2 + r2) == f(X, z1, z2)      # step00 .. step22
    print("  step_iff (step X = D + 3X) and the nine residue lemmas step00..step22 on 40 random sets")
    a, N = [], []
    X = {(0, 0)}
    for K in range(7):
        a.append(len(X))
        N.append(nbr(X))
        lo, wd = -3 ** K, 3 ** (K + 1)                                                  # the box of supp_seq
        assert all(lo + 1 <= z1 and z1 + 2 <= lo + wd and lo + 1 <= z2 and z2 + 2 <= lo + wd for z1, z2 in X)
        if K < 6:
            X = step3(X)
    for K in range(6):
        assert a[K + 1] + N[K] == 8 * a[K] and N[K + 1] == 4 * a[K] + N[K]               # a_step, n_step
    for K in range(5):
        assert a[K + 2] == 9 * a[K + 1] - 12 * a[K]                                      # a_rec
    for K in range(7):
        assert (a[K], N[K]) == pair_rec(K)                                               # a_n_pair
    stated = [8, 60, 444, 3276, 24156, 178092, 1312956, 9679500]
    assert a[1:7] == stated[:6] and [pair_rec(K)[0] for K in range(1, 9)] == stated     # a_values
    for K in range(40):
        assert pair_rec(K + 2)[0] == 9 * pair_rec(K + 1)[0] - 12 * pair_rec(K)[0]
    print(f"  P_K counted directly for K = 0..6: a_K = {a}, N_K = {N}; a_rec and a_n_pair hold there,")
    print(f"    a_values {stated} (K = 7, 8 from the two-state recurrence), and a_rec along it to K = 41")
    consts = [Fraction(2, 9), Fraction(5, 27), Fraction(37, 243), Fraction(91, 729), Fraction(671, 6561),
              Fraction(1649, 19683)]
    assert [Fraction(pair_rec(K)[0], 4 * 9 ** K) for K in range(1, 7)] == consts
    print("  lattice_cell_constants: a_K / (4 9^K) = 2/9, 5/27, 37/243, 91/729, 671/6561, 1649/19683 (K = 1..6)")
    print("  Section 2 passed.")


# ------------------------------------------------------------------------------------------------------------------
# Section 3: LaneConstant.lean (and LaneConstantEval.lean)
# ------------------------------------------------------------------------------------------------------------------

PHIN = [0, 1, 1]
# LaneConstantEval.lean's distinct-sum counts and (pair K).1, as Lean printed them (recorded in the archive's
# synthesis/lane_constant_check.log, column "S (Lean)" and "a_K (Lean)")
LEAN_EVAL = {(1, 2): (49, 8), (1, 3): (99, 8), (1, 4): (165, 8), (2, 2): (331, 60), (2, 3): (686, 60),
             (3, 2): (2376, 444)}


def lane_seq(K, M):
    V, Y = tables(3, K, *LANE3)
    return digit_lane_seq(3 ** K, M, V, Y), V, Y


def section_lane_constant():
    print("=== Section 3: LaneConstant.lean (CNT-21) and LaneConstantEval.lean: Theorem 1 in base 3 ===")
    pi, e = LANE3
    assert valid_pattern(3, pi, e)                                                       # pat3_valid
    # lane_prefix, for any tables V (values < B) and Y
    rng = random.Random(5)
    for _ in range(200):
        B, M = rng.randint(1, 6), rng.randint(1, 5)
        V = [rng.randrange(B) for _ in range(B)]
        Y = [rng.randint(0, 3 * B) for _ in range(B)]
        P = prefix(digit_lane_seq(B, M, V, Y))
        Pmd = prefix([x for u in range(B) for x in (1 + V[u], Y[u])])
        for u in range(B):
            for d in range(M):
                assert P[2 * (u * M + d)] == (M - 1) * (2 * B * M) * u + M * Pmd[2 * u] + 2 * B * M * d
    print("  lane_prefix: the prefix sums of digitLaneSeq for 200 random tables (V < B, any Y)")
    # link and P_bounds
    for K in range(6):
        B = 3 ** K
        V, _ = tables(3, K, pi, e)
        Phi = [digit_sum(3, PHIN, K, u) for u in range(B)]
        PK = expand(3, D3, K)
        assert PK == {(u - u2, Phi[u] - Phi[u2] + V[u]) for u in range(B) for u2 in range(B)}    # link
        for L, A in PK:
            assert 0 <= A <= B - 1 and (A != B - 1 or L >= 0)                                    # P_bounds
        assert len(PK) == pair_rec(K)[0]
    print("  link (P_K = {(u - u', Phi(u) - Phi(u') + V(u))}) and P_bounds (0 <= A <= 3^K - 1, A = 3^K - 1 => L >= 0)"
          " for K = 0..5")
    rows = []
    for K, Ms in ((0, range(1, 61)), (1, range(1, 31)), (2, range(1, 13)), (3, range(1, 7)), (4, range(1, 4)),
                  (5, range(1, 3))):
        B = 3 ** K
        aK = pair_rec(K)[0]
        Phi = [digit_sum(3, PHIN, K, u) for u in range(B)]
        for M in Ms:
            seq, V, Y = lane_seq(K, M)
            n = 2 * B * M
            assert len(seq) == n
            if M >= 2:
                assert is_perm(seq)                                                              # lane_isPerm
            P = prefix(seq)
            for u in range(B):
                for d in range(M):
                    F = M * n * u + M * Phi[u] + n * d
                    assert P[2 * (u * M + d)] == F                                               # F_eq
                    assert P[2 * (u * M + d) + 1] == F + M * V[u] + d + 1                        # G_eq
            mark = sum_marks(seq)
            S = mark.count(1)
            lo, hi = aK * M * M, aK * M * M + 2 * (B * (B * (2 * M - 1))) + 2 * B * M
            assert lo <= S <= hi, (K, M, S)                                                      # lane_constant
            assert aK * n * n <= 4 * B * B * S <= aK * n * n + 2 * B * (4 * B * B + 2 * B) * n   # lane_constant_n
            if (K <= 3 and M <= 6) or (K == 4 and M <= 2):
                # lower bound: the |val| of the x-to-x and y-to-y runs, one per (point, d, d'), all different
                vals = set()
                for u in range(B):
                    for u2 in range(B):
                        for d in range(M):
                            for d2 in range(M):
                                L, A = u - u2, Phi[u] - Phi[u2] + V[u]
                                val = M * (2 * B * M * L + A) + 2 * B * M * (d - d2) + d + 1
                                j, i = u * M + d, u2 * M + d2
                                if i <= j:
                                    assert P[2 * j + 1] - P[2 * i] == val                        # run_val
                                else:
                                    assert P[2 * i] - P[2 * j + 1] == -val
                                vals.add(abs(val))
                assert len(vals) == aK * M * M and all(mark[v] for v in vals)                    # val_inj, val_mem
                # upper bound: every run sum is in the cover list (run_cover)
                cover = set(vals)
                for u in range(B):
                    for u2 in range(B):
                        for kap in range(2 * M - 1):
                            ffv = M * n * (u - u2) + M * (Phi[u] - Phi[u2]) + n * (kap - (M - 1))
                            cover.add(ffv)
                            cover.add(ffv + M * (V[u] - V[u2]) + (kap - (M - 1)))
                cover.update(P[n] - P[p] for p in range(n))
                assert all(s in cover for s in range(len(mark)) if mark[s])
                rows.append((K, M, n, S, lo, hi))
    print("  lane_constant a_K M^2 <= S <= a_K M^2 + 2 9^K (2M - 1) + 2 3^K M and lane_constant_n, with F_eq, G_eq,")
    print("    lane_isPerm (M >= 2): K = 0 (M <= 60), 1 (M <= 30), 2 (M <= 12), 3 (M <= 6), 4 (M <= 3), 5 (M <= 2)")
    print("  run_val, val_inj, val_mem (exactly a_K M^2 distinct |val|, all run sums) and run_cover (every run sum in")
    print("    the cover list of length a_K M^2 + 2 9^K (2M - 1) + n), K <= 3 with M <= 6 and K = 4 with M <= 2:")
    for K, M, n, S, lo, hi in rows:
        if (K, M) in ((0, 6), (1, 6), (2, 6), (3, 6), (4, 2)):
            print(f"    K = {K}, M = {M}, n = {n}: {lo} <= S = {S} <= {hi}")
    for (K, M), (S_lean, a_lean) in sorted(LEAN_EVAL.items()):
        seq, _, _ = lane_seq(K, M)
        assert S_count(seq) == S_lean and pair_rec(K)[0] == a_lean
    print("  LaneConstantEval: the six counts Lean printed (49, 99, 165, 331, 686, 2376) and a_K (8, 8, 8, 60, 60, 444)"
          " are recomputed here")
    print("  Section 3 passed.")


# ------------------------------------------------------------------------------------------------------------------
# Section 4: SnakeRetention.lean
# ------------------------------------------------------------------------------------------------------------------

def apply_swaps(sws, seq):
    seq = list(seq)
    for a, b in sws:
        seq[a], seq[b] = seq[b], seq[a]
    return seq


def section_snake_retention():
    print("=== Section 4: SnakeRetention.lean (CNT-19): the snake, its edits, the min_digit 1/4 cap ===")
    for m in range(0, 301):
        s = snake_seq(m)
        assert is_perm(s)                                                                        # snakeSeq_isPerm
        assert all(s[2 * p] + s[2 * p + 1] == 2 * m + 1 for p in range(m))                       # snakeSeq_pair_sum
        assert fixed_parity_one(s)                                                               # snakeSeq_fixed_parity_one
        S = S_count(s)
        assert m * (m + 1) <= S <= m * m + 3 * m, (m, S)                                         # snakeSeq_exact_sandwich
    print("  snakeSeq_isPerm, snakeSeq_fixed_parity_one, snakeSeq_exact_sandwich m(m + 1) <= S <= m^2 + 3m: m = 0..300")
    rng = random.Random(7)
    for _ in range(400):                                                                         # periodic_block_r_edit_bound
        L, M, C = rng.randint(1, 5), rng.randint(1, 14), rng.randint(0, 12)
        B = sorted(rng.sample(range(M + 3), rng.randint(0, min(5, M + 3))))
        pi = []
        for p in range(M):
            if p in B:
                pi += [rng.randint(0, 3 * C + 3) for _ in range(L)]
            else:
                cuts = sorted(rng.randint(0, C) for _ in range(L - 1))
                pi += [y - x for x, y in zip([0] + cuts, cuts + [C])]
        P = prefix(pi)
        runs = {P[L * (p1 + d0 + 1)] - P[L * p1] for p1 in range(M) for d0 in range(M - p1)}
        r = len(B)
        assert 2 * len(runs) <= M * ((r + 1) * (r + 2)), (L, M, C, B)
    print("  periodic_block_r_edit_bound 2 #(block-boundary run sums) <= M (r + 1)(r + 2): 400 random sequences")
    for _ in range(400):                                                                         # snake_r_broken_pairs_bound
        m = rng.randint(1, 30)
        B = sorted(rng.sample(range(m + 2), rng.randint(0, min(6, m + 2))))
        top = rng.choice([3 * m, 10 ** 6])
        s = snake_seq(m)
        for p in B:
            if p < m:
                s[2 * p], s[2 * p + 1] = rng.randint(0, top), rng.randint(0, top)
        r = len(B)
        assert len(S_set(s)) <= m * m + (r * r + 5 * r + 3) * m, (m, B, s)
    print("  snake_r_broken_pairs_bound S <= m^2 + (r^2 + 5r + 3) m: 400 sequences with any values on r broken pairs")

    def k_swaps(m, sws):
        t = apply_swaps(sws, snake_seq(m))
        k = len(sws)
        assert is_perm(t)
        assert 4 * S_count(t) <= (2 * m) ** 2 + 2 * (4 * k * k + 10 * k + 3) * (2 * m), (m, sws)
    single = 0
    for m in range(1, 16):
        for a in range(2 * m):
            for b in range(2 * m):
                k_swaps(m, [(a, b)])
                single += 1
    double = 0
    for m in range(1, 6):
        pos = [(a, b) for a in range(2 * m) for b in range(2 * m)]
        for s1 in pos:
            for s2 in pos:
                k_swaps(m, [s1, s2])
                double += 1
    for _ in range(300):
        m = rng.randint(1, 100)
        k_swaps(m, [(rng.randrange(2 * m), rng.randrange(2 * m)) for _ in range(rng.randint(0, 10))])
    print(f"  snake_k_swaps_bound IsPerm and 4S <= n^2 + 2(4k^2 + 10k + 3) n: every single swap for m <= 15 ({single}),"
          f" every pair of swaps for m <= 5 ({double}), 300 random swap lists (k <= 10, m <= 100)")
    pats = 0
    for b, kmax in ((2, 9), (3, 5), (4, 4), (5, 2)):
        for pi, e in all_patterns(b):
            assert valid_pattern(b, pi, e)
            ff, gg, gf = (len(table_pairs(b, f, pi, e)) for f in (ff_pair, gg_pair, gf_pair))
            assert ff <= b * (b - 1) + 1 and gg <= b * (b - 1) + 1 and gf <= b * b
            for k in range(1, kmax + 1):
                seq = min_digit_seq(b, k, pi, e)
                assert is_perm(seq)
                S = S_count(seq)
                cap = ((b * (b - 1) + 1) ** k - 1) // 2 * 2 + (b * b) ** k + 2 * b ** k
                assert S <= cap, (b, k, pi, e, S, cap)
            pats += 1
    for _ in range(200):
        b = rng.randint(6, 10)
        pi, e = random_pattern(rng, b)
        ff, gg, gf = (len(table_pairs(b, f, pi, e)) for f in (ff_pair, gg_pair, gf_pair))
        assert ff <= b * (b - 1) + 1 and gg <= b * (b - 1) + 1 and gf <= b * b
        seq = min_digit_seq(b, 2, pi, e)
        assert is_perm(seq) and S_count(seq) <= ((b * (b - 1) + 1) ** 2 - 1) // 2 * 2 + b ** 4 + 2 * b * b
    for _ in range(100):
        b = rng.randint(5, 7)
        pi, e = random_pattern(rng, b)
        seq = min_digit_seq(b, 3, pi, e)
        assert is_perm(seq) and S_count(seq) <= ((b * (b - 1) + 1) ** 3 - 1) // 2 * 2 + b ** 6 + 2 * b ** 3
    print(f"  minDigit_all_patterns_quarter_cap (FF, GG <= b(b - 1) + 1, GF <= b^2, S(2 b^k) <= the cap): every pattern"
          f" of bases 2..5 ({pats} patterns; k <= 9, 5, 4, 2), 200 random patterns of bases 6..10 at k = 2, 100 of"
          f" bases 5..7 at k = 3")
    print("  Section 4 passed.")


# ------------------------------------------------------------------------------------------------------------------
# Section 5: ShapeBlindness.lean
# ------------------------------------------------------------------------------------------------------------------

def window_shuffle(rng, seq, W, L, keep_parity=False):
    out = list(seq)
    for w in range(W):
        pos = list(range(w * L, (w + 1) * L))
        groups = [[i for i in pos if seq[i] % 2 == r] for r in (0, 1)] if keep_parity else [pos]
        for g in groups:
            vals = [seq[i] for i in g]
            rng.shuffle(vals)
            for i, v in zip(g, vals):
                out[i] = v
    return out


def check_same_window(pi, sigma, W, L):
    n = W * L
    Pp, Ps = prefix(pi), prefix(sigma)
    assert all(Ps[w * L] == Pp[w * L] for w in range(W + 1))                       # sameWindowMultiset_prefSum_boundary
    assert all(abs(Ps[i] - Pp[i]) <= L * n for i in range(n + 1))                  # sameWindowMultiset_prefSum_close
    assert is_perm(sigma)                                                          # sameWindowMultiset_isPerm


def snake_window_digit(W, b, k, pi, e):
    m = b ** k
    L = 2 * m
    md = min_digit_seq(b, k, pi, e)
    return [(idx // L) * m + md[idx % L] if (idx % L) % 2 == 0 else natsub(W * L, (idx // L + 2) * m) + md[idx % L]
            for idx in range(W * L)]


def snake_one_swap(r):
    s = snake_seq(6 * r)
    s[2 * r], s[8 * r + 1] = s[8 * r + 1], s[2 * r]
    return s


def seq523(m):
    out = []
    for idx in range(8 * m):
        if idx < 2 * m:
            out.append(4 * (idx // 2) + 1 if idx % 2 == 0 else 8 * m - 1 - 4 * (idx // 2))
        elif idx < 4 * m:
            j = (idx - 2 * m) // 2
            out.append(4 * j + 3 if idx % 2 == 0 else 8 * m - 3 - 4 * j)
        elif idx < 6 * m:
            j = (idx - 4 * m) // 2
            out.append(8 * m - 2 - 4 * j if idx % 2 == 0 else 4 * j + 4)
        else:
            j = (idx - 6 * m) // 2
            out.append(4 * m - 2 - 4 * j if idx % 2 == 0 else 4 * m + 4 + 4 * j)
    return out


def geom523(G, u, v, wid):
    if wid < 2:
        return v + 1 <= 2 * G and 2 * u + 2 <= v
    if wid == 2:
        return v + 1 <= 2 * G and 2 * u + 2 <= 2 * G + v and v + 1 <= 2 * u
    if wid in (3, 5):
        return v + 1 <= 4 * G and 2 * G + 2 * u + 2 <= v
    if wid == 4:
        return v + 1 <= 4 * G and 2 * G <= v and v + 1 <= 2 * G + 2 * u and 2 * u + 2 <= v
    if wid < 14:
        idx = wid - 6
        i, j, w = idx // 4, (idx // 2) % 2, idx % 2
        return (2 * v + 2 + 4 * G <= 2 * u + (8 * w + 2 * i) * G and 2 * u + 2 + (8 * w + 2 * i) * G <= 2 * v + 6 * G
                and 2 * v + 2 + (8 + 2 * j) * G <= 4 * u + (8 * w + 4 * i) * G
                and 4 * u + 4 + (8 * w + 4 * i) * G <= 2 * v + (10 + 2 * j) * G)
    idx = wid - 14
    i, j, w = idx // 4, (idx // 2) % 2, idx % 2
    return (2 * u + 2 * v + 4 + 2 * i * G <= (8 * w + 4 + 8 * j) * G
            and (8 * w + 4 + 8 * j) * G <= 2 * u + 2 * v + (6 + 2 * i) * G
            and 2 * v + 2 + 8 * G <= 4 * u + (8 * w + 2 * j + 4 * i) * G
            and 4 * u + 4 + (8 * w + 2 * j + 4 * i) * G <= 2 * v + 14 * G)


RES_PAIRS18 = [(c3, c12) for c3 in range(3) for c12 in (1, 3, 5, 7, 9, 11)]


def tile_flags(G, u, v):
    g = [geom523(G, u, v, w) for w in range(22)]
    return (any(g[6:14]), g[0] or g[5], g[1] or g[2] or g[3] or g[4], g[14] or g[21], g[15] or g[16] or g[18],
            g[17] or g[19] or g[20])


def tile_covered(flags, c3, c12):
    has_all, m1, m3, r1, r3, r5 = flags
    r = (4 * c3 + 5 * c12) % 6
    return has_all or (m1 if c12 % 4 == 1 else m3) or (r1 if r == 1 else (r3 if r == 3 else r5))


def tile_score(flags):
    has_all, m1, m3, r1, r3, r5 = flags
    rc = int(r1) + int(r3) + int(r5)
    return (9 if has_all or m1 else 3 * rc) + (9 if has_all or m3 else 3 * rc)


def odd_list523(G, t):
    """The entries of oddList523 G t, in order (a generator)."""
    m = 6 * G * t
    for u in range(4 * G):
        for v in range(4 * G):
            fl = tile_flags(G, u, v)
            for c3, c12 in RES_PAIRS18:
                if tile_covered(fl, c3, c12):
                    for a in range(2 * t - 2):
                        for bb in range(t - 2):
                            yield 8 * m * (6 * t * u + 3 + 3 * a + c3) + (12 * t * v + 12 + 12 * bb + c12)


def even_list523(m, P):
    """The entries of evenList523 m = E1 ++ E2 ++ E3 (a generator)."""
    for k in range(2 * m):
        for j in range(4 * m):
            yield P[4 * m + j] - P[2 * k]
    for a in range(2 * m):
        for d in range(2 * m - a):
            yield P[4 * m + 2 * (a + d) + 1] - P[4 * m + 2 * a]
    for a in range(2 * m):
        for d in range(2 * m - a - 1):
            yield P[4 * m + 2 * (a + d + 1)] - P[4 * m + 2 * a + 1]


def check_list(gen, mark, parity):
    """Length of a list of run sums that is duplicate-free, of one parity, and inside the run sums `mark`."""
    seen = bytearray(len(mark))
    length = 0
    for x in gen:
        assert 0 <= x < len(mark) and mark[x] and x % 2 == parity and not seen[x]
        seen[x] = 1
        length += 1
    return length


def check_seq523_bound(t, total_score):
    m, n = 72 * t, 576 * t
    s = seq523(m)
    assert is_perm(s) and fixed_parity_zero(s) and flat_shape(s, 2)
    mark = sum_marks(s)
    S = mark.count(1)
    assert check_list(even_list523(m, prefix(s)), mark, 0) == 12 * m * m                       # evenList523_spec
    assert check_list(odd_list523(12, t), mark, 1) == total_score * ((2 * t - 2) * (t - 2))    # oddList523_spec
    assert 13824 * S + 3246912 * n >= 4471 * n * n, (t, S)                                    # seq523_lower_bound
    return n, S


def section_shape_blindness():
    print("=== Section 5: ShapeBlindness.lean (CNT-23): window blindness, one swap, flat 523, the 4-regime span ===")
    rng = random.Random(11)
    exhaustive = 0
    for pi in itertools.permutations(range(1, 7)):
        for t1 in itertools.permutations(range(3)):
            for t2 in itertools.permutations(range(3)):
                sigma = [pi[t1[j]] for j in range(3)] + [pi[3 + t2[j]] for j in range(3)]
                check_same_window(list(pi), sigma, 2, 3)
                exhaustive += 1
    for _ in range(200):
        W, L = rng.randint(1, 6), rng.randint(1, 10)
        pi = list(range(1, W * L + 1))
        rng.shuffle(pi)
        check_same_window(pi, window_shuffle(rng, pi, W, L), W, L)
    print(f"  sameWindowMultiset_prefSum_boundary, _prefSum_close (|P_sigma - P_pi| <= L n), _isPerm: every window"
          f" shuffle of every permutation of 1..6 (W = 2, L = 3; {exhaustive} pairs) and 200 random cases")
    fpz_sources = [digit_lane_seq(3, 2, *tables(3, 1, *PAT3)), digit_lane_seq(9, 2, *tables(3, 2, *PAT3)),
                   seq523(2), seq523(3), min_digit_seq(12, 1, *OV12), min_digit_seq(8, 2, *PAT8)]
    tested = 0
    for src in fpz_sources:
        assert fixed_parity_zero(src)
        n = len(src)
        for L in [d for d in range(1, n + 1) if n % d == 0]:
            for _ in range(8):
                sigma = window_shuffle(rng, src, n // L, L, keep_parity=True)
                Pp, Ps = prefix(src), prefix(sigma)
                assert all(Ps[i] % 2 == Pp[i] % 2 for i in range(n + 1))           # sameParityWindowMultiset_prefParity
                assert fixed_parity_zero(sigma)
                tested += 1
    print(f"  sameParityWindowMultiset_prefParity (prefix parities kept, FixedParityZero carried over): {tested}"
          f" parity-keeping window shuffles of six 5:3 designs, every window length dividing n")
    worst = Fraction(0)
    count = 0
    plist = [(b, k, pi, e) for b, kmax in ((2, 6), (3, 3), (4, 3), (5, 2)) for pi, e in all_patterns(b)
             for k in range(1, kmax + 1)]
    plist += [(8, k, *PAT8) for k in (1, 2)] + [(12, k, *OV12) for k in (1, 2)] + [(14, k, *PAT14) for k in (1, 2)]
    plist += [(b, 2, *random_pattern(rng, b)) for b in range(6, 13) for _ in range(5)]
    for b, k, pi, e in plist:
        seq = min_digit_seq(b, k, pi, e)
        assert flat_shape(seq, b + 1)                                                 # minDigitSeq_hasFlatMacroShape
        worst = max(worst, flat_ratio(seq) / (b + 1))
        count += 1
    print(f"  minDigitSeq_hasFlatMacroShape (C = b + 1): {count} (base, level, pattern) cases; the largest"
          f" max|2P(i) - i(n + 1)| / ((b + 1) n) is {float(worst):.4f}")
    assert [len(table_pairs(3, f, *PAT3)) for f in (ff_pair, gg_pair, gf_pair)] == [7, 7, 8]
    gap_rows = []
    for W, k in [(W, k) for W in range(1, 7) for k in range(1, 4)] + [(1, 4), (2, 4), (3, 4)] + \
            [(16, 1), (16, 2), (16, 3), (16, 4)]:
        n, L = W * 2 * 3 ** k, 2 * 3 ** k
        sn, dg = snake_seq(W * 3 ** k), snake_window_digit(W, 3, k, *PAT3)
        assert is_perm(sn) and is_perm(dg)
        assert all(sorted(sn[w * L:(w + 1) * L]) == sorted(dg[w * L:(w + 1) * L]) for w in range(W))
        S_sn, S_dg = S_count(sn), S_count(dg)
        assert 4 * S_sn >= n * n + 2 * n and S_dg <= (2 * W * W + 2 * W) * 8 ** k + n   # sameWindowMultiset_microscopic_gap
        gap_rows.append((W, k, n, S_sn, S_dg))
    print("  sameWindowMultiset_microscopic_gap (same W-windows; 4 S(snake) >= n^2 + 2n; S(snakeWindowDigit) <="
          " (2W^2 + 2W) 8^k + n), W = 1..6 with k = 1..3, W = 1..3 with k = 4, W = 16 (win16) with k = 1..4; table sizes"
          " 7, 7, 8:")
    for W, k, n, a, b2 in gap_rows:
        if (k == 3 and W in (1, 6)) or (k == 4 and W in (3, 16)):
            print(f"    W = {W}, k = {k}, n = {n}: S(snake)/n^2 = {a / n ** 2:.4f}, S(snakeWindowDigit)/n^2 = {b2 / n ** 2:.4f}")
    info = []
    for r in list(range(1, 101)) + [288]:
        n = 12 * r
        sw, sn = snake_one_swap(r), snake_seq(6 * r)
        assert is_perm(sw) and flat_shape(sw, 3)                                      # snakeOneSwap_isPerm, _hasFlatMacroShape
        Ps, Pn = prefix(sw), prefix(sn)
        assert all(Ps[i] - Pn[i] == (7 * r - 1 if 2 * r < i <= 8 * r + 1 else 0) for i in range(n + 1))  # snakeOneSwap_prefix
        if r % 2 == 1:
            assert all(sw[i] % 2 == sn[i] % 2 for i in range(n)) and fixed_parity_one(sw)  # snakeOneSwap_odd_fixedParityOne
        S_sw = S_count(sw)
        if r >= 5:
            assert 4 * S_count(sn) >= n * n + 2 * n and 9 * S_sw <= 2 * n * n + 36 * n + 54   # snake_one_swap_drop
        else:
            info.append((r, 9 * S_sw <= 2 * n * n + 36 * n + 54))
    print(f"  snake_one_swap_drop and its parts (IsPerm, flat shape C = 3, the prefix shift 7r - 1 on (2r, 8r + 1],"
          f" parities and FixedParityOne for odd r, 9S <= 2n^2 + 36n + 54): r = 5..100 and r = 288 (n = 3456)")
    print(f"    (outside the hypothesis r >= 5, the upper bound holds at r = 1..4: {[ok for _, ok in info]})")
    for m in range(1, 61):
        s = seq523(m)
        assert is_perm(s) and fixed_parity_zero(s) and flat_shape(s, 2)               # seq523_isPerm, _fixedParityZero, _flat
        if m <= 24:
            assert check_list(even_list523(m, prefix(s)), sum_marks(s), 0) == 12 * m * m  # evenList523_spec
    total, covered_ok = 0, True
    for u in range(48):
        for v in range(48):
            fl = tile_flags(12, u, v)
            sc = tile_score(fl)
            covered_ok &= sc == sum(1 for c3, c12 in RES_PAIRS18 if tile_covered(fl, c3, c12))
            total += sc
    assert covered_ok and total == 22548                                              # tileScore523_eq_filter_len, totalScore523_12
    print("  seq523 (m = 1..60): IsPerm, FixedParityZero, HasFlatMacroShape n 2; evenList523_spec (12 m^2 distinct even"
          " run sums) for m <= 24; totalScore523 12 = 22548 and every tile score = its covered classes")
    for t in (3, 4, 5):
        n, S = check_seq523_bound(t, total)
        print(f"  seq523_lower_bound t = {t} (n = {n}): oddList523_spec ({total * (2 * t - 2) * (t - 2)} distinct odd run"
              f" sums), 13824 S + 3246912 n >= 4471 n^2 with S/n^2 = {S / n ** 2:.6f} >= 4471/13824 - 234.875/n")
    # flat_macro_shape_microscopic_span at k = 3: n = 2 12^3 = 3456, r = 288, t = 6
    k = 3
    n = 2 * 12 ** k
    dig, one, sna = min_digit_seq(12, k, *OV12), snake_one_swap(2 * 12 ** (k - 1)), snake_seq(12 ** k)
    t = 6 * 12 ** (k - 3)
    for s in (dig, one, sna, seq523(72 * t)):
        assert len(s) == n and is_perm(s) and flat_shape(s, 24)
    assert fixed_parity_zero(dig) and fixed_parity_zero(seq523(72 * t))
    S_dig, S_one, S_sna = S_count(dig), S_count(one), S_count(sna)
    _, S_523 = check_seq523_bound(t, total)
    assert S_dig * 10000 ** k <= 4 * 803100 ** k + n * 10000 ** k
    assert 9 * S_one <= 2 * n * n + 36 * n + 54
    assert n * n + 2 * n <= 4 * S_sna <= n * n + 6 * n
    assert 13824 * S_523 + 3246912 * n >= 4471 * n * n
    print(f"  flat_macro_shape_microscopic_span at k = 3 (n = {n}), all four IsPerm with HasFlatMacroShape n 24:")
    print(f"    digit_ov12 (5:3) S/n^2 = {S_dig / n ** 2:.6f} (bound (4 803100^3 / 10^12 + n)/n^2 ="
          f" {(4 * 803100 ** 3 / 10 ** 12 + n) / n ** 2:.6f}); snakeOneSwap {S_one / n ** 2:.6f} (<= 2/9 + O(1/n));")
    print(f"    the snake {S_sna / n ** 2:.6f} (1/4 + O(1/n)); 523 (5:3) {S_523 / n ** 2:.6f} (>= 0.323423 - O(1/n))")
    print("  Section 5 passed.")


# ------------------------------------------------------------------------------------------------------------------
# Section 6: VarLaneDesign.lean
# ------------------------------------------------------------------------------------------------------------------

def section_var_lane_design():
    print("=== Section 6: VarLaneDesign.lean (CNT-35): the lane design with unequal blocks ===")
    rng = random.Random(13)
    for _ in range(400):                                                              # varLane_perm, _isPerm, _append
        B = rng.randint(1, 12)
        sizes = [rng.randint(1, 5) for _ in range(B)]
        V, W = list(range(B)), list(range(B))
        rng.shuffle(V)
        rng.shuffle(W)
        lst = var_lane_list(B, lambda v: sizes[v], V, W)
        assert len(lst) == 2 * sum(sizes) and is_perm(lst) and is_perm(lst + [len(lst) + 1])
    print("  varLane_perm, varLane_isPerm, varLane_append_isPerm: 400 random designs (B <= 12, sizes 1..5)")
    for _ in range(400):                                                              # varLane_const_eq
        B, M = rng.randint(1, 8), rng.randint(1, 5)
        V = [rng.randint(0, 3 * B) for _ in range(B)]                                 # no bound on V is needed
        Y = [rng.randint(0, 2 * B) for _ in range(B)]                                 # hY: Y u <= 2B
        assert var_lane_list(B, lambda v: M, V, [2 * B - y for y in Y]) == digit_lane_seq(B, M, V, Y)
    print("  varLane_const_eq: with sizes M and W = 2B - Y the design is digitLaneSeq entry by entry (400 random"
          " tables, any V, Y <= 2B)")
    for _ in range(300):                                                              # offs_extended, offs_add_periodic
        M, B = rng.randint(0, 5), rng.randint(0, 30)
        ext = [rng.random() < 0.5 for _ in range(B)]
        assert sum(M + int(x) for x in ext) == M * B + sum(ext)
        Pp = rng.randint(1, 6)
        base = [rng.randint(0, 6) for _ in range(Pp)]
        size = [base[v % Pp] for v in range(60)]
        x = rng.randint(0, 40)
        assert sum(size[:x + Pp]) == sum(size[:x]) + sum(size[:Pp])
    print("  offs_extended and offs_add_periodic: 300 random cases")
    for b in range(1, 6):
        for k in range(0, 5):
            B = b ** k
            for x in range(B):
                assert digit_rev(b, k, x) < B and digit_rev(b, k, digit_rev(b, k, x)) == x     # digitRev_lt, _invol
            for y in range(b ** (k + 1)):
                assert digit_rev(b, k + 1, y) == digit_rev(b, k, y % B) * b + y // B           # digitRev_top
            for s in range(B + 1):
                assert sum(1 for v in range(B) if digit_rev(b, k, v) < s) == s                 # digitRev_count
    print("  digitRev_lt, digitRev_top, digitRev_invol, digitRev_count: every x and s, bases 1..5, k = 0..4")
    built = 0
    for b, pi, e, ks in ((3, *PAT3, (0, 1, 2, 3)), (8, *PAT8, (1, 2)), (12, *OV12, (1, 2)), (14, *PAT14, (1, 2))):
        for k in ks:
            B = b ** k
            V, Y = tables(b, k, pi, e)
            assert valid_upper(B, V, Y)                                               # validUpperVY_of_pattern
            for M in ((1, 2, 3) if B <= 64 else (1, 2)):
                for s in range(B + 1):
                    d = digit_rev_design(b, k, pi, e, M, s)
                    assert len(d) == 2 * (M * B + s) and is_perm(d)                   # digitRev_design_size, _isPerm
                    built += 1
    print(f"  digitRev_design_size and digitRev_design_isPerm: {built} designs (PATTERNS[3] k <= 3, PATTERNS[8],"
          f" digit_ov12, PATTERNS[14] k <= 2; M = 1..3; every s <= b^k)")
    print("  Section 6 passed.")


# ------------------------------------------------------------------------------------------------------------------
# Section 7: VarLaneParity.lean
# ------------------------------------------------------------------------------------------------------------------

def size_decomp(b, m, even_M=False, step=1):
    """Some (k, M, s) with 2 <= M < 2b, s < b^k and m = M b^k + step s (M even if asked)."""
    k = 0
    while b ** k <= m:
        Bk = b ** k
        for M in range(2, 2 * b):
            if even_M and M % 2:
                continue
            rest = m - M * Bk
            if rest >= 0 and rest % step == 0 and rest // step < Bk:
                return k, M, rest // step
        k += 1
    return None


def ext_main(b, k, s, x):
    if k == 0:
        return 0
    return (s // b ** (k - 1)) * (x // b) + ext_main(b, k - 1, s % b ** (k - 1), x // b)


def section_var_lane_parity():
    print("=== Section 7: VarLaneParity.lean (CNT-36): the 5:3 colour, every size, the extended count ===")
    rng = random.Random(17)
    for _ in range(500):                                                              # fiveThree_of_list, list_of_fiveThree
        lst = [rng.randint(0, 9) for _ in range(rng.randint(0, 14))]
        assert is_five_three_at(0, lst) == fixed_parity_zero(lst)
    for _ in range(300):                                                              # varLane_fixedParityZero
        B = rng.randint(1, 10)
        sizes = [2 * rng.randint(1, 3) for _ in range(B)]
        V, W = list(range(B)), list(range(B))
        rng.shuffle(V)
        rng.shuffle(W)
        assert fixed_parity_zero(var_lane_list(B, lambda v: sizes[v], V, W))
    print("  fiveThree_of_list / list_of_fiveThree (500 lists); varLane_fixedParityZero (300 designs, even sizes)")
    hyp = 0
    for B in (1, 2, 3):
        for V in itertools.permutations(range(B)):
            for Y in itertools.permutations(range(B + 1, 2 * B + 1)):
                for M in (2, 4, 6):
                    assert fixed_parity_zero(digit_lane_seq(B, M, V, Y))             # digitLane_fixedParityZero_of_even
                for M in (3, 5, 7):
                    if any((V[u] + Y[u]) % 2 == 0 for u in range(B - 1)):
                        assert not fixed_parity_zero(digit_lane_seq(B, M, V, Y))     # digitLane_not_fixedParityZero_of_odd
                        hyp += 1
    print(f"  digitLane_fixedParityZero_of_even (M = 2, 4, 6) and digitLane_not_fixedParityZero_of_odd (M = 3, 5, 7):"
          f" every valid table for B <= 3 ({hyp} cases meet the odd hypothesis)")
    for b, pi, e, ks in ((3, *PAT3, (0, 1, 2)), (8, *PAT8, (0, 1, 2)), (12, *OV12, (0, 1)), (14, *PAT14, (0, 1))):
        for k in ks:
            B = b ** k
            V, Y = tables(b, k, pi, e)
            for M in (1, 2, 3, 4):
                for s in range(B + 1):
                    d = digit_rev_design(b, k, pi, e, M, s, c=2)
                    assert len(d) == 2 * (M * B + 2 * s) and is_perm(d)               # digitRev2_design_size, _isPerm
                    if M % 2 == 0:
                        assert fixed_parity_zero(d)                                   # digitRev2_design_fixedParityZero
            seq = digit_lane_seq(B, 2, V, Y)
            assert sum(seq) % 2 == (B * 2) % 2 and sum(digit_lane_seq(B, 3, V, Y)) % 2 == (B * 3) % 2   # lane_sum_parity
    print("  digitRev2_design_size, _isPerm, _fixedParityZero (M even), lane_sum_parity: PATTERNS[3], [8] k <= 2,"
          " digit_ov12, PATTERNS[14] k <= 1, M = 1..4, every s")
    plist = [(3, *PAT3), (8, *PAT8), (12, *OV12), (14, *PAT14)] + [(b, *random_pattern(rng, b)) for b in range(2, 10)
                                                                    for _ in range(6)]
    odd_cases = 0
    for b, pi, e in plist:
        for k in range(0, 3):
            for d in range(b - 1):
                assert (digit_sum(b, pi, k + 1, d) + y_val(b, k + 1, pi, e, d)) % 2 == (pi[d] + e[d] + b) % 2   # pattern_low_digit_parity
        if any((pi[d] + e[d] + b) % 2 == 0 for d in range(b - 1)) and b ** 2 <= 200:
            for k in (0, 1):
                V, Y = tables(b, k + 1, pi, e)
                for M in (3, 5):
                    assert not fixed_parity_zero(digit_lane_seq(b ** (k + 1), M, V, Y))  # pattern_odd_not_fixedParityZero
                    odd_cases += 1
    print(f"  pattern_low_digit_parity (levels 1..3) and pattern_odd_not_fixedParityZero ({odd_cases} level/M cases):"
          f" the four patterns and 48 random patterns of bases 2..9")
    iff_cases = 0
    for b, pi, e, levels in ((3, *PAT3, (1, 2, 3)), (8, *PAT8, (1, 2)), (14, *PAT14, (1, 2)), (12, *OV12, (1, 2))):
        for lev in levels:
            V, Y = tables(b, lev, pi, e)
            for M in range(2, 8):
                assert fixed_parity_zero(digit_lane_seq(b ** lev, M, V, Y)) == (M % 2 == 0)   # pattern_fiveThree_iff_even, ov12_
                iff_cases += 1
    print(f"  pattern_fiveThree_iff_even and ov12_fiveThree_iff_even (5:3 exactly when M is even): {iff_cases} cases,"
          f" levels 1..3 (base 3) and 1..2, M = 2..7")
    for b in (2, 3, 8, 12, 14):
        for m in range(2, 3001):
            k, M, s = size_decomp(b, m)
            assert 2 <= M < 2 * b and s < b ** k and m == M * b ** k + s              # size_decomp
    sizes_ok = 0
    for b, pi, e in ((3, *PAT3), (12, *OV12)):
        for n in range(4, 402):
            k, M, s = size_decomp(b, n // 2)
            d = digit_rev_design(b, k, pi, e, M, s)
            if n % 2 == 1:
                d = d + [n]
            assert len(d) == n and is_perm(d)                                         # every_even_size, every_odd_size
            if n >= 8 and n % 4 in (0, 1):
                n0 = 4 * (n // 4)
                k2, M2, s2 = size_decomp(b, n0 // 2, even_M=True, step=2)
                d2 = digit_rev_design(b, k2, pi, e, M2, s2, c=2)
                assert len(d2) == n0 and is_perm(d2) and fixed_parity_zero(d2)       # every_size_mod4_fiveThree
                if n % 4 == 1:
                    assert is_perm(d2 + [n]) and fixed_parity_zero(d2 + [n])         # fiveThree_append_odd
            sizes_ok += 1
    print(f"  size_decomp (m = 2..3000, bases 2, 3, 8, 12, 14); every_even_size, every_odd_size,"
          f" every_size_mod4_fiveThree, fiveThree_append_odd: n = 4..401 in bases 3 and 12 ({sizes_ok} sizes)")
    worst = 0
    for b, pi, e, ks in ((3, *PAT3, (1, 2, 3, 4)), (8, *PAT8, (1, 2)), (12, *OV12, (1, 2)), (14, *PAT14, (1, 2))):
        for k in ks:
            B = b ** k
            V, _ = tables(b, k, pi, e)
            for s in range(B):
                cnt = 0
                for x in range(B + 1):
                    em = ext_main(b, k, s, x)
                    assert em <= cnt <= em + k * b                                    # extCount_bounds
                    worst = max(worst, cnt - em)
                    if x < B and digit_rev(b, k, V[x]) < s:
                        cnt += 1
    print(f"  extCount_bounds extMain <= extCount <= extMain + k b: every s < b^k and x <= b^k (base 3 k <= 4, bases 8,"
          f" 12, 14 k <= 2); largest extCount - extMain {worst}")
    pad = 0
    for b, pi, e in ((3, *PAT3), (8, *PAT8), (12, *OV12), (14, *PAT14)):
        for k in (0, 1, 2):
            V, Y = tables(b, k, pi, e)
            for M in range(1, 6):
                if (b ** k * M) % 2:
                    continue
                base = digit_lane_seq(b ** k, M, V, Y)
                for r in range(2, 6):
                    padded = base + [len(base) + j + 1 for j in range(r)]             # mixedBasePaddedSeq
                    assert is_perm(padded) and not fixed_parity_zero(padded)          # padded_not_fixedParityZero
                    pad += 1
    print(f"  padded_not_fixedParityZero: {pad} padded designs (tail of 2..5 values, b^k M even)")
    for q in range(1, 9):
        for p in range(-10, 2 * q):
            for x in range(-9, 10):
                for y in range(-9, 10):
                    assert (q * y * (4 * q - p) <= (3 * q - p) * (2 * q * y - (2 * q - p) * x)
                            or q * y * (4 * q - p) <= (3 * q - p) * (q * (y + x)))                   # balance
        for p in range(-10, 20):
            assert (3 * q - p) * (2 * q * (3 * q - p) - (2 * q - p) * q) == q * (3 * q - p) * (4 * q - p)  # balance_tight
            assert (3 * q - p) * (q * ((3 * q - p) + q)) == q * (3 * q - p) * (4 * q - p)
    print("  balance (q > 0, p < 2q, all x, y in [-9, 9], q <= 8) and balance_tight (identities)")
    print("  Section 7 passed.")


# ------------------------------------------------------------------------------------------------------------------
# Section 8: VarLaneCount.lean
# ------------------------------------------------------------------------------------------------------------------

def level_data(b, pi, e, k, s):
    """Ecnt, Xcnt, Gsum, Rsum, Hsum and the tables of VarLaneCount.lean at level k with s extended values."""
    B = b ** k
    V, Y = tables(b, k, pi, e)
    W = [2 * B - y for y in Y]
    ext = [1 if digit_rev(b, k, v) < s else 0 for v in range(B)]
    E = [0]
    for v in range(B):
        E.append(E[-1] + ext[v])
    X, G, R, H = [0], [0], [0], [0]
    dE = lambda v: B * E[v] - s * v
    for u in range(B):
        X.append(X[-1] + ext[V[u]])
        G.append(G[-1] + (V[u] + 1 - W[u]))
        R.append(R[-1] + (E[V[u] + 1] - E[W[u]]))
        H.append(H[-1] + dE(V[u] + 1) - dE(W[u]))
    wF = [d * (natsub(2 * B, b) + 1) + pref_pe(pi, e, d) for d in range(b)]
    Fd = [digit_sum(b, wF, k, u) for u in range(B)]
    return dict(B=B, V=V, W=W, ext=ext, E=E, X=X, G=G, R=R, H=H, dE=dE, Fd=Fd)


def var_count_case(b, pi, e, k, M, c, s, planar, cover=True, runs=False, readings=()):
    """Checks one design (b, k, M, c, s); returns the measured |Delta|, |Xi|, |H| maxima and the counts."""
    L = level_data(b, pi, e, k, s)
    B, V, W, E, X, G, R, H, dE, Fd = (L[x] for x in ("B", "V", "W", "E", "X", "G", "R", "H", "dE", "Fd"))
    assert sum(L["ext"]) == s                                                         # Ecnt_top
    sz = [M + c * L["ext"][v] for v in range(B)]
    seq = var_lane_list(B, lambda v: sz[v], V, W)
    n = len(seq)
    assert n == 2 * (M * B + c * s) and is_perm(seq)                                  # n_eq; the design is a permutation
    P = prefix(seq)
    dec = [None] * n
    for u in range(B):
        Q = M * u + c * X[u]
        for i in range(sz[V[u]]):
            for p in (0, 1):
                t = 2 * (Q + i) + p
                assert dec[t] is None
                dec[t] = (u, i, p)
                assert P[t] == n * (Q + i) + M * (G[u] + p * V[u]) + c * (R[u] + p * E[V[u]]) + p * (1 + i)   # design_prefix
    assert all(x is not None for x in dec)                                            # position_decomp
    for u in range(B):
        assert G[u] == Fd[u] - 2 * B * u                                              # Gsum_eq
    for u in range(B + 1):
        assert B * R[u] - s * G[u] == H[u]                                            # Rsum_Hsum
    mD = max(abs(dE(v)) for v in range(B + 1))
    mX = max(abs(B * X[u] - s * u) for u in range(B + 1))
    mH = max(abs(h) for h in H)
    assert mD <= 2 * k * b ** (k + 1) and mX <= 2 * k * b ** (k + 1) and mH <= 2 * k * (k + 1) * b ** (k + 2)  # *_bound
    if k >= 1:                                                                        # the one-digit scalings
        K = k - 1
        sig, sp = s // b ** K, s % b ** K
        L2 = level_data(b, pi, e, K, sp)
        dE2 = L2["dE"]
        for y in range(b ** K + 1):
            assert E[b * y] == sig * y + L2["E"][y]                                   # Ecnt_mul
            assert dE(b * y) == b * dE2(y)                                            # DeltaE_mul
            assert X[b * y] == sig * y + L2["X"][y]                                   # Xcnt_mul
            assert H[b * y] == b * L2["H"][y]                                         # Hsum_mul
            if y < b ** K:                                                            # hterm_block
                assert H[b * y + b] - H[b * y] == b * (L2["H"][y + 1] - L2["H"][y])
    CX, CT = 4 * k * b, 4 * k * (k + 1) * b * b + 4 * k * b
    if cover:                                                                         # run_mem_cover, per endpoint pair
        Phi = lambda p, u: Fd[u] + p * V[u]
        for u1 in range(B):
            for u2 in range(B):
                du = u2 - u1
                a = (X[u2] - X[u1]) - (s * du) // B
                assert -CX <= a <= CX
                for p1 in (0, 1):
                    for p2 in (0, 1):
                        z = (du, Phi(p2, u2) - Phi(p1, u1) - 2 * B * du)
                        assert z[1] == (G[u2] + p2 * V[u2]) - (G[u1] + p1 * V[u1])
                        if (p1, p2) == (1, 0):
                            assert (-z[0], -z[1]) in planar["GF"]
                        else:
                            assert z in planar[{(0, 0): "FF", (1, 1): "GG", (0, 1): "GF"}[(p1, p2)]]
                        dT = (R[u2] + p2 * E[V[u2]]) - (R[u1] + p1 * E[V[u1]])
                        cc = dT - (s * z[1]) // B
                        assert -CT <= cc <= CT
    if runs:                                                                          # runVal reproduces every run sum
        for t1 in range(n):
            u1, i1, p1 = dec[t1]
            for t2 in range(t1 + 1, n):
                u2, i2, p2 = dec[t2]
                du = u2 - u1
                dG = (G[u2] + p2 * V[u2]) - (G[u1] + p1 * V[u1])
                a = (X[u2] - X[u1]) - (s * du) // B
                cc = ((R[u2] + p2 * E[V[u2]]) - (R[u1] + p1 * E[V[u1]])) - (s * dG) // B
                dX, dT = (s * du) // B + a, (s * dG) // B + cc
                pos = M * du + c * dX + i2 - i1
                Sv = n * pos + M * dG + c * dT + p2 * (1 + i2) - p1 * (1 + i1)
                Lv = 2 * pos + p2 - p1
                for A0, B0 in ((1, 0), (2, 1), (3, 5)):
                    assert abs(A0 * Sv + B0 * Lv) == A0 * (P[t2] - P[t1]) + B0 * (t2 - t1)
    counts = []
    readings = tuple(readings) + (((3, 5),) if readings else ())
    for A0, B0 in readings:                                                           # digitRev_design_planar_bound
        S = S_count(seq, A0, B0)
        bound = (len(planar["FF"]) + len(planar["GG"]) + 2 * len(planar["GF"])) * (
            (2 * CX + 1) * ((2 * CT + 1) * ((M + c) * (M + c)))) + n
        assert S <= bound
        if (b, pi, e) == (12, *OV12):                                                 # base12_design_bound
            assert S * 10000 ** k <= 8 * 803100 ** k * ((2 * CX + 1) * ((2 * CT + 1) * ((M + c) * (M + c)))) + \
                2 * (M * B + c * s) * 10000 ** k
        counts.append((S, bound))
    return mD / B, mX / B, mH / B, counts


def section_var_lane_count():
    print("=== Section 8: VarLaneCount.lean (CNT-39, METH-114): the count of the digit-reversed design ===")
    rng = random.Random(19)
    plan = [(3, PAT3, 1, None, True), (3, PAT3, 2, None, True), (3, PAT3, 3, None, False),
            (8, PAT8, 1, None, True), (8, PAT8, 2, 6, False), (12, OV12, 1, None, True), (12, OV12, 2, 3, False),
            (14, PAT14, 1, None, False)]
    for b, (pi, e), k, sample, runs in plan:
        B = b ** k
        D = digit_sets(b, pi, e)
        planar = {kind: expand(b, D[kind], k) for kind in D}
        ss = list(range(B)) if sample is None else sorted({0, B - 1, B // 2} | set(rng.sample(range(B), sample)))
        worst = (0, 0, 0)
        cases = 0
        for M in (1, 2, 3):
            for c in (1, 2):
                for s in ss:
                    r = var_count_case(b, pi, e, k, M, c, s, planar, cover=sample is None or (M, c) == (1, 1),
                                       runs=runs, readings=((1, 0), (2, 1)) if (M, c, s) == (2, 1, ss[-1]) else ())
                    worst = tuple(max(x, y) for x, y in zip(worst, r[:3]))
                    cases += 1
                    if r[3]:
                        last = (M, c, ss[-1], r[3])
        M, c, s, cnts = last
        which = "every s" if sample is None else f"{len(ss)} values of s"
        print(f"  b = {b}, k = {k}: {cases} designs (M = 1..3, c = 1, 2, {which}): IsPerm, design_prefix,"
              f" position_decomp, Gsum_eq, Rsum_Hsum, the scalings, the cover{', runVal at every run' if runs else ''}")
        print(f"    measured max |B E - s v|/B = {worst[0]:.3f}, |B X - s u|/B = {worst[1]:.3f}, |H|/B = {worst[2]:.3f};"
              f" proved {2 * k * b}, {2 * k * b}, {2 * k * (k + 1) * b * b}")
        print(f"    |P_k| FF, GG, GF = {len(planar['FF'])}, {len(planar['GG'])}, {len(planar['GF'])}; at M = {M}, c = {c},"
              f" s = {s}: S = {cnts[0][0]} (v), {cnts[1][0]} (2v + 1), {cnts[2][0]} (3v + 5) against the bound"
              f" {cnts[0][1]} (holds, vacuously)")
    scal = 0
    for b, (pi, e), Ks in ((3, PAT3, (0, 1, 2)), (8, PAT8, (0, 1)), (12, OV12, (0, 1)), (14, PAT14, (0, 1))):
        for K in Ks:
            BK = b ** K
            for s in range(b * BK):                                   # Ecnt_mul, DeltaE_mul, Xcnt_mul hold for every y, q
                sig, sp = s // BK, s % BK
                E1, E0, X1, X0 = [0], [0], [0], [0]
                for v in range(3 * b * BK):
                    E1.append(E1[-1] + (1 if digit_rev(b, K + 1, v) < s else 0))
                    X1.append(X1[-1] + (1 if digit_rev(b, K + 1, digit_sum(b, pi, K + 1, v)) < s else 0))
                for v in range(3 * BK):
                    E0.append(E0[-1] + (1 if digit_rev(b, K, v) < sp else 0))
                    X0.append(X0[-1] + (1 if digit_rev(b, K, digit_sum(b, pi, K, v)) < sp else 0))
                for y in range(3 * BK + 1):
                    assert E1[b * y] == sig * y + E0[y] and X1[b * y] == sig * y + X0[y]
                    assert b * BK * E1[b * y] - s * b * y == b * (BK * E0[y] - sp * y)
                    scal += 1
    print(f"  Ecnt_mul, DeltaE_mul, Xcnt_mul (stated for every y, q) also beyond the design, y, q <= 3 b^K: {scal} cases")
    print("  (the cover is checked for every pair of block endpoints: |a| <= CX = 4kb, |cc| <= CT = 4k(k + 1)b^2 + 4kb,"
          " and the planar point in P_k(D_FF), P_k(D_GG), P_k(D_GF) or -P_k(D_GF); for bases 8 and 12 at k = 2 on the"
          " sampled s with M = c = 1)")
    D12 = digit_sets(12, *OV12)
    assert [len(D12[x]) for x in ("FF", "GG", "GF")] == [85, 77, 88]                  # the sizes of ov12c_D_FF, _GG, _GF
    for k in (1, 2):
        for kind, Pk in (("FF", 801015), ("GG", 762923), ("GF", 803100)):
            assert len(expand(12, D12[kind], k)) * 10000 ** k <= 2 * Pk ** k          # ov12_counts
    print("  ov12_counts at k = 1, 2: |P_k| 10000^k <= 2 P^k for P = 801015, 762923, 803100 (digit sets of digit_ov12"
          " computed here: 85, 77, 88 points, the lengths of the lists copied into VarLaneCount.lean)")
    Kb12 = lambda k: (2 * (4 * k * 12) + 1) * ((2 * (4 * k * (k + 1) * 144 + 4 * k * 12) + 1) * 144)
    Kb12f = lambda k: (2 * (4 * k * 12) + 1) * ((2 * (4 * k * (k + 1) * 144 + 4 * k * 12) + 1) * 625)
    assert Kb12(1) == 97 * 2401 * 144 and all(Kb12(k) == (96 * k + 1) * (1152 * k * (k + 1) + 96 * k + 1) * 144
                                              for k in range(1, 50))
    every, five = 0, 0
    for n in range(24, 401):
        k = 1
        while 2 * 12 ** (k + 1) <= n:
            k += 1
        assert 2 * 12 ** k <= n < 2 * 12 ** (k + 1)
        h = n // 2
        M, s = h // 12 ** k, h % 12 ** k
        d = digit_rev_design(12, k, *OV12, M, s)
        if n % 2:
            d = d + [n]
        assert len(d) == n and is_perm(d)
        for A0, B0 in ((1, 0), (2, 1)):                                               # base12_every_n_bound
            assert S_count(d, A0, B0) * 10000 ** k <= 8 * 803100 ** k * Kb12(k) + 2 * n * 10000 ** k
        every += 1
        if n >= 48 and n % 4 in (0, 1):                                               # base12_fiveThree_bound
            n0 = 4 * (n // 4)
            k2, M2, s2 = size_decomp(12, n0 // 2, even_M=True, step=2)
            d2 = digit_rev_design(12, k2, *OV12, M2, s2, c=2) + ([n] if n % 4 == 1 else [])
            assert k2 >= 1 and 4 * 12 ** k2 <= n < 52 * 12 ** k2
            assert len(d2) == n and is_perm(d2) and fixed_parity_zero(d2)
            assert S_count(d2) * 10000 ** k2 <= 8 * 803100 ** k2 * Kb12f(k2) + 2 * n * 10000 ** k2
            five += 1
    print(f"  base12_every_n_bound (n = 24..400, #34 and 2v + 1) and base12_fiveThree_bound (n = 48..400, n = 0, 1 mod 4,"
          f" FixedParityZero): {every} and {five} sizes; IsPerm and the level window are real checks, the count bounds")
    print(f"    hold vacuously here: 8 803100 Kb12(1) / 10^4 = {8 * 803100 * Kb12(1) // 10000} > n(n + 1)/2 for every n < 3456")
    print("  Section 8 passed.")


# ------------------------------------------------------------------------------------------------------------------
# Section 9: SnakeLowerBound.lean
# ------------------------------------------------------------------------------------------------------------------

def split_snake(q, m, off, n):
    out = []
    for i in range(n):
        if i < off or i >= off + q * m:
            out.append(i + 1)
        else:
            r, col = (i - off) % q, (i - off) // q
            out.append(off + r * m + col + 1 if r % 2 == 0 else off + (r + 1) * m - col)
    return out


def section_snake_lower_bound():
    print("=== Section 9: SnakeLowerBound.lean (FAM-65): agent_13's split snake against the run 1 + t .. q + t ===")
    assert split_snake(4, 3, 1, 15) == [1, 2, 7, 8, 13, 3, 6, 9, 12, 4, 5, 10, 11, 14, 15]
    assert split_snake(4, 5, 7, 30) == [1, 2, 3, 4, 5, 6, 7, 8, 17, 18, 27, 9, 16, 19, 26, 10, 15, 20, 25, 11, 14, 21,
                                        24, 12, 13, 22, 23, 28, 29, 30]
    print("  the two `example`s (the Python generator's output at (q, m, off) = (4, 3, 1) and (4, 5, 7)) hold")
    cases = 0
    for h in range(0, 6):
        m = 2 * h + 1
        for t in range(0, 4):
            off = t * m + h
            for q in range(0, 15):
                for extra in (0, 4):
                    n = off + q * m + extra
                    sn = split_snake(q, m, off, n)
                    assert is_perm(sn)
                    for r in range(q):                                                # snake_col0, _even, _odd
                        v = sn[off + r]
                        assert (v + h == m * (r + 1 + t)) if r % 2 == 0 else (v == m * (r + 1 + t) + h)
                    for r1 in range(q):                                               # col0_run, decode
                        for ln in range(1, q - r1 + 1):
                            s = sum(sn[off + r1: off + r1 + ln])
                            T = sum(r + 1 + t for r in range(r1, r1 + ln))
                            ev = sum(1 for r in range(r1, r1 + ln) if r % 2 == 0)
                            assert s + h * ev == m * T + h * (ln - ev) and (s + h) // m == T
                    ident = [i + 1 + t for i in range(q)]
                    assert S_count(ident) <= S_count(sn)                              # snake_ge_run (t = 0: snake_ge_identity)
                    cases += 1
    print(f"  snake_ge_run S(1 + t, ..., q + t) <= S(split snake) with snake_col0, col0_run and decode: {cases} cases"
          f" (h = 0..5, m = 2h + 1, t = 0..3, off = tm + h, q = 0..14, n = off + qm and off + qm + 4); every split"
          f" snake built is a permutation (not stated in the file)")
    print("  Section 9 passed.")


if __name__ == "__main__":
    section_flat_floor()
    section_digit_recurrence()
    section_lane_constant()
    section_snake_retention()
    section_shape_blindness()
    section_var_lane_design()
    section_var_lane_parity()
    section_var_lane_count()
    section_snake_lower_bound()
    print()
    print("ALL MIN SIDE CHECKS PASSED.")

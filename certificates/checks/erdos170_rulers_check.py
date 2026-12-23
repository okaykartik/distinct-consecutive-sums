#!/usr/bin/env python3
"""
Stdlib-only companion check for the Erdos #170 ruler files (research archive: `erdos34_research/lean_oe/`).
Run from the repository root:  python3 -I checks/erdos170_rulers_check.py

  1. `lean/FourierCeiling170.lean` (CNT-31, CNT-32, CNT-33, BND-37).  Each definition is re-implemented from the
     Lean text (Nat semantics: x % 0 = x, x / 0 = 0) and each statement is tested exhaustively at small sizes and
     on random cases:
       tiling_forces_ap; class_zero_waste with zero_targets, totalPairs_split, totalPairs_nodup; ruler_colour_bound,
       marksFrom_one_colour, pairsDiv_one_colour; Wichmann W(r, 2r) (wichGaps_sum, wichMarks_split,
       wichmann_class_zero_waste, wichmann_totalPairs, wichmann_waste_of_complete, wichmann_complete_5);
       expandAt_length, diffMult_expandAt; sum_diffMult_multi, bochner_multi_eq / bochner_multi_identity and
       multi_leech_dirichlet with exact rational points z on the unit circle; multi_leech_bound on instances.
     `dirichlet_kernel_leech_bound` (the unit z with 2 Re sum z^d <= -0.434467 N + 20000) is StableLeech's and is
     checked by `checks/stable_leech_check.py`; here it is used, not rechecked.
  2. `lean/RelaxWitness170.lean` (BND-38).  The nine weight lists W, thresholds T and ceilings L are read from the
     Lean file, the nine `relax_ceiling_*` statements are parsed, and every condition is recomputed: length K + 1,
     corr W j >= T for every lag j = 1..K, 10^6 (sum W)^2 <= L K T, and W_i <= 10^6 with T = 10^12 for the capped
     two.  The L are compared with the values of BND-38's ledger row.
  3. `lean/RulerSqrt3.lean` (METH-101, METH-102).  Every identity and inequality over a range of its variables
     (a degree-2 identity checked at 3 or more points holds for all q), the as-if recursion behind
     `complete_bottom_values`, and the premises of `b6_holes` on real B6 x Singer sets (q = 2, 3, 4, 5, 7, 8, 9;
     the Singer sets are found by search) and of `complete_repeats` on Wichmann's complete rulers.
"""

import os
import random
import re
from collections import Counter
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN_DIR = os.path.join(HERE, "..", "lean")


def read_lean(name):
    with open(os.path.join(LEAN_DIR, name), encoding="utf-8") as fh:
        return fh.read()


# ---------------------------------------------------------------------------------------------------------------
# Lean Nat semantics and the definitions of StableLeech / ColourBound / FourierCeiling170
# ---------------------------------------------------------------------------------------------------------------

def lmod(a, q):
    return a if q == 0 else a % q


def ldiv(a, q):
    return 0 if q == 0 else a // q


def diff_mult(A, d):
    """StableLeech.diffMult: ordered pairs of list entries (a, b) with b < a and a - b = d."""
    return sum(1 for a in A for b in A if b < a and a - b == d)


def diff_mult_table(A, N):
    """diffMult A d for d = 1..N, from the value counts (same as diff_mult, faster)."""
    c = Counter(A)
    keys = sorted(c)
    out = [0] * (N + 1)
    for i, a in enumerate(keys):
        for b in keys[:i]:
            d = a - b
            if d <= N:
                out[d] += c[a] * c[b]
    return out


def pos_diff_count(A, N):
    t = diff_mult_table(A, N)
    return sum(1 for d in range(1, N + 1) if t[d] > 0)


def pair_count(P, L):
    return sum(1 for a in L for b in L if P(a, b))


def total_pairs(A):
    return pair_count(lambda a, b: b < a, A)


def pairs_div(A, q):
    return pair_count(lambda a, b: b < a and lmod(a - b, q) == 0, A)


def pairs_not_div(A, q):
    return pair_count(lambda a, b: b < a and lmod(a - b, q) != 0, A)


def cover_count(B, w, x):
    return sum(1 for b in B if b <= x <= b + w)


def marks_from(p, gs):
    out = [p]
    for g in gs:
        p += g
        out.append(p)
    return out


def zeros(q, gs):
    return sum(1 for v in gs if lmod(v, q) == 0)


def cnt(a, L):
    return sum(1 for x in L if x == a)


def wich_gaps(r):
    return [1] * r + [r + 1] + [2 * r + 1] * r + [4 * r + 3] * (2 * r) + [2 * r + 2] * (r + 1) + [1] * r


def wich_N(r):
    return 12 * r * r + 14 * r + 3


def expand_at(p, W):
    out = []
    for i, w in enumerate(W):
        out += [p + i] * w
    return out


def corr(W, d):
    return sum(W[i] * W[i + d] for i in range(len(W) - d)) if d < len(W) else 0


def self_pairs(A):
    """FourierCeiling170.selfPairs, by its recursion: 1 + 2 eqCount a as + selfPairs as."""
    s = 0
    for i, a in enumerate(A):
        s += 1 + 2 * sum(1 for b in A[i + 1:] if b == a)
    return s


# exact Gaussian rationals
def cmul(u, v):
    return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def cpows(z, n):
    out = [(Fraction(1), Fraction(0))]
    for _ in range(n):
        out.append(cmul(out[-1], z))
    return out


def unit_points():
    """Exact points of the unit circle: ((1 - t^2)/(1 + t^2), 2t/(1 + t^2)) and the four axis points."""
    pts = [(Fraction(1), Fraction(0)), (Fraction(-1), Fraction(0)), (Fraction(0), Fraction(1)),
           (Fraction(0), Fraction(-1))]
    for t in (Fraction(1, 2), Fraction(1, 3), Fraction(2, 3), Fraction(3, 2), Fraction(1, 7), Fraction(5, 12),
              Fraction(7, 3), Fraction(-2, 5), Fraction(11, 4), Fraction(1, 20)):
        den = 1 + t * t
        pts.append(((1 - t * t) / den, 2 * t / den))
    for z in pts:
        assert z[0] * z[0] + z[1] * z[1] == 1
    return pts


# ---------------------------------------------------------------------------------------------------------------
# Section 1: FourierCeiling170.lean
# ---------------------------------------------------------------------------------------------------------------

def check_tiling():
    """tiling_forces_ap: an exact cover of [lo, hi] by windows [b, b + w] has every b = lo (mod w + 1)."""
    covers = 0
    tested = 0
    for lo in range(0, 4):
        for length in range(0, 13):            # hi - lo
            hi = lo + length
            for w in range(0, length + 2):
                cand = list(range(lo, hi - w + 1))  # every b with lo <= b and b + w <= hi (hypothesis hin)
                for mask in range(1 << len(cand)):
                    B = [cand[i] for i in range(len(cand)) if mask >> i & 1]
                    tested += 1
                    if all(cover_count(B, w, x) == 1 for x in range(lo, hi + 1)):
                        covers += 1
                        assert all((b - lo) % (w + 1) == 0 for b in B), (lo, hi, w, B)
                        # the only exact covers are the progressions lo, lo + (w + 1), ... ending at hi - w
                        assert B == list(range(lo, hi + 1, w + 1)) and (hi - lo + 1) % (w + 1) == 0
    # lists with repeated entries: the hypotheses never hold (x = b is covered twice), so nothing to check,
    # but confirm the count is computed with multiplicity as in the Lean filter
    assert cover_count([2, 2], 1, 2) == 2
    print(f"  tiling_forces_ap: {tested} window sets B on [lo, hi], lo <= 3, hi - lo <= 12, every w; "
          f"{covers} exact covers, each one colour mod w + 1 (each the progression from lo)")


def check_class_zero():
    """class_zero_waste and its parts, with Lean's Nat semantics (q = 0 included)."""
    rng = random.Random(170)
    cases = 0
    # exhaustive: every subset A of {0..N}, N <= 9, every q <= N + 2
    for N in range(0, 10):
        for mask in range(1 << (N + 1)):
            A = [i for i in range(N + 1) if mask >> i & 1]
            tp = total_pairs(A)
            assert 2 * tp + len(A) == len(A) * len(A)                       # totalPairs_nodup
            pdc = pos_diff_count(A, N)
            for q in range(0, N + 3):
                pd = pairs_div(A, q)
                assert tp == pd + pairs_not_div(A, q)                        # totalPairs_split
                assert pdc + pd <= tp + ldiv(N, q), (A, N, q)                # class_zero_waste
                cases += 1
    # zero_targets
    for N in range(0, 60):
        for q in range(0, 15):
            assert sum(1 for i in range(N) if lmod(i + 1, q) == 0) == ldiv(N, q)
    # random lists with repeats (the Lean statement does not ask for distinct marks)
    for _ in range(3000):
        N = rng.randint(0, 30)
        A = [rng.randint(0, N) for _ in range(rng.randint(0, 14))]
        q = rng.randint(0, N + 3)
        tp, pd = total_pairs(A), pairs_div(A, q)
        assert tp == pd + pairs_not_div(A, q)
        assert pos_diff_count(A, N) + pd <= tp + ldiv(N, q), (A, N, q)
        cases += 1
    print(f"  class_zero_waste (with zero_targets, totalPairs_split, totalPairs_nodup): {cases} cases "
          f"(every subset of {{0..N}}, N <= 9, every q <= N + 2, q = 0 included; 3000 random lists with repeats)")


def check_colour():
    """ruler_colour_bound, marksFrom_one_colour, pairsDiv_one_colour."""
    rng = random.Random(1701)
    cases = 0

    def gap_lists(maxlen, maxval):
        lists = [[]]
        frontier = [[]]
        for _ in range(maxlen):
            frontier = [g + [v] for g in frontier for v in range(maxval + 1)]
            lists += frontier
        return lists

    for gs in gap_lists(5, 3):
        marks = marks_from(0, gs)
        for q in range(0, 7):
            cols = [lmod(m, q) for m in marks]
            Z = zeros(q, gs)
            M = len(gs) - Z
            for a in range(0, max(q, max(cols) if q == 0 else 0) + 2):
                c = cnt(a, cols)
                assert 2 * c <= 2 * Z + M + 3, (gs, q, a)                     # ruler_colour_bound
                assert c <= Z + (M + 1) // 2 + 1                               # = Z + ceil(M/2) + 1
                cases += 1
    for _ in range(2000):
        gs = [rng.randint(0, 12) for _ in range(rng.randint(0, 20))]
        q = rng.randint(1, 9)
        cols = [m % q for m in marks_from(0, gs)]
        Z = zeros(q, gs)
        for a in range(q):
            assert 2 * cnt(a, cols) <= 2 * Z + (len(gs) - Z) + 3
            cases += 1
    # a run of gaps divisible by q is one colour, and then every pair is in class 0
    for _ in range(1000):
        q = rng.randint(1, 9)
        p = rng.randint(0, 40)
        gs = [q * rng.randint(0, 6) for _ in range(rng.randint(0, 10))]
        M = marks_from(p, gs)
        assert all(m % q == p % q for m in M)                                   # marksFrom_one_colour
        assert pairs_div(M, q) == total_pairs(M)                                # pairsDiv_one_colour
        cases += 1
    print(f"  ruler_colour_bound, marksFrom_one_colour, pairsDiv_one_colour: {cases} cases "
          f"(every gap list over 0..3 of length <= 5 with q <= 6 and every colour a; random longer ones)")


def check_wichmann(R=60):
    """Wichmann W(r, 2r): its counts, the step-(4r + 3) progression and the forced waste; W(5, 10) complete."""
    complete_upto = -1
    for r in range(0, R + 1):
        gs = wich_gaps(r)
        N = wich_N(r)
        assert sum(gs) == N and len(gs) == 6 * r + 2                           # wichGaps_sum, wichGaps_length
        marks = marks_from(0, gs)
        assert len(marks) == 6 * r + 3 and len(set(marks)) == len(marks)       # wichMarks_length, _nodup
        assert all(0 <= m <= N for m in marks)                                   # wichMarks_le
        # wichMarks_split: the 2r + 1 marks from (r + 1)(2r + 1) with step 4r + 3 are consecutive marks
        start = (r + 1) * (2 * r + 1)
        prog = [start + k * (4 * r + 3) for k in range(2 * r + 1)]
        i = marks.index(start)
        assert marks[i:i + 2 * r + 1] == prog
        assert len({m % (4 * r + 3) for m in prog}) == 1
        diffs = {a - b for a in marks for b in marks if b < a}
        pdc = sum(1 for d in diffs if 1 <= d <= N)
        tp = len(marks) * (len(marks) - 1) // 2
        assert tp == N + (6 * r * r + r)                                         # wichmann_totalPairs
        assert 2 * pdc + 2 * (r * (2 * r + 1)) + (6 * r + 3) <= (6 * r + 3) ** 2 + 2 * (N // (4 * r + 3))
        # the reading of the docstring: at least r(2r + 1) - floor(N/(4r + 3)) pairs repeat a difference
        assert tp - pdc >= r * (2 * r + 1) - N // (4 * r + 3)
        if pdc == N:
            assert tp - pdc == 6 * r * r + r                                     # wichmann_waste_of_complete
            if complete_upto == r - 1:
                complete_upto = r
    assert pos_diff_count(marks_from(0, wich_gaps(5)), wich_N(5)) == wich_N(5) == 373   # wichmann_complete_5
    assert diff_mult_table(marks_from(0, wich_gaps(5)), 373)[1:] == [diff_mult(marks_from(0, wich_gaps(5)), d)
                                                                      for d in range(1, 374)]
    r = R
    print(f"  Wichmann W(r, 2r), r = 0..{R}: lengths, marks, the step-(4r + 3) progression, totalPairs = N + 6r^2 + r "
          f"and the class-0 waste inequality all hold; W(5, 10) is complete (373 lags)")
    print(f"    side data (Wichmann 1963, quoted in the ledger, not a Lean claim beyond r = 5): W(r, 2r) is complete "
          f"for every r <= {complete_upto}; at r = {r} the bound forces {r * (2 * r + 1) - wich_N(r) // (4 * r + 3)} "
          f"of the {6 * r * r + r} repeated pairs")
    return complete_upto


def check_weights():
    """expandAt_length and diffMult_expandAt (weights as marks: diffMult (expandAt p W) d = corr W d)."""
    rng = random.Random(17017)
    cases = 0

    def weight_lists(maxlen, maxval):
        lists = [[]]
        frontier = [[]]
        for _ in range(maxlen):
            frontier = [g + [v] for g in frontier for v in range(maxval + 1)]
            lists += frontier
        return lists

    for W in weight_lists(5, 3):
        for p in (0, 3):
            A = expand_at(p, W)
            assert len(A) == sum(W)                                              # expandAt_length
            assert all(p <= a and a + 1 <= p + len(W) for a in A)                # expandAt_ge, expandAt_le
            for d in range(1, len(W) + 2):
                assert diff_mult(A, d) == corr(W, d), (W, p, d)                  # diffMult_expandAt
                cases += 1
    for _ in range(300):
        W = [rng.randint(0, 6) for _ in range(rng.randint(1, 16))]
        p = rng.randint(0, 5)
        A = expand_at(p, W)
        t = diff_mult_table(A, p + len(W) + 2)
        for d in range(1, len(W) + 2):
            assert t[d] == corr(W, d)
            cases += 1
    print(f"  expandAt_length, diffMult_expandAt: {cases} cases (every weight list over 0..3 of length <= 5, "
          f"p in {{0, 3}}, every lag; random longer ones)")


def check_bochner_leech():
    """sum_diffMult_multi, bochner_multi_eq / bochner_multi_identity, multi_leech_dirichlet, multi_leech_bound."""
    rng = random.Random(1956)
    Z = unit_points()
    eq_cases = 0
    for _ in range(250):
        N = rng.randint(0, 14)
        A = [rng.randint(0, N) for _ in range(rng.randint(0, 10))]
        sp = self_pairs(A)
        assert sp == sum(m * m for m in Counter(A).values())
        t = diff_mult_table(A, N)
        assert sp + 2 * sum(t[1:]) == len(A) * len(A)                          # sum_diffMult_multi
        for z in Z:
            P = cpows(z, N)
            s = (sum(P[a][0] for a in A), sum(P[a][1] for a in A))
            lhs = s[0] * s[0] + s[1] * s[1]
            rhs = sp + 2 * sum(t[i + 1] * P[i + 1][0] for i in range(N))
            assert lhs == rhs                                                   # bochner_multi_eq
            assert rhs >= 0                                                     # bochner_multi_identity
            eq_cases += 1
    # multi_leech_dirichlet: A = expandAt 0 W with positive weights covers every lag 1..K; T = the least cover.
    dir_cases = 0
    equal = 0
    for _ in range(200):
        K = rng.randint(1, 22)
        W = [rng.randint(1, 3) for _ in range(K + 1)]
        A = expand_at(0, W)
        T = min(corr(W, d) for d in range(1, K + 1))
        tK = diff_mult_table(A, K)
        assert all(tK[d] >= T for d in range(1, K + 1)) and all(0 <= a <= K for a in A)   # hcov, hb
        theta_t = Fraction(22467, 10000 * K)        # z near the minimiser of sum cos(d theta), theta ~ 4.4934/K
        den = 1 + theta_t * theta_t
        zs = Z + [((1 - theta_t * theta_t) / den, 2 * theta_t / den)]
        for z in zs:
            P = cpows(z, K)
            re_sum = sum(P[d][0] for d in range(1, K + 1))
            lhs = 2 * (T * K)
            rhs = len(A) * len(A) + T * (2 * re_sum)
            assert lhs <= rhs, (W, z)                                           # multi_leech_dirichlet
            equal += lhs == rhs
            dir_cases += 1
        assert 2434467 * (T * K) <= 1000000 * (len(A) * len(A)) + 20000000000 * T     # multi_leech_bound
    print(f"  sum_diffMult_multi and bochner_multi_eq (exact, 14 rational unit points z): {eq_cases} cases, "
          f"lists with repeats, N <= 14")
    print(f"  multi_leech_dirichlet: {dir_cases} cases (positive weights on 0..K, K <= 22, T = least cover, "
          f"z near the minimiser included); 2TN <= RHS always, with equality in {equal} cases "
          f"(e.g. W = [1, 1], z = -1)")
    P = cpows((Fraction(-1), Fraction(0)), 1)
    assert 2 * (1 * 1) == len(expand_at(0, [1, 1])) ** 2 + 1 * (2 * P[1][0])


def check_fourier_ceiling():
    print("=== Section 1: FourierCeiling170.lean (CNT-31, CNT-32, CNT-33, BND-37) ===")
    check_tiling()
    check_class_zero()
    check_colour()
    complete_upto = check_wichmann()
    check_weights()
    check_bochner_leech()
    # multi_leech_bound on Wichmann's complete rulers (T = 1), where N passes 8215 and the bound has content
    for r in range(0, complete_upto + 1):
        N, M = wich_N(r), 6 * r + 3
        assert 2434467 * N <= 1000000 * M * M + 20000000000
    print(f"  multi_leech_bound on W(r, 2r), r <= {complete_upto} (T = 1, N up to {wich_N(complete_upto)}): holds")
    print("  Section 1 PASSED")
    return complete_upto


# ---------------------------------------------------------------------------------------------------------------
# Section 2: RelaxWitness170.lean
# ---------------------------------------------------------------------------------------------------------------

LEDGER_BND38 = {"79": 2454781, "120": 2448448, "153": 2446792, "200": 2443842, "300": 2442387, "400": 2441865,
                "600": 2440631, "C79": 2458060, "C153": 2450626}


def check_relax_witness():
    print("=== Section 2: RelaxWitness170.lean (BND-38) ===")
    src = read_lean("RelaxWitness170.lean")
    Ws = {m.group(1): [int(x) for x in m.group(2).split(",")]
          for m in re.finditer(r"def W(C?\d+) : List Nat := \[([0-9,\s]*)\]", src)}
    Ts = {m.group(1): int(m.group(2)) for m in re.finditer(r"def T(C?\d+) : Nat := (\d+)", src)}
    Ls = {m.group(1): int(m.group(2)) for m in re.finditer(r"def L(C?\d+) : Nat := (\d+)", src)}
    stmt = re.compile(
        r"theorem relax_ceiling_(C?\d+) :\s*"
        r"\u2203 W : List Nat, W\.length = (\d+) \u2227 \(\u2200 a \u2208 expandAt 0 W, a \u2264 (\d+)\) \u2227\s*"
        r"\(\u2200 i, i < (\d+) \u2192 T(C?\d+) \u2264 diffMult \(expandAt 0 W\) \(i \+ 1\)\) \u2227\s*"
        r"1000000 \* \(\(expandAt 0 W\)\.length \* \(expandAt 0 W\)\.length\) \u2264 L(C?\d+) \* \((\d+) \* T(C?\d+)\)"
        r"( \u2227\s*\(\u2200 w \u2208 W, w \u2264 1000000\))?")
    stmts = {m.group(1): m for m in stmt.finditer(src)}
    covs = {}
    for m in re.finditer(r"theorem cov(C?\d+)_(\d+) : coverRange W(C?\d+) T(C?\d+) (\d+) (\d+) = true", src):
        assert m.group(1) == m.group(3) == m.group(4)
        covs.setdefault(m.group(1), []).append((int(m.group(5)), int(m.group(6))))
    names = sorted(Ws, key=lambda s: (s.startswith("C"), int(s.lstrip("C"))))
    assert set(names) == set(Ts) == set(Ls) == set(stmts) == set(covs) == set(LEDGER_BND38), names
    for name in names:
        W, T, L, st = Ws[name], Ts[name], Ls[name], stmts[name]
        K = int(name.lstrip("C"))
        capped = name.startswith("C")
        # the statement's constants are the ones checked here
        assert int(st.group(2)) == K + 1 and int(st.group(3)) == K and int(st.group(4)) == K
        assert st.group(5) == st.group(6) == st.group(8) == name and int(st.group(7)) == K
        assert (st.group(9) is not None) == capped
        # the coverRange chunks of the proof cover the lags 1..K exactly
        lags = sorted(j for lo, c in covs[name] for j in range(lo + 1, lo + c + 1))
        assert lags == list(range(1, K + 1))
        # len, cover, bound, cap
        assert len(W) == K + 1
        cover = [corr(W, j) for j in range(1, K + 1)]
        assert min(cover) >= T, (name, min(cover), T)
        S = sum(W)
        assert 1000000 * (S * S) <= L * (K * T)
        if capped:
            assert T == 10 ** 12 and max(W) <= 10 ** 6
        assert L == LEDGER_BND38[name]
        # the value the witness gives, and what Leech's bound for weights says about it (BND-37)
        val = Fraction(S * S, K * T)
        assert val <= Fraction(L, 10 ** 6)
        assert 2434467 * (T * K) <= 1000000 * (S * S) + 20000000000 * T
        tag = "capped, weights in [0, 1]" if capped else "uncapped"
        print(f"  K = {K:3d} ({tag:25s}): {len(W)} weights, T = {T}, least cover - T = {min(cover) - T}, "
              f"(sum W)^2/(K T) = {float(val):.7f} <= L/10^6 = {L / 10 ** 6:.6f}")
    print(f"  all {len(names)} relax_ceiling_* statements parsed from the Lean file and recomputed; "
          f"the nine L equal BND-38's ledger values")
    print("  Section 2 PASSED")


# ---------------------------------------------------------------------------------------------------------------
# Section 3: RulerSqrt3.lean
# ---------------------------------------------------------------------------------------------------------------

B6 = [0, 1, 4, 10, 12, 17]


def planar_difference_set(q):
    """A set of q + 1 residues mod v = q^2 + q + 1 whose differences are every nonzero residue once (by search)."""
    v = q * q + q + 1
    k = q + 1
    used = [False] * v
    used[0] = True
    cur = [0, 1]
    used[1] = used[v - 1] = True

    def rec():
        if len(cur) == k:
            return True
        for x in range(cur[-1] + 1, v):
            new = []
            ok = True
            for y in cur:
                for d in ((x - y) % v, (y - x) % v):
                    if used[d] or d in new:
                        ok = False
                        break
                    new.append(d)
                if not ok:
                    break
            if ok:
                for d in new:
                    used[d] = True
                cur.append(x)
                if rec():
                    return True
                cur.pop()
                for d in new:
                    used[d] = False
        return False

    assert rec()
    D = list(cur)
    assert sorted((a - b) % v for a in D for b in D if a != b) == list(range(1, v))
    return D


def check_ruler_sqrt3(complete_upto):
    print("=== Section 3: RulerSqrt3.lean (METH-101, METH-102) ===")
    # gap_blind_margin, stable_at_36_5
    assert 31 * 216 == 91 * 72 + 144 and 144 * 108 == 72 * 216
    assert Fraction(31, 72) - Fraction(91, 216) == Fraction(1, 108)
    assert 36 - 5 == 31 and 31 * 2 * 36 == 31 * 72
    # b6_T, b6_M, b6_holes, b6_stable (identities in q), b6_stable_below (q >= 1)
    for q in range(0, 3001):
        T = (6 * q + 5) * (3 * q + 3)
        M2 = (6 * q + 6) * (6 * q + 6)
        assert T == 18 * (q * q) + 33 * q + 15
        assert M2 == 36 * (q * q) + 72 * q + 36
        assert 2 * T + 1 == 31 * (q * q + q + 1) + (5 * (q * q) + 35 * q)
        assert 10 * (3 * T) + 990 * q == 10 * M2 + 36 * (5 * (q * q) + 35 * q) + 90
        below = (10 * (3 * T) < 10 * M2 + 36 * (5 * (q * q) + 35 * q)) and (M2 < 3 * T)
        assert below == (q >= 1), q
        if q >= 1:
            h = Fraction(5 * q * q + 35 * q, 2)
            ratio = (3 * T - M2) / h
            assert ratio == Fraction(36, 5) - Fraction(2 * (99 * q - 9), 5 * q * q + 35 * q) < Fraction(36, 5)
    print("  gap_blind_margin (31/72 - 91/216 = 1/108), stable_at_36_5, b6_T, b6_M, b6_holes, b6_stable: hold for "
          "q = 0..3000; b6_stable_below holds exactly for q >= 1 (fails at q = 0, so its hypothesis is needed); "
          "(3T - M^2)/h = 36/5 - 2(99q - 9)/(5q^2 + 35q) < 36/5")
    # the premise of b6_holes on real sets: v*B6 + D, D a Singer (planar) set mod v
    rows = []
    for q in (2, 3, 4, 5, 7, 8, 9):
        v = q * q + q + 1
        D = planar_difference_set(q)
        S = sorted(v * b + c for b in B6 for c in D)
        n = 6 * q + 5
        T = n * (n + 1) // 2
        assert T == (6 * q + 5) * (3 * q + 3) and len(set(S)) == n + 1 == 6 * q + 6
        assert 0 <= S[0] and S[-1] <= T                                          # fits in [0, n(n + 1)/2]
        pos = {a - b for a in S for b in S if b < a}
        assert len(pos) == (31 * v - 1) // 2 and (31 * v - 1) % 2 == 0          # (31v - 1)/2 differences
        h = T - len(pos)                                                          # holes in [1, T]
        assert 2 * T + 1 == 31 * v + 2 * h and 2 * h == 5 * q * q + 35 * q        # b6_holes on the real set
        rows.append(f"q={q}: {len(pos)}/n^2 = {len(pos) / (n * n):.4f}")
    print("  b6_holes on real B6 x Singer sets (B6 = {0,1,4,10,12,17}, Singer sets found by search), "
          "(31v - 1)/2 distinct differences and 2h = 5q^2 + 35q:")
    print("    " + "; ".join(rows) + f"  (31/72 = {31 / 72:.4f})")
    # complete_repeats: the hypothesis 3(L + 1) <= (M + 2)^2 gives M^2 - 11M - 2 <= 3(M(M - 1) - 2L)
    cases = 0
    for M in range(-400, 401):
        lmax = ((M + 2) * (M + 2)) // 3 - 1                 # the largest L with 3(L + 1) <= (M + 2)^2
        for L in list(range(lmax - 40, lmax + 1)) + [-10 ** 6, -1, 0]:
            if 3 * (L + 1) <= (M + 2) * (M + 2):
                assert M * M - 11 * M - 2 <= 3 * (M * (M - 1) - 2 * L), (M, L)
                cases += 1
        # the conclusion is the hypothesis rearranged (both say 3L <= M^2 + 4M + 1): it fails just above lmax
        assert not (M * M - 11 * M - 2 <= 3 * (M * (M - 1) - 2 * (lmax + 1)))
    # on Wichmann's complete rulers (M = 6r + 3 marks, length L = N): the hypothesis holds, and the repeated
    # runs M(M - 1)/2 - L = 6r^2 + r are at least (M^2 - 11M - 2)/6
    for r in range(0, complete_upto + 1):
        M, L = 6 * r + 3, wich_N(r)
        assert 3 * (L + 1) <= (M + 2) ** 2
        assert 6 * (M * (M - 1) // 2 - L) >= M * M - 11 * M - 2
    print(f"  complete_repeats: {cases} integer pairs (M, L), |M| <= 400, L up to the largest allowed; "
          f"its conclusion is its hypothesis rearranged; Wichmann W(r, 2r), r <= {complete_upto}, satisfy both")
    # above_flat_stays_above (Int)
    cases = 0
    for D in range(-200, 201):
        for a in range(-200, 201):
            num = 3 * D + 8 * a
            if num % 32 == 0 and D < 8 * a:
                assert D < 8 * (num // 32)
                cases += 1
    # complete_bottom_values: the numerals, and the as-if recursion they come from (in 1536ths of n^2):
    # bottom 256 = 1/6; odd loss = block / 4; next block = 144 (= 3/32) + odd loss; fixed point 192 = 1/8, odd 48
    assert 6 * 256 == 1536 and 32 * 144 == 3 * 1536 and 8 * 192 == 1536 and 32 * 48 == 1536
    block = Fraction(256)
    odd = []
    for k in range(1, 40):
        o = block / 4
        odd.append(o)
        block = 144 + o
        assert o > 48 and block > 192
    assert odd[:3] == [64, 52, 49] and Fraction(64, 1536) == Fraction(1, 24) and Fraction(52, 1536) == Fraction(13, 384)
    assert 144 + 48 == 192 and 4 * 48 == 192
    # complete_bottom_route
    c20 = Fraction(610037, 1497600)
    assert c20 - Fraction(1, 24) == Fraction(547637, 1497600) and c20 - Fraction(1, 32) == Fraction(563237, 1497600)
    assert 547637 < 563237
    print(f"  above_flat_stays_above: {cases} integer cases; complete_bottom_values: odd losses 64, 52, 49 (1/24, "
          f"13/384, 49/1536) and above 48 = 1/32 at every k <= 39; complete_bottom_route: "
          f"{547637 / 1497600:.5f} < {563237 / 1497600:.5f}")
    print("  Section 3 PASSED")


if __name__ == "__main__":
    upto = check_fourier_ceiling()
    check_relax_witness()
    check_ruler_sqrt3(upto)
    print()
    print("ALL ERDOS170 RULERS CHECKS PASSED.")

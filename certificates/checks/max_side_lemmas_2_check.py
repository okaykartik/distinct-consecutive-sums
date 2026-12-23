#!/usr/bin/env python3
"""
Stdlib-only companion check for eleven Lean files mirrored from the research archive's `lean_oe/` (Erdos #34, the
maximum side, and the odd problem 2v + 1).  Run from the repository root:

    python3 -I checks/max_side_lemmas_2_check.py

Every section rechecks the main statements of one file with exact integer or Fraction arithmetic, independently of
the Lean: brute force over all small cases, random arrangements of moderate size, or a recomputation of the stated
value from the file's own definitions.  Claim IDs are those of the archive's CLAIMS.md.

   1. TwoGrids.lean      (METH-51)  the two-colouring: parity of a run from its end prefix sums, the left and right
                                     pairings, a dead family, reversal, and the family sizes.
   2. PairsLemma.lean    (ODD-1, ODD-3)  an EE run and an OO run with one sum give two odd-sum runs with one sum;
                                     with no holes up to M (EvenCover) every OO run up to M does; the odd block of a
                                     build with the odd values first.
   3. StrictCount.lean   (CNT-10)   one odd coincidence makes S <= T/2 + odd runs strict; 16 S <= 7 n^2 + 16 n on
                                     O||E permutations with such a pair, and on those with pi(1) + pi(2) <= n.
   4. SortedDensity.lean (METH-56)  the increasing arrangement 1, 2, 3, ...: run sums, windows, harmonic sums, the
                                     density bounds, and the odd-divisor correspondence.
   5. StepBlocks.lean    (METH-61)  the column count col, its step bound, the shortfall sum, one and B steps, the
                                     snake step against the sorted step.
   6. SizeRules.lean     (METH-68, METH-79, FAM-101)  second and third differences, uniqueness, the denominator of
                                     a class constant divides 2 d^2, the snake's even runs, the tables of constants.
   7. SplitLevels.lean   (METH-69)  a run at level r of v -> 2^r v + 2^r - 1, equal-length collisions, lengths mod
                                     2^r, full depth, the example 2 1 3 5 9 4 8 7 6 10 (45 against 44).
   8. PrimeForms.lean    (METH-83)  the 29 forms over prime powers, as rationals and cleared of denominators, and
                                     that each is the unique form with digits 0 <= d < p.
   9. StairCeiling.lean  (CAND-30)  Part 1 (ceiling_bound, general_from_ceiling, cell_bound, window_bound) on
                                     arrangements; Parts 2-4 recomputed from the definitions: ceiling_1..10, 12, 16,
                                     20, tent_1..10, all_runs_2, all_runs_4, best_1..best_4 over every layout, and the
                                     closed arithmetic (as_if_stair, values_close, tents_close, ...).
  10. RunDensity.lean    (METH-82)  the packing step, runs_density and slot_ceiling on arrangements with classes of
                                     prefix sums, band_eq_ov and band_le_window.
  11. StairOrders.lean   (CAND-30)  best_5 and best_6 over every layout, and each of the 25 + 216 chunk statements.

Sections 9 and 10 (StairCeiling, RunDensity) are enabled and run below (2026-12-18: `ceiling_20` refactored into a
4-way 200-cell kernel split and verified cleanly under Lean 4.37.0). Section 11 (StairOrders) is kept for when
`StairOrders.lean` (~25 min / 3.6 GB kernel check for `best_5`, `best_6`) is mirrored.

Not checked here: anything the Lean files themselves leave out (their "Not in Lean" lists), and whether the files
compile; that is the build's job.  Parts 2 to 4 of StairCeiling.lean and StairOrders.lean are values of a definition
(the ceiling of a stepped shape), not statements about arrangements, and are rechecked as such.
"""

import itertools
import random
from fractions import Fraction
from math import comb, gcd


def nsub(a, b):
    """Lean's truncated subtraction on Nat."""
    return a - b if a > b else 0


def prefix(v, N=None):
    """P[i] = v[0] + ... + v[i-1] for i = 0..N."""
    if N is None:
        N = len(v)
    P = [0]
    for i in range(N):
        P.append(P[-1] + v[i])
    return P


def all_sums(p):
    """E34OE.allConsecSums: the sums of the runs p[u..u+d], with multiplicity, in Lean's order."""
    n = len(p)
    out = []
    for u in range(n):
        s = 0
        for d in range(n - u):
            s += p[u + d]
            out.append(s)
    return out


def S_count(p):
    """E34OE.distinctSumCount."""
    return len(set(all_sums(p)))


def odd_coincidence(p):
    """Two runs with different starts and one odd sum (the hypothesis of strict_bound)."""
    first_start = {}
    n = len(p)
    for u in range(n):
        s = 0
        for d in range(n - u):
            s += p[u + d]
            if s % 2 == 1:
                if s in first_start and first_start[s] != u:
                    return True
                first_start.setdefault(s, u)
    return False


# ---------------------------------------------------------------------------------------------------------------------
# 1. TwoGrids.lean
# ---------------------------------------------------------------------------------------------------------------------

def check_two_grids():
    print("=== Section 1: TwoGrids.lean (METH-51) ===")
    rng = random.Random(20261217)
    cases = 0
    for _ in range(400):
        N = rng.randint(0, 24)
        v = [rng.randint(0, 9) for _ in range(2 * N + 4)]
        P = prefix(v, 2 * N + 3)
        for i in range(N + 1):
            for j in range(i, N + 1):
                # run_even_iff_same_colour
                assert ((P[j] - P[i]) % 2 == 0) == (P[i] % 2 == P[j] % 2)
        L = [v[2 * t] + v[2 * t + 1] for t in range(N + 1)]
        R = [v[2 * t + 1] + v[2 * t + 2] for t in range(N + 1)]
        PL, PR = prefix(L), prefix(R)
        for i in range(N + 1):
            assert P[2 * i] == PL[i] and P[2 * i + 1] == v[0] + PR[i]          # pre_even, pre_odd
            for j in range(N + 1):
                assert nsub(P[2 * j], P[2 * i]) == nsub(PL[j], PL[i])          # even_even_run
                assert nsub(P[2 * j + 1], P[2 * i + 1]) == nsub(PR[j], PR[i])  # odd_odd_run
        # odd values: the colour is the position
        w = [2 * rng.randint(0, 7) + 1 for _ in range(N + 1)]
        Q = prefix(w)
        for i in range(N + 1):
            assert Q[i] % 2 == i % 2                                           # pre_parity_of_odd
            for j in range(i, N + 1):
                assert (Q[j] - Q[i]) % 2 == (j - i) % 2                        # odd_run_parity
                assert ((Q[j] - Q[i]) % 2 == 0) == (i % 2 == j % 2)            # odd_run_even_iff
        # dead_family: every left pair has sum C
        C = rng.randint(0, 12)
        u = []
        for _ in range(N + 1):
            x = rng.randint(0, C)
            u += [x, C - x]
        U = prefix(u)
        for i in range(N + 1):
            for d in range(N + 1 - i):
                assert U[2 * (i + d)] - U[2 * i] == C * d
        # reversal_swaps: n = 2m + 1
        m = rng.randint(1, 12)
        z = [rng.randint(0, 9) for _ in range(2 * m + 1)]
        rev = lambda t: z[nsub(2 * m, t)]
        for t in range(m):
            assert rev(2 * t) + rev(2 * t + 1) == z[2 * (m - 1 - t) + 1] + z[2 * (m - 1 - t) + 2]
        # the meaning of pairs_split: a even and b odd prefix sums give C(a,2) + C(b,2) even-sum runs, a*b odd ones
        a = sum(1 for x in P[:N + 1] if x % 2 == 0)
        b = N + 1 - a
        ev = sum(1 for i in range(N + 1) for j in range(i + 1, N + 1) if (P[j] - P[i]) % 2 == 0)
        assert ev == comb(a, 2) + comb(b, 2) and N * (N + 1) // 2 - ev == a * b
        cases += 1
    print(f"  {cases} random sequences (lengths up to 51, values 0..9; odd values; constant left pair sums):")
    print("  run_even_iff_same_colour, odd_run_parity, odd_run_even_iff, even_even_run, odd_odd_run (every i, j, with")
    print("  truncated subtraction), dead_family and reversal_swaps hold")
    for a in range(80):
        for b in range(80):
            assert a * nsub(a, 1) + b * nsub(b, 1) + 2 * a * b == (a + b) * nsub(a + b, 1)   # pairs_split
    for t in range(200):
        assert t * nsub(t, 1) * 2 + 2 * t == 2 * t * t                                          # balanced_sizes
        assert 3 * t * nsub(3 * t, 1) + t * nsub(t, 1) + 4 * t == 10 * t * t                  # five_three_same
        assert 3 * t * t == 3 * (t * t) and (3 * t) * (3 * t) == 9 * (t * t)                  # five_three_cross, nine_to_one
    print("  pairs_split (a, b < 80), balanced_sizes, five_three_same, five_three_cross, nine_to_one (t < 200) hold;")
    print("  and the even-sum runs number C(a,2) + C(b,2) on every sequence tested")


# ---------------------------------------------------------------------------------------------------------------------
# 2. PairsLemma.lean
# ---------------------------------------------------------------------------------------------------------------------

def cover_limit(P):
    """The largest M such that every even s in 2..M is the sum of an EE run inside the given prefix sums."""
    ee = set()
    E = [x for x in P if x % 2 == 0]
    for i in range(len(E)):
        for j in range(i + 1, len(E)):
            ee.add(E[j] - E[i])
    M = 0
    while M + 2 in ee:
        M += 2
    return M + 1  # every even s <= M + 1 is covered as well


def pair_conclusion(P, l, j):
    """forced_of_cover's conclusion: some k, i with (k < l, i < j, P l - P k = P j - P i, odd) or the reverse."""
    N = len(P) - 1
    A = {P[l] - P[k] for k in range(l)}                      # k < l
    B = {P[j] - P[i] for i in range(j)}                      # i < j
    if any(x % 2 == 1 for x in A & B):
        return True
    A2 = {P[k] - P[l] for k in range(l + 1, N + 1)}          # l < k
    B2 = {P[i] - P[j] for i in range(j + 1, N + 1)}          # j < i
    return any(x % 2 == 1 for x in A2 & B2)


def has_coincidence(P):
    """PairsLemma.Coincidence on positions 0..N: two different runs with one odd sum."""
    seen = {}
    N = len(P) - 1
    for a in range(N + 1):
        for b in range(a + 1, N + 1):
            s = P[b] - P[a]
            if s % 2 == 1:
                if s in seen and seen[s] != (a, b):
                    return True
                seen.setdefault(s, (a, b))
    return False


def check_pairs_lemma():
    print("=== Section 2: PairsLemma.lean (ODD-1, ODD-3) ===")
    rng = random.Random(20261218)
    n_pairs = n_cover = n_single = n_five = n_five_c = 0
    for trial in range(4000):
        N = rng.randint(3, 16)
        if trial % 2 == 0:
            v = [rng.randint(1, 6) for _ in range(N)]
            m = 0
        else:
            m = rng.randint(3, N)
            v = [rng.choice((1, 3)) for _ in range(m)] + [rng.randint(1, 2) for _ in range(N - m)]
        P = prefix(v)
        # pairs: every EE run (k, i) and OO run (l, j) with one sum
        E = [x for x in range(N + 1) if P[x] % 2 == 0]
        O = [x for x in range(N + 1) if P[x] % 2 == 1]
        coin = has_coincidence(P)
        oo = {}
        for a in range(len(O)):
            for b in range(a + 1, len(O)):
                oo.setdefault(P[O[b]] - P[O[a]], []).append((O[a], O[b]))
        for a in range(len(E)):
            for b in range(a + 1, len(E)):
                k, i = E[a], E[b]
                for l, j in oo.get(P[i] - P[k], []):
                    ok1 = k < l and i < j and P[l] - P[k] == P[j] - P[i] and (P[l] - P[k]) % 2 == 1
                    ok2 = l < k and j < i and P[k] - P[l] == P[i] - P[j] and (P[k] - P[l]) % 2 == 1
                    assert ok1 or ok2, (v, k, i, l, j)
                    assert coin                                                        # coincidence
                    n_pairs += 1
        M = cover_limit(P)
        # forced_of_cover
        for l in O:
            for j in O:
                if l < j and P[j] - P[l] <= M:
                    assert pair_conclusion(P, l, j), (v, l, j, M)
                    n_cover += 1
        # single_value: an OO run whose sum is a value standing at an E point
        for l in O:
            for j in O:
                if l < j:
                    for q in range(N):
                        if P[q] % 2 == 0 and v[q] == P[j] - P[l]:
                            assert coin
                            n_single += 1
        if m:
            for j in range(m + 1):
                assert P[j] % 2 == j % 2                                               # odd_block_parity
            for p in range(1, m + 1, 2):
                for q in range(p + 2, m + 1, 2):
                    if P[q] - P[p] <= M:
                        assert pair_conclusion(P, p, q)                                # five_three_forced
                        n_five += 1
            if P[3] - P[1] <= M:
                assert coin                                              # five_three_coincidence
                n_five_c += 1
    assert min(n_pairs, n_cover, n_single, n_five, n_five_c) > 0
    print(f"  4000 random positive sequences (lengths 3..16; half with the first m >= 3 values odd):")
    print(f"  pairs / coincidence on {n_pairs} (EE run, OO run) pairs with one sum; forced_of_cover on {n_cover} OO runs")
    print(f"  under the cover; single_value on {n_single} cases; odd_block_parity; five_three_forced on {n_five} pairs of")
    print(f"  odd positions; five_three_coincidence on {n_five_c} builds: all hold")
    for m in range(0, 200):
        assert len(range(1, m + 1, 2)) == (m + 1) // 2
    print("  the odd positions p <= m number ceil(m/2), so the pairs are C(ceil(m/2), 2): C(n/4, 2) at m = n/2")


# ---------------------------------------------------------------------------------------------------------------------
# 3. StrictCount.lean
# ---------------------------------------------------------------------------------------------------------------------

def oe_perms(n):
    odds = [x for x in range(1, n + 1) if x % 2 == 1]
    evens = [x for x in range(1, n + 1) if x % 2 == 0]
    for a in itertools.permutations(odds):
        for b in itertools.permutations(evens):
            yield list(a) + list(b)


def check_strict_count():
    print("=== Section 3: StrictCount.lean (CNT-10) ===")
    rng = random.Random(20261219)
    # count_ge_two and odd_strict
    c2 = 0
    for _ in range(300):
        n = rng.randint(2, 14)
        p = list(range(1, n + 1))
        rng.shuffle(p)
        L = all_sums(p)
        starts = {}
        for u in range(n):
            s = 0
            for d in range(n - u):
                s += p[u + d]
                starts.setdefault(s, set()).add(u)
        for s, st in starts.items():
            if len(st) >= 2:
                assert L.count(s) >= 2
                c2 += 1
    od = 0
    for _ in range(2000):
        L = [rng.randint(0, 30) for _ in range(rng.randint(2, 25))]
        oddv = [x for x in L if x % 2 == 1]
        if any(L.count(x) >= 2 for x in oddv):
            assert len(set(oddv)) + 1 <= len(oddv)
            od += 1
    print(f"  count_ge_two on {c2} repeated sums of random permutations; odd_strict on {od} random lists: hold")
    # strict_bound: positive values with an odd-sum coincidence
    sb = 0
    for _ in range(1500):
        n = rng.randint(1, 16)
        p = [rng.randint(1, 12) for _ in range(n)]
        if odd_coincidence(p):
            L = all_sums(p)
            assert S_count(p) + 1 <= sum(p) // 2 + sum(1 for s in L if s % 2 == 1)
            sb += 1
    for n in range(1, 8):
        for p in itertools.permutations(range(1, n + 1)):
            if odd_coincidence(p):
                L = all_sums(p)
                assert S_count(p) + 1 <= sum(p) // 2 + sum(1 for s in L if s % 2 == 1)
                sb += 1
    print(f"  strict_bound on {sb} arrangements with a coincidence (random positive lists, every permutation n <= 7)")
    # oe_strict and oe_upper on every O||E permutation, n <= 10
    tot = withc = 0
    tight = 0
    for n in range(1, 12):
        for p in oe_perms(n):
            S = S_count(p)
            assert 16 * S <= 7 * n * n + 16 * n + 16                                  # oe_upper (OEUpper)
            if odd_coincidence(p):
                assert 16 * S <= 7 * n * n + 16 * n                                   # oe_strict
                withc += 1
                if 16 * S == 7 * n * n + 16 * n:
                    tight += 1
            tot += 1
    for _ in range(300):
        n = rng.randint(12, 40)
        odds = [x for x in range(1, n + 1) if x % 2 == 1]
        evens = [x for x in range(1, n + 1) if x % 2 == 0]
        rng.shuffle(odds)
        rng.shuffle(evens)
        p = odds + evens
        S = S_count(p)
        assert 16 * S <= 7 * n * n + 16 * n + 16
        if odd_coincidence(p):
            assert 16 * S <= 7 * n * n + 16 * n
            withc += 1
        tot += 1
    print(f"  oe_strict: {tot} O||E permutations (every one for n <= 11, 300 random for n = 12..40), {withc} with a")
    print(f"  coincidence, all with 16 S <= 7n^2 + 16n ({tight} of them with equality); oe_upper holds on all")
    # oe_strict_small_pair: k even >= 4, pi(1) + pi(2) <= n; the witness runs 1..q-1 and 3..q
    sp = 0
    sizes = [7, 8, 11]
    pool = []
    for n in sizes:
        pool += [(n, p) for p in oe_perms(n)]
    for _ in range(3000):
        n = rng.choice((12, 15, 16, 19, 20, 23, 24))
        odds = [x for x in range(1, n + 1) if x % 2 == 1]
        evens = [x for x in range(1, n + 1) if x % 2 == 0]
        rng.shuffle(odds)
        rng.shuffle(evens)
        pool.append((n, odds + evens))
    for n, p in pool:
        k = (n + 1) // 2
        assert k >= 3 and k % 2 == 0
        if p[1] + p[2] <= n:
            q = p.index(p[1] + p[2])
            assert q >= k
            P = prefix(p)
            sA, sB = P[q] - P[1], P[q + 1] - P[3]
            assert sA == sB and sA % 2 == 1
            assert 16 * S_count(p) <= 7 * n * n + 16 * n
            sp += 1
    print(f"  oe_strict_small_pair on {sp} O||E permutations with k even >= 4 and pi(1) + pi(2) <= n (every one at")
    print("  n = 7, 8, 11; random at n = 12..24): the runs from position 1 to q - 1 and from 3 to q have one odd sum,")
    print("  and 16 S <= 7n^2 + 16n")


# ---------------------------------------------------------------------------------------------------------------------
# 4. SortedDensity.lean
# ---------------------------------------------------------------------------------------------------------------------

def Srun(a, L):
    """SortedDensity.S: the sum a+1 + ... + a+L, by the recursion."""
    s = 0
    for i in range(L):
        s += a + i + 1
    return s


def check_sorted_density():
    print("=== Section 4: SortedDensity.lean (METH-56) ===")
    ST = [[Srun(a, L) for L in range(61)] for a in range(62)]
    for a in range(60):
        for L in range(60):
            s = ST[a][L]
            assert 2 * s == L * (2 * a + L + 1)                    # two_S
            assert ST[a + 1][L] == s + L                           # S_step
            assert s == ST[0][L] + a * L                           # S_shift
            assert L * (L + 1) <= 2 * s                            # S_min
            if L > 0:
                for b in range(a):
                    assert ST[b][L] != s                           # S_inj
    sums_of_len = []
    for L in range(0, 41):
        got, a = set(), 0
        while a <= 300:
            x = Srun(a, L)
            if x > 300:
                break
            got.add(x)
            a += 1
        sums_of_len.append(got)
    for s in range(0, 301):
        for L in range(0, 41):
            lhs = s in sums_of_len[L]
            Ms = range(0, 4) if L == 0 else ([2 * s // L] if (2 * s) % L == 0 else [])
            rhs = any(L * M == 2 * s and L < M and (L + M) % 2 == 1 for M in Ms)
            assert lhs == rhs, (s, L)                              # run_iff_factor
    print("  two_S, S_step, S_shift, S_min, S_inj (a, L < 60) and run_iff_factor (s <= 300, L <= 40) hold")

    def cnt(s, W, L, N):
        c, x = 0, Srun(0, L)
        for a in range(N):
            if a:
                x += L                                    # S(a, L) steps by L (S_step, checked above)
            if x > s + W:
                break
            if s < x:
                c += 1
        return c

    wl = wg = 0
    for s in range(0, 61):
        for W in range(0, 25):
            for L in range(1, 12):
                for N in (0, 1, 5, s + 1, s + W + 1, s + W + 5):
                    c = cnt(s, W, L, N)
                    assert c <= W // L + 1                      # window_le
                    wl += 1
                    if Srun(0, L) <= s and s + W < N:
                        assert W // L <= c                      # window_ge
                        wg += 1
    print(f"  window_le on {wl} cases and window_ge on {wg} (s <= 60, W < 25, 1 <= L < 12)")

    def H(W, m):
        return sum(W // L for L in range(1, m + 1))

    for W in range(0, 160):
        for t in range(0, 8):
            for m in range(0, 2 ** t):
                assert H(W, m) <= W * t                         # harmonic_le
        for T in range(0, 8):
            assert T * W <= 2 * H(W, 2 ** T) + 2 ** (T + 1)     # harmonic_ge
    print("  harmonic_le (W < 160, every m < 2^t, t < 8) and harmonic_ge (T < 8) hold")

    def R(s, W, N, M):
        return sum(cnt(s, W, L, N) for L in range(1, M + 1))

    rng = random.Random(20261220)
    dl = dg = 0
    for _ in range(600):
        s = rng.randint(0, 220)
        W = rng.randint(0, 60)
        m = 0
        while not 2 * (s + W) < (m + 1) * (m + 2):
            m += 1
        m += rng.choice((0, 0, 1, 3))
        t = 0
        while not m < 2 ** t:
            t += 1
        t += rng.choice((0, 0, 1))
        N = rng.choice((0, s // 2, s + W + 1, 2 * (s + W) + 3))
        M = rng.choice((0, m // 2, m, m + 4, 3 * m))
        assert R(s, W, N, M) <= W * t + m                       # density_le
        dl += 1
    for _ in range(400):
        T = rng.randint(0, 4)
        s = rng.randint(2 ** T * (2 ** T + 1) // 2, 400)
        W = rng.randint(0, 60)
        N = s + W + 1 + rng.randint(0, 20)
        assert T * W <= 2 * R(s, W, N, 2 ** T) + 2 ** (T + 1)   # density_ge
        dg += 1
    print(f"  density_le on {dl} random (s, W, m, t, N, M) and density_ge on {dg} random (s, W, T, N): hold")
    for h in range(1, 16):
        for q in range(h + 1, 50):
            assert Srun((2 * h + 1) * q - 1, 1) == (2 * h + 1) * q   # collision_of_odd_factor
            assert Srun(q - h - 1, 2 * h + 1) == (2 * h + 1) * q
    for q in range(2, 200):
        assert Srun(3 * q - 1, 1) == 3 * q and Srun(q - 2, 3) == 3 * q   # collision_three
    for a in range(40):
        for L in range(40):
            s = Srun(a, L)
            cands = [L] + ([2 * s // L] if L and (2 * s) % L == 0 else [1])
            ds = [d for d in cands if d % 2 == 1 and s % d == 0 and (L == d or L * d == 2 * s)]
            assert ds, (a, L)                                    # odd_divisor_of_run
    for h in range(0, 15):
        for q in range(1, 40):
            target = (2 * h + 1) * q
            found = False
            L = 1
            while L * (L + 1) <= 2 * target:
                r = target - Srun(0, L)
                if r % L == 0:
                    a = r // L
                    if Srun(a, L) == target and (L == 2 * h + 1 or L * (2 * h + 1) == 2 * target):
                        found = True
                L += 1
            assert found, (h, q)                                 # run_of_odd_divisor
    print("  collision_of_odd_factor, collision_three, odd_divisor_of_run, run_of_odd_divisor hold on their ranges")
    # Not a Lean theorem (the file says so): the numbers of runs and of odd divisors agree; a repeat in every three
    runs = [0] * 1001
    for L in range(1, 60):
        for a in range(0, 1001):
            x = Srun(0, L) + a * L
            if x > 1000:
                break
            runs[x] += 1
    for s in range(1, 1001):
        assert runs[s] == sum(1 for d in range(1, s + 1, 2) if s % d == 0)
    for x in range(6, 998):
        assert max(runs[x], runs[x + 1], runs[x + 2]) >= 2
    print("  (context, not in Lean: for s <= 1000 the runs with sum s are as many as the odd divisors of s, and every")
    print("  three consecutive integers from 6 on hold a sum of two runs)")


# ---------------------------------------------------------------------------------------------------------------------
# 5. StepBlocks.lean
# ---------------------------------------------------------------------------------------------------------------------

def col(q, I, T, v):
    return sum(1 for i in range(I) if T < q * (i + 1) + v)


def check_step_blocks():
    print("=== Section 5: StepBlocks.lean (METH-61) ===")
    n = 0
    for q in range(1, 7):
        for I in range(0, 13):
            for T in range(0, 36):
                for v in range(0, 36):
                    assert col(q, I, T, v) == nsub(I, nsub(T, v) // q)    # col_eq
                    n += 1
    rng = random.Random(20261221)
    for _ in range(20000):
        q = rng.randint(1, 9)
        I = rng.randint(0, 20)
        T = rng.randint(0, 120)
        v = rng.randint(0, 120)
        d = rng.randint(0, 60)
        v2 = rng.randint(0, v + d)
        assert q * col(q, I, T, v2) <= q * col(q, I, T, v) + d + q      # col_step
    for s in range(0, 400):
        tot = sum(t * nsub(s, t) for t in range(s))
        assert 6 * tot == s ** 3 - s and 6 * tot <= s ** 3             # six_shortfall (and its equality)
    print(f"  col_eq on {n} cases, col_step on 20000 random cases, six_shortfall (= s^3 - s) for s < 400: hold")
    bb = 0
    for _ in range(3000):
        q = rng.randint(1, 12)
        I = rng.randint(0, 25)
        T = rng.randint(0, 200)
        s = rng.randint(0, 12)
        v = [rng.randint(0, 150) for _ in range(s)]
        vs = [rng.randint(0, v[t] + t * (s - t) + s) if rng.random() < 0.5 else v[t] + t * (s - t) + s
              for t in range(s)]
        lhs = 6 * q * sum(col(q, I, T, vs[t]) for t in range(s))
        rhs = 6 * q * sum(col(q, I, T, v[t]) for t in range(s)) + s ** 3 + 6 * s * s + 6 * s * q
        assert lhs <= rhs                                                # block_bound
        bb += 1
    sb = 0
    for _ in range(800):
        q = rng.randint(1, 12)
        I = rng.randint(0, 25)
        T = rng.randint(0, 250)
        s = rng.randint(0, 8)
        B = rng.randint(0, 6)
        V = [rng.randint(0, 150) for _ in range(B * s)]
        Vs = [rng.randint(0, V[b * s + t] + t * (s - t) + s) for b in range(B) for t in range(s)]
        lhs = 6 * q * sum(col(q, I, T, Vs[i]) for i in range(B * s))
        rhs = 6 * q * sum(col(q, I, T, V[i]) for i in range(B * s)) + B * (s ** 3 + 6 * s * s + 6 * s * q)
        assert lhs <= rhs                                                # steps_bound
        sb += 1
    print(f"  block_bound on {bb} and steps_bound on {sb} random steps (shortfalls up to t(s - t) + s): hold")

    def snake_val(M, s, t):
        return 2 * nsub(M, t // 2) if t % 2 == 0 else 2 * (nsub(M, s) + 1 + t // 2)

    for M in range(0, 45):
        for t in range(0, M + 2):
            assert sum(2 * nsub(M, u) for u in range(t)) + t * t == t * (2 * M + 1)   # sorted_prefix
        for s in range(0, M + 1):
            for r in range(0, s // 2 + 1):
                assert sum(snake_val(M, s, u) for u in range(2 * r)) + 2 * r * s == r * (4 * M + 2)  # snake_even
            for t in range(0, s + 1):
                assert sum(2 * nsub(M, u) for u in range(t)) <= \
                    sum(snake_val(M, s, u) for u in range(t)) + t * (s - t)    # snake_shortfall
            if s >= 1:
                # context: the snake step is a rearrangement of the sorted step's s values, in pairs of one sum
                assert sorted(snake_val(M, s, u) for u in range(s)) == sorted(2 * (M - u) for u in range(s))
                if s % 2 == 0:
                    assert len({snake_val(M, s, 2 * r) + snake_val(M, s, 2 * r + 1) for r in range(s // 2)}) == 1
    print("  sorted_prefix, snake_even, snake_shortfall for M < 45, s <= M, t <= s hold; the snake step is the")
    print("  sorted step's values rearranged, in pairs of one sum when s is even")


# ---------------------------------------------------------------------------------------------------------------------
# 6. SizeRules.lean
# ---------------------------------------------------------------------------------------------------------------------

def check_size_rules():
    print("=== Section 6: SizeRules.lean (METH-68, METH-79, FAM-101) ===")
    rng = random.Random(20261222)

    def qf(a, b, c, x):
        return a * (x * x) + b * x + c

    for _ in range(20000):
        a, b, c, n, d = (rng.randint(-10 ** 6, 10 ** 6) for _ in range(5))
        assert qf(a, b, c, n + 2 * d) - 2 * qf(a, b, c, n + d) + qf(a, b, c, n) == 2 * a * d * d     # second_diff
        assert (qf(a, b, c, n + 3 * d) - 3 * qf(a, b, c, n + 2 * d) + 3 * qf(a, b, c, n + d)
                - qf(a, b, c, n)) == 0                                                              # third_diff
    print("  second_diff and third_diff on 20000 random integer forms")
    rng2 = range(-2, 3)
    un = 0
    for a, b, c in itertools.product(rng2, repeat=3):
        for n in (-2, 0, 3):
            for d in (-2, -1, 1, 3):
                vals = (qf(a, b, c, n), qf(a, b, c, n + d), qf(a, b, c, n + 2 * d))
                for a2, b2, c2 in itertools.product(rng2, repeat=3):
                    if (qf(a2, b2, c2, n), qf(a2, b2, c2, n + d), qf(a2, b2, c2, n + 2 * d)) == vals:
                        assert a2 == a                                                                # three_sizes_unique
                        if (a2, b2, c2) != (a, b, c):
                            un += 1
    assert un == 0
    print("  three_sizes_unique: no two different forms with coefficients in -2..2 agree at three sizes n, n + d,")
    print("  n + 2d (n in -2, 0, 3; d in -2, -1, 1, 3), so a fortiori their leading coefficients agree")
    for D in range(1, 41):
        for a in range(0, 41):
            for e in range(0, 41):
                if (a * e) % D == 0:
                    assert e % (D // gcd(D, a)) == 0                                                  # lowest_terms_dvd
    ld = 0
    for _ in range(20000):
        a = rng.randint(0, 3000)
        b = rng.randint(-3000, 3000)
        c = rng.randint(-3000, 3000)
        n = rng.randint(-200, 200)
        d = rng.randint(0, 60)
        f = rng.choice((1, 2, 6, 12, 24, 60, 360))
        a, b, c = a * f, b * f, c * f
        ys = (qf(a, b, c, n), qf(a, b, c, n + d), qf(a, b, c, n + 2 * d))
        g = gcd(gcd(abs(ys[0]), abs(ys[1])), abs(ys[2]))
        D = g if (g and rng.random() < 0.3) else gcd(g, rng.randint(1, 10 ** 6))
        S1, S2, S3 = (y // D for y in ys)
        assert all(D * Sx == y for Sx, y in zip((S1, S2, S3), ys))
        assert D * (S3 - 2 * S2 + S1) == 2 * a * d * d                                               # three_sizes
        den = D // gcd(D, a)
        assert den == Fraction(a, D).denominator
        assert (2 * d * d) % den == 0                                                                 # leading_denominator
        for p in range(1, min(den, 300) + 1):
            if den % p == 0:
                assert (2 * d * d) % p == 0                                                           # denominator_factor
        ld += 1
    print(f"  lowest_terms_dvd (D, a, e <= 40), three_sizes, leading_denominator and denominator_factor on {ld}")
    print("  random forms with D a divisor of the three values: the denominator of a/D divides 2 d^2")

    def sv(n, i):
        return i // 2 + 1 if i % 2 == 0 else nsub(n, i // 2)

    for n in range(0, 45):
        for j in range(0, n + 1):
            assert sv(n, 2 * j) + sv(n, 2 * j + 1) == n + 1                                          # snake_pair
            assert sv(n, 2 * j + 1) + sv(n, 2 * j + 2) == n + 2                                      # snake_pair_shifted
            for k in range(0, n + 1 - j):
                assert sum(sv(n, 2 * j + i) for i in range(2 * k)) == k * (n + 1)                    # snake_run
                assert sum(sv(n, 2 * j + 1 + i) for i in range(2 * k)) == k * (n + 2)                # snake_run_shifted
    for n in range(2, 60, 2):
        perm = [sv(n, i) for i in range(n)]
        assert sorted(perm) == list(range(1, n + 1))
    print("  snake_pair, snake_pair_shifted, snake_run, snake_run_shifted (n < 45, j + k <= n); the snake 1, n, 2,")
    print("  n - 1, ... is a permutation of 1..n at every even n < 60")
    F = Fraction
    assert 9216 * (4717 * 27648 - 9161 * 13824) == 91 * (13824 * 27648)
    assert F(4717, 13824) - F(9161, 27648) == F(91, 9216)                                             # drop_4717
    assert 9216 * (523 * 4608 - 1525 * 1536) == 88 * (1536 * 4608)
    assert F(523, 1536) - F(1525, 4608) == F(88, 9216)                                               # drop_523
    assert 9216 * (6277 - 6205) == 36 * 18432 and F(6277 - 6205, 18432) == F(36, 9216)                # drop_6277
    assert 9216 * (5663 * 2048 - 607 * 18432) == 100 * (18432 * 2048)
    assert F(5663, 18432) - F(607, 2048) == F(100, 9216)                                             # drop_agent16
    assert 9216 * (173 * 64 - 19 * 576) == 32 * (576 * 64)
    assert F(173, 576) - F(19, 64) == F(32, 9216)                                                    # drop_two_snakes
    for lim, den, num, loss, const in ((F(3, 8), 13824, 5184, 467, 4717), (F(3, 8), 1536, 576, 53, 523),
                                       (F(3, 8), 18432, 6912, 635, 6277), (F(3, 8), 576, 216, 43, 173),
                                       (F(3, 8), 64, 24, 5, 19), (F(13, 32), 1440, 585, 82, 503),
                                       (F(13, 32), 1393920, 566280, 74117, 492163),
                                       (F(41, 96), 1152, 492, 181, 311)):
        assert lim == F(num, den) and num - loss == const                                            # degree_*
    assert (61 * 324) % 171 != 0                                                                     # degree_agent03_fails
    assert F(503, 1440) - F(223, 640) == F(1, 1152) and F(223, 640) - F(1001, 2880) == F(1, 1152)     # ladder_1, ladder_2
    period = [(96, 1536), (96, 4608), (192, 18432), (576, 13824), (576, 27648), (576, 2048), (576, 4608),
              (576, 6144), (576, 18432), (48, 64), (48, 576), (72, 324), (960, 1440), (960, 230400), (960, 460800),
              (960, 921600), (720, 207360), (720, 1036800), (192, 18), (192, 36864), (48, 1152), (96, 4608),
              (31680, 1393920)]
    for d, D in period:
        assert (2 * d * d) % D == 0                                                                   # period_table
    assert 16 * 420 == 6720 and 2 * 6720 * 6720 == 90316800 == 8192 * 9 * 25 * 49 and 5 * 18063360 == 90316800
    assert 5 * 4808927 == 24042241 + 2394 and 24060241 == 24042241 + 18000
    assert 5 * 4812527 == 24042241 + 2394 + 18000 and 5 * 4794077 == 23967991 + 2394
    assert 23986891 == 23967991 + 18900 and 5 * 4797857 == 23967991 + 2394 + 18900 and 24042241 == 23967991 + 74250
    for num, frac in ((2394, F(19, 716800)), (18000, F(5, 25088)), (18900, F(3, 14336)), (74250, F(165, 200704))):
        assert F(num, 90316800) == frac                                                              # tent4_table
    assert 144 + 144 + 36 + 36 + 24 + 24 + 6 + 6 == 420
    for k in range(1, 420):                                                                          # (k = 0: 420 % 0 = 420)
        if 420 % k == 0:
            assert 60 % k == 0 or 84 % k == 0 or 140 % k == 0 or 210 % k == 0                         # proper_divisors_420
    print("  drop_* (the good-to-bad drops 91, 88, 36, 100, 32 in 9216ths), degree_*, degree_agent03_fails, ladder_1,")
    print("  ladder_2 (1/1152 apart), period_table (23 divisibilities), tent4_table and proper_divisors_420: hold")


# ---------------------------------------------------------------------------------------------------------------------
# 7. SplitLevels.lean
# ---------------------------------------------------------------------------------------------------------------------

def check_split_levels():
    print("=== Section 7: SplitLevels.lean (METH-69) ===")
    rng = random.Random(20261223)
    lv = lambda r, v: 2 ** r * v + 2 ** r - 1
    for _ in range(3000):
        f = [rng.randint(0, 50) for _ in range(30)]
        r = rng.randint(0, 7)
        s = rng.randint(0, 15)
        L = rng.randint(0, 15)
        assert sum(lv(r, f[s + i]) for i in range(L)) == 2 ** r * sum(f[s + i] for i in range(L)) + (2 ** r - 1) * L
    for r in range(0, 5):
        P = 2 ** r
        for s in range(0, 30):
            for s2 in range(0, 30):
                for L in range(0, 9):
                    assert (P * s + (P - 1) * L == P * s2 + (P - 1) * L) == (s == s2)               # same_length
                    for L2 in range(0, 20):
                        if P * s + (P - 1) * L == P * s2 + (P - 1) * L2:
                            assert L % P == L2 % P                                                  # lengths_mod
                            if L < P and L2 < P:
                                assert L == L2 and s == s2                                          # full_depth
    print("  level_run on 3000 random runs; same_length, lengths_mod, full_depth for r < 5, s, s' < 30, L < 9, L' < 20")
    rr = 0
    for _ in range(80):
        n = rng.randint(2, 14)
        f = list(range(1, n + 1))
        rng.shuffle(f)
        runs = [(s, L) for s in range(n) for L in range(1, n - s + 1)]
        base = {(s, L): sum(f[s:s + L]) for s, L in runs}
        for r in range(0, 5):
            P = 2 ** r
            lev = {k: P * x + (P - 1) * k[1] for k, x in base.items()}
            for (s1, L1) in runs:
                for (s2, L2) in runs:
                    e = lev[(s1, L1)] == lev[(s2, L2)]
                    if L1 == L2:
                        assert e == (base[(s1, L1)] == base[(s2, L2)])                              # runs_same_length
                    if e:
                        assert L1 % P == L2 % P                                                     # runs_lengths_mod
                        if L1 < P and L2 < P:
                            assert L1 == L2 and base[(s1, L1)] == base[(s2, L2)]                    # runs_full_depth
            # the consequence the header draws (METH-62): S_r <= E, with equality once 2^r > n
            Sr = len(set(lev.values()))
            E = len({(L, x) for (s, L), x in base.items()})
            assert Sr <= E and (Sr == E or P <= n)
            rr += 1
    print(f"  runs_same_length, runs_lengths_mod, runs_full_depth on {rr} (permutation, level) pairs; and the count at")
    print("  level r is at most E, the count with only equal-length collisions, with equality once 2^r > n")

    def count(l):
        return len({sum(l[i:i + d + 1]) for i in range(len(l)) for d in range(len(l) - i)})

    ex = [2, 1, 3, 5, 9, 4, 8, 7, 6, 10]
    assert sorted(ex) == list(range(1, 11))
    assert count(ex) == 45 and count([2 * v + 1 for v in ex]) == 44                                  # not_monotone
    for _ in range(2000):
        h, t, k, x = (rng.randint(0, 10 ** 6) for _ in range(4))
        assert (3 * t) * h + k * (3 * h) + x == (k + t) * (3 * h) + x                                # ooe_resonance
    print("  not_monotone: 2 1 3 5 9 4 8 7 6 10 has 45 distinct run sums and its image under v -> 2v + 1 has 44;")
    print("  ooe_resonance on 2000 random values")


# ---------------------------------------------------------------------------------------------------------------------
# 8. PrimeForms.lean: the 29 forms, transcribed from the file
#    (value, integer part, [(numerator digit d, prime p, power k)], form_k right side [(coefficient, multiplier)])
# ---------------------------------------------------------------------------------------------------------------------

PRIME_FORMS = [
    ((7, 16), 0, [(1, 2, 2), (1, 2, 3), (1, 2, 4)], [(1, 4), (1, 2), (1, 1)]),
    ((1, 32), 0, [(1, 2, 5)], [(1, 1)]),
    ((1, 4), 0, [(1, 2, 2)], [(1, 1)]),
    ((1, 16), 0, [(1, 2, 4)], [(1, 1)]),
    ((173, 576), 0, [(1, 2, 4), (1, 2, 6), (2, 3, 2)], [(1, 36), (1, 9), (2, 64)]),
    ((41, 1152), -1, [(1, 2, 2), (1, 2, 7), (2, 3, 1), (1, 3, 2)], [(1, 288), (1, 9), (2, 384), (1, 128)]),
    ((19, 64), 0, [(1, 2, 2), (1, 2, 5), (1, 2, 6)], [(1, 16), (1, 2), (1, 1)]),
    ((5, 128), 0, [(1, 2, 5), (1, 2, 7)], [(1, 4), (1, 1)]),
    ((523, 1536), -1, [(1, 2, 1), (1, 2, 3), (1, 2, 5), (1, 2, 6), (1, 2, 9), (2, 3, 1)],
     [(1, 768), (1, 192), (1, 48), (1, 24), (1, 3), (2, 512)]),
    ((53, 1536), -1, [(1, 2, 1), (1, 2, 3), (1, 2, 4), (1, 2, 7), (1, 2, 8), (1, 2, 9), (1, 3, 1)],
     [(1, 768), (1, 192), (1, 96), (1, 12), (1, 6), (1, 3), (1, 512)]),
    ((1525, 4608), -1, [(1, 2, 1), (1, 2, 2), (1, 2, 6), (1, 2, 7), (1, 2, 9), (1, 3, 1), (2, 3, 2)],
     [(1, 2304), (1, 1152), (1, 72), (1, 36), (1, 9), (1, 1536), (2, 512)]),
    ((203, 4608), -1, [(1, 2, 1), (1, 2, 4), (1, 2, 5), (1, 2, 8), (1, 2, 9), (1, 3, 1), (1, 3, 2)],
     [(1, 2304), (1, 288), (1, 144), (1, 18), (1, 9), (1, 1536), (1, 512)]),
    ((5, 128), 0, [(1, 2, 5), (1, 2, 7)], [(1, 4), (1, 1)]),
    ((1, 128), 0, [(1, 2, 7)], [(1, 1)]),
    ((29, 512), 0, [(1, 2, 5), (1, 2, 6), (1, 2, 7), (1, 2, 9)], [(1, 16), (1, 8), (1, 4), (1, 1)]),
    ((503, 1440), -1, [(1, 2, 1), (1, 2, 4), (1, 2, 5), (1, 3, 1), (2, 3, 2), (1, 5, 1)],
     [(1, 720), (1, 90), (1, 45), (1, 480), (2, 160), (1, 288)]),
    ((11, 320), -1, [(1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 2, 6), (4, 5, 1)],
     [(1, 40), (1, 20), (1, 10), (1, 5), (4, 64)]),
    ((49, 1280), -1, [(1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 2, 8), (4, 5, 1)],
     [(1, 160), (1, 80), (1, 40), (1, 20), (1, 5), (4, 256)]),
    ((83, 2560), -1, [(1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 2, 7), (1, 2, 8), (1, 2, 9), (4, 5, 1)],
     [(1, 320), (1, 160), (1, 80), (1, 20), (1, 10), (1, 5), (4, 512)]),
    ((37, 1280), -1, [(1, 2, 1), (1, 2, 3), (1, 2, 8), (2, 5, 1)], [(1, 640), (1, 160), (1, 5), (2, 256)]),
    ((29, 640), -1, [(1, 2, 2), (1, 2, 3), (1, 2, 4), (1, 2, 7), (3, 5, 1)],
     [(1, 160), (1, 80), (1, 40), (1, 5), (3, 128)]),
    ((13, 320), -1, [(1, 2, 1), (1, 2, 3), (1, 2, 6), (2, 5, 1)], [(1, 160), (1, 40), (1, 5), (2, 64)]),
    ((21, 640), -1, [(1, 2, 1), (1, 2, 3), (1, 2, 7), (2, 5, 1)], [(1, 320), (1, 80), (1, 5), (2, 128)]),
    ((19, 320), -1, [(1, 2, 1), (1, 2, 2), (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 5, 1)],
     [(1, 160), (1, 80), (1, 20), (1, 10), (1, 5), (1, 64)]),
    ((9, 320), -1, [(1, 2, 1), (1, 2, 2), (1, 2, 4), (1, 2, 6), (1, 5, 1)],
     [(1, 160), (1, 80), (1, 20), (1, 5), (1, 64)]),
    ((4717, 13824), 0, [(1, 2, 5), (1, 2, 7), (1, 2, 8), (1, 2, 9), (2, 3, 2), (2, 3, 3)],
     [(1, 432), (1, 108), (1, 54), (1, 27), (2, 1536), (2, 512)]),
    ((467, 13824), -1, [(1, 2, 2), (1, 2, 4), (1, 2, 6), (1, 2, 9), (2, 3, 1), (1, 3, 3)],
     [(1, 3456), (1, 864), (1, 216), (1, 27), (2, 4608), (1, 512)]),
    ((492163, 1393920), -1, [(1, 2, 3), (1, 2, 6), (1, 2, 7), (1, 2, 8), (2, 3, 2), (2, 5, 1), (6, 11, 1),
                             (4, 11, 2)],
     [(1, 174240), (1, 21780), (1, 10890), (1, 5445), (2, 154880), (2, 278784), (6, 126720), (4, 11520)]),
    ((13074379, 36864000), -1, [(1, 2, 2), (1, 2, 3), (1, 2, 4), (1, 2, 9), (1, 2, 10), (1, 2, 12), (1, 2, 13),
                                (1, 2, 14), (1, 2, 15), (2, 3, 1), (1, 3, 2), (3, 5, 2), (2, 5, 3)],
     [(1, 9216000), (1, 4608000), (1, 2304000), (1, 72000), (1, 36000), (1, 9000), (1, 4500), (1, 2250), (1, 1125),
      (2, 12288000), (1, 4096000), (3, 1474560), (2, 294912)]),
]


def canonical_form(fr):
    """a/b = N + sum over the primes p of b of digits d_k / p^k, 0 <= d_k < p: partial fractions, then base-p digits."""
    b = fr.denominator
    primes = {}
    x, p = b, 2
    while p * p <= x:
        while x % p == 0:
            primes[p] = primes.get(p, 0) + 1
            x //= p
        p += 1
    if x > 1:
        primes[x] = primes.get(x, 0) + 1
    rest = Fraction(0)
    digits = []
    for p in sorted(primes):
        e = primes[p]
        pe = p ** e
        r = (fr.numerator * pow(b // pe, -1, pe)) % pe     # the p-part in [0, 1): r / p^e
        rest += Fraction(r, pe)
        for k in range(1, e + 1):                           # base-p digits of r / p^e
            dk = (r // p ** (e - k)) % p
            if dk:
                digits.append((dk, p, k))
    N = fr - rest
    assert N.denominator == 1
    return int(N), digits


def check_prime_forms():
    print("=== Section 8: PrimeForms.lean (METH-83) ===")
    assert len(PRIME_FORMS) == 29
    for idx, ((a, b), N, terms, cleared) in enumerate(PRIME_FORMS):
        fr = Fraction(a, b)
        assert fr == N + sum(Fraction(d, p ** k) for d, p, k in terms), idx                   # rat_form_idx
        lhs = a + (-N) * b
        assert lhs == sum(c * mlt for c, mlt in cleared), idx                                   # form_idx
        assert [c for c, _ in cleared] == [d for d, _, _ in terms]
        assert [mlt for _, mlt in cleared] == [b // p ** k for _, p, k in terms] and all(b % p ** k == 0
                                                                                         for _, p, k in terms)
        assert all(0 < d < p for d, p, _ in terms)
        cN, cdig = canonical_form(fr)
        assert (cN, sorted(cdig, key=lambda t: (t[1], t[2]))) == (N, sorted(terms, key=lambda t: (t[1], t[2]))), idx
    print("  all 29 rat_form_k (as rationals) and form_k (cleared of the denominator: the multipliers are b / p^k)")
    print("  hold, and each form is the unique one with digits 0 <= d < p, recomputed by partial fractions; e.g. the")
    print("  tail-reversed 3-phase O_4's 492163/1393920 has the bracket 6/11 + 4/11^2")


# ---------------------------------------------------------------------------------------------------------------------
# 9. StairCeiling.lean: Part 1 on arrangements, Parts 2-4 from the file's definitions
# ---------------------------------------------------------------------------------------------------------------------

def ov(g, m, g2, m2, x):
    return nsub(min(g + m, nsub(g2 + m2, x)), max(g, nsub(g2, x)))


def same(p, q):
    return p[1] * q[1] + p[2] * q[2]


def cross(p, q):
    return p[1] * q[2] + p[2] * q[1]


def totk(p, q):
    return (p[1] + p[2]) * (q[1] + q[2])


def place(ps):
    out, g = [], 0
    for p in ps:
        out.append((g, p))
        g += p[0]
    return out


def dens_list(f, ps):
    """[dens f x (place 0 ps) for x = 0 .. total ps]: the pairs (p, q), p not after q, weighted by f * ov."""
    pl = place(ps)
    total = sum(p[0] for p in ps)
    ys = [0] * (total + 1)
    for i in range(len(pl)):
        g, p = pl[i]
        for j in range(i, len(pl)):
            g2, q = pl[j]
            w = f(p, q)
            if w == 0:
                continue
            lo = max(0, g2 - g - p[0])
            hi = min(total, g2 + q[0] - g)
            for x in range(lo, hi + 1):
                o = ov(g, p[0], g2, q[0], x)
                if o:
                    ys[x] += w * o
    return ys


def cap_area2(c, y0, y1):
    if y0 <= c and y1 <= c:
        return Fraction(y0 + y1)
    if c <= y0 and c <= y1:
        return Fraction(2 * c)
    t = Fraction(c - y0, y1 - y0)
    if y0 < c:
        return (y0 + c) * t + 2 * c * (1 - t)
    return 2 * c * t + (c + y1) * (1 - t)


def capped2(c, f, ps):
    ys = dens_list(f, ps)
    return sum((cap_area2(c, ys[i], ys[i + 1]) for i in range(len(ys) - 1)), Fraction(0))


def runs2(f, ps):
    ys = dens_list(f, ps)
    return sum(ys[i] + ys[i + 1] for i in range(len(ys) - 1))


def odd_prod_without(K, i):
    a = 1
    for j in range(K):
        if j + 1 != i:
            a *= 2 * j + 1
    return a


def even_step(K, i):
    return (nsub(2 * i, 1), 2 * K * odd_prod_without(K, i), 0)


def odd_block(K):
    P0 = odd_prod_without(K, 0)
    return (K * K, P0, P0)


def odd_step(K, i):
    w = K * odd_prod_without(K, i)
    return (nsub(2 * i, 1), w, w)


def stair(K, before, after):
    return [even_step(K, i) for i in before] + [odd_block(K)] + [even_step(K, i) for i in after]


def tent(K):
    return [even_step(K, j + 1) for j in range(K)] + [odd_step(K, K - j) for j in range(K)]


def is_order(K, l):
    return len(l) == K and all(1 <= x <= K for x in l) and all(l.count(i + 1) == 1 for i in range(K))


def cap(K):
    P0 = odd_prod_without(K, 0)
    return 2 * K * K * P0 * P0


def unit2(K):
    P0 = odd_prod_without(K, 0)
    return 32 * K ** 4 * P0 * P0


def ceiling(K, before, after):
    ps = stair(K, before, after)
    return (capped2(cap(K), same, ps) + capped2(cap(K), cross, ps)) / unit2(K)


def balanced(K, ps):
    return capped2(2 * cap(K), totk, ps) / unit2(K)


def all_layouts(K):
    for order in itertools.permutations(range(1, K + 1)):
        for i in range(K + 1):
            yield list(order[:i]), list(order[i:])


CEILINGS = [
    (1, [], [1], Fraction(3, 8)),
    (2, [1, 2], [], Fraction(25, 64)),
    (3, [1, 2, 3], [], Fraction(85, 216)),
    (4, [1, 3, 4], [2], Fraction(103, 256)),
    (5, [1, 3, 4, 5], [2], Fraction(649, 1600)),
    (6, [1, 3, 4, 5, 6], [2], Fraction(10529, 25920)),
    (7, [2], [7, 6, 5, 4, 3, 1], Fraction(8913, 21952)),
    (8, [2], [8, 7, 6, 5, 4, 3, 1], Fraction(1817, 4480)),
    (9, [1, 4], [9, 8, 7, 6, 5, 3, 2], Fraction(527, 1296)),
    (10, [1, 4], [10, 9, 8, 7, 6, 5, 3, 2], Fraction(4071, 10000)),
    (12, [2, 4], [12, 11, 10, 9, 8, 7, 6, 5, 3, 1], Fraction(433303, 1064448)),
    (16, [1, 4, 5], [16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 3, 2], Fraction(36705, 90112)),
    (20, [1, 5, 6, 7], [20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 4, 3, 2], Fraction(610037, 1497600)),
]

TENTS = [Fraction(3, 8), Fraction(41, 96), Fraction(31, 72), Fraction(12721, 29568), Fraction(103147, 239400),
         Fraction(1094593, 2537568), Fraction(2152625, 4988984), Fraction(98758393, 228933120),
         Fraction(4969089433, 11516071320), Fraction(196975499, 456386080)]

BEST = {1: Fraction(3, 8), 2: Fraction(25, 64), 3: Fraction(85, 216), 4: Fraction(103, 256),
        5: Fraction(649, 1600), 6: Fraction(10529, 25920)}


def check_stair_ceiling():
    print("=== Section 9: StairCeiling.lean (CAND-30) ===")
    rng = random.Random(20261224)
    # Part 1: arrangements of positive values
    arrs = []
    for n in range(1, 8):
        arrs += [list(p) for p in itertools.permutations(range(1, n + 1))]
    for _ in range(300):
        n = rng.randint(8, 13)
        p = list(range(1, n + 1))
        rng.shuffle(p)
        arrs.append(p)
    for _ in range(400):
        n = rng.randint(1, 18)
        arrs.append([rng.randint(1, 15) for _ in range(n)])
    for p in arrs:
        L = all_sums(p)
        T = sum(p)
        S = len(set(L))
        A = {s for s in range(1, T + 1) if rng.random() < 0.5}
        assert S <= len(A) + sum(1 for s in L if s not in A)                                   # ceiling_bound
        assert S <= T // 2 + sum(1 for s in L if s % 2 == 1)                                     # general_from_ceiling
        M = rng.randint(1, 8)
        key = {s: rng.randrange(M) for s in range(1, T + 1)}
        tc, rc = [0] * M, [0] * M
        for s in range(1, T + 1):
            tc[key[s]] += 1
        for s in L:
            rc[key[s]] += 1
        assert S <= sum(min(tc[j], rc[j]) for j in range(M))                                     # cell_bound
        for W in {0, 1, 2, 3, rng.randint(1, T + 2), T, T + 1}:
            k = (lambda s: s % 2) if W == 0 else (lambda s, W=W: 2 * (s // W) + s % 2)
            Mw = 2 * ((T // W) if W else 0) + 2
            tc, rc = [0] * Mw, [0] * Mw
            for s in range(1, T + 1):
                tc[k(s)] += 1
            for s in L:
                rc[k(s)] += 1
            assert S <= sum(min(tc[j], rc[j]) for j in range(Mw))                               # window_bound
    print(f"  Part 1 on {len(arrs)} arrangements (every permutation for n <= 7, 300 random ones for n = 8..13, 400")
    print("  random positive lists): ceiling_bound (random sets A), general_from_ceiling, cell_bound (random cell")
    print("  rules) and window_bound (W = 0, 1, 2, 3, T, T + 1 and one random W) hold")
    # Parts 2 and 3: the values
    for K, before, after, val in CEILINGS:
        assert is_order(K, before + after)                                                        # isLayout
        got = ceiling(K, before, after)
        assert got == val, (K, got, val)                                                          # ceiling_K
    print("  ceiling_1 .. ceiling_10, ceiling_12, ceiling_16, ceiling_20 recomputed exactly from the definitions:")
    print("  " + ", ".join(f"K={K}: {v}" for K, _, _, v in CEILINGS[:7]))
    print("  " + ", ".join(f"K={K}: {v}" for K, _, _, v in CEILINGS[7:]))
    for K, (b, a) in ((2, ([1, 2], [])), (4, ([1, 3, 4], [2]))):
        ps = stair(K, b, a)
        assert 16 * runs2(same, ps) == 5 * unit2(K) and 16 * runs2(cross, ps) == 3 * unit2(K)    # all_runs_2, _4
    print("  all_runs_2, all_runs_4: 5/16 of n^2 with an even sum and 3/16 with an odd sum")
    for K in range(1, 5):
        best, arg = None, None
        cnt = 0
        for b, a in all_layouts(K):
            c = ceiling(K, b, a)
            assert c <= BEST[K]                                                                   # best_K
            if best is None or c > best:
                best, arg = c, (b, a)
            cnt += 1
        assert best == BEST[K]
        print(f"  best_{K}: all {cnt} layouts are at most {BEST[K]}, reached by {arg[0]} | {arg[1]}")
    # Part 4: the tents
    for K in range(1, 11):
        assert balanced(K, tent(K)) == TENTS[K - 1], K                                            # tent_K
    print("  tent_1 .. tent_10 recomputed exactly: " + ", ".join(str(t) for t in TENTS[:4]) + ", ...,")
    print("  " + str(TENTS[9]))
    # the closed arithmetic
    F = Fraction
    for c, v in ((F(3, 8), F(11, 32)), (F(25, 64), F(23, 64)), (F(85, 216), F(313, 864)), (F(103, 256), F(95, 256)),
                 (F(649, 1600), F(599, 1600)), (F(10529, 25920), F(9719, 25920)),
                 (F(610037, 1497600), F(563237, 1497600))):
        assert c - F(1, 32) == v                                                                  # as_if_stair
    for c, v in ((F(3, 8), F(11, 32)), (F(25, 64), F(35, 96)), (F(85, 216), F(955, 2592)), (F(103, 256), F(73, 192)),
                 (F(649, 1600), F(923, 2400)), (F(10529, 25920), F(14983, 38880)), (F(36705, 90112), F(26145, 67584)),
                 (F(610037, 1497600), F(434537, 1123200))):
        assert F(41, 96) - F(4, 3) * (F(7, 16) - c) == v                                          # as_if_nested_stair
    assert F(3868, 10000) < F(26145, 67584) < F(434537, 1123200) < F(3869, 10000)
    lo, hi = F(4066, 10000), F(4074, 10000)
    for v in (F(527, 1296), F(4071, 10000), F(433303, 1064448), F(36705, 90112), F(610037, 1497600)):
        assert lo < v < hi                                                                        # values_close
    assert F(36705, 90112) < F(610037, 1497600) and F(610037, 1497600) - F(36705, 90112) < F(2, 100000)
    assert F(610037, 1497600) < F(7, 16)
    assert F(610037, 1497600) - F(1, 32) < F(3761, 10000)                                         # short_of_386
    assert F(610037, 1497600) + F(99, 10000) < F(386, 1000) + F(1, 32)
    assert (216 == 2 ** 3 * 3 ** 3 and 1600 == 2 ** 6 * 5 ** 2 and 25920 == 2 ** 6 * 3 ** 4 * 5
            and 21952 == 2 ** 6 * 7 ** 3 and 4480 == 2 ** 7 * 5 * 7 and 1296 == 2 ** 4 * 3 ** 4
            and 10000 == 2 ** 4 * 5 ** 4 and 1064448 == 2 ** 9 * 3 ** 3 * 7 * 11 and 90112 == 2 ** 13 * 11
            and 1497600 == 2 ** 9 * 3 ** 2 * 5 ** 2 * 13)                                         # denominators
    assert 29568 == 2 ** 7 * 3 * 7 * 11                                                           # tent_4_denominator
    t = TENTS
    assert F(427, 1000) < t[1] < t[2] and t[3] < t[2] < t[4] < t[5] < t[6] and t[7] < t[6] < t[8] < t[9]
    assert t[9] < F(4317, 10000)                                                                  # tents_close
    print("  as_if_stair, as_if_nested_stair, values_close, short_of_386, denominators, tent_4_denominator and")
    print("  tents_close hold in exact arithmetic")
    # the premise of Part 2: every corner of the density is at an integer, so it is a straight line on each unit cell
    def ovr(g, m, g2, m2, x):
        return max(Fraction(0), min(g + m, g2 + m2 - x) - max(g, g2 - x))
    for K, b, a, _ in CEILINGS[:6]:
        ps = stair(K, b, a)
        for f in (same, cross):
            ys = dens_list(f, ps)
            pl = place(ps)
            for x in range(len(ys) - 1):
                xm = Fraction(2 * x + 1, 2)
                mid = sum(f(pl[i][1], pl[j][1]) * ovr(pl[i][0], pl[i][1][0], pl[j][0], pl[j][1][0], xm)
                          for i in range(len(pl)) for j in range(i, len(pl)))
                assert 2 * mid == ys[x] + ys[x + 1]
    print("  (the definition's premise: for K <= 6 the run density at every half-integer is the mean of its two")
    print("  integer neighbours, as a density linear on each unit cell must be)")


# ---------------------------------------------------------------------------------------------------------------------
# 10. RunDensity.lean
# ---------------------------------------------------------------------------------------------------------------------

def band_brute(g, m, g2, m2, w, x1, x2):
    return sum(1 for a in range(m) for b in range(m2) if g + a + x1 < g2 + b + w and g2 + b < g + a + x2 + w)


def band_fast(g, m, g2, m2, w, x1, x2):
    """The same count, row by row: b in [0, m2) with g + a + x1 - w - g2 < b < g + a + x2 + w - g2."""
    tot = 0
    for a in range(m):
        lo = max(0, g + a + x1 - w - g2 + 1)
        hi = min(m2, g + a + x2 + w - g2)
        if hi > lo:
            tot += hi - lo
    return tot


def near(g, s, g2, s2, x1, x2, t, t2):
    return g + t * s + x1 < g2 + t2 * s2 + s2 and g2 + t2 * s2 < g + t * s + x2 + s


def make_classes(P, rng, mode):
    """Classes of prefix sums meeting the hypotheses of runs_density.  Returns (cls, cl)."""
    n = len(P) - 1
    if mode == 0:
        groups = {}
        for i in range(n + 1):
            groups.setdefault((i % 2, P[i] % 2), []).append(i)
    elif mode == 1:
        groups = {}
        for i in range(n + 1):
            groups.setdefault(P[i] % 2, []).append(i)
    else:
        groups = {}
        for i in range(n + 1):
            groups.setdefault((P[i] % 2, rng.randrange(3)), []).append(i)
    cls, cl = [], [0] * (n + 1)
    for idx, (key, mem) in enumerate(sorted(groups.items())):
        vals = sorted(P[i] for i in mem)
        gaps = [vals[i + 1] - vals[i] for i in range(len(vals) - 1)]
        sig = min(gaps) if gaps else rng.randint(1, 3)
        if mode == 2 and sig > 1:
            sig = rng.randint(1, sig)
        g = max(0, vals[0] - rng.randint(0, 2))
        L = (vals[-1] - g) // sig + 1 + rng.randint(0, 1)
        col = P[mem[0]] % 2 + 2 * rng.randint(0, 1)
        cls.append((g, sig, L, col))
        for i in mem:
            cl[i] = idx
    return cls, cl


def check_run_density():
    print("=== Section 10: RunDensity.lean (METH-82) ===")
    rng = random.Random(20261225)
    # band, the fast count against the definition; slots_le_band; band_eq_ov; band_le_window; ov_count
    sl = be = 0
    for _ in range(1500):
        g, g2 = rng.randint(0, 12), rng.randint(0, 12)
        s, s2 = rng.randint(1, 4), rng.randint(1, 4)
        L, L2 = rng.randint(0, 5), rng.randint(0, 5)
        x1 = rng.randint(0, 20)
        x2 = x1 + rng.randint(0, 12)
        w = s + s2
        bb = band_brute(g, L * s, g2, L2 * s2, w, x1, x2)
        assert bb == band_fast(g, L * s, g2, L2 * s2, w, x1, x2)
        nears = sum(1 for t in range(L) for t2 in range(L2) if near(g, s, g2, s2, x1, x2, t, t2))
        assert s * s2 * nears <= bb                                                              # slots_le_band
        sl += 1
        m, m2 = rng.randint(0, 15), rng.randint(0, 15)
        w = rng.randint(0, 6)
        x1 = rng.randint(w, w + 20)
        x2 = rng.randint(0, x1 + 15)
        bd = band_brute(g, m, g2, m2, w, x1, x2)
        assert bd == sum(ov(g, m, g2, m2, x) for x in range(x2 + w) if x1 < x + w and x < x2 + w)  # band_eq_ov
        assert bd <= sum(ov(g, m, g2, m2, x) for x in range(x2 + w) if x1 <= x < x2) + 2 * w * min(m, m2)  # band_le_window
        x = rng.randint(0, 30)
        assert sum(1 for a in range(m) if g2 <= g + a + x < g2 + m2) == ov(g, m, g2, m2, x)       # ov_count
        be += 1
    print(f"  slots_le_band on {sl} random pairs of stretches; band_eq_ov, band_le_window and ov_count on {be}")
    # runs_density and slot_ceiling on arrangements with classes
    rd = sc = 0
    for trial in range(500):
        n = rng.randint(1, 11)
        if trial % 2:
            p = list(range(1, n + 1))
            rng.shuffle(p)
        else:
            p = [rng.randint(1, 9) for _ in range(n)]
        P = prefix(p)
        cls, cl = make_classes(P, rng, trial % 3)
        C = len(cls)
        Tcap = max(c[2] for c in cls) + rng.randint(0, 2)
        # the hypotheses hs, hin, hsep (checked, so that the test is not vacuous)
        for c in cls:
            assert c[1] >= 1 and c[2] <= Tcap
        for i in range(n + 1):
            g, s, L, colr = cls[cl[i]]
            assert g <= P[i] < g + L * s and P[i] % 2 == colr % 2
            for j in range(n + 1):
                if cl[i] == cl[j] and P[i] < P[j]:
                    assert P[i] + s <= P[j]
        L_all = all_sums(p)

        def pdens(a, b, x1, x2, k):
            ga, sa, La, ca = cls[a]
            gb, sb, Lb, cb = cls[b]
            if (ca + cb) % 2 != k:
                return 0
            return band_fast(ga, La * sa, gb, Lb * sb, sa + sb, x1, x2) // (sa * sb)

        def bound(x1, x2, k):
            return sum(pdens(a, b, x1, x2, k) for a in range(C) for b in range(C))

        wins = []
        T = sum(p)
        for _ in range(4):
            x1 = rng.randint(0, T + 2)
            x2 = x1 + rng.randint(0, max(1, T // 2))
            k = rng.randint(0, 1)
            cnt = sum(1 for s in L_all if x1 <= s < x2 and s % 2 == k)
            assert cnt <= bound(x1, x2, k)                                                        # runs_density
            rd += 1
            wins.append((x1, x2, k))
        for r in range(0, 4):
            rs = rng.sample(wins, r)
            inw = lambda s: any(a <= s < b and s % 2 == k for a, b, k in rs)
            S = len(set(L_all))
            rhs = sum(1 for s in range(1, T + 1) if not inw(s)) + sum(bound(*w) for w in rs)
            assert S <= rhs                                                                        # slot_ceiling
            sc += 1
    print(f"  runs_density on {rd} random windows and slot_ceiling on {sc} lists of windows, over 500 arrangements")
    print("  (permutations and positive lists, n <= 11) with classes by (position parity, prefix parity), by prefix")
    print("  parity, or at random, each meeting the theorem's hypotheses: hold")


# ---------------------------------------------------------------------------------------------------------------------
# 11. StairOrders.lean
# ---------------------------------------------------------------------------------------------------------------------

def check_stair_orders():
    print("=== Section 11: StairOrders.lean (CAND-30) ===")
    for K, m in ((5, 2), (6, 3)):
        b = BEST[K]
        table = {}
        best, arg = None, None
        for order in itertools.permutations(range(1, K + 1)):
            worst = None
            for i in range(K + 1):
                c = ceiling(K, list(order[:i]), list(order[i:]))
                if worst is None or c > worst:
                    worst = c
                if best is None or c > best:
                    best, arg = c, (list(order[:i]), list(order[i:]))
            table[order] = worst
        assert best == b                                                                          # best_K, attained
        # each chunk K b pre (pre in [1..K]^m) is true: every order starting with pre has every split <= b
        chunks = 0
        for pre in itertools.product(range(1, K + 1), repeat=m):
            ok = all(table[o] <= b for o in table if o[:m] == pre)
            assert ok
            chunks += 1
        assert chunks == K ** m
        print(f"  best_{K}: all {len(table) * (K + 1)} layouts are at most {b}, reached by {arg[0]} | {arg[1]};")
        print(f"  each of the {chunks} statements chunk {K} ({b}) pre holds")
    from math import factorial
    total = sum(factorial(K) * (K + 1) for K in range(1, 7))
    assert total == 5912
    print(f"  with sections 9 and 11, every one of the {total} layouts for K = 1..6 is at most best_K (CAND-30 counts 5,912)")


if __name__ == "__main__":
    # Sections 1 to 10 are mirrored and checked here. Section 11 (StairOrders.lean: ~25 min / 3.6 GB kernel check
    # for best_5 and best_6) is kept for if/when StairOrders.lean is added to build.sh.
    for f in (check_two_grids, check_pairs_lemma, check_strict_count, check_sorted_density, check_step_blocks,
              check_size_rules, check_split_levels, check_prime_forms, check_stair_ceiling, check_run_density):
        f()
    print()
    print("ALL MAX SIDE LEMMAS 2 CHECKS PASSED.")

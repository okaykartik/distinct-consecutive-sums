#!/usr/bin/env python3
"""
Stdlib-only companion audit for lean_oe/EvenFirstInversionCap.lean (CNT-75; synthesis/effective_steps.tex,
Lemma 2 and Theorem 3).  The Lean definitions are transcribed literally (natural subtraction, floor division)
and every exported statement is rechecked at small sizes: exhaustively for m <= 4 and on random cases above.
Run: python3 -I even_first_inversion_cap_check.py
"""
import itertools
import random
from fractions import Fraction as F

random.seed(20261221)


def range_sum(pi, u, k):
    return sum(pi[u + t] for t in range(k))


def all_consec_sums(n, pi):
    out = []
    for u in range(n):
        for d in range(n - u):
            out.append(range_sum(pi, u, d + 1))
    return out


def distinct_sum_count(n, pi):
    return len(set(all_consec_sums(n, pi)))


def is_perm(n, pi):
    return sorted(pi[:n]) == list(range(1, n + 1))


def sum_to(f, N):
    return sum(f(u) for u in range(N))


def tsub(a, b):
    return a - b if a > b else 0


def winv(e, m):
    return sum_to(lambda j: sum_to(lambda i: tsub(e[i], e[j]), j), m)


def winv_up(e, m):
    return sum_to(lambda j: sum_to(lambda i: tsub(e[j], e[i]), j), m)


def abs_all(e, m):
    return sum_to(lambda j: sum_to(lambda i: tsub(e[i], e[j]), m), m)


def pre_tot(e, m):
    return sum_to(lambda j: sum(e[:j]), m)


def even_seq(a):
    return 2 * a + 2


def qlow(m, E, pi, u):
    return tsub(range_sum(pi, 0, u), E) // (2 * m)


def least_E(m, pi):
    return max([0] + [range_sum(pi, m, 2 * k) - 2 * k * m for k in range(m // 2 + 1)])


def even_first_cases(max_exhaustive, random_ms, per_m):
    for m in range(0, max_exhaustive + 1):
        ev = [2 * a + 2 for a in range(m)]
        od = [2 * a + 1 for a in range(m)]
        for e in itertools.permutations(ev):
            for o in itertools.permutations(od):
                yield m, list(e) + list(o)
    for m in random_ms:
        for _ in range(per_m):
            e = [2 * a + 2 for a in range(m)]
            o = [2 * a + 1 for a in range(m)]
            mode = random.randrange(4)
            if mode == 0:
                random.shuffle(e)
            elif mode == 1:
                e.reverse()
            elif mode == 2:
                half = m // 2
                lo, hi = e[:half], e[half:]
                random.shuffle(lo)
                random.shuffle(hi)
                e = lo + hi
            omode = random.randrange(3)
            if omode == 0:
                random.shuffle(o)
            elif omode == 1:
                o.reverse()
            yield m, e + o


# ---- Section 1: the three triangular identities and inv_key, for arbitrary sequences
cnt = 0
for _ in range(400):
    m = random.randrange(0, 14)
    e = [random.randrange(0, 30) for _ in range(m + 1)]
    for N in range(m + 1):
        c = random.randrange(0, 30)
        assert sum_to(lambda i: tsub(e[i], c), N) + N * c == sum_to(lambda i: tsub(c, e[i]), N) + sum(e[:N])   # tri_point
    assert winv(e, m) + sum_to(lambda j: j * e[j], m) == winv_up(e, m) + pre_tot(e, m)                       # winv_add_weighted
    assert abs_all(e, m) == winv(e, m) + winv_up(e, m)                                                        # absAll_split
    assert sum_to(lambda j: j * e[j], m) + pre_tot(e, m) + sum(e[:m]) == m * sum(e[:m])                      # weighted_add_preTot
    assert 2 * pre_tot(e, m) + abs_all(e, m) + sum(e[:m]) == 2 * winv(e, m) + m * sum(e[:m])                 # inv_key
    cnt += 1
for j in range(60):
    assert sum_to(even_seq, j) == j * (j + 1)                                                                 # sumTo_evenSeq
    assert winv([even_seq(a) for a in range(j)], j) == 0                                                      # winv_evenSeq
    assert sum_to(lambda t: t % 2, j + 1) == (j + 1) // 2                                                     # sumTo_mod_two
    assert 4 * ((2 * j + 1 - (j + 1) // 2) * ((j + 1) // 2)) <= 3 * j * j + 4 * j + 1                        # odd_runs_le
print("Section 1 (tri_point, winv_add_weighted, absAll_split, weighted_add_preTot, inv_key on %d random sequences; "
      "sumTo_evenSeq, winv_evenSeq, sumTo_mod_two, odd_runs_le for 60 sizes): OK" % cnt)

# ---- Sections 2 and 3: even-first permutations of 1..2m
n2 = n3 = 0
zero_only_increasing = True
tight = 0
for m, pi in even_first_cases(4, [5, 6, 7, 8, 10, 12, 15, 16, 21, 24, 32, 40], 12):
    n = 2 * m
    assert is_perm(n, pi) and all(pi[i] % 2 == 0 for i in range(m)) and all(pi[i] % 2 == 1 for i in range(m, n))
    P = [range_sum(pi, 0, j) for j in range(n + 1)]
    W = winv(pi, m)
    # the same W as the sum over inversions, written independently
    assert W == sum(pi[i] - pi[j] for i in range(m) for j in range(i + 1, m) if pi[i] > pi[j])
    assert sorted(pi[:m]) == [even_seq(a) for a in range(m)]                                                  # evens_perm
    assert P[m] == m * (m + 1)                                                                                # even_total
    assert sum(P[:m]) == sum_to(lambda x: x * (x + 1), m) + W                                                 # pre_tot_inversion
    if m <= 4:
        zero_only_increasing = zero_only_increasing and ((W == 0) == (pi[:m] == sorted(pi[:m])))
    assert all(P[u] % 2 == 0 for u in range(m + 1))                                                           # ef_pre_even_parity
    assert all(P[m + t] % 2 == t % 2 for t in range(m + 1))                                                   # ef_pre_odd_parity
    n2 += 1
    sums = all_consec_sums(n, pi)
    S = len(set(sums))
    assert S == distinct_sum_count(n, pi)
    odd_runs = sum(1 for s in sums if s % 2 == 1)
    assert odd_runs == (2 * m + 1 - (m + 1) // 2) * ((m + 1) // 2)                                            # ef_odd_runs
    for C in (0, m, m * (m + 1), m * (m + 1) + 2 * m):
        hi = {s for s in sums if s % 2 == 0 and s > C}
        assert S <= odd_runs + C // 2 + len(hi)                                                               # three_bucket
    for s in set(sums):                                                                                       # ef_even_hi_form
        if s % 2 == 0 and s > P[m]:
            assert any(s + P[u] == P[m + 2 * k] for u in range(m) for k in range(1, m // 2 + 1))
    for E in sorted({least_E(m, pi), least_E(m, pi) + 3, m * m}):
        assert all(range_sum(pi, m, 2 * k) <= 2 * k * m + E for k in range(m // 2 + 1))
        Q = sum_to(lambda u: tsub(m // 2, qlow(m, E, pi, u)), m) if m else 0
        assert S <= odd_runs + m * (m + 1) // 2 + Q                                                           # ef_master
        assert 2 * m * Q + sum(P[:m]) <= m * (m * m + 2 * m + E)                                              # ef_div_sum_bound
        lhs = 48 * (n * S) + 48 * W
        rhs = 19 * n ** 3 + 60 * n * n + 20 * n + 24 * (n * E)
        assert lhs <= rhs                                                                                     # even_first_cap
        if n:                                                                                                 # the paper's form
            assert F(S) <= F(19, 48) * n * n - F(W, n) + F(E, 2) + F(5, 4) * n + F(5, 12)
        tight = max(tight, F(lhs, rhs) if rhs else 0)
    n3 += 1
assert zero_only_increasing
print("Section 2 (evens_perm, even_total, pre_tot_inversion, parities; W = 0 only for the increasing order, m <= 4): "
      "%d permutations OK" % n2)
print("Section 3 (ef_odd_runs, three_bucket, ef_even_hi_form, ef_master, ef_div_sum_bound, even_first_cap and its "
      "rational form, three values of E each): %d permutations OK; largest ratio of the two sides %.4f" % (n3, float(tight)))

# ---- Section 4: n = 4h, the odd part in pairs of sum 4h
n4 = 0


def paired_cases():
    for h in (0, 1, 2):
        ev = [2 * a + 2 for a in range(2 * h)]
        lows = [2 * a + 1 for a in range(h)]
        for e in itertools.permutations(ev):
            for order in itertools.permutations(lows):
                for flips in itertools.product((0, 1), repeat=h):
                    o = []
                    for a, fl in zip(order, flips):
                        pair = [a, 4 * h - a]
                        o += pair[::-1] if fl else pair
                    yield h, list(e) + o
    for h in (3, 4, 5, 6, 8, 10):
        for _ in range(25):
            e = [2 * a + 2 for a in range(2 * h)]
            random.shuffle(e)
            lows = [2 * a + 1 for a in range(h)]
            random.shuffle(lows)
            o = []
            for a in lows:
                pair = [a, 4 * h - a]
                o += pair[::-1] if random.randrange(2) else pair
            yield h, e + o


for h, pi in paired_cases():
    n = 4 * h
    assert is_perm(n, pi) and all(pi[2 * h + 2 * k] + pi[2 * h + 2 * k + 1] == 4 * h for k in range(h))
    S = distinct_sum_count(n, pi)
    W = winv(pi, 2 * h)
    assert 48 * (n * S) + 48 * W <= 19 * n ** 3 + 48 * n * n + 8 * n                                          # eo_flat_19_48_inv
    assert 48 * S <= 19 * n * n + 48 * n + 8                                                                  # eo_flat_19_48 (CNT-12 item 4)
    assert least_E(2 * h, pi) == 0
    n4 += 1
print("Section 4 (eo_flat_19_48_inv, and the hypothesis of even_first_cap with E = 0 for a paired odd part): "
      "%d permutations OK" % n4)
print("ALL EVEN_FIRST_INVERSION_CAP CHECKS PASSED.")

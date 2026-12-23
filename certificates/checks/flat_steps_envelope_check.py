#!/usr/bin/env python3
"""
Stdlib-only companion audit for lean_oe/FlatStepsEnvelope.lean (CNT-75; synthesis/effective_steps.tex, Lemmas 7
and 8, Theorem 9 for rising steps, Theorem 10).  The Lean definitions are transcribed literally (natural
subtraction) and every exported statement is rechecked: exhaustively at the smallest sizes and on random cases.
Run: python3 -I flat_steps_envelope_check.py
"""
import itertools
import random
from fractions import Fraction as F

random.seed(20261222)


def tsub(a, b):
    return a - b if a > b else 0


def sum_to(f, N):
    return sum(f(u) for u in range(N))


def winv(e, m):
    return sum_to(lambda j: sum_to(lambda i: tsub(e(i), e(j)), j), m)


def pre_tot(e, m):
    return sum_to(lambda j: sum_to(e, j), m)


def cross(e, a, b):
    return sum_to(lambda j: sum_to(lambda i: tsub(e(i), e(a + j)), a), b)


def block_seq(a):
    return lambda t: 2 * (a + t) + 2


def sum_sq(l):
    return sum(k * k for k in l)


def sum_cube(l):
    return sum(k * (k * k) for k in l)


def cs_defect(l):
    if not l:
        return 0
    a, t = l[0], l[1:]
    return cs_defect(t) + sum(a * x * (tsub(a, x) * tsub(a, x) + tsub(x, a) * tsub(x, a)) for x in t)


def blocks(e, eta, a, ks):
    """The Lean predicate `Blocks e eta a ks`."""
    if not ks:
        return True
    k, rest = ks[0], ks[1:]
    perm = sorted(e(a + t) for t in range(k)) == sorted(block_seq(a)(t) for t in range(k))
    flat = all(sum_to(lambda t: e(a + t), j) <= (2 * a + k + 1) * j + eta and
               (2 * a + k + 1) * j <= sum_to(lambda t: e(a + t), j) + eta for j in range(k))
    return perm and flat and blocks(e, eta, a + k, rest)


def least_eta(seq, a, ks):
    eta = 0
    pos = a
    for k in ks:
        for j in range(k):
            eta = max(eta, abs(sum(seq[pos:pos + j]) - (2 * pos + k + 1) * j))
        pos += k
    return eta


def distinct_sum_count(pi):
    n = len(pi)
    P = [0]
    for v in pi:
        P.append(P[-1] + v)
    return len({P[j] - P[i] for i in range(n + 1) for j in range(i + 1, n + 1)})


def least_E(m, pi):
    return max([0] + [sum(pi[m:m + 2 * k]) - 2 * k * m for k in range(m // 2 + 1)])


def compositions(m):
    if m == 0:
        yield []
        return
    for k in range(1, m + 1):
        for rest in compositions(m - k):
            yield [k] + rest


# ---- Section 1: preTot_perm, winv_split, cross_zero, cross_above
c1 = 0
for _ in range(500):
    k = random.randrange(0, 10)
    s = sorted(random.randrange(0, 25) for _ in range(k))
    e = s[:]
    random.shuffle(e)
    assert winv(lambda t: s[t], k) == 0
    assert pre_tot(lambda t: e[t], k) == pre_tot(lambda t: s[t], k) + winv(lambda t: e[t], k)              # preTot_perm
    a = random.randrange(0, 8)
    b = random.randrange(0, 8)
    v = [random.randrange(0, 25) for _ in range(a + b + 1)]
    f = lambda t: v[t]
    assert winv(f, a + b) == winv(f, a) + winv(lambda t: v[a + t], b) + cross(f, a, b)                      # winv_split
    lo = [random.randrange(0, 10) for _ in range(a)]
    hi = [random.randrange(10, 20) for _ in range(b + 1)]
    g = lambda t: (lo + hi)[t]
    assert cross(g, a, b) == 0                                                                              # cross_zero
    w = [x + 10 for x in lo] + [random.randrange(0, 11) for _ in range(b + 1)]
    h = lambda t: w[t]
    assert cross(h, a, b) + a * sum(w[a:a + b]) == b * sum(w[:a])                                           # cross_above
    c1 += 1
print("Section 1 (preTot_perm, winv_split, cross_zero, cross_above): %d random cases OK" % c1)

# ---- Section 2: flat_block, exhaustively for k <= 5 and at random above
c2 = 0
worst = F(0)
for a in (0, 1, 3):
    for k in range(0, 6):
        vals = [block_seq(a)(t) for t in range(k)]
        for order in itertools.permutations(vals):
            e = lambda t, o=order: o[t]
            eta = max([0] + [abs(sum(order[:j]) - (2 * a + k + 1) * j) for j in range(k)])
            W = winv(e, k)
            assert pre_tot(block_seq(a), k) == (2 * a) * sum(range(k)) + sum(x * (x + 1) for x in range(k))
            assert 6 * W + k <= k * (k * k) + 6 * (k * eta) and k * (k * k) <= 6 * W + k + 6 * (k * eta)    # flat_block
            c2 += 1
for _ in range(300):
    a = random.randrange(0, 30)
    k = random.randrange(6, 40)
    order = [block_seq(a)(t) for t in range(k)]
    mode = random.randrange(3)
    if mode == 0:
        random.shuffle(order)
    elif mode == 1:                                    # low, high, next low, next high
        lo, hi, order2 = 0, k - 1, []
        while lo <= hi:
            order2.append(order[lo]); lo += 1
            if lo <= hi:
                order2.append(order[hi]); hi -= 1
        order = order2
    e = lambda t, o=order: o[t]
    eta = max([0] + [abs(sum(order[:j]) - (2 * a + k + 1) * j) for j in range(k)])
    W = winv(e, k)
    assert 6 * W + k <= k * (k * k) + 6 * (k * eta) and k * (k * k) <= 6 * W + k + 6 * (k * eta)
    if mode == 1:
        assert eta <= k
        worst = max(worst, F(abs(6 * W - (k ** 3 - k)), 6 * k * k))
    c2 += 1
print("Section 2 (flat_block; preTot_blockSeq): %d blocks OK; for the order low, high, next low, ... the "
      "flatness error is at most k and |W - (k^3 - k)/6| / k^2 is at most %.3f" % (c2, float(worst)))

# ---- Section 3: Blocks, blocks_lower, blocks_winv
c3 = 0
for _ in range(400):
    a = random.randrange(0, 6)
    ks = [random.randrange(1, 9) for _ in range(random.randrange(0, 5))]
    seq = [0] * a
    pos = a
    for k in ks:
        blk = [block_seq(pos)(t) for t in range(k)]
        random.shuffle(blk)
        seq += blk
        pos += k
    seq += [0]
    e = lambda t: seq[t]
    eta = least_eta(seq, a, ks)
    m = sum(ks)
    assert blocks(e, eta, a, ks)
    if eta > 0:
        assert not blocks(e, eta - 1, a, ks)
    assert all(2 * a + 2 <= e(a + t) for t in range(m))                                                     # blocks_lower
    W = winv(lambda t: e(a + t), m)
    assert 6 * W + m <= sum_cube(ks) + 6 * (m * eta) and sum_cube(ks) <= 6 * W + m + 6 * (m * eta)          # blocks_winv
    c3 += 1
print("Section 3 (Blocks, blocks_lower, blocks_winv): %d random block arrangements OK" % c3)

# ---- Section 4: the envelope
c4 = 0
eq_cases = 0
for L in range(0, 5):
    for l in itertools.product(range(0, 5), repeat=L):
        l = list(l)
        assert sum(l) * sum_cube(l) == sum_sq(l) * sum_sq(l) + cs_defect(l)                                 # cs_identity
        assert sum_sq(l) * sum_sq(l) <= sum(l) * sum_cube(l)                                                # cauchy_schwarz
        assert sum(l) * sum(l) <= len(l) * sum_sq(l)                                                        # sum_sq_le
        if all(x > 0 for x in l):
            eq = sum_sq(l) * sum_sq(l) == sum(l) * sum_cube(l)
            assert eq == all(x == y for x in l for y in l)                                                  # cs_eq_iff
            assert (cs_defect(l) == 0) == all(x == y for x in l for y in l)                                 # csDefect_zero_iff
            eq_cases += eq
        c4 += 1
assert sum_sq([0, 1]) ** 2 == sum([0, 1]) * sum_cube([0, 1])          # without positivity equality does not force equal sizes
for a in range(0, 12):
    for x in range(0, 12):
        d2 = tsub(a, x) * tsub(a, x) + tsub(x, a) * tsub(x, a)
        assert a * (a * a) * x + a * (x * (x * x)) == 2 * (a * a) * (x * x) + a * x * d2                    # cs_point
        if a > 0 and x > 0:
            assert (a * x * d2 == 0) == (a == x)                                                            # pair_term_zero
print("Section 4 (cs_identity, cauchy_schwarz, cs_eq_iff, csDefect_zero_iff, sum_sq_le on %d lists, %d of them "
      "with equality; cs_point, pair_term_zero on a 12 x 12 grid): OK" % (c4, eq_cases))

# ---- Section 5: flat_steps_cap and flat_steps_envelope on whole permutations
c5 = 0


def whole_cases():
    for m in range(0, 4):                                # exhaustive: every composition, every order in each block, every odd order
        od = [2 * a + 1 for a in range(m)]
        for ks in compositions(m):
            pos = 0
            choices = []
            for k in ks:
                choices.append(list(itertools.permutations([block_seq(pos)(t) for t in range(k)])))
                pos += k
            for pick in itertools.product(*choices):
                ev = [v for blk in pick for v in blk]
                for o in itertools.permutations(od):
                    yield m, ks, ev + list(o)
    for _ in range(160):
        K = random.randrange(1, 5)
        ks = [random.randrange(1, 8) for _ in range(K)]
        m = sum(ks)
        ev = []
        pos = 0
        for k in ks:
            blk = [block_seq(pos)(t) for t in range(k)]
            random.shuffle(blk)
            ev += blk
            pos += k
        o = [2 * a + 1 for a in range(m)]
        if random.randrange(2):
            random.shuffle(o)
        yield m, ks, ev + o


for m, ks, pi in whole_cases():
    n = 2 * m
    assert sorted(pi) == list(range(1, n + 1)) and sum(ks) == m
    e = lambda t: pi[t] if t < n else 0
    eta = least_eta(pi, 0, ks)
    E = least_E(m, pi)
    assert blocks(e, eta, 0, ks)
    S = distinct_sum_count(pi)
    R = 19 * n ** 3 + 60 * n * n + 24 * n + 24 * (n * E) + 48 * (m * eta)
    X = sum_sq(ks)
    assert 48 * (n * S) + 8 * sum_cube(ks) <= R                                                             # flat_steps_cap
    assert 48 * (n * (n * S)) + 16 * (X * X) <= n * R                                                       # flat_steps_envelope
    if n:
        w3 = F(sum_cube(ks), n ** 3)
        x = F(X, 2 * n * n)
        low = F(m * eta, n) + F(E, 2) + F(5, 4) * n + F(1, 2)
        assert F(S) <= (F(19, 48) - w3 / 6) * n * n + low                                                   # the paper's Theorem 9
        assert F(S) <= (F(19, 48) - F(4, 3) * x * x) * n * n + low                                          # the paper's Theorem 10
        assert w3 / 6 >= F(4, 3) * x * x
    c5 += 1
print("Section 5 (flat_steps_cap, flat_steps_envelope and their rational forms): %d permutations OK" % c5)
print("ALL FLAT_STEPS_ENVELOPE CHECKS PASSED.")

#!/usr/bin/env python3
"""
two_sided_cap_check.py -- exact checks for synthesis/two_sided_cap.tex (CNT-77), stdlib only.

Setting: n = 4h, m = 2h.  pi = (front even part F of p entries, odd part of m entries in pairs of sum n,
behind even part G of m - p entries); any order inside F and G.  With d ranging over the m distances of the
even positions from the odd part (the sum of the even entries between the position and the odd part),
c = ceil(d / n), f = floor(d / n):

  N_odd  = h (3h + 1)                                   the odd-sum runs
  T_e/2  = h (2h + 1)                                   the even values up to m (m + 1)
  N_long = sum_d floor((d + m - 1) / n) + p (m - p)     a bound on the even-sum runs above m (m + 1)
  near(q)  = q - q^2 + sum_d max(0, q - c)
  far(q')  = q'(q' + 1) - 2 h q' + sum_d max(0, min(h - c, q' + f - c))

Theorem: for all q, q' >= 0 with q + q' <= h:   S(pi) <= N_odd + T_e/2 + N_long - near(q) - far(q').

Checks:
 1. the theorem by brute force: every (q, q'), exhaustively for h = 1, 2 and on random arrangements up to n = 64;
 2. the three counts of the proof: the even-sum runs above m (m + 1) are at most N_long; the odd-sum runs with
    sum < n q are at least 2hq + near(q); those with n (h - q') < sum < n h are at least 2hq' + far(q');
 3. flat-step layouts K = 1 .. 9 of OWNER_GUESS.md section 3 at three sizes: the bound over n^2 against the
    two-sided continuum ceiling B = 5/16 + D + m_L m_R - int (Lambda - 2s)^+ computed exactly, which is C_K;
 4. the limit form: at the best (q, q') the bound exceeds B n^2 by a term of order n;
 5. lean_oe/TwoSidedCap.lean, its definitions transcribed literally (natural subtraction, floor division):
    two_sided_cap and two_sided_unclipped on the arrangements of check 1; ts_even_cover and ts_odd_cover (every
    sum is in a window or in one of the cover lists); oddF_bound, oddG_bound; keep_count, near_cnt, far_cnt,
    gap_sum, gap_arith on grids; farTerm = max(0, min(h - c, q' + f - c)).
usage: python -I -X utf8 two_sided_cap_check.py
"""
import itertools
import random
from collections import Counter
from fractions import Fraction as F

random.seed(20261223)
FAIL = []


def check(name, ok, detail=""):
    print("%s  %s%s" % ("PASS" if ok else "FAIL", name, ("  " + detail) if detail else ""))
    if not ok:
        FAIL.append(name)


def prefix(pi):
    P = [0]
    for v in pi:
        P.append(P[-1] + v)
    return P


def distances(front, behind):
    ds = []
    t = 0
    for v in reversed(front):
        t += v
        ds.append(t)
    t = 0
    for v in behind:
        t += v
        ds.append(t)
    return ds


def parts(h, front, behind):
    m = 2 * h
    n = 4 * h
    ds = distances(front, behind)
    c = [-(-d // n) for d in ds]
    f = [d // n for d in ds]
    n_odd = h * (3 * h + 1)
    te2 = h * (2 * h + 1)
    n_long = sum((d + m - 1) // n for d in ds) + len(front) * len(behind)

    def near(q):
        return q - q * q + sum(max(0, q - ci) for ci in c)

    def far(q2):
        return q2 * (q2 + 1) - 2 * h * q2 + sum(max(0, min(h - ci, q2 + fi - ci)) for ci, fi in zip(c, f))

    return n_odd, te2, n_long, near, far


def paired_odd(h, order=None, flips=None):
    lows = [2 * a + 1 for a in range(h)]
    if order is not None:
        lows = [lows[i] for i in order]
    out = []
    for i, a in enumerate(lows):
        pr = [a, 4 * h - a]
        if flips is not None and flips[i]:
            pr.reverse()
        out += pr
    return out


def cases():
    for h in (1, 2):                                   # exhaustive
        m = 2 * h
        ev = [2 * t for t in range(1, m + 1)]
        for e in itertools.permutations(ev):
            for p in range(m + 1):
                for order in itertools.permutations(range(h)):
                    for flips in itertools.product((0, 1), repeat=h):
                        yield h, list(e[:p]), paired_odd(h, order, flips), list(e[p:])
    for h in (3, 4, 5, 6, 8, 10, 12, 16):
        for _ in range(40 if h <= 8 else 12):
            m = 2 * h
            ev = [2 * t for t in range(1, m + 1)]
            random.shuffle(ev)
            p = random.randint(0, m)
            front, behind = ev[:p], ev[p:]
            mode = random.randrange(4)
            if mode == 1:
                front.sort()
                behind.sort(reverse=True)
            elif mode == 2:
                front.sort(reverse=True)
                behind.sort()
            order = list(range(h))
            random.shuffle(order)
            yield h, front, paired_odd(h, order, [random.randrange(2) for _ in range(h)]), behind


# ---- 1 and 2
n1 = n2 = 0
ok1 = ok2 = True
equal = 0
ALL_CASES = list(cases())
for h, front, odd, behind in ALL_CASES:
    m = 2 * h
    n = 4 * h
    pi = front + odd + behind
    assert sorted(pi) == list(range(1, n + 1))
    P = prefix(pi)
    sums = Counter()
    runs = []
    for i in range(n + 1):
        for j in range(i + 1, n + 1):
            runs.append(P[j] - P[i])
    S = len(set(runs))
    n_odd, te2, n_long, near, far = parts(h, front, behind)
    odd_runs = [s for s in runs if s % 2 == 1]
    ok2 = ok2 and len(odd_runs) == n_odd and sum(1 for s in runs if s % 2 == 0 and s > m * (m + 1)) <= n_long
    for q in range(h + 1):
        ok2 = ok2 and sum(1 for s in odd_runs if s < n * q) >= 2 * h * q + near(q)
        ok2 = ok2 and sum(1 for s in odd_runs if n * (h - q) < s < n * h) >= 2 * h * q + far(q)
        for q2 in range(h - q + 1):
            rhs = n_odd + te2 + n_long - near(q) - far(q2)
            ok1 = ok1 and S <= rhs
            equal += S == rhs
            n1 += 1
    n2 += 1
check("1. S <= N_odd + T_e/2 + N_long - near(q) - far(q') for every q + q' <= h", ok1,
      "%d arrangements (exhaustive for n = 4, 8; random up to n = 64), %d inequalities, %d of them equalities" % (n2, n1, equal))
check("2. the three counts of the proof (long even runs; odd runs in the near window; in the far window)", ok2)


# ---- 3 and 4: flat-step layouts
def antipodal(vals):
    lo, hi, out = 0, len(vals) - 1, []
    while lo <= hi:
        out.append(vals[lo])
        lo += 1
        if lo <= hi:
            out.append(vals[hi])
            hi -= 1
    return out


def continuum(K, behind_levels):
    """B = 5/16 + D + m_L m_R - integral of (Lambda - 2s)^+, exactly."""
    w = F(1, 2 * K)
    front = [j for j in range(K, 0, -1) if j not in behind_levels]            # from the odd part outward
    behind = sorted(behind_levels, reverse=True)
    segs = []
    for side in (front, behind):
        t = F(0)
        for j in side:
            a = F(2 * j - 1, 2 * K)
            segs.append((t, t + a * w, 1 / a))
            t += a * w
    lam = lambda s: sum(r * (min(s, hi) - lo) for lo, hi, r in segs if s > lo)
    bps = sorted({F(0), F(1, 4)} | {x for lo, hi, r in segs for x in (lo, hi)})
    clip = F(0)
    for a, b in zip(bps, bps[1:]):
        fa, fb = lam(a) - 2 * a, lam(b) - 2 * b
        if fa >= 0 and fb >= 0:
            clip += (fa + fb) / 2 * (b - a)
        elif fa > 0 > fb:
            clip += fa / 2 * ((b - a) * fa / (fa - fb))
        elif fa < 0 < fb:
            clip += fb / 2 * ((b - a) * fb / (fb - fa))
    D = sum(r * (hi - lo) * (lo + hi) / 2 for lo, hi, r in segs)
    return F(5, 16) + D + F(len(behind), 2 * K) * F(len(front), 2 * K) - clip


CK = {1: (F(3, 8), []), 2: (F(25, 64), []), 3: (F(85, 216), []), 4: (F(103, 256), [2]), 5: (F(649, 1600), [2]),
      6: (F(10529, 25920), [2]), 7: (F(8913, 21952), [2]), 8: (F(1817, 4480), [2]), 9: (F(527, 1296), [2, 4])}
ok3 = ok4 = True
print("     K  behind      n   bound/n^2   C_K        (bound - C_K n^2)/n")
for K, (C, behind_levels) in CK.items():
    B = continuum(K, behind_levels)
    ok3 = ok3 and B == C
    for mult in (1, 2, 4):
        lev = 2520 * mult // K
        m = lev * K
        h = m // 2
        n = 4 * h
        ev = [2 * t for t in range(1, m + 1)]
        levels = {j: antipodal(ev[(j - 1) * lev:j * lev]) for j in range(1, K + 1)}
        front = [v for j in range(1, K + 1) if j not in behind_levels for v in levels[j]]
        behind = [v for j in sorted(behind_levels, reverse=True) for v in levels[j]]
        ds = distances(front, behind)
        n_odd = h * (3 * h + 1)
        te2 = h * (2 * h + 1)
        n_long = sum((d + m - 1) // n for d in ds) + len(front) * len(behind)
        cc = Counter(-(-d // n) for d in ds)
        nearv = [0] * (h + 1)
        cnt = tot = 0
        for q in range(1, h + 1):
            cnt += cc.get(q - 1, 0)
            tot += cnt
            nearv[q] = q - q * q + tot
        cf = Counter((-(-d // n), d // n) for d in ds)
        # far(q') = q'(q'+1) - 2hq' + sum over positions of max(0, min(h - c, q' + f - c)), by difference arrays
        slope = [0] * (h + 3)
        for (c_, f_), k in cf.items():
            start = max(0, c_ - f_)            # the term is positive for q' > c - f and stops growing at q' = h - f
            stop = min(h, h - f_)
            if stop > start:
                slope[start + 1] += k
                slope[stop + 1] -= k
        farv = [0] * (h + 1)
        run = acc = 0
        for q2 in range(1, h + 1):
            run += slope[q2]
            acc += run
            farv[q2] = q2 * (q2 + 1) - 2 * h * q2 + acc
        assert all(farv[q2] == q2 * (q2 + 1) - 2 * h * q2 + sum(k * max(0, min(h - c_, q2 + f_ - c_)) for (c_, f_), k in cf.items())
                   for q2 in range(0, h + 1, max(1, h // 7)))
        best_far = [0] * (h + 1)
        for q2 in range(1, h + 1):
            best_far[q2] = max(best_far[q2 - 1], farv[q2])
        best = max(nearv[q] + best_far[h - q] for q in range(h + 1))
        bound = n_odd + te2 + n_long - best
        gap = F(bound) - C * n * n
        ok4 = ok4 and 0 <= gap <= 2 * n
        print("     %d  %-8s %6d   %.6f   %.6f   %.3f" % (K, behind_levels, n, bound / n / n, C, gap / n))
check("3. the continuum ceiling B of each layout, computed exactly, equals C_K, K = 1 .. 9", ok3)
check("4. at the best (q, q') the bound is between C_K n^2 and C_K n^2 + 2n at every size", ok4)

# ---- 5: the Lean file, literally
def tsub(a, b):
    return a - b if a > b else 0


def cdiv(h, d):
    return tsub(d + 4 * h, 1) // (4 * h)


def fdiv(h, d):
    return d // (4 * h)


def cnt_long(h, d):
    return tsub(d + 2 * h, 1) // (4 * h)


def far_term(h, q2, c, f):
    return tsub(tsub(h, c), tsub(h, q2 + f))


def keep_b(h, q, q2, c, f, k):
    return (not (c + k + 1 <= q)) and (not (h <= q2 + f + k and c + k + 1 <= h))


ok5 = True
n5 = 0
for idx, (h, front, odd, behind) in enumerate(ALL_CASES):
    pi = front + odd + behind
    n = 4 * h
    p = len(front)
    g = 2 * h - p
    P = prefix(pi)
    runs = [P[j] - P[i] for i in range(n + 1) for j in range(i + 1, n + 1)]
    S = len(set(runs))
    dF = [P[p] - P[i] for i in range(p)]
    dG = [P[p + 2 * h + j + 1] - P[p + 2 * h] for j in range(g)]
    ds = dF + dG
    n_long = sum(cnt_long(h, d) for d in ds) + p * g
    ok5 = ok5 and 4 * h * S <= 4 * h * ((3 * h + 1) * h + (2 * h * h + h) + p * g) + sum(ds) + (2 * h) * (2 * h)   # two_sided_unclipped
    C = h * (4 * h) + 2 * h
    L1 = [P[p + 2 * (h - t)] - P[i] for i in range(p) for t in range(cnt_long(h, dF[i]))]
    L2 = [P[p + 2 * h + j + 1] - P[p + 2 * k] for j in range(g) for k in range(cnt_long(h, dG[j]))]
    L3 = [P[p + 2 * h + j + 1] - P[i] for i in range(p) for j in range(g)]
    even_cover = set(L1) | set(L2) | set(L3)
    ok5 = ok5 and all(s_ in even_cover for s_ in runs if s_ % 2 == 0 and s_ > C)                                   # ts_even_cover
    pairs = [(q, q2) for q in range(h + 1) for q2 in range(h - q + 1)]
    if idx % 7:                                   # the full grid of (q, q') on every seventh case, three pairs otherwise
        pairs = [(0, 0), (h // 2, h - h // 2), (h // 3, h // 3)]
    for q, q2 in pairs:
        near_sum = sum(tsub(q, cdiv(h, d)) for d in ds)
        far_sum = sum(far_term(h, q2, cdiv(h, d), fdiv(h, d)) for d in ds)
        lhs = S + near_sum + far_sum + q + q2 * (q2 + 1)
        rhs = (3 * h + 1) * h + (2 * h * h + h) + n_long + q * q + 2 * h * q2
        ok5 = ok5 and lhs <= rhs                                                                                    # two_sided_cap
        T1 = set(2 * j + 1 for j in range(2 * h * q))
        T2 = set(tsub(h, q2) * (4 * h) + 2 * j + 1 for j in range(2 * h * q2))
        oddF = [P[p + 2 * k + 1] - P[i] for i in range(p) for k in range(h) if keep_b(h, q, q2, cdiv(h, dF[i]), fdiv(h, dF[i]), k)]
        oddG = [P[p + 2 * h + j + 1] - P[p + 2 * (h - 1 - k) + 1] for j in range(g) for k in range(h)
                if keep_b(h, q, q2, cdiv(h, dG[j]), fdiv(h, dG[j]), k)]
        oddL = [P[p + 2 * (k2 + (q + t)) + 1] - P[p + 2 * k2] for t in range(tsub(tsub(h, q2), q)) for k2 in range(tsub(h, q + t))]
        oddR = [P[p + 2 * (k + (q + 1 + t))] - P[p + 2 * k + 1] for t in range(tsub(tsub(h, q2), q)) for k in range(tsub(h, q + t))]
        cover = T1 | T2 | set(oddF) | set(oddG) | set(oddL) | set(oddR)
        ok5 = ok5 and all(s_ in cover for s_ in runs if s_ % 2 == 1)                                                # ts_odd_cover
        ok5 = ok5 and len(oddF) + sum(tsub(q, cdiv(h, d)) for d in dF) + sum(far_term(h, q2, cdiv(h, d), fdiv(h, d)) for d in dF) <= p * h
        ok5 = ok5 and len(oddG) + sum(tsub(q, cdiv(h, d)) for d in dG) + sum(far_term(h, q2, cdiv(h, d), fdiv(h, d)) for d in dG) <= g * h
        n5 += 1
okg = True
for h in range(0, 9):
    for q in range(0, h + 1):
        okg = okg and 2 * h * q + (h - q) * (h - q + 1) + q == h * h + h + q * q                                    # gap_arith
        for q2 in range(0, h - q + 1):
            tri = lambda M: sum(M - a for a in range(M))
            okg = okg and sum(tsub(h, q + t) for t in range(h - q2 - q)) + tri(q2) == tri(h - q)                   # gap_sum
            for c in range(0, h + 3):
                for f in range(0, c + 1):
                    kept = sum(1 for k in range(h) if keep_b(h, q, q2, c, f, k))
                    okg = okg and kept + tsub(q, c) + far_term(h, q2, c, f) <= h                                    # keep_count
                    okg = okg and far_term(h, q2, c, f) == max(0, min(h - c, q2 + f - c))
                    for N in range(0, h + 2):
                        okg = okg and sum(1 for k in range(N) if c + k + 1 <= q) == (N if N <= tsub(q, c) else tsub(q, c))          # near_cnt
                        okg = okg and sum(1 for k in range(N) if h <= q2 + f + k and c + k + 1 <= h) == tsub(N if N <= tsub(h, c) else tsub(h, c), tsub(h, q2 + f))   # far_cnt
check("5a. TwoSidedCap.lean: two_sided_cap, two_sided_unclipped, ts_even_cover, ts_odd_cover, oddF_bound, oddG_bound", ok5,
      "%d arrangements, %d pairs (q, q')" % (len(ALL_CASES), n5))
check("5b. TwoSidedCap.lean: gap_arith, gap_sum, keep_count, near_cnt, far_cnt, and farTerm = max(0, min(h - c, q' + f - c)), h <= 8", okg)
print()
print("ALL PASS" if not FAIL else "FAILED: %s" % FAIL)

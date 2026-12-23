#!/usr/bin/env python3
"""A permutation of 1..2*b^k with few distinct run sums: its prefix sums are digit-additive in base b.

Index j = (j_1..j_k) in base b, j_1 the leading digit.  The permutation is x_0, y_0, x_1, y_1, ..., with
  x_j = 1 + sum_t b^(k-t) * pi_t(j_t)                                     (these are the values 1..b^k)
  y_j = 2 b^k - b^(k-s) * (b - e_s(j_s)) - sum_{t<s} b^(k-t) * pi_t(j_t)   (s = the last digit of j that is not b-1)
  y_j = 2 b^k for the last j.
pi_t is a permutation of 0..b-1 and e_s a bijection from 0..b-2 onto 1..b-1 (here the same pair on every level).

Then F(j) = (sum before x_j) and G(j) = F(j) + x_j are sums of one term per digit, so every run sum is a sum of
per-digit differences, and the number of distinct run sums is at most
  (FF^k - 1)/2 + (GG^k - 1)/2 + GF^k + 2 b^k,
where FF, GG, GF are the numbers of distinct per-digit differences (two-sided, FF and GG with 0).  Proof and tables:
synthesis/min_side.md.

  python3 -I synthesis/min_digit.py                      check small cases in pure Python (about 1 minute)
  python3 -I synthesis/min_digit.py emit FILE            write the permutations of the table to FILE (one per line)
                                                         and print their bounds; count them with min_count.c
  python3 -I synthesis/min_digit.py perm b k "pi" "e"    print one permutation
  python3 -I synthesis/min_digit.py classes b "pi" "e"   print FF, GG, GF
Patterns: min_digit_pattern.c (exhaustive for b <= 8, annealed above).
"""
import sys

# base: (pi, e).  Exhaustive optimum of max(FF, GG, GF) for b <= 8; annealed for b >= 10.
PATTERNS = {
    3: ([2, 0, 1], [1, 2]),
    4: ([2, 0, 1, 3], [2, 3, 1]),
    5: ([2, 1, 0, 3, 4], [3, 4, 2, 1]),
    6: ([0, 1, 5, 4, 3, 2], [5, 4, 1, 2, 3]),
    7: ([0, 1, 2, 3, 6, 5, 4], [6, 5, 4, 3, 1, 2]),
    8: ([0, 1, 5, 4, 6, 7, 3, 2], [7, 6, 3, 2, 1, 4, 5]),
    10: ([8, 9, 7, 6, 1, 0, 2, 3, 5, 4], [1, 2, 3, 4, 9, 8, 7, 6, 5]),
    12: ([9, 10, 11, 8, 7, 1, 0, 2, 3, 6, 5, 4], [2, 1, 3, 4, 5, 11, 10, 9, 8, 6, 7]),
    14: ([8, 7, 6, 9, 10, 11, 13, 12, 5, 4, 3, 0, 1, 2], [6, 7, 5, 4, 3, 2, 1, 8, 9, 10, 11, 13, 12]),
}
# (base, k) of the table in min_side.md; the largest is n = 65536
JOBS = [(3, k) for k in range(2, 9)] + [(4, k) for k in range(2, 7)] + [(5, k) for k in range(2, 6)] + \
       [(6, k) for k in range(2, 6)] + [(7, k) for k in range(2, 6)] + [(8, k) for k in range(2, 6)] + \
       [(10, 2), (10, 3), (10, 4), (12, 2), (12, 3), (14, 2), (14, 3)]


def build(b, k, pi, e):
    m = b ** k
    out = []
    for j in range(m):
        dig = [(j // b ** (k - t)) % b for t in range(1, k + 1)]            # dig[t-1] = j_t
        x = 1 + sum(b ** (k - t) * pi[dig[t - 1]] for t in range(1, k + 1))
        s = k
        while s >= 1 and dig[s - 1] == b - 1:
            s -= 1
        if s == 0:
            y = 2 * m
        else:
            y = 2 * m - b ** (k - s) * (b - e[dig[s - 1]]) - sum(b ** (k - t) * pi[dig[t - 1]] for t in range(1, s))
        out += [x, y]
    return out


def classes(b, pi, e):
    """numbers of distinct per-digit differences: FF and GG two-sided with 0, GF two-sided.
    A difference is determined by its kind, the number l of large steps, and the sum of the small parts."""
    ff, gg, gf = set(), set(), set()
    for d0 in range(b):
        for d1 in range(d0 + 1, b):
            ff.add((d1 - d0, sum(pi[i] + e[i] for i in range(d0, d1))))
            gg.add((d1 - d0, sum(e[i] + pi[i + 1] for i in range(d0, d1))))
    for d0 in range(b):            # digit of the F point
        for d1 in range(b):        # digit of the G point
            if d1 >= d0:
                gf.add((1, d1 - d0, sum(pi[i] for i in range(d0, d1 + 1)) + sum(e[i] for i in range(d0, d1))))
            else:
                gf.add((-1, d0 - d1, sum(e[i] for i in range(d1, d0)) + sum(pi[i] for i in range(d1 + 1, d0))))
    return 2 * len(ff) + 1, 2 * len(gg) + 1, len(gf)


def bound(b, k, pi, e):
    ff, gg, gf = classes(b, pi, e)
    return (ff ** k - 1) // 2 + (gg ** k - 1) // 2 + gf ** k + 2 * b ** k


def count(p):
    seen = bytearray(sum(p) + 1)
    n = len(p)
    for i in range(n):
        s = 0
        for j in range(i, n):
            s += p[j]
            seen[s] = 1
    return sum(seen)


def digit_additive(b, k, pi, e, p):
    """check F(j) = sum_t f_t(j_t): rebuild the prefix sums from per-digit tables read off the permutation itself"""
    m = b ** k
    pre = [0]
    for v in p:
        pre.append(pre[-1] + v)
    F = [pre[2 * j] for j in range(m)]
    G = [pre[2 * j + 1] for j in range(m)]
    f = [[F[d * b ** (k - t)] - F[0] for d in range(b)] for t in range(1, k + 1)]
    g0 = [[G[d * b ** (k - t)] - G[0] for d in range(b)] for t in range(1, k + 1)]
    for j in range(m):
        dig = [(j // b ** (k - t)) % b for t in range(1, k + 1)]
        if F[j] != F[0] + sum(f[t][dig[t]] for t in range(k)) or G[j] != G[0] + sum(g0[t][dig[t]] for t in range(k)):
            return False
    return True


def check():
    import math
    print("digit-additive permutations of 1..2b^k: permutation, digit-additivity, exact count against the bound")
    for b, (pi, e) in PATTERNS.items():
        ff, gg, gf = classes(b, pi, e)
        print(f"base {b}: pi = {pi}, e = {e}; classes FF, GG, GF = {ff}, {gg}, {gf} "
              f"(without coincidences {b * (b - 1) + 1}, {b * (b - 1) + 1}, {b * b}); "
              f"exponent of the bound log_b(max) = {math.log(max(ff, gg, gf)) / math.log(b):.4f}")
        k = 1
        while 2 * b ** (k + 1) <= 1500:
            k += 1
        for kk in range(1, k + 1):
            p = build(b, kk, pi, e)
            n = len(p)
            assert sorted(p) == list(range(1, n + 1)), (b, kk)
            assert digit_additive(b, kk, pi, e, p), (b, kk)
            s, bd = count(p), bound(b, kk, pi, e)
            assert s <= bd, (b, kk, s, bd)
            print(f"   k = {kk}: n = {n}, permutation ok, digit-additive ok, S = {s} <= bound {bd}; S/n^2 = {s / n / n:.5f}")
    print("all checks passed")


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "check"
    if mode == "check":
        check()
    elif mode == "emit":
        with open(sys.argv[2], "w") as f:
            for b, k in JOBS:
                pi, e = PATTERNS[b]
                p = build(b, k, pi, e)
                assert sorted(p) == list(range(1, len(p) + 1)), (b, k)
                f.write(" ".join(map(str, p)) + "\n")
                ff, gg, gf = classes(b, pi, e)
                bd = bound(b, k, pi, e)
                print(f"b={b} k={k} n={len(p)} bound={bd} bound/n^2={bd / len(p) ** 2:.5f} classes FF,GG,GF={ff},{gg},{gf}")
    elif mode == "perm":
        b, k = int(sys.argv[2]), int(sys.argv[3])
        print(" ".join(map(str, build(b, k, list(map(int, sys.argv[4].split())), list(map(int, sys.argv[5].split()))))))
    elif mode == "classes":
        b = int(sys.argv[2])
        print(classes(b, list(map(int, sys.argv[3].split())), list(map(int, sys.argv[4].split()))))

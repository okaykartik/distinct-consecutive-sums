#!/usr/bin/env python3
"""
Stdlib-only independent check for lean/CyclicDelayChain.lean and lean/CyclicChainRigidTerm.lean
(claims CNT-72, CNT-73, scope AFFINE-DESIGN).

The delay necklace: for a permutation idx of 1..m and a delay d < m, position 2t holds m + idx(t) and position 2t+1
holds m + 1 - idx(t - d) (indices mod m); n = 2m.  The cut at s reads it from position s once round.  The open delay
chain is idx(0..d) as highs, then (low t, high t+d+1) for t = 0..m-d-2, then the last d+1 lows.

Part A (any order idx; CyclicDelayChain.lean), by brute force from the entries:
  A1. the necklace and every cut are permutations of 1..2m;
  A2. P(2t) + W(0) = t(2m+1) + W(t) and P(2t+1) = P(2t) + m + idx(t), W(t) the sum of the d values before t;
  A3. 2P(k) - k(2m+1) + 2W(0) lies in [d(d+1), 2(d+1)m - d(d+1) - 1] for k <= 2m, and every cut has the same width;
  A4. for coprime (A, B), A >= 2d+2: the count of every cut in the reading A*v+B equals its same-length count;
  A5. position 2d+1+j of cut 0 equals position d+1+j of the open chain for j < 2m-2d-1;
  A6. the kernel-checked counts of the Lean file (3v+1, d = 2, p = 13, 17, 29; the Lean orbit starts at g^1).
Part B (powers of a cancelling primitive root, g^(d+1) + g^d = 2 mod p; CyclicChainRigidTerm.lean), every cut:
  B1. p | 2W(u) + w(u); the level c(u) = (2W(u) + w(u))/p is in 1..2d; c(u+h) = 2d+1-c(u); W'(u) = W(u+h) + p(c(u)-d);
  B2. OO(t,k) - EE(t+h,k) = p (c(t+k) - c(t)) for the even-length arcs of the two strands;
  B3. the number of repeated even-length run sums of every cut (even and odd) is sum_i [C(a_i,2) + C(b_i,2)];
  B4. the same number is (sum_{i<=d} N_i^2 + sum_{i<=d} T_i^2)/2 + a_* - h - 1/2 (the prime and the cut separated),
      and it is the same h blocks later;
  B5. the runs of length p that start on a high and the runs of length p-2 that start on a low take at most 2d sums
      each in every cut, by the formulas h(2m+1) + m + p(d+1-c(t)) and h(2m+1) - m + p(d-c(t)).
These are statements about one named family of arrangements and its cuts; they bound no constant of any problem.

Run with:  python3 -I cyclic_delay_chain_check.py
"""
import random
from collections import Counter
from itertools import permutations
from math import gcd


def is_prime(n):
    return n > 1 and all(n % q for q in range(2, int(n ** 0.5) + 1))


def is_primitive(g, p):
    m = p - 1
    x, q, fac = m, 2, []
    while q * q <= x:
        if x % q == 0:
            fac.append(q)
            while x % q == 0:
                x //= q
        q += 1
    if x > 1:
        fac.append(x)
    return all(pow(g, m // q, p) != 1 for q in fac)


def necklace(m, idx, d):
    out = []
    for t in range(m):
        out += [m + idx[t], m + 1 - idx[(t - d) % m]]
    return out


def open_chain(m, idx, d):
    out = [m + idx[k] for k in range(d + 1)]
    for t in range(m - d - 1):
        out += [m + 1 - idx[t], m + idx[t + d + 1]]
    return out + [m + 1 - idx[k] for k in range(m - d - 1, m)]


def cut(seq, s):
    return seq[s:] + seq[:s]


def count(seq, A, B):
    vals = set()
    for i in range(len(seq)):
        t = 0
        for j in range(i, len(seq)):
            t += A * seq[j] + B
            vals.add(t)
    return len(vals)


def same_len_count(seq):
    vals = set()
    for i in range(len(seq)):
        t = 0
        for j in range(i, len(seq)):
            t += seq[j]
            vals.add((j - i + 1, t))
    return len(vals)


def even_repeats(seq):
    n = len(seq)
    pre = [0]
    for v in seq:
        pre.append(pre[-1] + v)
    return sum((n - L + 1) - len({pre[i + L] - pre[i] for i in range(n - L + 1)}) for L in range(2, n + 1, 2))


def part_a(m, idx, d, readings):
    """A1, A2, A3, A5 on one (m, idx, d); A4 on the given readings."""
    n = 2 * m
    neck = necklace(m, idx, d)
    assert sorted(neck) == list(range(1, n + 1)), "A1"
    W = [sum(idx[(t - i) % m] for i in range(1, d + 1)) for t in range(m + 1)]
    P = [0]
    for v in neck:
        P.append(P[-1] + v)
    for t in range(m + 1):
        assert P[2 * t] + W[0] == t * (2 * m + 1) + W[t], "A2 even"
        if t < m:
            assert P[2 * t + 1] == P[2 * t] + m + idx[t], "A2 odd"
    F = [2 * P[k] - k * (2 * m + 1) + 2 * W[0] for k in range(n + 1)]
    lo, hi = d * (d + 1), 2 * (d + 1) * m - d * (d + 1) - 1
    assert lo <= min(F) and max(F) <= hi, "A3"
    for s in range(n):
        c = cut(neck, s)
        assert sorted(c) == list(range(1, n + 1)), "A1 cut"
        Q = [0]
        for v in c:
            Q.append(Q[-1] + v)
        G = [2 * Q[k] - k * (2 * m + 1) for k in range(n + 1)]
        assert max(G) - min(G) <= hi - lo, "A3 cut"
    op = open_chain(m, idx, d)
    assert sorted(op) == list(range(1, n + 1))
    for j in range(2 * m - 2 * d - 1):
        assert neck[2 * d + 1 + j] == op[d + 1 + j], "A5"
    for (A, B) in readings:
        for s in range(n):
            c = cut(neck, s)
            assert count(c, A, B) == same_len_count(c), "A4"


def main():
    rng = random.Random(20261220)
    # Part A on every permutation idx with m <= 5 and every delay, and on random ones up to m = 14
    na = 0
    for m in range(2, 6):
        for idx in permutations(range(1, m + 1)):
            for d in range(1, m):
                part_a(m, list(idx), d, [(2 * d + 2, 1), (2 * d + 3, 2)] if m <= 4 else [])
                na += 1
    nr = 0
    for _ in range(60):
        m = rng.randint(6, 14)
        idx = list(range(1, m + 1))
        rng.shuffle(idx)
        d = rng.randint(1, min(m - 1, 4))
        rd = [(A, B) for A in (2 * d + 2, 2 * d + 3, 2 * d + 5) for B in (1, 2, 5) if gcd(A, B) == 1][:3]
        part_a(m, idx, d, rd)
        nr += 1
    print("A1-A5. every permutation idx with m <= 5 and every delay (%d cases), and %d random ones with 6 <= m <= 14: "
          "permutation, prefix formula, spread, freeze of every cut at A >= 2d+2, shared block hold" % (na, nr))
    # A6: the Lean witnesses.  The Lean orbit is welchOrbitIdx p g k = g^(k+1) mod p; welchPowIdx is g^k.
    for (p, g, c_neck, s2, c_cut, c_open1, c_open0) in ((13, 7, 278, 22, 278, 266, 264), (17, 3, 483, 30, 481, 475, 467),
                                                        (29, 11, 1463, 54, 1458, 1435, 1432)):
        m, d = p - 1, 2
        assert is_primitive(g, p) and (pow(g, d + 1, p) + pow(g, d, p) - 2) % p == 0
        idx1 = [pow(g, k + 1, p) for k in range(m)]
        idx0 = [pow(g, k, p) for k in range(m)]
        neck = necklace(m, idx1, d)
        got = (count(neck, 3, 1), count(cut(neck, s2), 3, 1), count(open_chain(m, idx1, d), 3, 1),
               count(open_chain(m, idx0, d), 3, 1))
        assert got == (c_neck, c_cut, c_open1, c_open0), (p, got)
        assert cut(neck, 2 * m - 2) == necklace(m, idx0, d), "the g^0 necklace is cut 2m-2 of the g^1 necklace"
        print("A6. p = %d, g = %d, 3v+1, d = 2: necklace %d, its cut %d: %d, open chain (orbit from g^1) %d, "
              "open chain (orbit from g^0) %d" % (p, g, got[0], s2, got[1], got[2], got[3]))
    # Part B at every cut
    chains = cuts = 0
    for d in range(1, 7):
        for p in range(5, 152):
            if not is_prime(p) or d > p - 3:
                continue
            for g in range(2, p):
                if (pow(g, d + 1, p) + pow(g, d, p) - 2) % p or not is_primitive(g, p):
                    continue
                m = p - 1
                h, n = m // 2, 2 * m
                w = [pow(g, t, p) for t in range(m)]
                W = [sum(w[(u - i) % m] for i in range(1, d + 1)) for u in range(m)]
                Wp = [W[u] + w[u] for u in range(m)]
                assert all((2 * W[u] + w[u]) % p == 0 for u in range(m)), "B1 divisibility"
                c = [(2 * W[u] + w[u]) // p for u in range(m)]
                assert all(1 <= c[u] <= 2 * d and c[(u + h) % m] == 2 * d + 1 - c[u]
                           and Wp[u] == W[(u + h) % m] + p * (c[u] - d) for u in range(m)), "B1"
                for t in range(m):
                    for k in range(1, m):
                        oo = k * (2 * m + 1) + Wp[(t + k) % m] - Wp[t]
                        ee = k * (2 * m + 1) + W[(t + h + k) % m] - W[(t + h) % m]
                        assert oo - ee == p * (c[(t + k) % m] - c[t]), "B2"
                neck = necklace(m, w, d)
                N = Counter(c)
                S2 = sum(N[i] ** 2 for i in range(1, d + 1))
                P = [0]
                for k in range(2 * n):
                    P.append(P[-1] + neck[k % n])
                vals = []
                for s in range(m):
                    a = Counter(c[(s + j) % m] for j in range(h + 1))
                    be = Counter(c[(s + h + j) % m] for j in range(h))
                    bo = Counter(c[(s + h + 1 + j) % m] for j in range(h))
                    pen = sum((a[i] - a[2 * d + 1 - i]) ** 2 for i in range(1, d + 1))
                    for parity, b, astar in ((0, be, a[c[s]]), (1, bo, a[2 * d + 1 - c[s]])):
                        f = sum(v * (v - 1) // 2 for v in a.values()) + sum(v * (v - 1) // 2 for v in b.values())
                        pos = 2 * s + parity
                        assert even_repeats(cut(neck, pos)) == f, ("B3", p, g, d, pos)
                        assert 2 * f == S2 + pen + 2 * astar - 2 * h - 1, ("B4", p, g, d, pos)
                        vals.append(f)
                        hi = [i for i in range(pos, pos + n - p + 1) if i % 2 == 0]
                        lo = [i for i in range(pos, pos + n - (p - 2) + 1) if i % 2 == 1]
                        assert all(P[i + p] - P[i] == h * (2 * m + 1) + m + p * (d + 1 - c[(i // 2) % m]) for i in hi), "B5"
                        assert all(P[i + p - 2] - P[i] == h * (2 * m + 1) - m + p * (d - c[(i // 2) % m]) for i in lo), "B5"
                        assert len({P[i + p] - P[i] for i in hi}) <= 2 * d and len({P[i + p - 2] - P[i] for i in lo}) <= 2 * d
                        cuts += 1
                assert all(vals[j] == vals[(j + 2 * h) % n] for j in range(n)), "B4 period"
                chains += 1
    print("B1-B5. every cancelling primitive root of every prime below 152, d = 1..6: %d chains, %d cuts: staircase "
          "facts, partner identity, the even-length formula, the separated form, its period and the two half-cycle "
          "lengths hold at every cut" % (chains, cuts))
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()

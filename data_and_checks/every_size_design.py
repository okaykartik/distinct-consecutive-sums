#!/usr/bin/env python3
"""Check of the construction "digit-additive permutations with blocks of two sizes"
(the theorem for every n on the minimum side).

For a pattern (rho, e) in base b, a level k, block sizes M and M + c, and a number s < b^k of
enlarged blocks, the program

  1. builds the sequence and checks that it is a permutation of 1..n, n = 2(M b^k + c s);
  2. checks the formula for the prefix sums used in the written proof;
  3. checks the three remainder bounds of the proof:
        |B E(v) - s v|        <= (b-1) k B         (0 <= v <= B),
        |B X(u) - s u|        <= (b-1) k B         (0 <= u <= B),
        |H(u)|                <= (b-1)^2 k (k+1) B (0 <= u <= B);
  4. counts the different pairs (length, sum) of runs and the distinct run sums, and compares
     with the bound of the theorem
        n + (|Z1| + |Z2| + 2|Z3|) (M+c)^2 (4(b-1)k + 1) (4(b-1)^2 k(k+1) + 4(b-1)k + 1).

Exact integer arithmetic only.  Usage: python3 every_size_design.py
"""
import itertools
import sys


def digits(j, b, k):
    return [(j // b**i) % b for i in range(k)]


def pattern_tables(b, rho, e):
    p = [0] * b
    for d in range(1, b):
        p[d] = p[d - 1] + rho[d - 1] + e[d - 1]
    q = [p[d] + rho[d] for d in range(b)]
    T1 = {(d2 - d1, p[d2] - p[d1]) for d1 in range(b) for d2 in range(b)}
    T2 = {(d2 - d1, q[d2] - q[d1]) for d1 in range(b) for d2 in range(b)}
    T3 = {(d2 - d1, q[d2] - p[d1]) for d1 in range(b) for d2 in range(b)}
    return T1, T2, T3


def expand(T, b, k):
    Z = {(0, 0)}
    for _ in range(k):
        Z = {(t[0] + b * z[0], t[1] + b * z[1]) for t in T for z in Z}
    return Z


def level_xy(b, k, rho, e):
    """x_j and y_j of the digit-additive sequence (Definition of the paper)."""
    B = b**k
    xs, ys = [], []
    for j in range(B):
        dg = digits(j, b, k)
        xs.append(1 + sum(rho[dg[i]] * b**i for i in range(k)))
        t = 0
        while t < k and dg[t] == b - 1:
            t += 1
        if t == k:
            ys.append(2 * B)
        else:
            ys.append(2 * B - b**(t + 1) + e[dg[t]] * b**t
                      - sum(rho[dg[i]] * b**i for i in range(t + 1, k)))
    return xs, ys


def rev(v, b, k):
    dg = digits(v, b, k)
    return sum(dg[i] * b**(k - 1 - i) for i in range(k))


def build(b, k, rho, e, M, c, s):
    B = b**k
    xs, ys = level_xy(b, k, rho, e)
    V = [x - 1 for x in xs]            # a bijection of 0..B-1
    W = [2 * B - y for y in ys]        # a bijection of 0..B-1
    ext = [1 if rev(v, b, k) < s else 0 for v in range(B)]
    size = [M + c * ext[v] for v in range(B)]
    O = [0] * (B + 1)
    for v in range(B):
        O[v + 1] = O[v] + size[v]
    n = 2 * O[B]
    assert n == 2 * (M * B + c * s)
    seq = []
    where = []                          # (u, i, p) of the prefix before each entry
    for u in range(B):
        o = O[V[u]]
        sz = size[V[u]]
        for i in range(sz - 1):
            where.append((u, i, 0)); seq.append(o + 1 + i)
            where.append((u, i, 1)); seq.append(n - o - 1 - i)
        where.append((u, sz - 1, 0)); seq.append(o + sz)
        where.append((u, sz - 1, 1)); seq.append(n - O[W[u]])
    return seq, where, V, W, ext, O, n


def check_one(b, k, rho, e, M, c, s, count=True):
    B = b**k
    seq, where, V, W, ext, O, n = build(b, k, rho, e, M, c, s)
    assert sorted(seq) == list(range(1, n + 1)), "not a permutation"
    # E(v), X(u), Delta, H
    E = [0] * (B + 1)
    for v in range(B):
        E[v + 1] = E[v] + ext[v]
    assert E[B] == s
    X = [0] * (B + 1)
    for u in range(B):
        X[u + 1] = X[u] + ext[V[u]]
    G = [0] * (B + 1)
    R = [0] * (B + 1)
    for u in range(B):
        G[u + 1] = G[u] + V[u] + 1 - W[u]
        R[u + 1] = R[u] + E[V[u] + 1] - E[W[u]]
    Delta = [B * E[v] - s * v for v in range(B + 1)]
    H = [0] * (B + 1)
    for u in range(B):
        H[u + 1] = H[u] + Delta[V[u] + 1] - Delta[W[u]]
    for u in range(B + 1):
        assert B * R[u] - s * G[u] == H[u]
    mE = max(abs(x) for x in Delta)
    mX = max(abs(B * X[u] - s * u) for u in range(B + 1))
    mH = max(abs(x) for x in H)
    assert mE <= (b - 1) * k * B, ("E", mE)
    assert mX <= (b - 1) * k * B, ("X", mX)
    assert mH <= (b - 1)**2 * k * (k + 1) * B, ("H", mH)
    # prefix sums against the formula
    P = [0]
    for a in seq:
        P.append(P[-1] + a)
    for idx, (u, i, p) in enumerate(where):
        assert idx == 2 * (M * u + c * X[u] + i) + p
        pre = (n * (M * u + c * X[u] + i) + M * (G[u] + p * V[u])
               + c * (R[u] + p * E[V[u]]) + p * (1 + i))
        assert pre == P[idx], (u, i, p)
    out = dict(n=n, mE=mE, mX=mX, mH=mH)
    if count:
        pairs = set()
        sums = set()
        for i in range(n):
            for j in range(i + 1, n + 1):
                d = P[j] - P[i]
                pairs.add((j - i, d))
                sums.add(d)
        T1, T2, T3 = pattern_tables(b, rho, e)
        z = len(expand(T1, b, k)) + len(expand(T2, b, k)) + 2 * len(expand(T3, b, k))
        bound = n + z * (M + c)**2 * (4 * (b - 1) * k + 1) * (
            4 * (b - 1)**2 * k * (k + 1) + 4 * (b - 1) * k + 1)
        assert len(pairs) <= bound
        out.update(pairs=len(pairs), sums=len(sums), bound=bound, z=z)
    return out


def main():
    cases = [
        (3, (2, 0, 1), (1, 2), (1, 2, 3)),
        (3, (0, 2, 1), (2, 1), (1, 2)),
        (4, (1, 3, 0, 2), (2, 1, 3), (1, 2)),
        (5, (0, 1, 2, 4, 3), (1, 2, 4, 3), (1, 2)),
        (6, (0, 1, 2, 3, 5, 4), (1, 2, 3, 5, 4), (1,)),
    ]
    total = 0
    worst = dict(E=0.0, X=0.0, H=0.0)
    print("base  k  M  c   number of s   largest |BE-sv|/B  |BX-su|/B   |H|/B   (bounds (b-1)k, (b-1)k, (b-1)^2 k(k+1))")
    for b, rho, e, ks in cases:
        for k in ks:
            B = b**k
            for M in (1, 2, 3):
                for c in (1, 2):
                    mE = mX = mH = 0
                    for s in range(B):
                        do_count = (2 * (M * B + c * s) <= 400)
                        r = check_one(b, k, rho, e, M, c, s, count=do_count)
                        mE = max(mE, r["mE"]); mX = max(mX, r["mX"]); mH = max(mH, r["mH"])
                        total += 1
                    print(f"{b:4d} {k:2d} {M:2d} {c:2d} {B:10d}      {mE / B:10.3f} {mX / B:10.3f} {mH / B:10.3f}"
                          f"     ({(b - 1) * k}, {(b - 1) * k}, {(b - 1)**2 * k * (k + 1)})")
                    worst["E"] = max(worst["E"], mE / B / ((b - 1) * k))
                    worst["X"] = max(worst["X"], mX / B / ((b - 1) * k))
                    worst["H"] = max(worst["H"], mH / B / ((b - 1)**2 * k * (k + 1)))
    print(f"{total} designs checked: permutation, prefix formula, three remainder bounds; "
          f"the count of pairs against the bound whenever n <= 400.")
    print("largest ratio remainder/bound:", {key: round(val, 4) for key, val in worst.items()})

    # every n from 6 to 200 in base 3: the permutation of the theorem, its numbers of pairs and of sums
    b, rho, e = 3, (2, 0, 1), (1, 2)
    print("\nbase 3, pattern rho=(2,0,1), e=(1,2): every n from 6 to 200 (odd n: the value n appended)")
    print("   n   k  M    s   pairs   sums   n(n+1)/2")
    for n in list(range(6, 201)):
        h = n // 2
        k = 1
        while b**(k + 1) <= h:
            k += 1
        B = b**k
        M, s = divmod(h, B)
        seq, *_ = build(b, k, rho, e, M, 1, s)
        if n % 2:
            seq = seq + [n]
        assert sorted(seq) == list(range(1, n + 1))
        P = [0]
        for a in seq:
            P.append(P[-1] + a)
        pairs = {(j - i, P[j] - P[i]) for i in range(n) for j in range(i + 1, n + 1)}
        sums = {x[1] for x in pairs}
        if n in (6, 7, 10, 18, 19, 30, 54, 55, 100, 162, 163, 200):
            print(f"{n:4d} {k:3d} {M:2d} {s:4d} {len(pairs):7d} {len(sums):6d} {n * (n + 1) // 2:9d}")
    print("all sizes 6..200 give permutations.")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""O2_theory brute-force check of the reading lemmas (exact integers, no numpy).

Notation.  pi a permutation of 1..n, P_k prefix sums (P_0 = 0),
  delta(k) = 2 P_k - k(n+1)  (k = 0..n; delta(0) = delta(n) = 0),
  W = max delta - min delta over k = 0..n,
  reading (A,B): value of a run of length L and plain sum S is A*S + B*L,
  M = A(n+1) + 2B,
  E = sum over L of the number of distinct plain sums of runs of length L.

Statements checked for every permutation visited and every reading:
  L0   W >= n-1,  W == (n+1) mod 2 only if ... (parity: all delta(k) == k(n+1) mod 2)
  P1   S_{A,B} <= E, and two runs of equal length collide iff their plain sums agree
  P1'  colliding runs have lengths congruent mod A
  P2   2W < M  ==>  S_{A,B} = E
  P2c  (complement lemma) prefix a / suffix n-a collide iff 2*A*delta(a) = (n-2a)*M
  P3   #distinct sums of length L <= min(n-L+1, c_L),  c_L = #{d in [-W,W], d == L(n+1) mod 2}
       and (vacuity) c_L >= n-L+1 always
  P4*  S_{A,B} <= min over 0<=L0<=n of  R(L0) + T(n-L0),
       R(0) = 0, R(L0) = floor((A*W + L0*M)/2) - (A+B) + 1,  T(m) = m(m+1)/2
Recorded for sharpness:
  min over permutations WITH a cross-length collision of 2W - M   (0 means P2's threshold is attained)
  number of permutations with 2W >= M and NO cross-length collision (the converse of P2 fails)
Usage: python3 o2_verify.py [NMAX_EXHAUSTIVE=8] [RANDOM_NMAX=60] [SAMPLES=200]
"""
import sys, itertools, random

READINGS = [(1,0),(2,1),(3,1),(3,2),(4,1),(4,3),(5,2),(6,1)]

def stats(perm):
    n = len(perm)
    P = [0]
    for v in perm: P.append(P[-1] + v)
    delta = [2*P[k] - k*(n+1) for k in range(n+1)]
    assert delta[0] == 0 and delta[n] == 0
    W = max(delta) - min(delta)
    byL = []                       # byL[L-1] = list of plain sums of runs of length L
    for L in range(1, n+1):
        byL.append([P[i+L] - P[i] for i in range(n-L+1)])
    return n, P, delta, W, byL

def check(perm, viol, sharp):
    n, P, delta, W, byL = stats(perm)
    # L0
    if W < n-1: viol['L0'] += 1
    for k in range(n+1):
        if (delta[k] - k*(n+1)) % 2: viol['L0'] += 1
    dist = [len(set(s)) for s in byL]
    E = sum(dist)
    # P3 and its vacuity
    for L in range(1, n+1):
        par = (L*(n+1)) % 2
        cL = sum(1 for d in range(-W, W+1) if d % 2 == par)
        if dist[L-1] > min(n-L+1, cL): viol['P3'] += 1
        if cL < n-L+1: sharp['P3_nonvacuous'] += 1
        for s in byL[L-1]:
            d = 2*s - L*(n+1)
            if abs(d) > W or d % 2 != par: viol['P3'] += 1
    for (A, B) in READINGS:
        M = A*(n+1) + 2*B
        val = {}
        cross = False; badmod = False
        for L in range(1, n+1):
            for s in byL[L-1]:
                v = A*s + B*L
                if 2*v != A*(2*s - L*(n+1)) + L*M: viol['identity'] += 1
                if v in val:
                    if val[v] != L:
                        cross = True
                        if (val[v] - L) % A: badmod = True
                else:
                    val[v] = L
        # NOTE: val keeps the first length seen for v; to detect every cross pair we need all lengths
        lens = {}
        for L in range(1, n+1):
            for s in set(byL[L-1]):
                lens.setdefault(A*s + B*L, []).append(L)
        S = len(lens)
        cross = any(len(x) > 1 for x in lens.values())
        for x in lens.values():
            for L in x:
                if (L - x[0]) % A: viol["P1'"] += 1
        if S > E: viol['P1'] += 1
        if (S < E) != cross: viol['P1'] += 1
        if 2*W < M and S != E: viol['P2'] += 1
        key = (n, A, B)
        rec = sharp['P2'].setdefault(key, [None, 0, 0, 0, None])
        # rec = [min(2W-M) among cross-colliding, #frozen, #not frozen & no cross, #perms, example]
        rec[3] += 1
        if 2*W < M: rec[1] += 1
        if cross:
            g = 2*W - M
            if rec[0] is None or g < rec[0]:
                rec[0] = g; rec[4] = tuple(perm)
        elif 2*W >= M:
            rec[2] += 1
        # complement lemma
        for a in range(1, n):
            coll = (A*P[a] + B*a == A*(P[n]-P[a]) + B*(n-a))
            if coll != (2*A*delta[a] == (n-2*a)*M): viol['P2c'] += 1
        # P4*
        best = None
        for L0 in range(0, n+1):
            R = 0 if L0 == 0 else (A*W + L0*M)//2 - (A+B) + 1
            m = n - L0
            b = R + m*(m+1)//2
            if best is None or b < best: best = b
            # the part actually used: values from lengths <= L0 are <= floor((A*W+L0*M)/2), >= A+B
            if L0 >= 1:
                vs = {A*s + B*L for L in range(1, L0+1) for s in byL[L-1]}
                if len(vs) > R or max(vs) > (A*W + L0*M)//2 or min(vs) < A+B: viol['P4*'] += 1
        if S > best: viol['P4*'] += 1
        sl = sharp['P4slack'].setdefault(key, None)
        if sl is None or best - S < sl: sharp['P4slack'][key] = best - S
    return W, E

def sharp_family(n):
    """n == 2 mod 4, n >= 6: W = n+2 (so 2W = M for (2,1)) with a cross-length collision in (2,1)."""
    assert n % 4 == 2 and n >= 6
    a = (n-2)//2
    u, v = n, (n+4)//2
    used = {u, v, 1, (n-2)//2}
    bigs = [y for y in range(n, n//2, -1) if y not in used]
    npre = (a-2)//2
    pre = []
    for y in bigs[:npre]: pre += [y, n+1-y]
    pre += [u, v]
    suf = [1, (n-2)//2]
    for y in bigs[npre:]: suf += [y, n+1-y]
    perm = pre + suf
    assert sorted(perm) == list(range(1, n+1)) and len(pre) == a
    return perm

def main():
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    RN = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    SAMP = int(sys.argv[3]) if len(sys.argv) > 3 else 200
    viol = dict.fromkeys(['L0','identity','P1',"P1'",'P2','P2c','P3','P4*'], 0)
    sharp = {'P2': {}, 'P3_nonvacuous': 0, 'P4slack': {}}
    tot = 0
    Wdist = {}
    for n in range(1, NMAX+1):
        for perm in itertools.permutations(range(1, n+1)):
            W, E = check(perm, viol, sharp); tot += 1
            Wdist.setdefault(n, {}).setdefault(W - (n-1), 0)
            Wdist[n][W-(n-1)] += 1
    print(f"EXHAUSTIVE n = 1..{NMAX}: {tot} permutations x {len(READINGS)} readings")
    print("violations:", viol)
    print("P3 non-vacuous instances (c_L < n-L+1):", sharp['P3_nonvacuous'])
    print("min W - (n-1) over all permutations, by n:", {n: min(d) for n, d in Wdist.items()})
    print("number of permutations with W - (n-1) = 0,1,2 (the (2,1) freeze window), by n:",
          {n: [d.get(j, 0) for j in (0,1,2)] for n, d in Wdist.items()})
    print("\nP2 sharpness, exhaustive.  columns: n  (A,B)  M  #perms  #frozen(2W<M)  "
          "min(2W-M | cross collision)  #(2W>=M and no cross collision)  example attaining the min")
    for (n, A, B), rec in sorted(sharp['P2'].items(), key=lambda t: (t[0][1], t[0][2], t[0][0])):
        if n >= 4:
            print(f"  n={n} ({A},{B}) M={A*(n+1)+2*B:3d} perms={rec[3]:6d} frozen={rec[1]:6d} "
                  f"min_gap={rec[0]} nonfrozen_nocross={rec[2]:6d} ex={rec[4]}")
    print("\nP4* slack min over permutations (bound - S), n = NMAX:",
          {k[1:]: v for k, v in sharp['P4slack'].items() if k[0] == NMAX})
    # random part
    viol2 = dict.fromkeys(viol, 0)
    sharp2 = {'P2': {}, 'P3_nonvacuous': 0, 'P4slack': {}}
    rng = random.Random(20261222); cnt = 0
    for n in range(NMAX+1, RN+1):
        k = SAMP if n <= 30 else max(20, SAMP//5)
        for _ in range(k):
            perm = list(range(1, n+1)); rng.shuffle(perm)
            check(perm, viol2, sharp2); cnt += 1
        # also low-drift samples: random (big,small) pair arrangements, which sit in the (2,1) freeze window
        if n % 2 == 0:
            for _ in range(k//4 + 1):
                ys = list(range(n//2 + 1, n+1)); rng.shuffle(ys)
                perm = []
                for y in ys: perm += [y, n+1-y]
                check(perm, viol2, sharp2); cnt += 1
    print(f"\nRANDOM n = {NMAX+1}..{RN}: {cnt} permutations x {len(READINGS)} readings")
    print("violations:", viol2)
    print("P3 non-vacuous instances:", sharp2['P3_nonvacuous'])
    fro = {}
    for (n, A, B), rec in sharp2['P2'].items():
        f = fro.setdefault((A, B), [0, 0, None]); f[0] += rec[1]; f[1] += rec[3]
        if rec[0] is not None and (f[2] is None or rec[0] < f[2]): f[2] = rec[0]
    print("frozen samples / samples / min(2W-M | cross) by reading:", fro)
    # explicit sharp family for (2,1)
    print("\nSharp family for (2,1), n == 2 mod 4:  2W - M and whether a cross-length collision exists")
    out = []
    for n in range(6, 63, 4):
        perm = sharp_family(n)
        _, P, delta, W, byL = stats(perm)
        M = 2*(n+1) + 2
        a = (n-2)//2
        coll = (2*P[a] + a == 2*(P[n]-P[a]) + (n-a))
        out.append((n, 2*W - M, coll, min(delta) == 0))
    print(out)

if __name__ == '__main__':
    main()

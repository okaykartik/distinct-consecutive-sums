#!/usr/bin/env python3
"""O2_theory: exact check of the window (Erdos-Turan / sonar-type) lower bound on same-length loss.

For a permutation pi of 1..n: delta(k) = 2P_k - k(n+1), W = max - min, r_L(d) = #{i : delta(i+L)-delta(i) = d},
  loss_{<u}(pi) = sum_{L=1}^{u-1} sum_d (r_L(d) - 1)_+     (same-length loss carried by lengths < u).
Claim (Proposition W): for all integers u >= 2, v >= 1,
  2v(u-1) * loss_{<u}  >=  2u^2v^2(n+1)^2/((n+u)(W+2v)) - uv(n+1) - u(u-1)v^2 .
Checked with Fractions for every permutation of 1..n (n <= NMAX) and all 2 <= u <= n+1, 1 <= v <= n,
and for random / pair / low-drift samples at larger n.  Also prints the asymptotic constant
  c(w) = max_{a,b} (ab/4) (2/((1+a)(w+b)) - 1)   (loss >= c(w) n^2 - O(n) when W <= w n).
Usage: python3 o2_window.py [NMAX=7] [RANDOM_NMAX=40]
"""
import sys, itertools, random
from fractions import Fraction as F

def lossprefix(perm):
    n = len(perm); P = [0]
    for v in perm: P.append(P[-1]+v)
    d = [2*P[k]-k*(n+1) for k in range(n+1)]
    W = max(d)-min(d)
    cum = [0, 0]          # cum[u] = loss_{<u}
    for L in range(1, n+1):
        vals = [d[i+L]-d[i] for i in range(n-L+1)]
        cum.append(cum[-1] + len(vals) - len(set(vals)))
    return n, W, cum      # cum[u] for u = 1..n+1

def check(perm, rec):
    n, W, cum = lossprefix(perm)
    for u in range(2, n+2):
        for v in range(1, n+1):
            rhs = F(2*u*u*v*v*(n+1)**2, (n+u)*(W+2*v)) - u*v*(n+1) - u*(u-1)*v*v
            lhs = 2*v*(u-1)*cum[u]
            if lhs < rhs: rec['viol'] += 1
            b = rhs / (2*v*(u-1))
            if b > rec['best'].get(n, (0,))[0]: rec['best'][n] = (b, cum[u], u, v, W)
    rec['count'] += 1

def cconst(w, steps=400):
    best = (0, 0, 0)
    for i in range(1, steps):
        a = i/steps
        for j in range(1, steps):
            b = 1.5*j/steps
            val = (a*b/4)*(2/((1+a)*(w+b)) - 1)
            if val > best[0]: best = (val, a, b)
    return best

def main():
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    RN = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    rec = {'viol': 0, 'count': 0, 'best': {}}
    for n in range(1, NMAX+1):
        for p in itertools.permutations(range(1, n+1)): check(p, rec)
    print(f"exhaustive n<= {NMAX}: perms {rec['count']}, violations {rec['viol']}")
    rng = random.Random(7); rec2 = {'viol': 0, 'count': 0, 'best': {}}
    for n in range(NMAX+1, RN+1):
        for _ in range(6):
            p = list(range(1, n+1)); rng.shuffle(p); check(p, rec2)
        if n % 2 == 0:
            for _ in range(6):
                ys = list(range(n//2+1, n+1)); rng.shuffle(ys); p = []
                for y in ys: p += [y, n+1-y]
                check(p, rec2)
    print(f"samples n = {NMAX+1}..{RN}: perms {rec2['count']}, violations {rec2['viol']}")
    print("largest certified loss found per n (bound, actual loss_{<u}, u, v, W), n = 20,30,40:")
    for n in (20, 30, 40):
        if n in rec2['best']:
            b = rec2['best'][n]; print("  n=%d bound=%.3f actual=%d u=%d v=%d W=%d" % (n, float(b[0]), b[1], b[2], b[3], b[4]))
    # large-n pair arrangement: the bound against the true loss
    for n in (200, 400):
        ys = list(range(n//2+1, n+1)); rng.shuffle(ys); p = []
        for y in ys: p += [y, n+1-y]
        nn, W, cum = lossprefix(p)
        best = (F(0), 0, 0)
        for u in range(2, n+2, max(1, n//100)):
            for v in range(1, n+1, max(1, n//100)):
                rhs = F(2*u*u*v*v*(n+1)**2, (n+u)*(W+2*v)) - u*v*(n+1) - u*(u-1)*v*v
                b = rhs/(2*v*(u-1))
                assert 2*v*(u-1)*cum[u] >= rhs
                if b > best[0]: best = (b, u, v)
        print("  random (big,small)-pair arrangement n=%d W=%d: certified loss >= %.1f = %.5f n^2 at u=%d v=%d; "
              "true total same-length loss %d = %.5f n^2" % (n, W, float(best[0]), float(best[0])/n**2, best[1], best[2], cum[n+1], cum[n+1]/n**2))
    print("asymptotic constant c(w) = max (ab/4)(2/((1+a)(w+b)) - 1), grid search (value, a, b):")
    for w in (1.0, 1.25, 1.5, 1.75, 1.9, 2.0):
        c = cconst(w); print("  w=%.2f  c=%.6f  a=%.3f b=%.3f" % (w, c[0], c[1], c[2]))

main()

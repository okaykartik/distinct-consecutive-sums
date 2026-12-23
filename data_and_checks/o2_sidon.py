#!/usr/bin/env python3
"""O2_theory: the reading (A,B) as a difference-set problem, and the Erdos-Turan window bound (exact check).

Q_k = A*P_k + B*k (k = 0..n) are the prefix sums of the read sequence A*pi(i)+B; run values = Q_j - Q_i (i<j).
N = Q_n = A*n(n+1)/2 + B*n.  r(d) = #{i<j : Q_j - Q_i = d},  loss_{<u} = sum_{d=1}^{u-1} (r(d)-1)_+ .
Claim (Proposition ET): for every integer u >= 2,
   (u-1) * loss_{<u}  >=  (n+1)^2 u^2 / (2(N+u)) - (n+1)u/2 - u(u-1)/2 ,
and total loss n(n+1)/2 - S_{A,B}(pi) >= loss_{<u}.
Usage: python3 o2_sidon.py [NMAX=7]
"""
import sys, itertools, random, math
from fractions import Fraction as F
READINGS = [(1,0),(2,1),(3,1),(3,2),(4,1),(4,3),(5,2),(6,1)]
def check(perm, A, B, us):
    n = len(perm); Q = [0]
    for i, v in enumerate(perm): Q.append(Q[-1] + A*v + B)
    N = Q[-1]; assert N == A*n*(n+1)//2 + B*n
    r = {}
    for i in range(n+1):
        for j in range(i+1, n+1):
            d = Q[j]-Q[i]; r[d] = r.get(d, 0) + 1
    S = len(r); total = n*(n+1)//2 - S
    ds = sorted(r); viol = 0; best = F(0)
    for u in us(N):
        lu = sum(r[d]-1 for d in ds if d < u)
        rhs = F((n+1)**2*u*u, 2*(N+u)) - F((n+1)*u, 2) - F(u*(u-1), 2)
        if (u-1)*lu < rhs or lu > total: viol += 1
        best = max(best, rhs/(u-1))
    return viol, best, total
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 7
v = 0; c = 0
for n in range(1, NMAX+1):
    for p in itertools.permutations(range(1, n+1)):
        for (A, B) in READINGS:
            v += check(p, A, B, lambda N: range(2, N+2))[0]; c += 1
print(f"exhaustive n<={NMAX}: {c} (perm, reading) pairs, all u in [2, N+1]: violations {v}")
rng = random.Random(3); v = 0; c = 0
for n in (20, 40, 80, 160):
    p = list(range(1, n+1)); rng.shuffle(p)
    for (A, B) in READINGS:
        vi, best, total = check(p, A, B, lambda N: range(2, N+2, max(1, N//400)))
        v += vi; c += 1
        if (A, B) in ((1,0),(2,1),(3,1)):
            print(f"  random n={n} ({A},{B}): certified loss >= {float(best):9.2f} = {float(best)/n**2:.5f} n^2 ; true loss {total} = {total/n**2:.5f} n^2")
print(f"random samples: {c} pairs, violations {v}")
print("asymptotic forced loss constant ((1 - sqrt(A/2))_+)^2 / 2:", {A: round(max(0.0, 1-math.sqrt(A/2))**2/2, 6) for A in (1, 2, 3, 6)})
print("Sidon density ratio (n+1)/sqrt(N) -> sqrt(2/A):", {A: round(math.sqrt(2/A), 4) for A in (1, 2, 3, 4, 6, 12)})

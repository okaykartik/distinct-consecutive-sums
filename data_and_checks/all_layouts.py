# Coordinator's own check of Table "levels" (Appendix D of draft v2): the exact ceiling C(J) for EVERY layout J of
# {1..K}, K <= 12 (2^K layouts each), by exact integration; the maximum C_K and all layouts attaining it.
# Also: the identity of the lemma on repeated odd sums, on random sequences.
import sys, importlib.util, random, itertools
from fractions import Fraction as F
import os
spec = importlib.util.spec_from_file_location('clf', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'check_level_formula.py'))
src = open(spec.origin).read().split("KMAX=int(sys.argv[1])")[0]          # the function definitions only
ns = {}; exec(src, ns); ceiling = ns['ceiling']
expected = {1: F(3, 8), 2: F(25, 64), 3: F(85, 216), 4: F(103, 256), 5: F(649, 1600), 6: F(10529, 25920), 7: F(8913, 21952),
            8: F(1817, 4480), 9: F(527, 1296), 10: F(4071, 10000), 11: F(13007, 31944), 12: F(433303, 1064448)}
ok = True
for K in range(1, 13):
    best = None; arg = []
    for mask in range(1 << K):
        J = {j + 1 for j in range(K) if mask >> j & 1}
        C = ceiling(K, J)
        if best is None or C > best: best, arg = C, [J]
        elif C == best: arg.append(J)
    comp = lambda J: frozenset(set(range(1, K + 1)) - J)
    classes = sorted({min(tuple(sorted(J)), tuple(sorted(comp(J))), key=lambda t: (len(t), t)) for J in arg})
    good = best == expected[K]; ok &= good
    print('K=%2d  C_K = %s  %s  layouts attaining it (up to exchanging the sides): %s' % (K, best, 'as in the table' if good else 'DIFFERS', classes), flush=True)
val = F(7, 16) - F(1, 16) - sum(F(13, 32) - expected[K] for K in range(3, 9))
print('7/16 - 1/16 - sum_{K=3..8} (13/32 - C_K) =', val, '=', float(val), '; equals 63443263/177811200:', val == F(63443263, 177811200),
      '; equals 23/64 - 457637/177811200:', val == F(23, 64) - F(457637, 177811200))
# lemma on repeated odd sums:  sum_{s odd} C(r(s),2) = sum_d r_A(d) r_B(d) + M
random.seed(7); bad = 0
for _ in range(3000):
    n = random.randint(1, 14); a = [random.randint(1, 9) for _ in range(n)]
    P = [0]
    for x in a: P.append(P[-1] + x)
    A = [x for x in P if x % 2 == 0]; B = [x for x in P if x % 2 == 1]
    r = {}
    for i in range(n + 1):
        for j in range(i + 1, n + 1):
            s = P[j] - P[i]
            if s % 2: r[s] = r.get(s, 0) + 1
    lhs = sum(v * (v - 1) // 2 for v in r.values())
    rA = {}; rB = {}
    for S_, rr in ((A, rA), (B, rB)):
        for x, y in itertools.combinations(sorted(S_), 2): rr[y - x] = rr.get(y - x, 0) + 1
    M = sum(1 for a_ in A for b in B for a2 in A for b2 in B if a_ > b and a2 < b2 and a_ - b == b2 - a2)
    if lhs != sum(rA[d] * rB.get(d, 0) for d in rA) + M: bad += 1
print('lemma on repeated odd sums: 3000 random sequences, violations', bad)
print('ALL PASS' if ok and bad == 0 else 'SOME CHECK FAILED')

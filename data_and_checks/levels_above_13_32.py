# For each K from 9 to KMAX: the exact counting bound C(J) of one layout (levels behind the odd block: every
# second level below aK and every third level between aK and theta K, at the solution theta = 0.4747095,
# a = 0.20782 of the heuristic of Section 6.2, best of the six phases).  C_K >= C(J), so C(J) > 13/32 shows
# C_K > 13/32.  Exact rational arithmetic (the function ceiling of check_level_formula.py).
import sys, os, time
from fractions import Fraction as F
HERE = sys.argv[1]
src = open(os.path.join(HERE, 'check_level_formula.py')).read()
head = src[:src.index('def formula(')]
ns = {}; exec(head, ns); ceiling = ns['ceiling']
t, a = 0.4747095161, 0.2078161561
def pattern(K, p2, p3):
    A = int(a * K); T = int(t * K)
    return {j for j in range(1, A + 1) if j % 2 == p2} | {j for j in range(A + 1, T + 1) if (j - A) % 3 == p3}
KMAX = int(sys.argv[2]); bad = []; least = None; t0 = time.time()
for K in range(9, KMAX + 1):
    best = max(ceiling(K, pattern(K, p2, p3)) for p2 in (0, 1) for p3 in (0, 1, 2))
    if best <= F(13, 32): bad.append(K)
    if K >= 25 and (least is None or best < least[1]): least = (K, best)
    if K in (9, 12, 24, 25, 32, 50, 100, 150, 200, 240) or K == KMAX:
        print('K = %3d: C(J) = %.7f  (13/32 = 0.40625)' % (K, float(best)), flush=True)
print('K from 9 to %d: layouts of this kind with C(J) <= 13/32 at K =' % KMAX, bad)
print('least value for 25 <= K <= %d: %.7f at K = %d' % (KMAX, float(least[1]), least[0]))

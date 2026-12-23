# The two patterns of the paper: tables, exact counts, the bounds of min_new.tex, and the recursion in base 3.
#   base 3:  rho = (2,0,1), e = (1,2)                      (Theorem thm:digit(iii)), levels 1..8
#   base 16: the pattern of Theorem thm:base16,             levels 1..3
# Run (in this directory):  python3 test_paper_patterns.py > test_paper_patterns.log
import sys
from fractions import Fraction
from digitlib import *

ok = True


def req(cond, msg):
    global ok
    if not cond:
        ok = False
        print('FAIL:', msg)


# ---------------------------------------------------------------- tables
print('== tables ==')
p3, q3 = pq(3, RHO3, E3)
T3 = diff_tables(3, RHO3, E3)
S3 = sum_tables(3, RHO3, E3)
print('base 3: p =', p3, ' q =', q3)
for m in range(3):
    print('  T_%d (%d elements):' % (m + 1, len(T3[m])), sorted(T3[m]))
for m in range(3):
    print('  Sigma_%d (%d elements):' % (m + 1, len(S3[m])), sorted(S3[m]))
req([len(t) for t in T3] == [7, 7, 8], 'difference tables of the base-3 pattern are not 7, 7, 8')
req([len(t) for t in S3] == [6, 6, 8], 'sum tables of the base-3 pattern are not 6, 6, 8')
req(S3[0] == {(0, 0), (1, 3), (2, 5), (2, 6), (3, 8), (4, 10)}, 'Sigma_1 base 3')
req(S3[1] == {(0, 4), (1, 5), (2, 6), (2, 8), (3, 9), (4, 12)}, 'Sigma_2 base 3')
req(S3[2] == {(0, 2), (1, 3), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 11)}, 'Sigma_3 base 3 (eq. min:eq:Sigma3)')
# residues modulo 3 of Sigma_1 and Sigma_2 are pairwise different (used for |Y_1| = |Y_2| = 6^k)
for m in (0, 1):
    req(len({(c % 3, x % 3) for c, x in S3[m]}) == 6, 'residues of Sigma_%d modulo 3 are not distinct' % (m + 1))
print('  residues mod 3 of Sigma_1:', sorted((c % 3, x % 3) for c, x in S3[0]))
print('  residues mod 3 of Sigma_2:', sorted((c % 3, x % 3) for c, x in S3[1]))
# the set D' of the proof: image of Sigma_3 under (c, eps) -> (c, eps - 2c - 2)
Dp = {(c, x - 2 * c - 2) for c, x in S3[2]}
print('  image of Sigma_3 under (c,eps) -> (c, eps-2c-2):', sorted(Dp))
req(Dp == {(0, 0), (1, 1), (1, -1), (2, 0), (2, 1), (3, 0), (3, 1), (4, 1)}, 'the set D-prime of the proof')
cls = {}
for z in Dp:
    cls.setdefault((z[0] % 3, z[1] % 3), []).append(z)
print('  its residue classes modulo 3:', {k: sorted(v) for k, v in sorted(cls.items())})
req(sorted(cls) == [(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1)], 'classes of D-prime')
req(sorted(cls[(0, 0)]) == [(0, 0), (3, 0)] and sorted(cls[(1, 1)]) == [(1, 1), (4, 1)], 'double classes of D-prime')

p16, q16 = pq(16, RHO16, E16)
T16 = diff_tables(16, RHO16, E16)
S16 = sum_tables(16, RHO16, E16)
print('base 16: p =', p16)
print('         q =', q16)
print('  |T_1|, |T_2|, |T_3| =', [len(t) for t in T16])
print('  |Sigma_1|, |Sigma_2|, |Sigma_3| =', [len(t) for t in S16])
req([len(t) for t in S16] == [100, 92, 150], 'sum tables of the base-16 pattern are not 100, 92, 150')
req([len(t) for t in T16] == [151, 135, 141], 'difference tables of the base-16 pattern are not 151, 135, 141')
sys.stdout.flush()

# ---------------------------------------------------------------- base 3, levels 1..8
print('== base 3, rho = (2,0,1), e = (1,2) ==')
a = [1, 8]
c = [1, 8]
for j in range(2, 10):
    a.append(9 * a[-1] - 12 * a[-2])      # Proposition prop:recursion
    c.append(8 * c[-1] - 8 * c[-2])       # the recursion of min_new.tex for |Y_3|
Y1 = product_set_sizes(3, S3[0], 8)
Y2 = product_set_sizes(3, S3[1], 8)
Y3 = product_set_sizes(3, S3[2], 8)
print('  |Y_1| for k=1..8:', Y1)
print('  |Y_2| for k=1..8:', Y2)
print('  |Y_3| for k=1..8:', Y3)
print('  c_k   for k=1..8:', c[1:9])
req(Y1 == [6 ** k for k in range(1, 9)] and Y2 == Y1, '|Y_1| = |Y_2| = 6^k')
req(Y3 == c[1:9], '|Y_3| = c_k')
print('  k      n    |A|        |S|     |A-A|      bound(A-A)      |A+A|   2*6^k+c_k+n+1   2*6^k+8^k+n+1')
S_paper = [15, 96, 678, 4950, 36491, 269059, 1979393, 14524617]           # caption of Figure fig:minimum
AA_coord = [24, 130, 794, 5049, 32566, 211261, 1374907, 8971761]          # the coordinator's counts
rows3 = []
for k in range(1, 9):
    seq = sequence(3, k, RHO3, E3)
    n = len(seq)
    req(sorted(seq) == list(range(1, n + 1)), 'permutation, base 3, k=%d' % k)
    P = prefix(seq)
    s = positive_differences(P)
    aa = sumset_size(P)
    dbound = 2 * a[k] + 2 * 7 ** k + 4 * 3 ** k - 1          # Corollary: |A-A| <= 2a_k + 2*7^k + 2n - 1
    sbound = 2 * 6 ** k + c[k] + n + 1                       # Proposition: |A+A| <= 2*6^k + c_k + n + 1
    tbound = 2 * 6 ** k + 8 ** k + n + 1                     # Theorem with tuples
    print('  %d %6d %6d %10d %10d %12d %10d %12d %12d' % (k, n, n + 1, s, 2 * s + 1, dbound, aa, sbound, tbound))
    req(s == S_paper[k - 1], '|S| differs from the paper, k=%d' % k)
    req(aa == AA_coord[k - 1], '|A+A| differs from the coordinator, k=%d' % k)
    req(2 * s + 1 <= dbound, 'difference bound, k=%d' % k)
    req(aa <= sbound <= tbound, 'sum bound, k=%d' % k)
    # closed estimates printed in min_new.tex
    req(Fraction(2 * s + 1) < 3 * Fraction(n) ** 2 and (2 * s + 1) ** 10000 < 3 ** 10000 * n ** 18185,
        '|A-A| < 3 n^1.8185, k=%d' % k)
    req(aa ** 10000 < 2 ** 10000 * n ** 17487, '|A+A| < 2 n^1.7487, k=%d' % k)
    rows3.append((k, n, s, aa))
    sys.stdout.flush()
# the closed estimates for the bounds themselves, k = 1..60 (exact integers)
a2 = [1, 8]; c2 = [1, 8]
for j in range(2, 61):
    a2.append(9 * a2[-1] - 12 * a2[-2]); c2.append(8 * c2[-1] - 8 * c2[-2])
for k in range(1, 61):
    n = 2 * 3 ** k
    req((2 * a2[k] + 2 * 7 ** k + 2 * n - 1) ** 10000 < 3 ** 10000 * n ** 18185, 'bound(A-A) < 3 n^1.8185, k=%d' % k)
    req((2 * 6 ** k + c2[k] + n + 1) ** 10000 < 2 ** 10000 * n ** 17487, 'bound(A+A) < 2 n^1.7487, k=%d' % k)
    # c_k < 1.21 * lambda'^k with lambda' = 4 + 2 sqrt 2 < 6.82843:  c_k < 1.21 * 6.82843^k
    req(c2[k] * 100 * 100000 ** k < 121 * 682843 ** k, 'c_k < 1.21 * 6.82843^k, k=%d' % k)
    # the constants used in the proof: 2*6^k + n + 1 <= 4 * 6^k, and a_k < 1.11 * 7.37229^k
    req(2 * 6 ** k + n + 1 <= 4 * 6 ** k, '2*6^k + n + 1 <= 4*6^k, k=%d' % k)
    req(a2[k] * 100 * 100000 ** k < 111 * 737229 ** k, 'a_k < 1.11 * 7.37229^k, k=%d' % k)
print('  closed estimates |A-A| <= ... < 3 n^1.8185 and |A+A| <= ... < 2 n^1.7487 checked for k = 1..60 (exact integers)')

# ---------------------------------------------------------------- base 16, levels 1..3
print('== base 16, the pattern of Theorem thm:base16 ==')
Y16 = [product_set_sizes(16, S16[m], 3) for m in range(3)]
for m in range(3):
    print('  |Y_%d| for k=1..3:' % (m + 1), Y16[m], ' tuples:', [len(S16[m]) ** k for k in range(1, 4)])
print('  k      n    |A|        |S|     |A-A|      bound(A-A)      |A+A|   sum|Y_m|+n+1   150^k+100^k+92^k+n+1')
S16_paper = [240, 33600, 4659285]
AA16_coord = [333, 35733, 3990782]
for k in range(1, 4):
    seq = sequence(16, k, RHO16, E16)
    n = len(seq)
    req(sorted(seq) == list(range(1, n + 1)), 'permutation, base 16, k=%d' % k)
    P = prefix(seq)
    s = positive_differences(P)
    aa = sumset_size(P)
    # Corollary: |A-A| <= 8*132.8647^k + 2n + 1, i.e. 10^(4k) (|A-A| - 2n - 1) <= 8 * 1328647^k
    dok = 10 ** (4 * k) * (2 * s + 1 - 2 * n - 1) <= 8 * 1328647 ** k
    dbound = Fraction(8 * 1328647 ** k, 10 ** (4 * k)) + 2 * n + 1
    vbound = Y16[0][k - 1] + Y16[1][k - 1] + Y16[2][k - 1] + n + 1
    tbound = 150 ** k + 100 ** k + 92 ** k + n + 1
    print('  %d %6d %6d %10d %10d %14.1f %10d %12d %12d' % (k, n, n + 1, s, 2 * s + 1, float(dbound), aa, vbound, tbound))
    req(s == S16_paper[k - 1], '|S| differs from the paper, base 16, k=%d' % k)
    req(aa == AA16_coord[k - 1], '|A+A| differs from the coordinator, base 16, k=%d' % k)
    req(dok, 'difference bound, base 16, k=%d' % k)
    req(aa <= vbound <= tbound, 'sum bound, base 16, k=%d' % k)
    sys.stdout.flush()
for k in range(1, 41):
    n = 2 * 16 ** k
    # 150^k + 100^k + 92^k + n + 1 < 3 * 150^k  and 150^k = (n/2)^{log_16 150} < n^1.8073 / 2^{1.8073} ...
    req(100 ** k + 92 ** k + n + 1 < 2 * 150 ** k, 'base 16: tuple bound < 3*150^k, k=%d' % k)
    req(n + 1 <= 48 ** k and 92 ** k + 48 ** k <= 150 ** k, 'base 16: n+1 <= 48^k, 92^k+48^k <= 150^k, k=%d' % k)
    req((3 * 150 ** k) ** 10000 < n ** 18073, 'base 16: 3*150^k < n^1.8073, k=%d' % k)
print('  150^k+100^k+92^k+n+1 < 3*150^k < n^1.8073 checked for k = 1..40 (exact integers)')

print('RESULT:', 'PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)

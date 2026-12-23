# The steps of the proof of the base-3 proposition of min_new.tex (the recursion r_{k+2} = 8 r_{k+1} - 8 r_k),
# checked one by one on the sets themselves, and the number E^+ of pairs (i+i', P_i+P_i') for small levels.
#   D' = image of Sigma_3 under (c, eps) -> (c, eps - 2c - 2);  Q_0 = {(0,0)},  Q_{k+1} = D' + 3 Q_k;
#   u = (1,0);  m_k = #{z in Q_k : z + u in Q_k};  R_k = Q_k u (Q_k + u).
# Claims: |Q_k| = |Y_3| at level k;  Q_{k+1} is the disjoint union of (1,-1)+3Q_k, (2,0)+3Q_k, (2,1)+3Q_k,
#   (3,1)+3Q_k, 3R_k and (1,1)+3R_k;  |R_k| = 2|Q_k| - m_k;  |Q_{k+1}| = 8|Q_k| - 2 m_k;  m_{k+1} = 4|Q_k|;
#   the count of y with y+u in Q_{k+1}, class by class, is as in the table of the proof.
# Run (in this directory):  python3 test_recursion_steps.py > test_recursion_steps.log
import sys
from digitlib import *

ok = True


def req(cond, msg):
    global ok
    if not cond:
        ok = False
        print('FAIL:', msg)


S3 = sum_tables(3, RHO3, E3)[2]
Dp = sorted((c, x - 2 * c - 2) for c, x in S3)
print('D\' =', Dp)
req(set(Dp) == {(0, 0), (1, 1), (1, -1), (2, 0), (2, 1), (3, 0), (3, 1), (4, 1)}, 'D-prime')
add = lambda z, t: (z[0] + t[0], z[1] + t[1])
tr = lambda d, X: {(d[0] + 3 * z[0], d[1] + 3 * z[1]) for z in X}
u = (1, 0)
Q = {(0, 0)}
Ysizes = product_set_sizes(3, S3, 7)
r = [1, 8]
for j in range(2, 9):
    r.append(8 * r[-1] - 8 * r[-2])
print('  k   |Q_k|     m_k    |R_k|   |Q_{k+1}|   m_{k+1}   counts by class of y: (1,1)+3w, (2,0)+3z, (2,1)+3z, (3,1)+3z, others')
for k in range(0, 7):
    m = sum(1 for z in Q if add(z, u) in Q)
    R = Q | {add(z, u) for z in Q}
    parts = [tr((1, -1), Q), tr((2, 0), Q), tr((2, 1), Q), tr((3, 1), Q), tr((0, 0), R), tr((1, 1), R)]
    Qn = {(d[0] + 3 * z[0], d[1] + 3 * z[1]) for d in Dp for z in Q}
    union = set().union(*parts)
    req(union == Qn and sum(len(p) for p in parts) == len(Qn), 'decomposition of Q_{k+1}, k=%d' % k)
    req(len(R) == 2 * len(Q) - m, '|R_k| = 2|Q_k| - m_k, k=%d' % k)
    req(len(Qn) == 8 * len(Q) - 2 * m, '|Q_{k+1}| = 8|Q_k| - 2m_k, k=%d' % k)
    cnt = [sum(1 for y in p if add(y, u) in Qn) for p in parts]
    # order of parts: (1,-1)+3Q, (2,0)+3Q, (2,1)+3Q, (3,1)+3Q, 3R, (1,1)+3R
    req(cnt[0] == 0 and cnt[4] == 0, 'rows "never", k=%d' % k)
    req(cnt[1] == cnt[2] == cnt[3] == len(Q), 'rows "always", k=%d' % k)
    req(cnt[5] == len(Q), 'row (1,1)+3w, k=%d' % k)
    # in the row (1,1)+3w the y with y+u in Q_{k+1} are exactly those with w in Q_k
    req({y for y in parts[5] if add(y, u) in Qn} == tr((1, 1), Q), 'row (1,1)+3w: exactly w in Q_k, k=%d' % k)
    mn = sum(1 for y in Qn if add(y, u) in Qn)
    req(mn == 4 * len(Q), 'm_{k+1} = 4|Q_k|, k=%d' % k)
    req(len(Q) == r[k] and len(Qn) == r[k + 1], '|Q_k| = r_k, k=%d' % k)
    req(len(Qn) == Ysizes[k], '|Q_{k+1}| = |Y_3| at level %d' % (k + 1))
    print('  %d %7d %7d %8d %10d %9d   %d, %d, %d, %d, %d' % (k, len(Q), m, len(R), len(Qn), mn, cnt[5], cnt[1], cnt[2], cnt[3], cnt[0] + cnt[4]))
    Q = Qn
    sys.stdout.flush()

print('E^+ = number of distinct pairs (i+i\', P_i+P_i\'), and |A+A|, base-3 pattern')
for k in range(1, 7):
    P = prefix(sequence(3, k, RHO3, E3))
    n = len(P) - 1
    Pa = np.array(P, dtype=np.int64)
    idx = np.arange(n + 1, dtype=np.int64)
    M = 1 << 34
    codes = ((idx[:, None] + idx[None, :]) * M + (Pa[:, None] + Pa[None, :])).ravel()
    Eplus = int(np.unique(codes).size)
    aa = int(np.unique(Pa[:, None] + Pa[None, :]).size)
    bound = 2 * 6 ** k + r[k] + n + 1
    Qa = 2 * Pa + idx                                    # prefix sums of 2 pi(i) + 1: the set A_{2,1}
    aodd = int(np.unique(Qa[:, None] + Qa[None, :]).size)
    print('  k=%d n=%5d  E^+ = %8d  |A+A| = %8d  |A_{2,1}+A_{2,1}| = %8d  bound 2*6^k + r_k + n + 1 = %8d'
          % (k, n, Eplus, aa, aodd, bound))
    req(aa <= Eplus <= bound and aodd <= Eplus, 'E^+ bound, k=%d' % k)
    req(Eplus == bound, 'E^+ equals the bound, k=%d' % k)
print('E^+ and |A+A|, base-16 pattern')
S16 = sum_tables(16, RHO16, E16)
for k in (1, 2):
    P = prefix(sequence(16, k, RHO16, E16))
    n = len(P) - 1
    Pa = np.array(P, dtype=np.int64)
    idx = np.arange(n + 1, dtype=np.int64)
    M = 1 << 34
    codes = ((idx[:, None] + idx[None, :]) * M + (Pa[:, None] + Pa[None, :])).ravel()
    Eplus = int(np.unique(codes).size)
    aa = int(np.unique(Pa[:, None] + Pa[None, :]).size)
    bound = sum(len(s) ** k for s in S16) + n + 1
    print('  k=%d n=%5d  E^+ = %8d  |A+A| = %8d  bound 150^k+100^k+92^k+n+1 = %8d' % (k, n, Eplus, aa, bound))
    req(aa <= Eplus <= bound, 'E^+ bound, base 16, k=%d' % k)
print('RESULT:', 'PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)

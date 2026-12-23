# Test of the sumset theorem of min_new.tex (Theorem "Sums of prefix sums") on many patterns.
# For a pattern (rho, e) in base b at level k, with prefix sums P_0..P_n of its digit-additive sequence:
#   (a) the sequence is a permutation of 1..n and the prefix sums satisfy (min:eq:prefix);
#   (b) the three kinds: {(2(j+j'), F(j)+F(j'))} = Phi(Y_1), {(2(j+j')+2, G(j)+G(j'))} = (2,2)+Phi(Y_2),
#       {(2(j+j')+1, F(j)+G(j'))} = (1,1)+Phi(Y_3), with Phi(c,eps) = (2c, Kc+eps) and Y_m the product set of Sigma_m;
#   (c) N_plus := #{(i+i', P_i+P_i')} <= |Y_1|+|Y_2|+|Y_3|+n+1 <= |Sigma_1|^k+|Sigma_2|^k+|Sigma_3|^k+n+1;
#   (d) |A_{a,c} + A_{a,c}| <= N_plus for A_{a,c} = {a P_i + c i}, several (a, c); (a,c) = (1,0) is |A+A|.
# Exhaustive over all patterns in bases 2, 3, 4 at levels 1..4; random patterns in bases 5..9 and 16.
# Run (in this directory):  python3 test_sumset_bound.py > test_sumset_bound.log
import random
import sys
from digitlib import *

AC = [(1, 0), (2, 1), (1, 5), (3, -2), (-1, 4), (0, 1)]
fails = 0
count = 0


def check(b, k, rho, e):
    global fails, count
    B = b ** k
    n = 2 * B
    K = 2 * B - b + 1
    seq = sequence(b, k, rho, e)
    ok = sorted(seq) == list(range(1, n + 1))
    P = prefix(seq)
    p, q = pq(b, rho, e)
    F = [P[2 * j] for j in range(B)]
    G = [P[2 * j + 1] for j in range(B)]
    for j in range(B):                                    # (a) the identity (min:eq:prefix)
        dg = digits(j, b, k)
        ok &= F[j] == sum(b ** i * (dg[i] * K + p[dg[i]]) for i in range(k))
        ok &= G[j] == 1 + sum(b ** i * (dg[i] * K + q[dg[i]]) for i in range(k))
    S = sum_tables(b, rho, e)
    Y = [product_set(b, S[m], k) for m in range(3)]
    Phi = lambda z, sh: (2 * z[0] + sh, K * z[0] + z[1] + sh)
    kind1 = {(2 * (j + j2), F[j] + F[j2]) for j in range(B) for j2 in range(B)}
    kind2 = {(2 * (j + j2) + 2, G[j] + G[j2]) for j in range(B) for j2 in range(B)}
    kind3 = {(2 * (j + j2) + 1, F[j] + G[j2]) for j in range(B) for j2 in range(B)}
    ok &= kind1 == {Phi(z, 0) for z in Y[0]}              # (b)
    ok &= kind2 == {Phi(z, 2) for z in Y[1]}
    ok &= kind3 == {Phi(z, 1) for z in Y[2]}
    pairs = {(i + i2, P[i] + P[i2]) for i in range(n + 1) for i2 in range(i, n + 1)}
    Nplus = len(pairs)
    bound_values = len(Y[0]) + len(Y[1]) + len(Y[2]) + n + 1
    bound_tuples = len(S[0]) ** k + len(S[1]) ** k + len(S[2]) ** k + n + 1
    ok &= Nplus <= bound_values <= bound_tuples           # (c)
    ok &= len(S[0]) <= b * (b + 1) // 2 and len(S[1]) <= b * (b + 1) // 2
    sizes = []
    for a, c in AC:                                       # (d)
        A = [a * P[i] + c * i for i in range(n + 1)]
        ss = len({x + y for x in A for y in A})
        sizes.append(ss)
        ok &= ss <= Nplus
    count += 1
    if not ok:
        fails += 1
        print('FAIL', b, k, rho, e)
    return Nplus, bound_values, bound_tuples, sizes[0]


print('exhaustive: every pattern in bases 2, 3, 4, levels 1..4')
for b in (2, 3, 4):
    npat = 0
    worst = 0.0
    for rho, e in all_patterns(b):
        npat += 1
        for k in range(1, 5):
            Nplus, bv, bt, aa = check(b, k, rho, e)
            worst = max(worst, Nplus / bt)
    print('  base %d: %d patterns x 4 levels, largest ratio N_plus / (tuple bound) = %.4f' % (b, npat, worst))
    sys.stdout.flush()

print('random patterns (seed 20261222): bases 5..9 and 16, levels with n <= 1500')
random.seed(20261222)
for b in (5, 6, 7, 8, 9, 16):
    npat = 40
    inst = 0
    worst = 0.0
    for _ in range(npat):
        rho = list(range(b)); random.shuffle(rho)
        e = list(range(1, b)); random.shuffle(e)
        k = 1
        while 2 * b ** k <= 1500:
            Nplus, bv, bt, aa = check(b, k, tuple(rho), tuple(e))
            worst = max(worst, Nplus / bt)
            inst += 1
            k += 1
    print('  base %d: %d random patterns, %d instances, largest ratio N_plus / (tuple bound) = %.4f' % (b, npat, inst, worst))
    sys.stdout.flush()

print('instances checked: %d, failures: %d' % (count, fails))
print('RESULT:', 'PASS' if fails == 0 else 'FAIL')
sys.exit(1 if fails else 0)

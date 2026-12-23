# Mutation tests: a deliberately wrong table, recursion or bound must make a check fail.
# Each line reports "caught" if the wrong object is detected; the script fails if any mutant survives.
# Run (in this directory):  python3 test_mutation.py > test_mutation.log
import sys
from digitlib import *

survivors = 0
total = 0


def report(name, caught):
    global survivors, total
    total += 1
    if not caught:
        survivors += 1
    print('  %-88s %s' % (name, 'caught' if caught else 'SURVIVED'))


def kinds_ok(b, k, rho, e, S):
    """The check (b) of test_sumset_bound.py with the tables S given from outside: every pair of each kind must
    lie in the image of the product set of the given table."""
    B = b ** k
    K = 2 * B - b + 1
    P = prefix(sequence(b, k, rho, e))
    F = [P[2 * j] for j in range(B)]
    G = [P[2 * j + 1] for j in range(B)]
    Y = [product_set(b, S[m], k) for m in range(3)]
    Phi = lambda z, sh: (2 * z[0] + sh, K * z[0] + z[1] + sh)
    k1 = {(2 * (j + j2), F[j] + F[j2]) for j in range(B) for j2 in range(B)}
    k2 = {(2 * (j + j2) + 2, G[j] + G[j2]) for j in range(B) for j2 in range(B)}
    k3 = {(2 * (j + j2) + 1, F[j] + G[j2]) for j in range(B) for j2 in range(B)}
    return (k1 <= {Phi(z, 0) for z in Y[0]}, k2 <= {Phi(z, 2) for z in Y[1]}, k3 <= {Phi(z, 1) for z in Y[2]})


print('control: the true tables pass')
for name, b, rho, e in (('base 3', 3, RHO3, E3), ('base 16', 16, RHO16, E16)):
    S = sum_tables(b, rho, e)
    for k in (1, 2):
        res = kinds_ok(b, k, rho, e, S)
        print('  %s, level %d: %s' % (name, k, res))
        if not all(res):
            survivors += 1
            print('  CONTROL FAILED')

print('mutation 1: one element removed from one sum table (every element of every table, levels 1 and 2)')
for name, b, rho, e in (('base 3', 3, RHO3, E3), ('base 16', 16, RHO16, E16)):
    S = sum_tables(b, rho, e)
    for k in (1, 2):
        caught = 0
        tried = 0
        for m in range(3):
            for t in sorted(S[m]):
                mut = [set(x) for x in S]
                mut[m].discard(t)
                tried += 1
                if not kinds_ok(b, k, rho, e, mut)[m]:
                    caught += 1
        report('%s, level %d: %d single removals, %d detected' % (name, k, tried, caught), caught == tried)
        sys.stdout.flush()

print('mutation 2: one element of one sum table altered by +1 in the second coordinate (base 3, level 2)')
S = sum_tables(3, RHO3, E3)
caught = tried = 0
for m in range(3):
    for t in sorted(S[m]):
        mut = [set(x) for x in S]
        mut[m].discard(t)
        mut[m].add((t[0], t[1] + 1))
        tried += 1
        if not kinds_ok(3, 2, RHO3, E3, mut)[m]:
            caught += 1
report('base 3, level 2: %d altered elements, %d detected' % (tried, caught), caught == tried)

print('mutation 3: tables computed from a wrong p (the contribution of e left out)')
for name, b, rho, e in (('base 3', 3, RHO3, E3), ('base 16', 16, RHO16, E16)):
    p = [sum(rho[u] for u in range(d)) for d in range(b)]
    q = [p[d] + rho[d] for d in range(b)]
    R = range(b)
    mut = ({(d + d2, p[d] + p[d2]) for d in R for d2 in R}, {(d + d2, q[d] + q[d2]) for d in R for d2 in R},
           {(d + d2, p[d] + q[d2]) for d in R for d2 in R})
    res = kinds_ok(b, 1, rho, e, mut)
    report('%s, level 1: result %s' % (name, res), not all(res))

print('mutation 4: the tables of another pattern (base 3: rho = (0,2,1), e = (2,1))')
res = kinds_ok(3, 2, RHO3, E3, sum_tables(3, (0, 2, 1), (2, 1)))
report('base 3, level 2: result %s' % (res,), not all(res))

print('mutation 5a: a wrong table size is caught by the number of distinct pairs of that kind at level 1')
def kind_counts(b, rho, e):
    P = prefix(sequence(b, 1, rho, e))
    F = [P[2 * j] for j in range(b)]
    G = [P[2 * j + 1] for j in range(b)]
    R = range(b)
    return (len({(2 * (j + j2), F[j] + F[j2]) for j in R for j2 in R}),
            len({(2 * (j + j2) + 2, G[j] + G[j2]) for j in R for j2 in R}),
            len({(2 * (j + j2) + 1, F[j] + G[j2]) for j in R for j2 in R}))
kc3 = kind_counts(3, RHO3, E3)
kc16 = kind_counts(16, RHO16, E16)
print('  numbers of distinct pairs of the three kinds at level 1: base 3 %s, base 16 %s' % (kc3, kc16))
if kc3 != (6, 6, 8) or kc16 != (100, 92, 150):
    survivors += 1
    print('  CONTROL FAILED')
for name, kc, claim in (('base 3', kc3, (6, 6, 7)), ('base 3', kc3, (5, 6, 8)), ('base 3', kc3, (6, 7, 8)),
                        ('base 16', kc16, (100, 92, 149)), ('base 16', kc16, (99, 92, 150)), ('base 16', kc16, (100, 93, 150))):
    report('%s with claimed sizes %s' % (name, claim), kc != claim)

print('mutation 5b: a bound with a table size that is much too small is violated by the exact count of |A+A|')
AA3 = [24, 130, 794, 5049, 32566, 211261, 1374907, 8971761]          # test_paper_patterns.log
AA16 = [333, 35733, 3990782]
viol = [k for k in range(1, 9) if AA3[k - 1] > 6 ** k + 6 ** k + 6 ** k + 2 * 3 ** k + 1]
report('base 3 with |Sigma_3| = 6 in place of 8: violated at levels %s' % viol, len(viol) > 0)
viol = [k for k in range(1, 4) if AA16[k - 1] > 100 ** k + 92 ** k + 100 ** k + 2 * 16 ** k + 1]
report('base 16 with |Sigma_3| = 100 in place of 150: violated at levels %s' % viol, len(viol) > 0)
print('  information (not mutants): errors by one in a table size are NOT detected by the count of |A+A|,')
print('  because the exact counts are below the bound; they are detected by mutations 1 and 5a.')
for name, AA, b, sizes in (('base 3, sizes (6,6,7)', AA3, 3, (6, 6, 7)), ('base 3, sizes (5,6,8)', AA3, 3, (5, 6, 8)),
                           ('base 16, sizes (100,92,149)', AA16, 16, (100, 92, 149))):
    viol = [k for k in range(1, len(AA) + 1) if AA[k - 1] > sum(x ** k for x in sizes) + 2 * b ** k + 1]
    print('    %s: levels at which the exact count exceeds the wrong bound: %s' % (name, viol))

print('mutation 6: a wrong recursion for |Y_3| in base 3 must disagree with the direct count')
Y3 = product_set_sizes(3, sum_tables(3, RHO3, E3)[2], 8)
for coef in ((8, -7), (8, -9), (9, -12), (7, -8)):
    c = [1, 8]
    for j in range(2, 9):
        c.append(coef[0] * c[-1] + coef[1] * c[-2])
    report('c_{k+2} = %d c_{k+1} %+d c_k' % coef, c[1:9] != Y3)
c = [1, 8]
for j in range(2, 9):
    c.append(8 * c[-1] - 8 * c[-2])
print('  control: c_{k+2} = 8 c_{k+1} - 8 c_k agrees with the direct count for k = 1..8:', c[1:9] == Y3)
if c[1:9] != Y3:
    survivors += 1

print('mutation 7: the lower-order term: the bound without "+ n + 1" must fail somewhere (bases 2, 3, level 1..3)')
bad = 0
for b in (2, 3):
    for rho, e in all_patterns(b):
        for k in (1, 2, 3):
            n = 2 * b ** k
            P = prefix(sequence(b, k, rho, e))
            S = sum_tables(b, rho, e)
            aa = len({x + y for x in P for y in P})
            if aa > sum(len(s) ** k for s in S):
                bad += 1
report('instances violating the bound without the term n + 1: %d' % bad, bad > 0)

print('mutants: %d, survivors: %d' % (total, survivors))
print('RESULT:', 'PASS' if survivors == 0 else 'FAIL')
sys.exit(1 if survivors else 0)

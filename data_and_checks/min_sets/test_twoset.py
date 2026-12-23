# Test of the remark of min_new.tex on Lemma lem:extension for two sets (Solymosi's setting):
#   A = {a_0 < ... < a_n} with pairwise distinct consecutive differences, B a finite set of translates,
#   E a set of pairs (beta, i), beta in B, 1 <= i <= n, r = number of different beta in E,
#   U, V finite with a_{i-1} + beta in U and a_i + beta in V for (beta, i) in E.   Then |E|(|E|+1) <= 2 r |U||V|.
# Consequence (E = all pairs, V = A+B, U = (A+B) minus its largest element):
#   2 |A+B| (|A+B| - 1) >= (|A|-1) ((|A|-1)|B| + 1),  hence  |A+B| > (|A|-1) sqrt(|B|/2).
# Run (in this directory):  python3 test_twoset.py > test_twoset.log
import itertools, random, sys
from fractions import Fraction

fails = 0
count_cons = 0
count_lem = 0


def dcd(A):
    g = [A[i] - A[i - 1] for i in range(1, len(A))]
    return len(set(g)) == len(g)


def consequence(A, B):
    """A sorted tuple with distinct consecutive differences, |A| >= 2; B a non-empty set. Exact arithmetic."""
    global fails, count_cons
    k, l = len(A), len(B)
    m = len({a + b for a in A for b in B})
    count_cons += 1
    ok = 2 * m * (m - 1) >= (k - 1) * ((k - 1) * l + 1)
    ok &= 2 * m * m > (k - 1) ** 2 * l            # |A+B| > (|A|-1) sqrt(|B|/2), squared
    if not ok:
        fails += 1
        print('FAIL consequence', A, sorted(B))
    return Fraction(2 * m * m, (k - 1) ** 2 * l)


def lemma(A, B, E):
    """E a non-empty list of pairs (beta, i); U and V the smallest admissible sets."""
    global fails, count_lem
    U = {A[i - 1] + beta for beta, i in E}
    V = {A[i] + beta for beta, i in E}
    r = len({beta for beta, i in E})
    count_lem += 1
    if not len(E) * (len(E) + 1) <= 2 * r * len(U) * len(V):
        fails += 1
        print('FAIL lemma', A, sorted(B), E)


print('exhaustive: all A in {0..9} with distinct consecutive differences, |A| >= 2, all non-empty B in {0..5}')
smallest = None
nA = 0
for size in range(2, 11):
    for A in itertools.combinations(range(10), size):
        if not dcd(A):
            continue
        nA += 1
        for mask in range(1, 64):
            B = [x for x in range(6) if mask >> x & 1]
            ratio = consequence(A, B)
            smallest = ratio if smallest is None else min(smallest, ratio)
            lemma(A, B, [(beta, i) for beta in B for i in range(1, len(A))])     # the full family
print('  sets A: %d; instances of the consequence: %d; smallest value of 2|A+B|^2 / ((|A|-1)^2 |B|): %s = %.4f'
      % (nA, count_cons, smallest, float(smallest)))
sys.stdout.flush()

print('random (seed 34): integer and rational sets, random subfamilies E')
random.seed(34)
for trial in range(20000):
    n = random.randint(1, 14)
    gaps = random.sample(range(1, 60), n)
    scale = random.choice([1, 1, 3, 7])
    A = [Fraction(random.randint(-20, 20), scale)]
    for g in gaps:
        A.append(A[-1] + Fraction(g, scale))
    kind = random.randint(0, 3)
    l = random.randint(1, 14)
    if kind == 0:
        B = set(random.sample(range(-40, 40), l))                    # arbitrary integers
    elif kind == 1:
        B = {-a for a in random.sample(A, min(l, len(A)))}           # B inside -A (the case of the paper)
    elif kind == 2:
        B = {Fraction(i) for i in range(l)}                          # an interval, as in Ruzsa's example
    else:
        B = {Fraction(random.randint(-200, 200), random.choice([1, 2, 5])) for _ in range(l)}
    B = sorted(B)
    consequence(tuple(A), B)
    full = [(beta, i) for beta in B for i in range(1, len(A))]
    lemma(tuple(A), B, full)
    for _ in range(3):
        E = random.sample(full, random.randint(1, len(full)))
        lemma(tuple(A), B, E)
print('  instances so far: consequence %d, lemma %d' % (count_cons, count_lem))

print('mutation: sets A WITHOUT distinct consecutive differences must violate the consequence somewhere')
viol = 0
for k in range(3, 30):
    A = tuple(range(k)); B = list(range(k))
    m = len({a + b for a in A for b in B})
    if not 2 * m * (m - 1) >= (k - 1) * ((k - 1) * k + 1):
        viol += 1
print('  arithmetic progressions A = B = {0..k-1}, 3 <= k < 30: violated for %d values of k -> %s'
      % (viol, 'caught' if viol > 0 else 'SURVIVED'))
if viol == 0:
    fails += 1
print('mutation: the constant 2 replaced by 1 (|E|(|E|+1) <= r|U||V|) must fail somewhere')
viol = 0
for size in range(2, 8):
    for A in itertools.combinations(range(8), size):
        if dcd(A):
            for mask in range(1, 16):
                B = [x for x in range(4) if mask >> x & 1]
                E = [(beta, i) for beta in B for i in range(1, len(A))]
                U = {A[i - 1] + beta for beta, i in E}; V = {A[i] + beta for beta, i in E}
                if len(E) * (len(E) + 1) > len(B) * len(U) * len(V):
                    viol += 1
print('  violated in %d instances -> %s' % (viol, 'caught' if viol > 0 else 'SURVIVED'))
if viol == 0:
    fails += 1

print('failures: %d' % fails)
print('RESULT:', 'PASS' if fails == 0 else 'FAIL')
sys.exit(1 if fails else 0)

# Checks for Section 2.6 of the paper (runs of odd and of even length) and for the readings 2 pi + 1, 2 pi + 3.
# Everything here is an exact count of a finite object; the statements of the paper have formal proofs in Lean
# and this program only checks that the printed objects are the ones of the Lean files, at small sizes.
# usage: python3 -I odd_even_overlap.py > odd_even_overlap.log
import itertools, math, random, sys
import numpy as np

def runs_by_parity(a):
    """Return (list of sums of odd-length runs, list of sums of even-length runs) of the sequence a."""
    n = len(a); P = np.concatenate([[0], np.cumsum(np.array(a, dtype=np.int64))])
    odd, even = [], []
    for d in range(1, n + 1):
        s = P[d:] - P[:-d]
        (odd if d % 2 else even).append(s)
    return (np.concatenate(odd) if odd else np.array([], dtype=np.int64),
            np.concatenate(even) if even else np.array([], dtype=np.int64))

def stats(a):
    o, e = runs_by_parity(a)
    T = int(sum(a))
    so, co = np.unique(o, return_counts=True); se, ce = np.unique(e, return_counts=True)
    both = np.intersect1d(so, se)
    allv, call = np.unique(np.concatenate([o, e]), return_counts=True)
    hi = lambda v: 2 * v >= T
    exc = int((call[hi(allv)] - 1).sum())
    exo = int((co[hi(so)] - 1).sum()); exe = int((ce[hi(se)] - 1).sum())
    Ihi = int(hi(both).sum())
    return dict(S=len(allv), So=len(so), Se=len(se), I=len(both), exc=exc, exo=exo, exe=exe, Ihi=Ihi)

print('1. The identity of the upper half and |S| = |S_odd-length| + |S_even-length| - I, on random permutations')
random.seed(20261222)
ok = True
for n in (5, 12, 33, 64, 150):
    for _ in range(20):
        p = list(range(1, n + 1)); random.shuffle(p)
        st = stats(p)
        ok &= (st['exc'] == st['exo'] + st['exe'] + st['Ihi']) and (st['S'] == st['So'] + st['Se'] - st['I'])
print('   100 permutations, n = 5, 12, 33, 64, 150: both identities hold:', ok)

print()
print('2. The permutation kappa_k of 1, ..., 24k+2 (Lean: piKiller)')
def J(k, q):
    if q < 2 * k + 1: return 3 * q
    if q < 4 * k + 1: return 3 * (q - (2 * k + 1)) + 1
    return 3 * (q - (4 * k + 1)) + 2
def kappa(k):
    out = []
    for r in range(12 * k + 1):
        if r < 3 * k: a, b = r + 1, 12 * k - r
        elif r < 9 * k + 1: a, b = 12 * k + 1 + J(k, r - 3 * k), 24 * k + 2 - J(k, r - 3 * k)
        else: a, b = 6 * k + 1 + (r - (9 * k + 1)), 6 * k - (r - (9 * k + 1))
        out += [a, b]
    return out
def parity_defects(p):
    """e_c = number of even entries that stand directly after a prefix sum of parity c."""
    e = [0, 0]; s = 0
    for v in p:
        if v % 2 == 0: e[s % 2] += 1
        s += v
    return e
def G(p, m):
    n = len(p); P = np.concatenate([[0], np.cumsum(np.array(p, dtype=np.int64))]); T = int(P[-1])
    tau = 3816632135e-15; theta = 4 * math.atan(tau / (T // 2 ** 18))
    x = m * theta * (P - T / 2.0)
    return complex(np.cos(x).sum(), np.sin(x).sum())
for k in (1, 2, 5, 20, 60, 100):
    p = kappa(k); n = len(p)
    assert sorted(p) == list(range(1, n + 1)) and n == 24 * k + 2
    st = stats(p); e0, e1 = parity_defects(p)
    print('   k = %3d  n = %4d  permutation: yes   sums of runs of even length: %6d (17(n+2) = %6d)   |S| = %8d = %.4f n^2   e_0, e_1 = %d, %d (2k = %d)   I = %d   R+ (repeats in the upper half among runs whose lengths have the same parity) = %d = %.4f n^2, of which among even lengths %d'
          % (k, n, st['Se'], 17 * (n + 2), st['S'], st['S'] / n ** 2, e0, e1, 2 * k, st['I'], st['exo'] + st['exe'], (st['exo'] + st['exe']) / n ** 2, st['exe']))
    assert st['Se'] <= 17 * (n + 2) and min(e0, e1) >= 2 * k
for k in (10000, 40000):
    p = kappa(k); n = len(p); g1, g2 = G(p, 1), G(p, 2); e0, e1 = parity_defects(p)
    print('   k = %d  n = %d  Re G_1 / n = %.4f  Im G_1 / n = %+.5f  Re G_2 / n = %.4f   e_0, e_1 = %d, %d  (n/500 = %.0f)'
          % (k, n, g1.real / n, g1.imag / n, g2.real / n, e0, e1, n / 500))

print()
print('3. Permutations with no number that is a sum of a run of odd length and of a run of even length')
def snake(m, g):
    out = []
    for k in range(m):
        a = 2 * g * (k // g) + (k % g) + 1
        out += [a, 2 * m + 1 - a]
    return out
def overlap_zero(p):
    n = len(p); P = [0]
    for v in p: P.append(P[-1] + v)
    odd = set(); even = set()
    for i in range(n):
        for j in range(i + 1, n + 1):
            (odd if (j - i) % 2 else even).add(P[j] - P[i])
    return not (odd & even)
for n in range(2, 10):
    found = [p for p in itertools.permutations(range(1, n + 1)) if overlap_zero(p)]
    if n % 2 == 0:
        m = n // 2
        expected = set()
        for g in range(1, m + 1):
            if m % g == 0:
                s = tuple(snake(m, g)); expected.add(s); expected.add(tuple(reversed(s)))
        print('   n = %d: %d permutations; the arrangements sigma_{m,g}, g | m, and their reversals: %d; the two sets are equal: %s'
              % (n, len(found), len(expected), set(found) == expected))
    else:
        print('   n = %d: %d permutations%s' % (n, len(found), ('; among them ' + str(found[0])) if found else ''))
print('   (1,7,3,5,4,6,2) has no such number:', overlap_zero((1, 7, 3, 5, 4, 6, 2)), '  and |S| =', stats([1, 7, 3, 5, 4, 6, 2])['S'])
bad = 0; tested = 0
for m in range(1, 61):
    for g in range(1, m + 1):
        if m % g: continue
        st = stats(snake(m, g)); tested += 1
        if not (st['I'] == 0 and st['So'] == m * (m + 1) and st['Se'] == 3 * m - g - m // g and st['S'] == m * m + 4 * m - g - m // g): bad += 1
print('   sigma_{m,g} for all m <= 60 and g | m (%d arrangements): I = 0, m(m+1) sums of odd length, 3m - g - m/g of even length, |S| = m^2 + 4m - g - m/g: %s'
      % (tested, 'all agree' if bad == 0 else '%d disagree' % bad))

print()
print('4. The permutation of 1, ..., 24h that separates the readings 2 pi + 1 and 2 pi + 3 (Lean: oddFirstCollapsePerm)')
def ofc(h):
    out = []
    for i in range(24 * h):
        p, q = i // 2, i % 2
        if i < 12 * h - 2: v = 2 * p + 1 if q == 0 else 12 * h - 2 - 2 * p
        elif i < 16 * h - 2:
            r = p - (6 * h - 1); v = 12 * h + 3 + 6 * r if q == 0 else 24 * h - 6 * r
        elif i < 20 * h - 2:
            r = p - (8 * h - 1); v = 12 * h + 5 + 6 * r if q == 0 else 24 * h - 2 - 6 * r
        elif i < 24 * h - 4:
            r = p - (10 * h - 1); v = 12 * h + 7 + 6 * r if q == 0 else 24 * h - 4 - 6 * r
        else: v = 12 * h - 1 + (i - (24 * h - 4))
        out.append(v)
    return out
for h in (1, 2, 5, 20, 50):
    p = ofc(h); n = len(p)
    assert sorted(p) == list(range(1, n + 1))
    s1 = stats([2 * v + 1 for v in p]); s3 = stats([2 * v + 3 for v in p]); s0 = stats(p)
    assert 144 * s3['S'] <= 31 * n * n + 3222 * n and 33 * n * n <= 144 * s1['S'] + 792 * n
    assert 72 * s3['S'] + n * n <= 72 * s1['S'] + 2007 * n
    print('   h = %2d  n = %4d   2pi+1: %d = %.4f n^2 (33/144 = 0.2292)   2pi+3: %d = %.4f n^2 (31/144 = 0.2153)   difference %.4f n^2 (1/72 = 0.0139)   pi: %.4f n^2;  sums of even length in 2pi+3: %d'
          % (h, n, s1['S'], s1['S'] / n ** 2, s3['S'], s3['S'] / n ** 2, (s1['S'] - s3['S']) / n ** 2, s0['S'] / n ** 2, s3['Se']))

print()
print('5. An arrangement that alternates in parity, read as 2 pi + 1 and as 6 pi + 5: residues of the run sums modulo 4')
for n in (40, 200):
    od = list(range(1, n + 1, 2)); ev = list(range(2, n + 1, 2)); random.shuffle(od); random.shuffle(ev)
    p = [x for pair in zip(od, ev) for x in pair]
    for A, B in ((2, 1), (6, 5), (4, 1)):
        o, e = runs_by_parity([A * v + B for v in p])
        allv = np.concatenate([o, e])
        res = [int((allv % 4 == r).sum()) for r in range(4)]
        print('   n = %3d, reading %d pi + %d: number of runs with sum = 0, 1, 2, 3 (mod 4): %s' % (n, A, B, res))

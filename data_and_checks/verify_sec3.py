# Coordinator's own check of Section 3 of draft v2 ("The maximum from below").  Exact arithmetic.
# Usage: python3 verify_sec3.py <path to erdos34_lower_127142465567_358318080000.lean>
import sys, re, random, itertools, subprocess, os
from fractions import Fraction as F
import numpy as np
random.seed(20261222)
ok = True
def report(name, cond, detail=''):
    global ok
    ok &= bool(cond)
    print(('PASS ' if cond else 'FAIL ') + name + ('  ' + detail if detail else ''))
def prefix(v): return np.concatenate(([0], np.cumsum(np.asarray(v, dtype=np.int64))))
def sums(v):
    P = prefix(v); n = len(v); i, j = np.triu_indices(n + 1, k=1); return P[j] - P[i]
def nsums(v): return len(np.unique(sums(v)))

# --- Example (n = 16) -------------------------------------------------------------------------------------------
pi = [6, 4, 2, 8, 14, 12, 10, 16, 1, 15, 3, 13, 5, 11, 7, 9]
s = sums(pi); od = s[s % 2 == 1]; ev = s[s % 2 == 0]
report('example n = 16: prefix sums, 136 runs, 52 odd-sum runs with 44 values, 84 runs with 59 even values, |S| = 103',
       list(prefix(pi)) == [0, 6, 10, 12, 20, 34, 46, 56, 72, 73, 88, 91, 104, 109, 120, 127, 136]
       and (len(s), len(od), len(np.unique(od)), len(ev), len(np.unique(ev)), nsums(pi)) == (136, 52, 44, 84, 59, 103))

# --- the setting: evens (front), odd pairs of sum n, evens (back) -----------------------------------------------
def setting(pi, p):
    """returns h, distances, L(j) function, and checks the shape."""
    n = len(pi); h = n // 4; assert n == 4 * h
    g = 2 * h - p
    front, oddb, back = pi[:p], pi[p:p + 2 * h], pi[p + 2 * h:]
    assert all(x % 2 == 0 for x in front + back) and all(x % 2 == 1 for x in oddb)
    assert all(oddb[2 * k] + oddb[2 * k + 1] == n for k in range(h))
    d = [sum(front[u:]) for u in range(p)] + [sum(back[:j]) for j in range(1, g + 1)]
    return n, h, p, g, d
def Lfun(d, n): return lambda j: sum(1 for x in d if x <= n * j)
def random_shape(h, p=None, kind='random'):
    n = 4 * h
    ev = list(range(2, n + 1, 2)); od_small = [x for x in range(1, n // 2, 2)]
    if kind == 'random': random.shuffle(ev)
    elif kind == 'incr': pass
    elif kind == 'decr': ev.reverse()
    random.shuffle(od_small)
    odd = [t for x in od_small for t in ((x, n - x) if random.random() < .5 else (n - x, x))]
    if p is None: p = random.randint(0, 2 * h)
    return ev[:p] + odd + ev[p:], p
def Wdef(e): return sum(e[i] - e[j] for i in range(len(e)) for j in range(i + 1, len(e)) if e[i] > e[j])
n, h, p, g, d = setting(pi, 8)
L = Lfun(d, n)
report('example n = 16: locations and L(1), L(2), L(3) = 1, 2, 3',
       sorted(-x for x in d) == [-72, -66, -62, -60, -52, -38, -26, -16] and (L(1), L(2), L(3)) == (1, 2, 3))

def bound_a(n, h, p, g, d, windows):
    L = Lfun(d, n)
    val = 7 * h * h + 2 * h + p * g - sum(L(j) for j in range(1, h))
    for a, b in windows:
        val -= sum(L(j) - 2 * j for j in range(a + 1, b)) - 2 * a
    return val
def Lam(d, n): return lambda s: F(sum(1 for x in d if x <= s * n * n), n)
def integral_step(d, n, lo, hi, f):
    """exact integral over [lo, hi] of f(Lambda(s), s) where f is given piecewise by breakpoints d/n^2; f must be
    of the form Lambda - c*s or its positive part handled by the caller. Here: returns list of (s0, s1, value of Lambda)."""
    pts = sorted(set([lo, hi] + [F(x, n * n) for x in d if lo < F(x, n * n) < hi]))
    return [(pts[i], pts[i + 1], F(sum(1 for x in d if F(x, n * n) <= pts[i]), n)) for i in range(len(pts) - 1)]
def int_Lam(d, n, lo, hi): return sum((s1 - s0) * v for s0, s1, v in integral_step(d, n, lo, hi, None))
def int_pos(d, n, lo, hi):
    tot = F(0)
    for s0, s1, v in integral_step(d, n, lo, hi, None):
        # integral of (v - 2s)^+ over [s0, s1]
        z = v / 2
        a, b = s0, min(s1, max(s0, z))
        tot += v * (b - a) - (b * b - a * a)
    return tot

bad = {k: 0 for k in 'count_a count_b evenfirst rearr a b c'.split()}
tests = 0; gap114 = None
for trial in range(700):
    h = random.randint(1, 9)
    kind = random.choice(['random', 'incr', 'decr'])
    arr, p = random_shape(h, kind=kind)
    n, h, p, g, d = setting(arr, p)
    s = sums(arr); S = len(np.unique(s)); tests += 1
    if int((s % 2 == 1).sum()) != h * (3 * h + 1): bad['count_a'] += 1
    evs = len(np.unique(s[s % 2 == 0]))
    if evs > 2 * h * h + h + p * g + sum(sum(1 for t in range(h) if n * t < x) for x in d): bad['count_b'] += 1
    # (a) with random windows
    for _ in range(6):
        r = random.randint(0, 3)
        cuts = sorted(random.sample(range(0, h + 1), min(2 * r, h + 1) // 2 * 2))
        windows = [(cuts[2 * i], cuts[2 * i + 1]) for i in range(len(cuts) // 2)]
        if S > bound_a(n, h, p, g, d, windows): bad['a'] += 1
        rr = len(windows)
        rhs = n * n * (F(7, 16) + F(p * g, n * n) - int_Lam(d, n, 0, F(1, 4))
                       - sum(int_Lam(d, n, F(a, n), F(b, n)) - (F(b, n) ** 2 - F(a, n) ** 2) for a, b in windows)) + F((rr + 2) * n, 2)
        if S > rhs: bad['b'] += 1
    B = F(7, 16) + F(p * g, n * n) - int_Lam(d, n, 0, F(1, 4)) - int_pos(d, n, 0, F(1, 4))
    for M in (1, 2, 3, 5, 8):
        if S > n * n * B + F(n * n, 4 * M) + F((M + 4) * n, 2): bad['c'] += 1
arrs = 0
for trial in range(500):
    h = random.randint(1, 10); n = 4 * h
    arr, p = random_shape(h, p=2 * h, kind=random.choice(['random', 'incr', 'decr']))
    e = arr[:2 * h]; arrs += 1
    W = Wdef(e)
    if sum((t + 1) * x for t, x in enumerate(sorted(e))) - sum((t + 1) * x for t, x in enumerate(e)) != W: bad['rearr'] += 1
    if nsums(arr) > F(19, 48) * n * n - F(W, n) + n + F(1, 6): bad['evenfirst'] += 1   # the constant as printed (and as in Lean eo_flat_19_48_inv)
report('lemma (count) (a): exactly h(3h+1) odd-sum runs', bad['count_a'] == 0, '%d random arrangements of the shape' % tests)
report('lemma (count) (b): bound for the even values', bad['count_b'] == 0)
report('lemma (rearrangement identity)', bad['rearr'] == 0, '%d arrangements' % arrs)
report('prop (even entries first): |S| <= 19n^2/48 - W/n + n + 1/6 (the printed constant)', bad['evenfirst'] == 0)
report('prop (two-sided) (a), random windows', bad['a'] == 0)
report('prop (two-sided) (b), random windows, exact integrals', bad['b'] == 0)
report('prop (two-sided) (c), M = 1, 2, 3, 5, 8, exact integrals', bad['c'] == 0)
# exhaustive for n = 8 over the class (all p, all orders): maximum of |S|, and W range
best = 0; cnt = 0
for p in range(0, 5):
    for ev in itertools.permutations([2, 4, 6, 8]):
        for od in itertools.permutations([1, 3]):
            for fl in itertools.product((0, 1), repeat=2):
                odd = [t for x, f in zip(od, fl) for t in ((8 - x, x) if f else (x, 8 - x))]
                arr = list(ev[:p]) + odd + list(ev[p:]); cnt += 1
                S = nsums(arr); best = max(best, S)
                n_, h_, p_, g_, d_ = setting(arr, p)
                if S > bound_a(n_, h_, p_, g_, d_, []): bad['a'] += 1
report('the class at n = 8: maximum of |S| is 30 (exhaustive), f(8) = 32', best == 30 and bad['a'] == 0, '%d arrangements' % cnt)
n = 16; e = list(range(n, 0, -2))
report('W of the decreasing order = n^3/24 - n/6', all(Wdef(list(range(nn, 0, -2))) == F(nn ** 3, 24) - F(nn, 6) for nn in (4, 8, 12, 16, 40)))
# Example (K blocks)
bk = 0
for h, K in ((2, 1), (2, 2), (4, 2), (6, 3), (8, 4), (8, 2), (12, 3), (12, 6)):
    n = 4 * h; k = 2 * h // K
    blocks = []
    for q in range(K):
        blk = []
        for s_ in range(k // 2): blk += [2 * q * k + 2 * k - 2 - 4 * s_, 2 * q * k + 4 * s_ + 4]
        blocks += blk
    assert sorted(blocks) == list(range(2, n + 1, 2))
    if Wdef(blocks) != F(n ** 3, 48 * K * K) - F(n, 3): bk += 1
    od = [t for x in range(1, n // 2, 2) for t in (x, n - x)]
    if nsums(blocks + od) > (F(19, 48) - F(1, 48 * K * K)) * n * n + F(5 * n, 4) + F(1, 2): bk += 1
report('example (K rising blocks): W(e) = n^3/(48K^2) - n/3 and the bound', bk == 0)
report('example n = 16: bound (a) gives 114', bound_a(*setting(pi, 8), []) == 114, str(bound_a(*setting(pi, 8), [])))

# --- the family pi_n from the Lean source ------------------------------------------------------------------------
src = open(sys.argv[1], encoding='utf-8').read()
chunks = {}
for mm in re.finditer(r'private def cellChunk_(\d+) : List CellSpec := \[(.*?)\]', src, re.S):
    chunks[int(mm.group(1))] = [tuple(map(int, x)) for x in re.findall(r'⟨(\d+), (\d+), (\d+), (\d+)⟩', mm.group(2))]
cells = [c for k in sorted(chunks) for c in chunks[k]]
report('cell table: 160 chunks, 2880 rows', len(chunks) == 160 and len(cells) == 2880)
report('(j,g) -> (c,b) is a bijection onto {0..7} x {0..359}', sorted((c[0], c[1]) for c in cells) == [(a, b) for a in range(8) for b in range(360)]
       and all(c[2] in (0, 1) and c[3] in (0, 1) for c in cells))
def tparam(n): return 0 if n < 57600 else 480 * ((n - 57600) // 5529600) + 5
def family(n):
    t = tparam(n); m = 1440 * t; out = []
    for p in range(n):
        if p < 2 * m:
            i = p // 2; out.append(4 * (m - 1 - i) + 2 if p % 2 == 0 else 4 * i + 4)
        elif p < 4 * m:
            q = p - 2 * m; i = q // 2; out.append(4 * m + 4 * (m - 1 - i) + 2 if q % 2 == 0 else 4 * m + 4 * i + 4)
        elif p < 8 * m:
            q = p - 4 * m; pair = q // 2; ori = q % 2
            g = pair // (8 * t); rem = pair % (8 * t); u = rem // 8; tr = rem % 8
            fam, hh, dr, orr = cells[tr * 360 + g]
            ab = fam // 4; rho = fam % 4
            u2 = t - 1 - u if dr == 1 else u
            idx = 4 * (hh * t + u2) + rho
            lo = 4 * idx + (1 if ab == 1 else 3)
            out.append(lo if ori == orr else 8 * m - lo)
        else: out.append(p + 1)
    return out
def family_paper(n):
    """Definition (the family) exactly as printed in the paper."""
    if n < 57600: return list(range(1, n + 1))
    t = 480 * ((n - 57600) // 5529600) + 5; m = 1440 * t; N = 8 * m; out = []
    for i in range(m): out += [4 * (m - i) - 2, 4 * i + 4]
    for i in range(m): out += [4 * m + 4 * (m - i) - 2, 4 * m + 4 * i + 4]
    for k in range(2 * m):
        g = k // (8 * t); u = (k % (8 * t)) // 8; j = k % 8
        c, b, dl, om = cells[j * 360 + g]
        u2 = u if dl == 0 else t - 1 - u
        lam = 16 * (b * t + u2) + (4 * c + 3 if c <= 3 else 4 * c - 15)
        out += [lam, N - lam] if om == 0 else [N - lam, lam]
    out += list(range(N + 1, n + 1))
    return out
for n in (57600, 57601, 60000):
    a = family(n)
    report('pi_n as printed in the paper equals the Lean definition and is a permutation, n = %d' % n,
           a == family_paper(n) and sorted(a) == list(range(1, n + 1)))
n = 57600; a = family(n); N = n
open('family_57600.txt', 'w').write('\n'.join(map(str, a)) + '\n')
out = subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)), 'count_sums'), 'family_57600.txt'], capture_output=True, text=True).stdout.split()
nn, S, Sodd, Rodd = map(int, out)
c = F(127142465567, 358318080000)
report('direct enumeration at n = 57600: |S(pi_n)| = 1,177,281,273', S == 1177281273,
       '|S| = %d = c n^2 %+.4f n ; odd-sum runs %d with %d values (%d repeated = %.5f n^2); even values %d'
       % (S, float((S - c * n * n) / n), Rodd, Sodd, Rodd - Sodd, (Rodd - Sodd) / n ** 2, S - Sodd))
n_, h_, p_, g_, d_ = setting(a, 2 * (n // 4))
dsorted = np.sort(np.asarray(d_, dtype=np.int64))
Lv = np.searchsorted(dsorted, n * np.arange(0, h_ + 1), side='right')
aval = 7 * h_ * h_ + 2 * h_ - int(Lv[1:h_].sum())
report('pi_n at n = 57600: L(j) <= 2j for all j, bound (a) = 1,296,057,598, difference exceeds 0.0358 n^2',
       bool((Lv <= 2 * np.arange(0, h_ + 1)).all()) and aval == 1296057598 and (aval - S) > F(358, 10000) * n * n,
       'bound (a) = %d ; (a) - |S| = %d = %.5f n^2' % (aval, aval - S, (aval - S) / n ** 2))
x = 127142465567 * 10 ** 7 - 3548312 * 358318080000
from math import gcd
report('arithmetic: fraction in lowest terms, exceeds 0.3548312, vacuous up to 786,519,276,262,604',
       gcd(127142465567, 358318080000) == 1 and x == 312589040000 and 10 ** 26 // 127142465567 == 786519276262604,
       'floor(10^26 / 127142465567) = %d' % (10 ** 26 // 127142465567))
print('ALL PASS' if ok else 'SOME CHECK FAILED')

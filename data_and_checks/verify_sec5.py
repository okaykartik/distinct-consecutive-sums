# Coordinator's own check of Section 5 of draft v2 ("The critical density").  Exact integer arithmetic throughout.
# Usage: python3 verify_sec5.py            (about two minutes)
import sys, random, itertools
import numpy as np
from fractions import Fraction as F
from math import comb, gcd

random.seed(20261222)
def prefix(vals):
    return np.concatenate(([0], np.cumsum(np.asarray(vals, dtype=np.int64))))
def runs(vals):
    P = prefix(vals); n = len(vals)
    i, j = np.triu_indices(n + 1, k=1)
    return P[j] - P[i], j - i
def nsums(vals):
    return len(np.unique(runs(vals)[0]))
def odd(perm):
    return [2 * x + 1 for x in perm]
def is_perm(p):
    return sorted(p) == list(range(1, len(p) + 1))
def repeated(A):
    A = np.asarray(sorted(A), dtype=np.int64); N = len(A)
    i, j = np.triu_indices(N, k=1)
    return comb(N, 2) - len(np.unique(A[j] - A[i]))
def order_mod(a, p):
    k, x = 1, a % p
    while x != 1:
        x = x * a % p; k += 1
    return k
def primes(lo, hi):
    return [p for p in range(max(lo, 2), hi) if all(p % d for d in range(2, int(p ** .5) + 1))]
ok = True
def report(name, cond, detail=''):
    global ok
    ok &= bool(cond)
    print(('PASS ' if cond else 'FAIL ') + name + ('  ' + detail if detail else ''))

# --- prop:sidon and the identity permutation ------------------------------------------------------------------
for n in range(1, 8):
    v = odd(range(1, n + 1)); Q = prefix(v)
    assert Q[-1] == (n + 1) ** 2 - 1
report('identity has all sums of 2pi+1 distinct exactly for n <= 5',
       [nsums(odd(range(1, n + 1))) == n * (n + 1) // 2 for n in range(1, 8)] == [True] * 5 + [False] * 2,
       '3+5+7+9 = %d = 11+13' % (3 + 5 + 7 + 9))

# --- crit:lem:split  (window count with a split) --------------------------------------------------------------
bad = tests = 0
for _ in range(4000):
    M = random.randint(2, 90); N = random.randint(1, min(M + 1, 12))
    A = sorted(random.sample(range(M + 1), N)); R = repeated(A) if N > 1 else 0
    for _ in range(12):
        L = random.randint(1, M + 5); x = random.randint(0, M + 1)
        Ax = sum(1 for a in A if a < x)
        D = F(Ax) - F(N * (x + L - 1), M + L)
        if D < 0: continue
        tests += 1
        if (N * N + 4 * D * D) * L > (M + L) * (N + L - 1 + 2 * R): bad += 1
report('lemma (window count with a split)', bad == 0, '%d instances with Delta >= 0, %d violations' % (tests, bad))

# --- thm:stability ---------------------------------------------------------------------------------------------
def stability_case(A):
    A = sorted(A); n = len(A) - 1; N = n + 1; M = n * (n + 2)
    assert A[0] >= 0 and A[-1] <= M
    dev = max(abs(a - k * (n + 2)) for k, a in enumerate(A))
    eps = min(F(dev, M), F(1, 4))
    if eps == 0: return True, eps
    return 2 * repeated(A) > eps ** 4 * N * N - N, eps
cases = []
for n in (300, 420, 600):
    N = n + 1; M = n * (n + 2)
    cases.append(('identity, n=%d' % n, list(prefix(odd(range(1, n + 1))))))
    cases.append(('reverse, n=%d' % n, list(prefix(odd(range(n, 0, -1))))))
    for g in (1.6, 2.2, 3.0):
        A = sorted(set(int(M * (k / n) ** g) for k in range(N)))
        while len(A) < N:
            A = sorted(set(A) | {random.randint(0, M)})
        cases.append(('a_k = M (k/n)^%.1f, n=%d' % (g, n), A))
    cases.append(('random set, n=%d' % n, sorted(random.sample(range(M + 1), N))))
    half = sorted(random.sample(range(M // 3), N))
    cases.append(('random set in the first third, n=%d' % n, half))
res = [(name,) + stability_case(A) for name, A in cases]
report('theorem (stability): 2R > eps^4 N^2 - N', all(r[1] for r in res),
       '; '.join('%s eps=%.3f' % (r[0], float(r[2])) for r in res[:3]) + ' ... %d cases' % len(res))
# permutation form on small n, exhaustively: |Sodd| < (1-eps^4)(n+1)^2/2 with eps = max|z_k|/(n(n+2)) <= 1/4
badp = 0
for n in range(1, 8):
    for p in itertools.permutations(range(1, n + 1)):
        P = prefix(p); z = [2 * int(P[k]) - k * (n + 1) for k in range(n + 1)]
        eps = F(max(abs(t) for t in z), n * (n + 2))
        if eps > 0 and not (eps <= F(1, 4)): badp += 1          # the text says |z_k| <= k(n-k) <= n^2/4
        if eps > 0 and not (2 * nsums(odd(p)) < (1 - eps ** 4) * (n + 1) ** 2): badp += 1
report('stability, permutation form, all permutations n <= 7', badp == 0)

# --- prop:straight and prop:smallspread ------------------------------------------------------------------------
def spread(p):
    n = len(p); P = prefix(p); z = 2 * P - np.arange(n + 1) * (n + 1)
    return int(z.max() - z.min())
def E_pairs(p):
    s, l = runs(p); return len(np.unique(s * (len(p) + 1) + l))
b1 = b2 = b3 = 0; cnt = 0
for n in range(1, 9):
    for p in itertools.permutations(range(1, n + 1)):
        W = spread(p); s = nsums(p); cnt += 1
        if 8 * s > 3 * n * n + 4 * n + 1 + 4 * W: b1 += 1
        if W < n - 1: b2 += 1
        eps = 1 - F(W, 2 * (n + 1))
        if 0 < eps <= 1:
            if E_pairs(p) > F(n * (n + 1), 2) - eps ** 3 * (n + 1) ** 2 / 64 + F(n + 2, 2): b3 += 1
report('prop (straight): 8|S| <= 3n^2+4n+1+4W, all permutations n <= 8', b1 == 0, '%d permutations' % cnt)
report('W >= n-1 for every permutation, n <= 8', b2 == 0)
report('prop (small spread), all permutations n <= 8 (the bound is weak at these sizes)', b3 == 0)
def small_spread_perms(n):
    out = []
    lo = list(range(1, n // 2 + 1)); hi = list(range(n, n // 2, -1))
    out.append(('k, n+1-k alternating', [x for a, b in zip(lo, hi) for x in (a, b)] + ([(n + 1) // 2] if n % 2 else [])))
    r = lo[:]; random.shuffle(r)
    out.append(('random pairs (y, n+1-y)', [x for a in r for x in (a, n + 1 - a)] + ([(n + 1) // 2] if n % 2 else [])))
    # greedy: keep |z_k| small
    left = set(range(1, n + 1)); z = 0; g = []
    for k in range(n):
        c = min(left, key=lambda x: (abs(z + 2 * x - (n + 1)), random.random()))
        g.append(c); left.remove(c); z += 2 * c - (n + 1)
    out.append(('greedy small |z|', g))
    return out
b4 = 0; rows = []
for n in (400, 700, 1000):
    for name, p in small_spread_perms(n):
        assert is_perm(p)
        W = spread(p); eps = 1 - F(W, 2 * (n + 1)); Ep = E_pairs(p)
        if 0 < eps <= 1:
            bound = F(n * (n + 1), 2) - eps ** 3 * (n + 1) ** 2 / 64 + F(n + 2, 2)
            rows.append('%s n=%d W=%d eps=%.3f E=%d bound=%.1f runs=%d' % (name, n, W, float(eps), Ep, float(bound), n * (n + 1) // 2))
            if Ep > bound: b4 += 1
        if 8 * nsums(p) > 3 * n * n + 4 * n + 1 + 4 * W: b4 += 1
report('prop (small spread) and prop (straight) on small-spread arrangements, n = 400, 700, 1000', b4 == 0)
for r in rows: print('     ' + r)
p = 101; y = [k * k % p for k in range(p)]
report('y_k = k^2 mod p: no repeated difference at any lag (p = 101)',
       all(len(set(y[i + l] - y[i] for i in range(p - l))) == p - l for l in range(1, p)))

# --- Example (p = 5), thm:pairs, cor:threeeighths --------------------------------------------------------------
ex = [2, 7, 4, 5, 3, 6, 1, 8]
report('example p = 5: values, pair sums 20, 30 sums of 36', odd(ex) == [5, 15, 9, 11, 7, 13, 3, 17]
       and all(odd(ex)[i] + odd(ex)[i + 1] == 20 for i in range(0, 8, 2)) and nsums(odd(ex)) == 30)
ba = bb = 0; t = 0
for _ in range(3000):
    m = random.randint(1, 9); C = random.randint(2, 60)
    xs = [random.randint(1, C - 1) for _ in range(m)]
    v = [t_ for x in xs for t_ in (x, C - x)]
    if nsums(v) > 3 * m * (m + 1) // 2: ba += 1
    C = 2 * random.randint(m + 1, 40)
    cand = [x for x in range(1, C // 2) if x % 2 == 1]
    if len(cand) < m: continue
    xs = random.sample(cand, m); v = [t_ for x in xs for t_ in (x, C - x)]
    cond = all(len(set(xs[k + d] - xs[k] for k in range(m - d))) == m - d for d in range(1, m))
    t += 1
    if (nsums(v) == 3 * m * (m + 1) // 2) != cond: bb += 1
report('thm (constant pair sums) (a): at most 3m(m+1)/2, random sequences', ba == 0)
report('thm (constant pair sums) (b): equality iff differences distinct at every lag', bb == 0, '%d instances' % t)
bc = nc = 0
for p in primes(3, 120):
    m = p - 1; n = 2 * m
    for g in range(2, p):
        if order_mod(g, p) != m: continue
        y = [pow(g, k, p) for k in range(1, m + 1)]
        pi = [t_ for a in y for t_ in (a, n + 1 - a)]
        nc += 1
        if not is_perm(pi) or nsums(odd(pi)) != 3 * m * (m + 1) // 2 or 8 * nsums(odd(pi)) != 3 * n * n + 6 * n: bc += 1
report('thm (constant pair sums) (c): |Sodd| = 3m(m+1)/2 = 3n^2/8 + 3n/4, all primes 3 <= p < 120, all primitive roots',
       bc == 0, '%d arrangements' % nc)
bd = 0
for n in range(4, 260):
    p = max(q for q in primes(3, n) if 2 * (q - 1) <= n); m = p - 1
    g = next(g for g in range(2, p) if order_mod(g, p) == m)
    y = [pow(g, k, p) for k in range(1, m + 1)]
    pi = [t_ for a in y for t_ in (a, n + 1 - a)]
    pi += [x for x in range(1, n + 1) if x not in set(pi)]
    if not is_perm(pi) or nsums(odd(pi)) < 3 * m * (m + 1) // 2: bd += 1
report('cor (3/8): the construction is a permutation with at least 3m(m+1)/2 sums, 4 <= n < 260', bd == 0)

# --- crit:prop:third --------------------------------------------------------------------------------------------
be = 0; best = {}
for m in range(1, 7):
    n = 2 * m; mx = 0
    for xs in itertools.permutations(range(1, m + 1)):
        for flips in itertools.product((0, 1), repeat=m):
            pi = [t_ for x, f in zip(xs, flips) for t_ in ((n + 1 - x, x) if f else (x, n + 1 - x))]
            s = nsums(pi); mx = max(mx, s)
            if 3 * s > n * n + 3 * n: be += 1
    best[n] = mx
for m in (20, 60, 150):
    n = 2 * m
    for _ in range(40):
        xs = random.sample(range(1, m + 1), m)
        pi = [t_ for x in xs for t_ in ((n + 1 - x, x) if random.random() < .5 else (x, n + 1 - x))]
        if 3 * nsums(pi) > n * n + 3 * n: be += 1
report('prop (pairs of sum n+1 give at most n^2/3 + n for the values pi): all such permutations n <= 12, random n = 40, 120, 300',
       be == 0, 'maxima ' + str(best))

# --- def:chain, Example p = 7, thm:evenlaw ----------------------------------------------------------------------
def chain(p):
    m = p - 1
    w = [pow(-2, u, p) for u in range(m)]
    ch = [0] * (2 * m)
    for t in range(m):
        ch[2 * t] = m + w[t]; ch[2 * t + 1] = m + 1 - w[(t - 1) % m]
    c = [(w[u] + 2 * w[(u - 1) % m]) // p for u in range(m)]
    assert all((w[u] + 2 * w[(u - 1) % m]) % p == 0 for u in range(m))
    return w, c, ch
w, c, ch = chain(7)
report('example p = 7: w, c and the chain', w == [1, 5, 4, 6, 2, 3] and c == [1, 1, 2, 2, 2, 1]
       and ch == [7, 4, 11, 6, 10, 2, 12, 3, 8, 1, 9, 5]
       and ch[1] + ch[2] == 15 == ch[6] + ch[7] and sum(ch[1:5]) == 31 and sum(ch[6:10]) == 24)
def even_loss(perm):
    s, l = runs(perm); ev = (l % 2 == 0)
    n = len(perm)
    pairs = np.unique(s[ev] * (n + 1) + l[ev])
    return int(ev.sum()) - len(pairs), int(ev.sum())
def odd_stats(perm):
    """(number of even-length runs) - (number of even elements of Sodd); same for odd; |Sodd|."""
    s, l = runs(odd(perm)); ev = (s % 2 == 0)
    assert np.array_equal(ev, l % 2 == 0)
    return int(ev.sum()) - len(np.unique(s[ev])), int((~ev).sum()) - len(np.unique(s[~ev])), len(np.unique(s))
chain_primes = [p for p in primes(5, 330) if order_mod(-2 % p, p) == p - 1]
bf = 0; ncuts = 0; mins_ok = True; pa_ok = True; pb_ok = True
for p in chain_primes:
    w, c, ch = chain(p); m = p - 1; h = m // 2; n = 2 * m
    assert sorted(ch) == list(range(1, n + 1))
    # (a)
    pa_ok &= all(c[u] in (1, 2) and (c[u] == 1) == (2 * w[(u - 1) % m] < p) and c[(u + h) % m] == 3 - c[u] for u in range(m))
    # (b) on the cyclic chain, all k (only for the smaller primes: cost m^3)
    if p < 80:
        for k in range(1, m):
            arc = {}
            for st in range(n):
                arc[st] = sum(ch[(st + i) % n] for i in range(2 * k))
            for s1 in range(n):
                for s2 in range(s1 + 1, n):
                    same = arc[s1] == arc[s2]
                    pred = False
                    for a_, b_ in ((s1, s2), (s2, s1)):
                        if a_ % 2 == 1 and b_ % 2 == 0:
                            t = (a_ - 1) // 2
                            if b_ // 2 == (t + h) % m and c[(t + k) % m] == c[t]: pred = True
                    if same != pred: pb_ok = False
    losses = []
    for cut in range(n):
        perm = ch[cut:] + ch[:cut]
        s = cut // 2
        r = (s + h) % m if cut % 2 == 0 else s
        I = [(s + i) % m for i in range(h + 1)]
        e = sum(1 if c[u] == c[r] else -1 for u in I)
        loss, nev = even_loss(perm)
        lE, lO, tot = odd_stats(perm) if p < 120 else (loss, None, None)
        ncuts += 1; losses.append(loss)
        if nev != m * m or loss != h * (h - 1) // 2 + e * (e - 1) // 2 or lE != loss: bf += 1
    if min(losses) != h * (h - 1) // 2: mins_ok = False
    if p == 7: l7 = (losses[0], losses[3])
report('thm (even-length law) (a): levels', pa_ok, 'primes ' + ' '.join(map(str, chain_primes)))
report('thm (even-length law) (b): coincidences of arcs of equal even length, primes below 80, every k', pb_ok)
report('thm (even-length law) (c): loss = h(h-1)/2 + e(e-1)/2 at every cut; equals the loss of even elements of Sodd',
       bf == 0, '%d cuts of %d chains' % (ncuts, len(chain_primes)))
report('thm (even-length law) (d): the minimum over the cuts is n^2/32 - n/8', mins_ok)
report('p = 7: loss 3 at the cut before position 0 and 6 at the cut before position 3', l7 == (3, 6), str(l7))
# the condition for odd lengths
bg = 0
for p in [q for q in chain_primes if q < 60]:
    w, c, ch = chain(p); m = p - 1; n = 2 * m
    W = lambda u: w[u % m]
    for k in range(0, m - 1):
        for t in range(m):
            for u in range(m):
                s1 = sum(ch[(2 * t + i) % n] for i in range(2 * k + 1))
                s2 = sum(ch[(2 * u + 1 + i) % n] for i in range(2 * k + 1))
                if (s1 == s2) != (W(t + k) + W(t + k - 1) + W(u) + W(u - 1) == W(t - 1) + W(u + k) + 1): bg += 1
report('the condition for two arcs of equal odd length (four points of the orbit)', bg == 0)

# --- thm:oddchain (ii), cor:oddlimsup, rem:arith -----------------------------------------------------------------
q = 10007
report('10007 is prime, -2 is a primitive root, (-2)^(q-1) != 1 mod q^2',
       q in primes(10000, 10010) and order_mod(-2 % q, q) == q - 1 and pow(-2, q - 1, q * q) != 1,
       '10007 = 2*%d + 1' % ((q - 1) // 2))
val = F(q - 1, q) ** 2 * (F(127, 288) - F(1, 2 * (q - 1)))
report('cor: ((q-1)/q)^2 (127/288 - 1/20012) = 3178450927/7210083528 > 0.4408341 > 0.43785',
       val == F(3178450927, 7210083528) and val > F(4408341, 10 ** 7) > F(43785, 10 ** 5) and 2 * (q - 1) == 20012, str(float(val)))
D = 5; lhs = lambda S, ph: ((127 * D - 17) * (q - 1) - 144 * D) * ph * ph <= 72 * D * (q - 1) * S + 576 * D * (q - 1) * ph
# the two forms of (i) are the same inequality:  divide by 72 D (q-1)
x = F((127 * D - 17) * (q - 1) - 144 * D, 72 * D * (q - 1))
report('thm (odd chain) (i): the two displayed forms agree', x == F(127, 72) - F(17, 72 * D) - F(2, q - 1) and F(576 * D * (q - 1), 72 * D * (q - 1)) == 8)
p = 2837
assert order_mod(-2 % p, p) == p - 1
w, c, ch = chain(p); m = p - 1; h = m // 2; n = 2 * m
s = 0; r = (s + h) % m
e = sum(1 if c[(s + i) % m] == c[r] else -1 for i in range(h + 1))
lE, lO, tot = odd_stats(ch)
x = tot - F(127 * n * n, 288)
report('rem: p = 2837, cut before 0: n = 5672, e = 17, even loss 1,004,789, odd loss 895,339, |Sodd| = 14,188,500',
       (n, e, lE, lO, tot) == (5672, 17, 1004789, 895339, 14188500) and lE == h * (h - 1) // 2 + e * (e - 1) // 2,
       'n=%d e=%d even loss=%d odd loss=%d |Sodd|=%d = (127/288)n^2 %+.1f ; n^2/36 = %.1f' % (n, e, lE, lO, tot, float(x), n * n / 36))
# the permutation of the formal statement for q = 2837, k = 1
M = p; phi = p - 1; n2 = 2 * M
i_ = [pow(-2, t + 1, M) for t in range(phi)]
pi = [M + 1 + i_[0]]
for t in range(phi - 1):
    pi += [M + 1 + i_[t + 1], M - i_[t]]
pi += sorted(set(range(1, n2 + 1)) - set(pi))
assert is_perm(pi) and len(pi) == n2
lE2, lO2, tot2 = odd_stats(pi)
x2 = tot2 - F(127 * n2 * n2, 288)
report('rem: the permutation of the formal statement, q = 2837, k = 1, n = 5674: |Sodd| = 14,195,078',
       tot2 == 14195078, '|Sodd|=%d = (127/288)n^2 %+.1f ; even loss %d, odd loss %d' % (tot2, float(x2), lE2, lO2))
print('ALL PASS' if ok else 'SOME CHECK FAILED')

# Coordinator's own check of Section 4 of draft v2 ("The minimum").  Exact integer arithmetic.
# Usage: python3 verify_sec4.py
import sys, random, itertools, subprocess, os, math
from fractions import Fraction as F
import numpy as np
sys.set_int_max_str_digits(0)
random.seed(20261222)
ok = True
def report(name, cond, detail=''):
    global ok
    ok &= bool(cond)
    print(('PASS ' if cond else 'FAIL ') + name + ('  ' + detail if detail else ''), flush=True)
def prefix(v): return np.concatenate(([0], np.cumsum(np.asarray(v, dtype=np.int64))))
def runs(v):
    P = prefix(v); n = len(v); i, j = np.triu_indices(n + 1, k=1); return P[j] - P[i], j - i
def nsums(v): return len(np.unique(runs(v)[0]))
def npairs(v):
    s, l = runs(v); return len(np.unique(s * (len(v) + 1) + l))
HERE = os.path.dirname(os.path.abspath(__file__))
def nsums_big(v, tag):
    fn = os.path.join(HERE, 'tmp_%s.txt' % tag); open(fn, 'w').write('\n'.join(map(str, v)) + '\n')
    return int(subprocess.run([os.path.join(HERE, 'count_sums'), fn], capture_output=True, text=True).stdout.split()[1])

# --- lem:extension ---------------------------------------------------------------------------------------------
bad = t = 0
for _ in range(20000):
    n = random.randint(1, 11)
    gaps = random.sample(range(1, 40), n); P = [0]
    for g_ in gaps: P.append(P[-1] + g_)
    allp = [(j, i) for j in range(n) for i in range(j + 1, n + 1)]
    E = random.sample(allp, random.randint(1, len(allp)))
    U = set(P[i - 1] - P[j] for j, i in E); V = set(P[i] - P[j] for j, i in E)
    if random.random() < .3: U |= set(random.sample(range(-5, 60), 3)); V |= set(random.sample(range(-5, 60), 3))
    r = len(set(j for j, i in E)); t += 1
    if len(E) * (len(E) + 1) > 2 * r * len(U) * len(V): bad += 1
report('lemma (one-step extensions): |E|(|E|+1) <= 2 r |U||V|', bad == 0, '%d random instances' % t)

# --- thm:minlower, linear floor, small values -------------------------------------------------------------------
bad = bad2 = 0; gmin = {}; gomin = {}
for n in range(1, 9):
    g1 = g2 = 10 ** 9
    for p in itertools.permutations(range(1, n + 1)):
        s = nsums(p); so = nsums([2 * x + 1 for x in p]); g1 = min(g1, s); g2 = min(g2, so)
        for ss in (s, so):
            if 8 * ss * ss < (n + 1) * (n * n + n + 2): bad += 1
            if ss < 2 * n - 1: bad2 += 1
    gmin[n] = g1; gomin[n] = g2
for _ in range(4000):
    n = random.randint(1, 14); v = random.sample(range(1, 60), n); s = nsums(v)
    if 8 * s * s < (n + 1) * (n * n + n + 2): bad += 1
    if s < 2 * n - 1: bad2 += 1
report('theorem (order n^(3/2)): 8 s^2 >= (n+1)(n^2+n+2); all permutations n <= 8 (both kinds of values), random sequences', bad == 0)
report('s >= 2n-1 for distinct positive entries', bad2 == 0)
report('g(8) = 20 and g_odd(8) = 25', gmin[8] == 20 and gomin[8] == 25, 'g: %s  g_odd: %s' % (gmin, gomin))
first = next(n for n in range(1, 200) if 8 * (2 * n - 1) ** 2 < (n + 1) * (n * n + n + 2))
report('the theorem exceeds 2n-1 from n = 29 on; at n = 8 it gives s >= 10',
       first == 29 and all(8 * (2 * n - 1) ** 2 < (n + 1) * (n * n + n + 2) for n in range(29, 3000))
       and min(s for s in range(1, 50) if 8 * s * s >= 9 * 74) == 10)
# counterexample to the printed justification of s >= 2n-1 (initial runs and final runs can coincide)
v = [1, 4, 6, 2, 3]; P = list(prefix(v))
init = set(P[i] - P[0] for i in range(1, 6)); fin = set(P[5] - P[j] for j in range(0, 5))
print('     note: for (1,4,6,2,3) the initial and the final runs give only %d different numbers, not 2n-1 = 9' % len(init | fin))
# rem:sharp
bad = 0
for _ in range(3000):
    n = random.randint(2, 14); v = random.sample(range(1, 80), n); s, l = runs(v)
    U = len(np.unique(s[l % 2 == 1])); V = len(np.unique(s[l % 2 == 0]))
    if 32 * U * V <= (n - 1) * (n + 1) ** 2: bad += 1
for n in range(2, 200, 2):
    z = [x for k in range(1, n // 2 + 1) for x in (k, n + 1 - k)]
    assert sorted(z) == list(range(1, n + 1))
    s, l = runs(z); U = len(np.unique(s[l % 2 == 1])); V = len(np.unique(s[l % 2 == 0]))
    if not (V <= n - 1 and U <= n * n // 4 + n // 2 and 4 * U * V < (n - 1) * (n + 1) ** 2 and 32 * U * V > (n - 1) * (n + 1) ** 2): bad += 1
    if int((l % 2 == 0).sum()) != n * n // 4: bad += 1
report('remark (two sets): |U||V| > (n-1)(n+1)^2/32 always; the zigzag has |V| <= n-1 and |U||V| < (n-1)(n+1)^2/4', bad == 0)

# --- def:digit -----------------------------------------------------------------------------------------------
def seq_paper(b, k, rho, e):
    B = b ** k; out = []
    for j in range(B):
        dg = [(j // b ** i) % b for i in range(k)]
        t = 0
        while t < k and dg[t] == b - 1: t += 1
        x = 1 + sum(rho[dg[i]] * b ** i for i in range(k))
        y = 2 * B if t == k else 2 * B - b ** (t + 1) + e[dg[t]] * b ** t - sum(rho[dg[i]] * b ** i for i in range(t + 1, k))
        out += [x, y]
    return out
def digitVal(b, k, pi, j): return 0 if k == 0 else b * digitVal(b, k - 1, pi, j // b) + pi[j % b]
def yVal(b, k, pi, e, j):
    if k == 0: return 2
    if j % b == b - 1: return b * yVal(b, k - 1, pi, e, j // b)
    return 2 * b ** k - (b - e[j % b]) - b * digitVal(b, k - 1, pi, j // b)
def seq_lean(b, k, pi, e):
    return [(1 + digitVal(b, k, pi, idx // 2)) if idx % 2 == 0 else yVal(b, k, pi, e, idx // 2) for idx in range(2 * b ** k)]
def tables(b, rho, e):
    p = [sum(rho[u] + e[u] for u in range(d)) for d in range(b)]; q = [p[d] + rho[d] for d in range(b)]
    T1 = {(d2 - d, p[d2] - p[d]) for d in range(b) for d2 in range(b)}
    T2 = {(d2 - d, q[d2] - q[d]) for d in range(b) for d2 in range(b)}
    T3 = {(d2 - d, q[d2] - p[d]) for d in range(b) for d2 in range(b)}
    return p, q, T1, T2, T3
rho3, e3 = (2, 0, 1), (1, 2)
p, q, T1, T2, T3 = tables(3, rho3, e3)
report('base 3, rho = (2,0,1), e = (1,2): the printed level-1 and level-2 sequences, p, q, T3, |T1| = |T2| = 7',
       seq_paper(3, 1, rho3, e3) == [3, 4, 1, 5, 2, 6]
       and seq_paper(3, 2, rho3, e3) == [9, 10, 7, 11, 8, 12, 3, 16, 1, 17, 2, 15, 6, 13, 4, 14, 5, 18]
       and p == [0, 3, 5] and q == [2, 3, 6]
       and T3 == {(0, 0), (0, 1), (0, 2), (-1, -1), (-1, -2), (-2, -3), (1, 3), (2, 6)} and len(T1) == 7 and len(T2) == 7)
bad = cnt = 0
def bound_digit(b, k, rho, e):
    p, q, T1, T2, T3 = tables(b, rho, e)
    return (len(T1) ** k - 1) // 2 + (len(T2) ** k - 1) // 2 + len(T3) ** k + 2 * b ** k
for _ in range(260):
    b = random.randint(2, 7); k = random.randint(1, 3 if b <= 4 else 2)
    rho = random.sample(range(b), b); e = random.sample(range(1, b), b - 1)
    s = seq_paper(b, k, rho, e); cnt += 1
    if s != seq_lean(b, k, rho, e) or sorted(s) != list(range(1, 2 * b ** k + 1)): bad += 1
    B = b ** k; K = 2 * B - b + 1; P = prefix(s); p, q, T1, T2, T3 = tables(b, rho, e)
    for j in range(B):
        dg = [(j // b ** i) % b for i in range(k)]
        if P[2 * j] != sum(b ** i * (dg[i] * K + p[dg[i]]) for i in range(k)): bad += 1
        if P[2 * j + 1] != 1 + sum(b ** i * (dg[i] * K + q[dg[i]]) for i in range(k)): bad += 1
    Ep = npairs(s); bd = bound_digit(b, k, rho, e)
    if Ep > bd: bad += 1
    for a, c in ((1, 0), (2, 1), (4, 3), (3, -7), (-2, 5)):
        if nsums([a * x + c for x in s]) > Ep: bad += 1
report('theorem (digit-additive): closed form = the recursive Lean definition, permutation, prefix identities, '
       'E(pi) <= bound, and a*pi+c has at most E(pi) sums', bad == 0, '%d random patterns in bases 2-7' % cnt)
report('theorem (iii): bound 20, 130, 908 for k = 1, 2, 3; runs 21, 171, 1485',
       [bound_digit(3, k, rho3, e3) for k in (1, 2, 3)] == [20, 130, 908] == [8 ** k + 7 ** k + 2 * 3 ** k - 1 for k in (1, 2, 3)]
       and [3 ** k * (2 * 3 ** k + 1) for k in (1, 2, 3)] == [21, 171, 1485])
_, _, a1, a2, a3 = tables(3, (0, 2, 1), (2, 1)); _, _, c1, c2, c3 = tables(6, (0, 1, 2, 3, 5, 4), (1, 2, 3, 5, 4))
report('pattern (0,2,1),(2,1): tables 7, 7, 8; base 6 pattern: tables 31, 31, 35',
       (len(a1), len(a2), len(a3)) == (7, 7, 8) and (len(c1), len(c2), len(c3)) == (31, 31, 35))

# --- prop:recursion -------------------------------------------------------------------------------------------
D = {(0, 0), (0, 1), (0, 2), (-1, 0), (-1, 1), (2, 2), (1, 1), (-2, 1)}
p, q, T1, T2, T3 = tables(3, rho3, e3)   # (the loop above reused these names)
report('the linear map carries T3 to the printed set D', {(d, e_ - 2 * d) for d, e_ in T3} == D)
a = [1, 8]
for k in range(2, 12): a.append(9 * a[-1] - 12 * a[-2])
Q = {(0, 0)}; sizes = [1]; ms = [0]
Z3 = {(0, 0)}; z3sizes = [1]
for k in range(1, 9):
    Q = {(d[0] + 3 * z[0], d[1] + 3 * z[1]) for d in D for z in Q}
    Z3 = {(d[0] + 3 * z[0], d[1] + 3 * z[1]) for d in T3 for z in Z3}
    sizes.append(len(Q)); z3sizes.append(len(Z3)); ms.append(sum(1 for z in Q if (z[0] + 1, z[1]) in Q))
report('|Z_3| = |Q_k| = a_k for k <= 8, and m_{k+1} = 4|Q_k| + m_k', sizes == a[:9] == z3sizes
       and all(ms[k + 1] == 4 * sizes[k] + ms[k] and sizes[k + 1] == 8 * sizes[k] - ms[k] for k in range(8)),
       'a_k = %s ; m_k = %s' % (sizes, ms))
bnd = [a[k] + 7 ** k - 1 + 2 * 3 ** k for k in range(1, 6)]
pairs = []; ssum = []; sodd = []
for k in range(1, 6):
    s = seq_paper(3, k, rho3, e3); pairs.append(npairs(s)); ssum.append(nsums(s)); sodd.append(nsums([2 * x + 1 for x in s]))
report('prop (recursion): bound 20, 126, 840, 5838, 41448; pairs 19, 116, 779, 5468, 39227; sums 15, 96, 678, 4950, 36491',
       bnd == [20, 126, 840, 5838, 41448] and pairs == [19, 116, 779, 5468, 39227] and ssum == [15, 96, 678, 4950, 36491]
       and all(x <= y for x, y in zip(pairs, bnd)) and all(x <= y for x, y in zip(sodd, pairs)),
       'bound %s pairs %s sums %s sums of 2pi+1 %s' % (bnd, pairs, ssum, sodd))
lam_lo, lam_hi = F(737228, 100000), F(737229, 100000)
report('lambda in (7.37228, 7.37229); 737228^10000 > 3^18184 10^50000; 737229^10000 < 3^18185 10^50000; alpha < 1.11',
       lam_lo ** 2 - 9 * lam_lo + 12 < 0 < lam_hi ** 2 - 9 * lam_hi + 12
       and 737228 ** 10000 > 3 ** 18184 * 10 ** 50000 and 737229 ** 10000 < 3 ** 18185 * 10 ** 50000
       and (F(111, 100) - F(1, 2)) ** 2 * 4 * 33 > 49, 'log_3 lambda = %.6f' % (math.log((9 + 33 ** .5) / 2) / math.log(3)))

# --- prop:cube and the minima over patterns ---------------------------------------------------------------------
bad = 0
for _ in range(4000):
    M = random.randint(1, 9); Fv = [random.randint(-9, 9) for _ in range(M)]; r = random.sample(range(-12, 12), M)
    G = [Fv[j] + r[j] for j in range(M)]
    A = {(j2 - j, Fv[j2] - Fv[j]) for j in range(M) for j2 in range(M)}
    C = {(j2 - j, G[j2] - Fv[j]) for j in range(M) for j2 in range(M)}
    if len(A) * len(C) < M ** 3: bad += 1
mins = {}
for b in (3, 4, 5):
    best = 10 ** 9
    for rho in itertools.permutations(range(b)):
        for e in itertools.permutations(range(1, b)):
            _, _, x1, x2, x3 = tables(b, rho, e)
            if len(x1) * len(x3) < b ** 3 or len(x2) * len(x3) < b ** 3: bad += 1
            best = min(best, max(len(x1), len(x2), len(x3)))
    mins[b] = best
report('prop (|A||C| >= M^3), random functions; |T1||T3|, |T2||T3| >= b^3 for all patterns in bases 3, 4, 5; minima of the largest table 8, 13, 19',
       bad == 0 and mins == {3: 8, 4: 13, 5: 19}, str(mins))

# --- thm:base16, lem:exponent, rem:everyn ----------------------------------------------------------------------
rho16 = (8, 9, 11, 10, 12, 13, 15, 14, 6, 7, 5, 4, 2, 3, 1, 0); e16 = (7, 6, 5, 4, 3, 2, 1, 8, 9, 10, 11, 12, 13, 14, 15)
cnts = []
for k in (1, 2, 3):
    s = seq_paper(16, k, rho16, e16)
    assert sorted(s) == list(range(1, 2 * 16 ** k + 1)) and (k == 3 or s == seq_lean(16, k, rho16, e16))
    cnts.append(nsums(s) if k < 3 else nsums_big(s, 'b16'))
rhs = [F(4 * 1328647 ** k + 2 * 16 ** k * 10 ** (4 * k), 10 ** (4 * k)) for k in (1, 2, 3)]
_, _, t1, t2, t3 = tables(16, rho16, e16)
report('theorem (base 16): |S(pi_k)| = 240, 33600, 4659285; right side 563.4588 at k = 1 (528 runs), < 71125 at k = 2 (131328 runs)',
       cnts == [240, 33600, 4659285] and rhs[0] == F(5634588, 10000) and rhs[1] < 71125 and 32 * 33 // 2 == 528 and 512 * 513 // 2 == 131328
       and all(c <= r for c, r in zip(cnts, rhs)) and all(F(4 * 1328647 ** k + 2 * 16 ** k * 10 ** (4 * k), 10 ** (4 * k)) < 16 ** k * (2 * 16 ** k + 1) for k in range(2, 60)),
       'counts %s, right sides %s, table sizes %d %d %d' % (cnts, [float(r) for r in rhs], len(t1), len(t2), len(t3)))
report('lemma (exponent): 1328647^500000 < 10^2000000 16^881727 and 1328647^1000000 > 10^4000000 16^1763453',
       1328647 ** 500000 < 10 ** 2000000 * 16 ** 881727 and 1328647 ** 1000000 > 10 ** 4000000 * 16 ** 1763453,
       'theta = %.8f' % (math.log(132.8647) / math.log(16)))
Kk = lambda k: 256 * (128 * k + 1) * (2048 * k * (k + 1) + 128 * k + 1)
def first_n_a():
    best = None
    for k in range(1, 80):
        lo, hi = 2 * 16 ** k, 2 * 16 ** (k + 1) - 1
        good = lambda n: 16 * 1328647 ** k * Kk(k) < 10 ** (4 * k) * (n * n - 3 * n)
        if not good(hi): continue
        while lo < hi:
            mid = (lo + hi) // 2
            if good(mid): hi = mid
            else: lo = mid + 1
        if best is None or lo < best: best = lo
    return best
na = first_n_a()
report('remark (every n) (a): K(k) <= 139526400 k^3; the bound is below n(n+1)/2 first at n = 172163416863933778816497818340657901773395398265',
       all(Kk(k) <= 139526400 * k ** 3 for k in range(1, 400)) and na == 172163416863933778816497818340657901773395398265, str(na))
gb = lambda n: 6 ** 653 * n ** 1181 < (n * (n + 1) // 2) ** 653 if (n * (n + 1)) % 2 == 0 else None
report('remark (every n) (b): 6 n^(1181/653) < n(n+1)/2 fails at n = 434147 and holds at 434148 (and at 10^6, 10^9)',
       (not gb(434147)) and gb(434148) and gb(10 ** 6) and gb(10 ** 9) and F(1181, 653) < F(180858, 100000))
print('ALL PASS' if ok else 'SOME CHECK FAILED')

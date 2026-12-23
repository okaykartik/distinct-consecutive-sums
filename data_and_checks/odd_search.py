#!/usr/bin/env python3
"""odd_search.py -- driver for odd_search.c, and exact checks of the small cases of the odd problem.

Part (a): reads the file of perfect arrangements (all run sums of 2*pi+1 distinct), re-verifies EVERY line
          with Python integers, and tabulates the drift spread W = max - min of d(k) = 2 P_k - k(n+1), k = 0..n.
          W <= n+1 is the "frozen" case: no two runs of different lengths can collide in the reading 2v+1.
Part (b): simulated annealing (odd_search.c) for the readings 2v+1 and 3v+1 from random, open-chain,
          half-orbit and arithmetic-progression starts.  Every reported count is recounted here with an
          independent Python-integer implementation; a mismatch aborts.
Deterministic: fixed seeds, fixed numbers of moves.

Usage: python3 odd_search.py /path/to/odd_search_binary /path/to/odd_perfect.txt [quick]
       (needs numpy, and readings.py in the same directory)
Output: text on stdout (kept as odd_search.log).
"""
import sys, os, math, subprocess, random
from fractions import Fraction
from concurrent.futures import ThreadPoolExecutor
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import readings as R

BIN = sys.argv[1]; PERFECT = sys.argv[2]; QUICK = len(sys.argv) > 3

def count(perm, A=2, B=1):
    """exact number of distinct values A*sum + B*length over all runs (Python integers)."""
    n = len(perm); P = [0]
    for x in perm: P.append(P[-1] + x)
    return len({A * (P[k] - P[a]) + B * (k - a) for a in range(n) for k in range(a + 1, n + 1)})
def count_np(perm, A=2, B=1):
    n = len(perm); P = np.zeros(n + 1, dtype=np.int64); P[1:] = np.cumsum(perm)
    V = A * (P[None, :] - P[:, None]) + B * (np.arange(n + 1)[None, :] - np.arange(n + 1)[:, None])
    return len(np.unique(V[np.triu_indices(n + 1, 1)]))
def same_length_count(perm):
    n = len(perm); P = [0]
    for x in perm: P.append(P[-1] + x)
    return sum(len({P[a + L] - P[a] for a in range(n - L + 1)}) for L in range(1, n + 1))
def drift(perm):
    n = len(perm); d = [0]; P = 0
    for k, x in enumerate(perm, 1):
        P += x; d.append(2 * P - k * (n + 1))
    return max(d) - min(d)
def T(n): return n * (n + 1) // 2

# ------------------------------------------------------------------ part (a)
print("# odd_search.log -- produced by odd_search.py (driver) and odd_search.c (annealer); all counts exact integers")
print("# ---- (a) perfect arrangements of the odd problem: every line of odd_perfect.txt re-verified ----")
print("# n  lines  all_perfect  frozen(W<=n+1)  minW  medianW  maxW   (n-1 <= W always; frozen window is n-1..n+1)")
byn = {}
for line in open(PERFECT):
    if line.startswith('#') or ':' not in line: continue
    head, body = line.split(':'); n, t = map(int, head.split()); perm = list(map(int, body.split()))
    assert len(perm) == n and sorted(perm) == list(range(1, n + 1)) and t == T(n)
    ok = count(perm) == T(n)
    byn.setdefault(n, []).append((ok, drift(perm), perm))
tot = 0; totfrozen = 0
for n in sorted(byn):
    rows = byn[n]; Ws = sorted(w for _, w, _ in rows); fr = sum(1 for w in Ws if w <= n + 1)
    tot += len(rows); totfrozen += fr
    print(f"{n:2d} {len(rows):5d}  {all(ok for ok, _, _ in rows)!s:5}  {fr:5d}  {Ws[0]:4d} {Ws[len(Ws)//2]:4d} {Ws[-1]:4d}")
print(f"# total lines {tot}, every one perfect: {all(ok for n in byn for ok, _, _ in byn[n])}; frozen (W <= n+1): {totfrozen}")
for n in (16, 17, 18, 19, 20):
    for ok, w, perm in byn[n]:
        if n >= 19 or (ok, w, perm) == byn[n][0]:
            print(f"#   n={n} W={w} (n+1={n+1}) W/(n+1)={w/(n+1):.3f} : {' '.join(map(str, perm))}")
# the n = 21 arrangement with one repeat, from odd_perfect.log
p21 = [(x - 1) // 2 for x in [3,5,37,9,17,27,25,13,35,21,41,19,15,43,31,33,39,11,29,7,23]]
print(f"# n=21 (log's one-repeat arrangement): count {count(p21)} of {T(21)}, W={drift(p21)} (n+1=22)")
sys.stdout.flush()

# ------------------------------------------------------------------ part (b)
def primes_desc(lim): return [p for p in range(lim, 2, -1) if R.is_prime(p)]
def chain_below(n):          # open chain at the largest size 2q <= n, the missing values n0+1..n appended
    for q in primes_desc(n // 2):
        try: c = R.open_chain(q)
        except AssertionError: continue
        if sorted(c) == list(range(1, 2 * q + 1)): return c + list(range(2 * q + 1, n + 1)), 2 * q
    return None, None
def chain_above(n):          # open chain at the smallest size 2q >= n, entries larger than n deleted
    q = (n + 1) // 2
    while True:
        if R.is_prime(q):
            try:
                c = R.open_chain(q)
                if sorted(c) == list(range(1, 2 * q + 1)): return [x for x in c if x <= n], 2 * q
            except AssertionError: pass
        q += 1
def half_below(n):           # half-orbit at the largest prime p <= n (g = -2), p+1..n appended
    for p in primes_desc(n):
        h = R.half_orbit(p)
        if sorted(h) == list(range(1, p + 1)): return h + list(range(p + 1, n + 1)), p
    return None, None
def best_ap(n, A, B):        # pi(i) = ((a + d*i) mod n) + 1, best over d coprime to n (d <= n/2) and all a
    best = (-1, None)
    for d in range(1, n // 2 + 1):
        if math.gcd(d, n) != 1: continue
        for a in range(n):
            perm = [((a + d * i) % n) + 1 for i in range(n)]
            c = count_np(perm, A, B)
            if c > best[0]: best = (c, perm, a, d)
    return best
def natural(n):              # the designs at their own sizes nearest to n, not annealed (for comparison)
    out = []
    c, n0 = chain_below(n)
    if c: cc = c[:n0]; out.append(("open_chain", n0, count(cc), drift(cc)))
    c, n1 = chain_above(n); cc = R.open_chain(n1 // 2); out.append(("open_chain", n1, count(cc), drift(cc)))
    h, p = half_below(n)
    if h: hh = h[:p]; out.append(("half_orbit", p, count(hh), drift(hh)))
    return out

MOVES = {30: 4000000, 40: 4000000, 60: 3000000, 80: 2000000, 120: 1000000, 160: 500000, 240: 300000}
if QUICK: MOVES = {k: v // 20 for k, v in MOVES.items()}

def run(job):
    label, n, A, B, perm, moves, T0, T1, seed = job
    out = subprocess.run([BIN, str(n), str(A), str(B), str(moves), str(T0), str(T1), "0.25", str(seed), label],
                         input=' '.join(map(str, perm)), capture_output=True, text=True, check=True).stdout.strip()
    head, body = out.split(' : '); best_perm = list(map(int, body.split()))
    f = dict(x.split('=') for x in head.split()[2:])
    c = count(best_perm, A, B)
    assert c == int(f['best']) and sorted(best_perm) == list(range(1, n + 1)), "recount mismatch"
    assert int(f['start']) == count(perm, A, B)
    return dict(label=label, n=n, A=A, B=B, start=int(f['start']), best=c, W=drift(best_perm), W0=drift(perm),
                E=same_length_count(best_perm), perm=best_perm, moves=moves)

jobs = []; info = {}
def add_jobs(n, A, B, nrand):
    m = MOVES[n]
    for s in range(1, nrand + 1): jobs.append((f"random{s}", n, A, B, R.rand_perm(n, s), m, 1.0, 0.05, s))
    c, n0 = chain_below(n)
    if c: jobs.append((f"chain{n0}+tail", n, A, B, c, m, 0.3, 0.03, 11))
    c, n1 = chain_above(n); jobs.append((f"chain{n1}cut", n, A, B, c, m, 0.3, 0.03, 12))
    h, p = half_below(n)
    if h: jobs.append((f"half{p}+tail", n, A, B, h, m, 0.3, 0.03, 13))
    b = best_ap(n, A, B); jobs.append((f"ap(a={b[2]},d={b[3]})", n, A, B, b[1], m, 0.3, 0.03, 14))
    p = primes_desc(n)[0]
    if p != n:               # the best arithmetic progression modulo the largest prime p <= n, p+1..n appended
        b = best_ap(p, A, B); jobs.append((f"ap{p}(a={b[2]},d={b[3]})+tail", n, A, B, b[1] + list(range(p + 1, n + 1)), m, 0.3, 0.03, 15))
SIZES = [30, 40, 60, 80, 120, 160, 240]
for n in SIZES: add_jobs(n, 2, 1, 3)
for n in (60, 120): add_jobs(n, 3, 1, 2)
with ThreadPoolExecutor(max_workers=4) as ex: results = list(ex.map(run, jobs))

c0 = Fraction(17, 288)
def table(A, B, sizes):
    print(f"# ---- (b) annealing, reading {A}v+{B}: seeds, exact counts (recounted in Python) ----")
    print("# n  seed                 start_count  best_count  loss=T-best  loss/n^2   W(start)  W(best)  W(best)/n  E(best)=same-length count  cross-length loss")
    summary = []
    for n in sizes:
        rs = [r for r in results if r['n'] == n and r['A'] == A]
        for r in rs:
            loss = T(n) - r['best']
            print(f"{n:4d} {r['label']:26s} {r['start']:8d} {r['best']:8d} {loss:7d}  {loss/n/n:.5f}  {r['W0']:7d} {r['W']:7d}  {r['W']/n:6.3f}  {r['E']:8d}  {r['E']-r['best']:6d}")
        b = max(rs, key=lambda r: r['best']); summary.append((n, b))
    print(f"# best per n, reading {A}v+{B}:   n  T=n(n+1)/2  best  loss  loss/n^2  (17/288)n^2  loss/((17/288)n^2)  W/n  seed")
    for n, b in summary:
        loss = T(n) - b['best']
        print(f"#BEST {A}v+{B} {n:4d} {T(n):6d} {b['best']:6d} {loss:5d}  {loss/n/n:.5f}  {float(c0*n*n):8.1f}  {loss/float(c0*n*n):.3f}  {b['W']/n:6.3f}  {b['label']}")
    for n, b in summary:
        print(f"#PERM {A}v+{B} n={n} best={b['best']} : {' '.join(map(str, b['perm']))}")
    return summary
s2 = table(2, 1, SIZES)
print("# increments between consecutive sizes of the best loss found: (L(n2)-L(n1))/(n2^2-n1^2)   [17/288 = %.5f]" % float(c0))
for (n1, b1), (n2, b2) in zip(s2, s2[1:]):
    L1 = T(n1) - b1['best']; L2 = T(n2) - b2['best']
    print(f"#INC {n1}->{n2}: {(L2-L1)/(n2*n2-n1*n1):.5f}")
s3 = table(3, 1, [60, 120])
print("# ---- arithmetic progressions pi(i) = (d*i mod p)+1 at primes p, reading 2v+1, best d (a = 0 only), not annealed ----")
print("# p  best d  count  loss  loss/p^2   [17/288 = %.5f]" % float(c0))
for p in ([61, 127] if QUICK else [61, 101, 127, 199, 251, 401, 503, 797, 997]):
    bc, bd = max((count_np([(d * i) % p + 1 for i in range(p)]), d) for d in range(1, p // 2 + 1))
    print(f"#AP {p} {bd} {bc} {T(p)-bc} {(T(p)-bc)/p/p:.5f}")
    sys.stdout.flush()
print("# ---- the chain designs at their own sizes near each n (not annealed), reading 2v+1 ----")
print("# design  size  count  loss  loss/size^2  W  W/size")
for n in SIZES:
    for name, sz, c, w in natural(n):
        print(f"#NAT near {n}: {name} {sz} {c} {T(sz)-c} {(T(sz)-c)/sz/sz:.5f} {w} {w/sz:.3f}")

#!/usr/bin/env python3
"""readings_table.py -- reproducible exact counts of distinct consecutive sums in affine readings.

Reading (A,B), gcd(A,B)=1: entries A*pi(i)+B; a run of length L with plain sum s has value A*s+B*L.
(1,0) is Erdos #34; (2,1) is the odd variant (entries 3,5,...,2n+1).

For each design, size and reading this prints EXACT INTEGERS (and their quotient by n^2):
  S      = number of distinct run values in the reading
  E      = sum over L of the number of distinct plain sums of runs of length L (reading-independent)
  same   = n(n+1)/2 - E          same-length loss, split by parity of L (reading-independent)
  cross  = E - S                 cross-length loss, split by parity of L (see convention below)
  W      = max delta - min delta, delta(k) = 2*P_k - k*(n+1), P_k = prefix sums (k = 0..n)
  profile= loss per bin of L/n (10 bins), for the same-length loss and for the cross-length loss
Convention for attributing a cross-length loss to a length: inside one class of runs with equal value,
the shortest length present is kept and every further distinct length present counts one loss at that
length. (Sum over classes of (#distinct lengths - 1) = E - S, exactly.)

Everything is a count at the stated n. Nothing printed here is a limit. The 1/n and n^(-1/2) fits at
the end are fits, labelled as such.

Usage:  python3 readings_table.py            (default sizes, about 3 minutes)
        python3 readings_table.py --quick    (three sizes, under a minute)
Deterministic: seeds 1..5 for the random permutations; no other randomness except the validation
(seed 20261222).
"""
import sys, os, time, math, random
sys.dont_write_bytecode = True
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import readings as R

READINGS = [(1, 0), (2, 1), (3, 1), (4, 1), (4, 3), (5, 1), (6, 1), (6, 17), (8, 1), (12, 1)]
BINS = 10
T0 = time.time()


def name(AB):
    A, B = AB
    return ("v" if A == 1 else "%dv" % A) + ("" if B == 0 else "+%d" % B)


# ----------------------------------------------------------------------------- exact counter
def full(perm, readings, bins=BINS):
    """Exact integer statistics. Independent of readings.analyze (single-key sort instead of lexsort)."""
    n = len(perm)
    assert sorted(perm) == list(range(1, n + 1))
    P = np.zeros(n + 1, dtype=np.int64)
    P[1:] = np.cumsum(np.array(perm, dtype=np.int64))
    delta = 2 * P - np.arange(n + 1, dtype=np.int64) * (n + 1)
    W = int(delta.max() - delta.min())
    N = n * (n + 1) // 2
    S = np.empty(N, dtype=np.int64)
    Lv = np.empty(N, dtype=np.int64)
    hi = np.zeros(n + 1, dtype=np.int64)   # max over runs of length L of Delta = 2s - L(n+1)
    lo = np.zeros(n + 1, dtype=np.int64)
    pos = 0
    for L in range(1, n + 1):
        s = P[L:] - P[:-L]
        m = n - L + 1
        S[pos:pos + m] = s
        Lv[pos:pos + m] = L
        hi[L] = 2 * int(s.max()) - L * (n + 1)
        lo[L] = 2 * int(s.min()) - L * (n + 1)
        pos += m
    assert pos == N
    binof = np.minimum((np.arange(n + 1, dtype=np.int64) * bins) // n, bins - 1)
    out = dict(n=n, N=N, W=W)
    # same-length: distinct (L, s) pairs
    K = int(S.max()) + 1
    key = Lv * K + S
    key.sort()
    dup = np.zeros(N, dtype=bool)
    dup[1:] = key[1:] == key[:-1]
    ls = key // K
    E = N - int(dup.sum())
    out['E'] = E
    out['same'] = N - E
    out['same_even'] = int((dup & (ls % 2 == 0)).sum())
    out['same_odd'] = int((dup & (ls % 2 == 1)).sum())
    out['same_prof'] = np.bincount(binof[ls[dup]], minlength=bins).astype(np.int64)
    for (A, B) in readings:
        assert math.gcd(A, B) == 1
        v = A * S + B * Lv
        key = v * (n + 1) + Lv           # 1 <= L <= n < n+1, so the pair (v, L) is recovered exactly
        key.sort()
        vs = key // (n + 1)
        ls = key - vs * (n + 1)
        samev = np.zeros(N, dtype=bool)
        samev[1:] = vs[1:] == vs[:-1]
        samevl = np.zeros(N, dtype=bool)
        samevl[1:] = key[1:] == key[:-1]
        cross = samev & ~samevl          # new length inside a value class, not the first of the class
        cnt = N - int(samev.sum())
        ncross = int(cross.sum())
        assert ncross == E - cnt, (ncross, E, cnt)
        M = A * (n + 1) + 2 * B
        # refined sufficient test: a collision of lengths L and L+A*k (k>=1) needs
        # Delta - Delta' = k*M with Delta a length-L difference and Delta' a length-(L+Ak) difference
        refined = True
        k = 1
        while A * k <= n - 1:
            d = hi[1:n + 1 - A * k] - lo[1 + A * k:n + 1]
            if int(d.max()) >= k * M:
                refined = False
                break
            k += 1
        out[(A, B)] = dict(S=cnt, cross=ncross,
                           cross_even=int((cross & (ls % 2 == 0)).sum()),
                           cross_odd=int((cross & (ls % 2 == 1)).sum()),
                           cross_prof=np.bincount(binof[ls[cross]], minlength=bins).astype(np.int64),
                           M=M, freeze=(2 * W < M), refined=refined)
    return out


# ----------------------------------------------------------------------------- naive reference
def naive(perm, readings, bins=BINS):
    n = len(perm)
    runs = []
    for i in range(n):
        s = 0
        for j in range(i, n):
            s += perm[j]
            runs.append((j - i + 1, s))
    N = len(runs)
    E = len(set(runs))
    P = [0]
    for x in perm:
        P.append(P[-1] + x)
    d = [2 * P[k] - k * (n + 1) for k in range(n + 1)]
    out = dict(n=n, N=N, E=E, W=max(d) - min(d))
    bylen = {}
    for (L, s) in runs:
        bylen.setdefault(L, []).append(s)
    out['same_even'] = sum(len(v) - len(set(v)) for L, v in bylen.items() if L % 2 == 0)
    out['same_odd'] = sum(len(v) - len(set(v)) for L, v in bylen.items() if L % 2 == 1)
    for (A, B) in readings:
        cls = {}
        for (L, s) in runs:
            cls.setdefault(A * s + B * L, []).append(L)
        ce = co = le = lo_ = 0
        for val, Ls in cls.items():
            Ls.sort()
            for L in sorted(set(Ls))[1:]:
                if L % 2 == 0: ce += 1
                else: co += 1
            for L in Ls[1:]:               # readings.py convention: every run after the first of the class
                if L % 2 == 0: le += 1
                else: lo_ += 1
        out[(A, B)] = dict(S=len(cls), cross_even=ce, cross_odd=co, loss_even=le, loss_odd=lo_)
    return out


def validate(cases=200, seed=20261222):
    rng = random.Random(seed)
    small = []
    for q in (5, 7, 13, 23):                       # -2 is a primitive root for these
        small.append(('open_chain q=%d' % q, R.open_chain(q)))
        small.append(('half_orbit p=%d' % q, R.half_orbit(q)))
    for p in (5, 7, 11, 13, 17, 19):
        small.append(('welch p=%d' % p, R.welch(p)))
        small.append(('welch_pairs p=%d' % p, R.welch_pairs(p)))
    small.append(('identity 17', R.identity(17)))
    small.append(('snake 18', R.snake(18)))
    tests = list(small)
    while len(tests) < cases:
        n = rng.randint(1, 40)
        a = list(range(1, n + 1))
        rng.shuffle(a)
        tests.append(('random n=%d' % n, a))
    bad_mine = bad_lib = 0
    checks = 0
    for label, perm in tests:
        n = len(perm)
        nv = naive(perm, READINGS)
        mine = full(perm, READINGS)
        lib = R.analyze(perm, READINGS)
        ok = (mine['E'] == nv['E'] and mine['W'] == nv['W'] and mine['N'] == nv['N']
              and mine['same_even'] == nv['same_even'] and mine['same_odd'] == nv['same_odd'])
        okl = (round(lib['E'] * n * n) == nv['E'] and round(lib['same_loss'] * n * n) == nv['N'] - nv['E'])
        for AB in READINGS:
            checks += 1
            m, r, l = mine[AB], nv[AB], lib[AB]
            ok = ok and m['S'] == r['S'] and m['cross_even'] == r['cross_even'] and m['cross_odd'] == r['cross_odd'] \
                and m['cross'] == nv['E'] - r['S'] and int(m['cross_prof'].sum()) == m['cross']
            okl = okl and round(l['c'] * n * n) == r['S'] and round(l['cross'] * n * n) == nv['E'] - r['S'] \
                and round(l['lossE'] * n * n) == r['loss_even'] and round(l['lossO'] * n * n) == r['loss_odd'] \
                and round(float(l['prof'].sum()) * n * n) == nv['N'] - r['S']
        if not ok:
            bad_mine += 1; print("  MISMATCH (readings_table.full):", label)
        if not okl:
            bad_lib += 1; print("  MISMATCH (readings.analyze):", label)
    print("VALIDATION against a naive set-based O(n^2) count: %d permutations (n <= 40; %d structured, %d random),"
          % (len(tests), len(small), len(tests) - len(small)))
    print("  %d (permutation, reading) pairs. readings_table.full: %d mismatches. readings.analyze: %d mismatches."
          % (checks, bad_mine, bad_lib))
    assert bad_mine == 0 and bad_lib == 0
    return len(tests), checks


# ----------------------------------------------------------------------------- designs
def primes_with_minus2(target):
    """smallest prime p >= target with -2 a primitive root mod p"""
    p = target
    while not (R.is_prime(p) and R.is_primroot(p - 2, p)):
        p += 1
    return p


def fmt(x, n):  # count / n^2 to 6 decimals, rounded to nearest (the integer beside it is the exact datum)
    return "%.6f" % (x / (n * n))


def report(label, perm, readings=READINGS, verbose=True):
    r = full(perm, readings)
    n = r['n']
    print("\n### %s   n = %d   runs N = n(n+1)/2 = %d" % (label, n, r['N']))
    print("  E = %d (E/n^2 = %s)   same-length loss = %d (%s): even L %d (%s), odd L %d (%s)"
          % (r['E'], fmt(r['E'], n), r['same'], fmt(r['same'], n), r['same_even'], fmt(r['same_even'], n),
             r['same_odd'], fmt(r['same_odd'], n)))
    print("  W = %d   W/n = %.4f   (2W = %d)" % (r['W'], r['W'] / n, 2 * r['W']))
    print("  same-length loss by bin of L/n (count): " + " ".join(str(int(x)) for x in r['same_prof']))
    print("  %-7s %12s %9s %10s %9s %10s %10s  %-6s %-7s  cross loss by bin of L/n (count)"
          % ("reading", "S", "S/n^2", "cross", "cross/n2", "cross evL", "cross odL", "2W<M", "refined"))
    for AB in readings:
        d = r[AB]
        print("  %-7s %12d %9s %10d %9s %10d %10d  %-6s %-7s  %s"
              % (name(AB), d['S'], fmt(d['S'], n), d['cross'], fmt(d['cross'], n), d['cross_even'], d['cross_odd'],
                 "yes" if d['freeze'] else "no", "yes" if d['refined'] else "no",
                 " ".join(str(int(x)) for x in d['cross_prof'])))
    sys.stdout.flush()
    return r


def fit(ns, ys, power):
    """least squares y = c + a * n^(-power); returns (c, a, rms residual)"""
    x = np.array([float(n) ** (-power) for n in ns])
    y = np.array(ys, dtype=float)
    Am = np.vstack([np.ones_like(x), x]).T
    sol, *_ = np.linalg.lstsq(Am, y, rcond=None)
    res = y - Am @ sol
    return float(sol[0]), float(sol[1]), float(np.sqrt((res ** 2).mean()))


def fitline(tag, ns, ys, target=None):
    c1, a1, r1 = fit(ns, ys, 1.0)
    c2, a2, r2 = fit(ns, ys, 0.5)
    last2 = (ys[-1] * ns[-1] - ys[-2] * ns[-2]) / (ns[-1] - ns[-2])   # two-point 1/n extrapolation, last two sizes
    s = "  %-34s last %.6f | 1/n fit %.6f (rms %.1e) | n^-1/2 fit %.6f (rms %.1e) | last-two 1/n %.6f" \
        % (tag, ys[-1], c1, r1, c2, r2, last2)
    if target is not None:
        s += " | claimed %s = %.6f" % (target, float(target))
    print(s)
    return c1, c2, last2


def main():
    quick = '--quick' in sys.argv
    print("readings_table.py   python %s   numpy %s   mode: %s" % (sys.version.split()[0], np.__version__,
                                                                 "quick" if quick else "default"))
    print("All integers below are exact counts at the stated n. Quotients by n^2 are rounded to nearest at 6")
    print("decimals for display only; they are not limits and not bounds.\n")
    validate()

    tq = [175, 350, 700] if quick else [175, 350, 700, 1400, 2800]
    tp = [350, 700, 1400] if quick else [350, 700, 1400, 2800, 5600]
    rn = [350, 700, 1400] if quick else [350, 700, 1400, 2800]
    qs = [primes_with_minus2(t) for t in tq]      # open chain n = 2q ; Welch pairs n = 2(q-1)
    ps = [primes_with_minus2(t) for t in tp]      # half-orbit n = p ; Welch n = p-1
    print("\nprimes q with -2 a primitive root (open chain, n = 2q; Welch pairs use the same q, n = 2(q-1)):", qs)
    print("primes p with -2 a primitive root (half-orbit, n = p; Welch uses the same p, n = p-1):", ps)

    res = {}
    print("\n" + "=" * 100 + "\nDESIGN 1: open chain (unit-part chain, g = -2), n = 2q\n" + "=" * 100)
    res['open'] = [report("open chain q = %d" % q, R.open_chain(q)) for q in qs]
    print("\n" + "=" * 100 + "\nDESIGN 2: half-orbit antipodal chain (g = -2, delay 1), n = p\n" + "=" * 100)
    res['half'] = [report("half-orbit p = %d" % p, R.half_orbit(p)) for p in ps]
    print("\n" + "=" * 100 + "\nDESIGN 3: Welch pairs y, n+1-y (y = g^i mod q), n = 2(q-1)\n" + "=" * 100)
    res['wp'] = [report("Welch pairs q = %d (g = %d)" % (q, R.primroot(q)), R.welch_pairs(q)) for q in qs]
    print("\n" + "=" * 100 + "\nDESIGN 4: Welch permutation g^i mod p (least primitive root g), n = p-1\n" + "=" * 100)
    res['welch'] = [report("Welch p = %d (g = %d)" % (p, R.primroot(p)), R.welch(p)) for p in ps]
    print("\n" + "=" * 100 + "\nDESIGN 5: uniformly random permutation, seeds 1..5 (random.Random(seed).shuffle)\n" + "=" * 100)
    res['rand'] = []
    for n in rn:
        rr = []
        for seed in range(1, 6):
            rr.append(report("random n = %d seed = %d" % (n, seed), R.rand_perm(n, seed)) if seed == 1
                      else full(R.rand_perm(n, seed), READINGS))
        res['rand'].append(rr)
        print("\n  random n = %d, five seeds: exact S per seed, mean and sample s.d. of S/n^2, model, mean - model" % n)
        print("  model(A) = (A/2)(1 - (A/2)(1 - exp(-2/A)))  [heuristic Poisson occupancy; proved only for A = 1 (Konieczny)]")
        for AB in READINGS:
            c = [r[AB]['S'] for r in rr]
            x = np.array(c) / n ** 2
            print("  %-7s S = %s  mean %.6f sd %.6f  model %.6f  mean-model %+.6f"
                  % (name(AB), c, x.mean(), x.std(ddof=1), R.rand_model(AB[0]), x.mean() - R.rand_model(AB[0])))
        e = np.array([r['E'] for r in rr]) / n ** 2
        w = np.array([r['W'] for r in rr]) / n
        print("  E/n^2 mean %.6f sd %.6f ; (1/2 - E/n^2)*sqrt(n) = %.4f ; W/n mean %.3f ; W/n^1.5 mean %.4f"
              % (e.mean(), e.std(ddof=1), (0.5 - e.mean()) * math.sqrt(n), w.mean(), w.mean() / math.sqrt(n)))
        sys.stdout.flush()

    # ------------------------------------------------------------------ analysis 1: convergence
    print("\n" + "=" * 100 + "\nANALYSIS 1: convergence in n. FITS, NOT VALUES. 'rms' = rms residual of the fit over the sizes.\n" + "=" * 100)
    F = Fraction
    oc = res['open']; ns = [r['n'] for r in oc]
    print("open chain, sizes n =", ns)
    fitline("S/n^2 in 2v+1", ns, [r[(2, 1)]['S'] / r['n'] ** 2 for r in oc], F(127, 288))
    fitline("S/n^2 in 3v+1 (= E/n^2)", ns, [r[(3, 1)]['S'] / r['n'] ** 2 for r in oc], F(131, 288))
    fitline("S/n^2 in v", ns, [r[(1, 0)]['S'] / r['n'] ** 2 for r in oc], F(1945, 6144))
    fitline("same-length loss, even L", ns, [r['same_even'] / r['n'] ** 2 for r in oc], F(1, 32))
    fitline("same-length loss, odd L", ns, [r['same_odd'] / r['n'] ** 2 for r in oc], F(1, 72))
    fitline("cross-length loss in 2v+1", ns, [r[(2, 1)]['cross'] / r['n'] ** 2 for r in oc], F(1, 72))
    fitline("  of which at even L", ns, [r[(2, 1)]['cross_even'] / r['n'] ** 2 for r in oc])
    fitline("  of which at odd L", ns, [r[(2, 1)]['cross_odd'] / r['n'] ** 2 for r in oc])
    fitline("W/n", ns, [r['W'] / r['n'] for r in oc], F(3, 2))
    print("  exact: n^2 * (127/288) - S(2v+1) and n^2*(131/288) - E, per n:")
    for r in oc:
        n = r['n']
        d1 = F(127, 288) * n * n - r[(2, 1)]['S']; d2 = F(131, 288) * n * n - r['E']
        print("    n=%5d  (127/288)n^2 - S = %10.2f = %+.4f n   (131/288)n^2 - E = %10.2f = %+.4f n   W - 3n/2 = %s"
              % (n, float(d1), float(d1) / n, float(d2), float(d2) / n, F(2 * r['W'] - 3 * n, 2)))
    ho = res['half']; ns = [r['n'] for r in ho]
    print("half-orbit, sizes n =", ns)
    fitline("E/n^2 (= S/n^2 for A >= 4)", ns, [r['E'] / r['n'] ** 2 for r in ho], F(17, 36))
    fitline("S/n^2 in 2v+1", ns, [r[(2, 1)]['S'] / r['n'] ** 2 for r in ho])
    fitline("S/n^2 in 3v+1", ns, [r[(3, 1)]['S'] / r['n'] ** 2 for r in ho])
    fitline("S/n^2 in v", ns, [r[(1, 0)]['S'] / r['n'] ** 2 for r in ho])
    fitline("same-length loss, even L", ns, [r['same_even'] / r['n'] ** 2 for r in ho], F(0))
    fitline("same-length loss, odd L", ns, [r['same_odd'] / r['n'] ** 2 for r in ho], F(1, 36))
    fitline("cross-length loss in 2v+1", ns, [r[(2, 1)]['cross'] / r['n'] ** 2 for r in ho])
    fitline("cross-length loss in 3v+1", ns, [r[(3, 1)]['cross'] / r['n'] ** 2 for r in ho])
    fitline("W/n", ns, [r['W'] / r['n'] for r in ho])
    print("  exact: n^2*(17/36) - E per n, and same-even * 1 (counts):")
    for r in ho:
        n = r['n']; d = F(17, 36) * n * n - r['E']
        print("    n=%5d  (17/36)n^2 - E = %10.2f = %+.4f n   same-length even-L loss = %d = %.4f n   W/n = %.5f"
              % (n, float(d), float(d) / n, r['same_even'], r['same_even'] / n, r['W'] / n))
    wp = res['wp']; ns = [r['n'] for r in wp]
    print("Welch pairs, sizes n =", ns)
    fitline("E/n^2 (= S/n^2 for A >= 2)", ns, [r['E'] / r['n'] ** 2 for r in wp], F(3, 8))
    fitline("S/n^2 in v", ns, [r[(1, 0)]['S'] / r['n'] ** 2 for r in wp])
    for r in wp:
        n = r['n']
        print("    n=%5d  E = %d ; 3n^2/8 + 3n/4 = %s ; E - that = %s ; W - (n-1) = %d"
              % (n, r['E'], F(3 * n * n, 8) + F(3 * n, 4), r['E'] - F(3 * n * n, 8) - F(3 * n, 4), r['W'] - (n - 1)))
    we = res['welch']; ns = [r['n'] for r in we]
    print("Welch, sizes n =", ns, "  (model = heuristic value for a random permutation)")
    for AB in READINGS:
        fitline("S/n^2 in %s" % name(AB), ns, [r[AB]['S'] / r['n'] ** 2 for r in we])
        print("      per size: " + " ".join("%.6f" % (r[AB]['S'] / r['n'] ** 2) for r in we)
              + "   model %.6f" % R.rand_model(AB[0]))
    print("  Welch same-length loss (exact):", [r['same'] for r in we], " W/n:", ["%.2f" % (r['W'] / r['n']) for r in we],
          " W/n^1.5:", ["%.4f" % (r['W'] / r['n'] ** 1.5) for r in we])
    ns = rn
    print("random (mean of 5 seeds), sizes n =", ns)
    for AB in READINGS:
        ys = [float(np.mean([r[AB]['S'] for r in rr])) / n ** 2 for rr, n in zip(res['rand'], ns)]
        fitline("S/n^2 in %s" % name(AB), ns, ys)
        print("      per size: " + " ".join("%.6f" % y for y in ys) + "   model %.6f" % R.rand_model(AB[0]))

    # ------------------------------------------------------------------ analysis 2: freeze
    print("\n" + "=" * 100 + "\nANALYSIS 2: is the cross-length loss exactly 0, and does the threshold 2W < A(n+1)+2B explain it?\n" + "=" * 100)
    for key, lab in (('open', 'open chain'), ('half', 'half-orbit'), ('wp', 'Welch pairs'), ('welch', 'Welch')):
        print(lab + ":")
        for r in res[key]:
            n = r['n']
            row = []
            for AB in READINGS:
                d = r[AB]
                row.append("%s:%s%s%s" % (name(AB), "0" if d['cross'] == 0 else str(d['cross']),
                                          "/T" if d['freeze'] else "/-", "R" if d['refined'] else "-"))
            print("  n=%5d W=%7d 2W/(n+1)=%.4f | " % (n, r['W'], 2 * r['W'] / (n + 1)) + "  ".join(row))
    print("  legend: reading:cross-loss count / T = 2W < A(n+1)+2B holds, R = refined length-resolved test holds")
    bad = 0
    for key in res:
        rows = res[key] if key != 'rand' else [x for rr in res['rand'] for x in rr]
        for r in rows:
            for AB in READINGS:
                d = r[AB]
                if (d['freeze'] or d['refined']) and d['cross'] != 0: bad += 1
                if d['freeze'] and not d['refined']: bad += 1
    print("  consistency: cases where a sufficient test holds but cross loss != 0 (or T holds and R fails): %d" % bad)

    # ------------------------------------------------------------------ analysis 4: Welch A-scan
    print("\n" + "=" * 100 + "\nANALYSIS 4: Welch permutation, scan of readings Av+1\n" + "=" * 100)
    AS = list(range(1, 17)) + [20, 24, 32, 48, 64, 96, 128]
    scan = {}
    for p in ps[:3] if quick else ps[:4]:
        r = full(R.welch(p), [(A, 1) for A in AS])
        scan[p] = r
        n = r['n']
        print("\n  Welch p = %d, n = %d, W = %d, 2W/(n+1) = %.3f, E = %d (N - E = %d)"
              % (p, n, r['W'], 2 * r['W'] / (n + 1), r['E'], r['N'] - r['E']))
        print("   A      S        S/n^2    loss=N-S  loss/n^2  A*loss/n^2  model S/n^2  2W<M refined")
        for A in AS:
            d = r[(A, 1)]
            print("  %3d %10d  %.6f %9d  %.6f  %.6f    %.6f     %-4s %s"
                  % (A, d['S'], d['S'] / n ** 2, r['N'] - d['S'], (r['N'] - d['S']) / n ** 2,
                     A * (r['N'] - d['S']) / n ** 2, R.rand_model(A), "yes" if d['freeze'] else "no",
                     "yes" if d['refined'] else "no"))
        xs = [A for A in AS if 3 <= A <= 16 and r['N'] - r[(A, 1)]['S'] > 0]
        ly = np.log([(r['N'] - r[(A, 1)]['S']) / n ** 2 for A in xs]); lx = np.log(xs)
        sl, ic = np.polyfit(lx, ly, 1)
        xs2 = [A for A in AS if 1 <= A <= 6]
        ly2 = np.log([(r['N'] - r[(A, 1)]['S']) / n ** 2 for A in xs2]); sl2, ic2 = np.polyfit(np.log(xs2), ly2, 1)
        print("  power fit of loss/n^2 = C * A^(-alpha): A in 3..16: alpha = %.3f, C = %.4f ; A in 1..6: alpha = %.3f, C = %.4f"
              % (-sl, math.exp(ic), -sl2, math.exp(ic2)))
        print("  (model loss 1/2 - model(A) = 1/(3A) - 1/(6A^2) + ... : local exponent -> 1)")
    print("\n  crossover: smallest A (reading Av+1) at which the Welch count/n^2 exceeds")
    print("  p(Welch)   n     vs 131/288=0.454861   vs 17/36=0.472222   [model: A = 7 and A = 12]")
    for p, r in scan.items():
        n = r['n']
        a1 = min(A for A in AS if r[(A, 1)]['S'] * 288 > 131 * n * n)
        a2 = min(A for A in AS if r[(A, 1)]['S'] * 36 > 17 * n * n)
        print("  %6d %6d        A = %d                A = %d" % (p, n, a1, a2))
    am1 = min(A for A in range(1, 100) if R.rand_model(A) > 131 / 288)
    am2 = min(A for A in range(1, 100) if R.rand_model(A) > 17 / 36)
    print("  model crossing: A = %d (%.6f > 0.454861), A = %d (%.6f > 0.472222)"
          % (am1, R.rand_model(am1), am2, R.rand_model(am2)))
    # ------------------------------------------------------------------ analysis 5: the offset B
    print("\n" + "=" * 100 + "\nANALYSIS 5: the offset B. Cross-length collisions depend on (A,B,n) only through A and M = A(n+1)+2B;\n"
          "a = M/(n+1) = A + 2B/(n+1) is an 'effective sparsity'. Readings Av+B with B a fraction of n.\n" + "=" * 100)
    iq = 2 if len(qs) > 2 else len(qs) - 1
    designs5 = [("open chain q=%d" % qs[iq], R.open_chain(qs[iq])), ("half-orbit p=%d" % ps[iq], R.half_orbit(ps[iq])),
                ("Welch pairs q=%d" % qs[iq], R.welch_pairs(qs[iq])), ("Welch p=%d" % ps[iq], R.welch(ps[iq])),
                ("random n=1400 seed=1", R.rand_perm(1400, 1))]
    for lab, perm in designs5:
        n = len(perm)
        rd = [(1, 0)] + [(1, (n * j) // 8) for j in (1, 2, 3, 4, 6, 8, 12, 16)] \
            + [(2, 1)] + [(2, ((n * j) // 16) * 2 + 1) for j in (1, 2, 3, 4, 6, 8)] + [(3, -1), (3, 1), (3, 2)]
        r = full(perm, rd)
        print("\n  %s   n = %d   E = %d (%.6f)   W = %d" % (lab, n, r['E'], r['E'] / n ** 2, r['W']))
        print("   A      B   a=M/(n+1)          S     S/n^2      cross  cross/n^2  2W<M refined  model(a)")
        for (A, B) in rd:
            d = r[(A, B)]
            a = d['M'] / (n + 1)
            print("  %2d %6d   %8.4f %11d  %.6f %10d   %.6f  %-4s %-7s  %.6f"
                  % (A, B, a, d['S'], d['S'] / n ** 2, d['cross'], d['cross'] / n ** 2,
                     "yes" if d['freeze'] else "no", "yes" if d['refined'] else "no", R.rand_model(a)))
    print("\ntotal time %.1f s" % (time.time() - T0))


if __name__ == '__main__':
    main()

# digit_recurrence.py - the level recurrence of the digit-additive designs, derived (2026-12-16; BND-35, METH-106; FAM-159).
# The written proof is synthesis/digit_recurrence.md.  This script checks every step and computes what it needs:
#   part 1  the level functions: in the digit lane design (lowest level of base M = m + 1), F(u, d) = sum_t s_t (n u_t + phi(u_t)) + n d
#           and G = F + sum_t s_t pi(u_t) + d + 1, s_t = M b^(K-t), phi(c) = sum_(c' < c) (pi(c') + e(c') - (b - 1)); checked exactly
#   part 2  the reduction: the runs from an x to an x and from a y to a y (G(j) - F(i), both signs) take exactly |P_K| M^2 values, where
#           P_K = D + b D + ... + b^(K-1) D in Z^2 and D = {(c - c', phi(c) - phi(c') + pi(c))}; the two signs never share a value;
#           every other run adds O(M).  So the n^2 constant of the lane design is c_K = |P_K| / (4 b^(2K))
#   part 3  the recurrence: |D + bX| and |(D + bX) n (D + bX + v)| by residue classes mod b and inclusion-exclusion close on a finite
#           family of counts (2 states in base 3 to 10, 3 in base 12 and 14); the minimal recurrence of a_K = |P_K|; checked against
#           direct expansion
#   part 4  c_K = a_K / (4 b^(2K)) against the exact constants of the lattice cells (lane_cell_constants.csv, digit_levels.log)
#   part 5  no shared value between the two signs at any K: a finite search of the carries of D + D
#   part 6  the minimum side: S <= |P_K| + (|Q^F_K| - 1)/2 + (|Q^G_K| - 1)/2 + 2 b^K for the METH-43 permutation (M = 1), with the
#           FF and GG expansions Q^F, Q^G counted the same way; growth rates and the exponents; against the exact counts
# Pure Python (new counts that rust_cells does not have: digit-set expansions and their automata, and runs split by kind at small
# sizes).  Run from erdos34_research/:  python -I synthesis/digit_recurrence.py   (about a minute)
import itertools, math, os, sys, csv
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from min_digit import PATTERNS

def phi(b):
    pi, e = PATTERNS[b]; out = [0]
    for c in range(b - 1): out.append(out[-1] + pi[c] + e[c] - (b - 1))
    return out

def digit_sets(b):
    """GF: (c - c', phi(c) - phi(c') + pi(c)); FF: (c - c', phi(c) - phi(c')); GG: (c - c', phi(c) - phi(c') + pi(c) - pi(c'))"""
    pi = PATTERNS[b][0]; ph = phi(b); R = range(b)
    return {"GF": sorted({(c - d, ph[c] - ph[d] + pi[c]) for c in R for d in R}),
            "FF": sorted({(c - d, ph[c] - ph[d]) for c in R for d in R}),
            "GG": sorted({(c - d, ph[c] - ph[d] + pi[c] - pi[d]) for c in R for d in R})}

def lane_perm(b, K, m):
    """the digit lane design (synthesis/digit_lanes.py, rust_cells digit_lane_design) at size m: n = 2 b^K (m + 1)"""
    pi, e = PATTERNS[b]; B = b ** K; out = []
    for u in itertools.product(range(b), repeat=K):
        V = 0
        for t in range(K): V = V * b + pi[u[t]]
        for i in range(m): out += [V * m + V + 1 + i, (2 * B - V) * m + 2 * B - 1 - V - i]
        s = K - 1
        while s >= 0 and u[s] == b - 1: s -= 1
        Y = 2 * B if s < 0 else 2 * B - b ** (K - 1 - s) * (b - e[u[s]]) - sum(b ** (K - 1 - t) * pi[u[t]] for t in range(s))
        out += [(V + 1) * m + V + 1, Y * m + Y]
    return out

def expand(b, DD, K):
    X = {(0, 0)}
    for _ in range(K): X = {(b * L + l, b * A + a) for (L, A) in X for (l, a) in DD}
    return X

def norm(V):
    m0 = min(V); return frozenset((x - m0[0], y - m0[1]) for x, y in V)

def automaton(b, DD):
    """states: patterns S (finite, normalised); N_S(X) = #{x : x + S in X}.  Row of S: N_S(DD + bX) as a combination of N_S'(X)."""
    T = {}
    for (l, a) in DD:
        r = (l % b, a % b); T.setdefault(r, []).append(((l - r[0]) // b, (a - r[1]) // b))
    start = norm({(0, 0)}); states = {start: 0}; order = [start]; rows = []; i = 0
    while i < len(order):
        S = order[i]; i += 1; row = {}
        for rho in itertools.product(range(b), repeat=2):
            per = []
            for s in S:
                q = (rho[0] + s[0], rho[1] + s[1]); r = (q[0] % b, q[1] % b); w = ((q[0] - r[0]) // b, (q[1] - r[1]) // b)
                if r not in T: per = None; break
                per.append([(w[0] - t[0], w[1] - t[1]) for t in T[r]])   # y + s in X' iff z + (w_s - t) in X for some t
            if per is None: continue
            # the indicator of z: prod over s of (1 - prod over t of (1 - [z + w_s - t in X])), expanded
            choices = [[((-1) ** (k + 1), W) for k in range(1, len(vs) + 1) for W in itertools.combinations(vs, k)] for vs in per]
            for combo in itertools.product(*choices):
                sign = 1; V = set()
                for sg, W in combo: sign *= sg; V.update(W)
                key = norm(V)
                if key not in states: states[key] = len(order); order.append(key)
                row[states[key]] = row.get(states[key], 0) + sign
        rows.append(row)
    return order, rows

def sequence(order, rows, K):
    v = [1 if len(S) == 1 else 0 for S in order]; out = []      # X_0 = {0}
    for _ in range(K + 1):
        out.append(v[0]); v = [sum(c * v[j] for j, c in rows[i].items()) for i in range(len(order))]
    return out

def berlekamp_massey(seq):
    s = [Fr(x) for x in seq]; C = [Fr(1)]; Bp = [Fr(1)]; L = 0; m = 1; bb = Fr(1)
    for n in range(len(s)):
        d = s[n] + sum(C[i] * s[n - i] for i in range(1, L + 1))
        if d == 0: m += 1; continue
        Tm = C[:]; coef = d / bb
        C = C + [Fr(0)] * (len(Bp) + m - len(C))
        for i in range(len(Bp)): C[i + m] -= coef * Bp[i]
        if 2 * L <= n: L = n + 1 - L; Bp = Tm; bb = d; m = 1
        else: m += 1
    return [-x for x in C[1:L + 1]]

def largest_root(rec):
    """the largest real root of x^L - rec[0] x^(L-1) - ... - rec[L-1] (the growth rate): Newton's method from above the Cauchy
    bound, which decreases monotonically to it"""
    c = [1.0] + [-float(x) for x in rec]
    f = lambda x: sum(ci * x ** (len(c) - 1 - i) for i, ci in enumerate(c))
    df = lambda x: sum(ci * (len(c) - 1 - i) * x ** (len(c) - 2 - i) for i, ci in enumerate(c[:-1]))
    x = 1.0 + max(abs(ci) for ci in c[1:])
    for _ in range(200):
        x1 = x - f(x) / df(x)
        if abs(x1 - x) < 1e-13 * x: return x1
        x = x1
    return x

def carry_hit(b, E, W0):
    """the vectors of W0 that are sum_(t=1..K) b^(K-t) e_t with e_t in E for some K >= 1 (search of the carries w -> (w - e)/b)"""
    hit = []
    for w0 in W0:
        seen = {w0}; frontier = [w0]; found = False
        while frontier and not found:
            nxt = []
            for w in frontier:
                for e in E:
                    d = (w[0] - e[0], w[1] - e[1])
                    if d[0] % b or d[1] % b: continue
                    w1 = (d[0] // b, d[1] // b)
                    if w1 == (0, 0): found = True; break
                    if w1 not in seen: seen.add(w1); nxt.append(w1)
                if found: break
            frontier = nxt
        if found: hit.append(w0)
    return hit

def check_rows(b, DD, order, rows, trials=12, seed=1):
    """the one-step identity N_S(DD + bX) = sum_S' rows[S][S'] N_S'(X), for every state S, on random finite sets X"""
    import random
    rnd = random.Random(seed * 1000 + b)
    def N(S, Y): return sum(1 for y in Y if all((y[0] + s[0], y[1] + s[1]) in Y for s in S))
    for _ in range(trials):
        X = {(rnd.randint(-5, 5), rnd.randint(-5, 5)) for _ in range(rnd.randint(1, 40))}
        Y = {(b * L + l, b * A + a) for (L, A) in X for (l, a) in DD}
        vals = [N(S, X) for S in order]
        for i, S in enumerate(order):
            if N(S, Y) != sum(c * vals[j] for j, c in rows[i].items()): return False
    return True

def prefix(v):
    P = [0]
    for x in v: P.append(P[-1] + x)
    return P

if __name__ == "__main__":
    BASES = sorted(PATTERNS)
    print("digit_recurrence, part 1: the level functions of the digit lane design (lowest level of base M = m + 1)")
    for b, K, m in ((3, 2, 5), (3, 3, 2), (4, 2, 4), (5, 2, 3), (6, 2, 2), (8, 2, 1), (14, 1, 3)):
        v = lane_perm(b, K, m); M = m + 1; B = b ** K; n = 2 * B * M; P = prefix(v); pi = PATTERNS[b][0]; ph = phi(b)
        assert sorted(v) == list(range(1, n + 1))
        ok = True
        for J, u in enumerate(itertools.product(range(b), repeat=K)):
            for d in range(M):
                j = J * M + d
                F = sum(M * b ** (K - 1 - t) * (n * u[t] + ph[u[t]]) for t in range(K)) + n * d
                G = F + sum(M * b ** (K - 1 - t) * pi[u[t]] for t in range(K)) + d + 1
                ok &= P[2 * j] == F and P[2 * j + 1] == G
        print("  b = %2d, K = %d, M = %d (n = %4d): F and G equal the formulas at every pair: %s" % (b, K, M, n, ok))
        if not ok: sys.exit("part 1 failed")
    print("  phi:", "; ".join("b = %d: %s" % (b, phi(b)) for b in BASES))
    print("")
    print("digit_recurrence, part 2: the runs x..x and y..y (G(j) - F(i)) take |P_K| M^2 values, and the two signs never share one")
    for b, K, m in ((3, 2, 6), (3, 3, 2), (4, 2, 5), (5, 1, 9), (6, 2, 4), (8, 1, 9), (8, 2, 3), (14, 1, 4)):
        v = lane_perm(b, K, m); M = m + 1; B = b ** K; P = prefix(v)
        F = [P[2 * j] for j in range(B * M)]; G = [P[2 * j + 1] for j in range(B * M)]
        pos, neg = set(), set()
        for i in range(B * M):
            for j in range(B * M):
                x = G[j] - F[i]
                (pos.add(x) if x > 0 else neg.add(-x))
        PK = len(expand(b, digit_sets(b)["GF"], K))
        allS = len(set(P[q] - P[p] for p in range(len(P)) for q in range(p + 1, len(P))))
        print("  b = %2d, K = %d, M = %2d: x..x %d + y..y %d = %d = |P_K| M^2 = %d x %d; shared %d; all runs S = %d, S - |P_K| M^2 = %d (n = %d)" % (
            b, K, M, len(pos), len(neg), len(pos) + len(neg), PK, M * M, len(pos & neg), allS, allS - PK * M * M, len(v)))
        if len(pos) + len(neg) != PK * M * M or pos & neg: sys.exit("part 2 failed")
    print("")
    print("digit_recurrence, part 3: a_K = |P_K| by residue classes; the states, the matrix, the minimal recurrence")
    A = {}
    for b in BASES:
        D = digit_sets(b)["GF"]; order, rows = automaton(b, D)
        seq = sequence(order, rows, 2 * len(order) + 8); A[b] = seq
        direct = [len(expand(b, D, K)) for K in range(4 if b <= 10 else 3)]
        rec = berlekamp_massey(seq)
        mat = [[rows[i].get(j, 0) for j in range(len(order))] for i in range(len(order))]
        rnd_ok = check_rows(b, D, order, rows)
        print("  b = %2d: |D| = %3d; states %s; matrix %s; a_K = %s ...; direct expansion %s %s; the step identity on 12 random sets: %s; a_(K+1) = %s" % (
            b, len(D), [sorted(S) for S in order], mat, seq[:6], direct, "equal" if seq[:len(direct)] == direct else "DIFFER", "holds" if rnd_ok else "FAILS",
            " ".join("%+d a_(K%s)" % (c, "" if i == 0 else "-%d" % i) for i, c in enumerate(rec))))
        if seq[:len(direct)] != direct or not rnd_ok: sys.exit("part 3 failed")
    print("  base 3 by hand: D fills 7 of the 9 classes mod 3; the class (1, 1) holds (-2, 1) and (1, 1), so |D + 3X| = 8|X| - N(X),")
    print("  N(X) = |X n (X + (1, 0))|; and N(D + 3X) = 4|X| + N(X): the matrix [[8, -1], [4, 1]], trace 9, determinant 12")
    print("")
    print("digit_recurrence, part 4: c_K = a_K / (4 b^(2K)) against the exact constants of the lattice cells")
    exact = {}
    with open(os.path.join(HERE, "..", "sequences", "lane_cell_constants.csv"), encoding="utf-8", newline="") as f:
        for r in csv.DictReader(f):
            if r["design"].startswith("digit ") and r["problem"] == "34":
                bb, kk = [int(x.split("=")[1]) for x in r["design"].split()[1:3]]
                exact[bb, kk] = Fr(int(r["numerator"]), int(r["denominator"]))
    with open(os.path.join(HERE, "digit_levels.log"), encoding="utf-8") as f:
        for line in f:
            mm = __import__("re").match(r"\s+base (\d+), (\d+) level\(s\) .*?: (\d+)/(\d+) =", line)
            if mm: exact[int(mm.group(1)), int(mm.group(2))] = Fr(int(mm.group(3)), int(mm.group(4)))
    agree = 0
    for (bb, kk), c in sorted(exact.items()):
        mine = Fr(A[bb][kk], 4 * bb ** (2 * kk))
        agree += mine == c
        if mine != c: sys.exit("part 4: b = %d, K = %d: %s against %s" % (bb, kk, mine, c))
    print("  %d exact constants (bases %s): every one equals a_K / (4 b^(2K))" % (agree, sorted({bb for bb, _ in exact})))
    for b in (3, 4, 5, 6, 8):
        print("  b = %d: c_K = %s" % (b, ", ".join("%s" % Fr(A[b][K], 4 * b ** (2 * K)) for K in range(1, 7))))
    print("")
    print("digit_recurrence, part 5: no value of the runs x..x is the value of a run y..y, at any K")
    for b in BASES:
        D = digit_sets(b)["GF"]; E = sorted({(p[0] + q[0], p[1] + q[1]) for p in D for q in D})
        al = [a for _, a in D]
        hit = carry_hit(b, E, [(l, s) for l in (-1, 0, 1) for s in (-1, -2)])
        print("  b = %2d: alpha in [%d, %d] (width %d <= 2(b - 1) = %d: %s); vectors (L, A) in {-1, 0, 1} x {-1, -2} of P_K + P_K: %s" % (
            b, min(al), max(al), max(al) - min(al), 2 * (b - 1), max(al) - min(al) <= 2 * (b - 1), hit if hit else "none, at any K"))
        if hit or max(al) - min(al) > 2 * (b - 1): sys.exit("part 5 failed")
    print("")
    print("digit_recurrence, part 6: the minimum side, S <= |P_K| + (|Q^F_K| - 1)/2 + (|Q^G_K| - 1)/2 + 2 b^K for the METH-43 permutation")
    print("  (each automaton below also passes its step identity on 12 random sets and equals the direct expansion for small K)")
    grow = {}
    for b in BASES:
        out = []; rates = {}
        for name, DD in digit_sets(b).items():
            order, rows = automaton(b, DD); seq = sequence(order, rows, 2 * len(order) + 8); rec = berlekamp_massey(seq)
            direct = [len(expand(b, DD, K)) for K in range(4 if b <= 10 else 3)]
            if seq[:len(direct)] != direct or not check_rows(b, DD, order, rows, seed=2): sys.exit("part 6: automaton of %s at b = %d" % (name, b))
            rates[name] = largest_root(rec); grow[b, name] = (order, rows)
            out.append("%s %d digits, %d states, %s, growth %.4f" % (name, len(DD), len(order), "x^%d" % len(rec) + "".join(" %+d" % (-c) + ("x^%d" % (len(rec) - 1 - i) if len(rec) - 1 - i else "") for i, c in enumerate(rec)), rates[name]))
        top = max(rates.values())
        print("  b = %2d: %s; exponent log_b %.4f = %.5f (BND-25's product form: %.5f)" % (
            b, "; ".join(out), top, math.log(top, b), math.log(max(len(D) for D in digit_sets(b).values()), b)))
    with open(os.path.join(HERE, "..", "sequences", "digit_additive_counts.csv"), encoding="utf-8", newline="") as f:
        rows_csv = list(csv.DictReader(f))
    worst = 0
    for r in rows_csv:
        b, k = int(r["b"]), int(r["k"])
        val = {}
        for name in ("GF", "FF", "GG"):
            order, rows = grow[b, name]; val[name] = sequence(order, rows, k)[k]
        bound = val["GF"] + (val["FF"] - 1) // 2 + (val["GG"] - 1) // 2 + 2 * b ** k
        S = int(r["S34"])
        if S > bound: sys.exit("part 6: b = %d, k = %d: S = %d above %d" % (b, k, S, bound))
        worst = max(worst, S / bound)
    print("  digit_additive_counts.csv: all %d exact counts are at most the refined bound (S / bound up to %.3f; BND-25's bound up to %.3f)" % (
        len(rows_csv), worst, max(int(r["S34"]) / int(r["bound"]) for r in rows_csv)))
    print("  So g(2 b^K) = O(x^K), x the largest growth of the three: the best is b = 14, x = 106.1779 (FF and GG), g(2*14^K) = O(n^1.76772)")

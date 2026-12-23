#!/usr/bin/env python3
"""test_d_certificate.py -- every number that lower_new.tex prints about the table of the formal proof, recounted
from the Lean source, and the properties (T1)-(T5) evaluated in the form printed in lower_new.tex.

Run:  python3 -I test_d_certificate.py /path/to/lean/dir > test_d_certificate.log

The table is read from the Lean file as text (leantables.py).  The 40 progressions are those of the paper
(paperdef.progressions, built from the printed Table tau); the witnesses refer to them by number, in the order
checked in test_b (the five of the first display, then the rows of Table tau by (j, v)).
No part of the Lean checker (bit masks, precomputed forms, tile lists) is used.
The second part does the same counts for the small file erdos34_lower_1371049_3888000.lean and compares the
arrangement described after Proposition lower:prop:small with the Lean definition pi3Phase.
"""
import sys, os, re, math
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import leantables as LT
import paperdef as PD
import method as M

LEAN = sys.argv[1]
ok = True


def report(name, cond, detail=""):
    global ok
    ok &= bool(cond)
    print(("PASS " if cond else "FAIL ") + name + ("  [" + detail + "]" if detail else ""), flush=True)


d = LT.read(os.path.join(LEAN, LT.MAIN))
progs = PD.progressions()
wrows, profs, traps = d["wits"], d["profs"], d["traps"]
wits = [M.Witness(progs[w[0]], progs[w[1]], w[2]) for w in wrows]

report("sizes: 541 witnesses, 1318 lists, 3282 trapezoids; 541 + 1318 + 3282 = 5141",
       (len(wits), len(profs), len(traps)) == (541, 1318, 3282), "%d %d %d" % (len(wits), len(profs), len(traps)))
report("every witness names two of the 40 progressions; every list names witnesses; every trapezoid names a list",
       all(0 <= w[0] < 40 and 0 <= w[1] < 40 for w in wrows) and all(0 <= k < 541 for p in profs for k in p[1])
       and all(0 <= T[6] < 1318 for T in traps))

# ------------------------------------------------------------------ (T1)
n1 = sum(w.W1() for w in wits)
n2 = sum(w.W2() for w in wits)
n3 = sum(w.W3() for w in wits)
report("(T1) every witness is admissible: (W1), (W2), (W3) as printed", n1 == n2 == n3 == 541, "%d %d %d of 541" % (n1, n2, n3))
dets = sorted({abs(w.Delta) for w in wits})
pairs = len({(w[0], w[1]) for w in wrows})
sig = (min(w[2] for w in wrows), max(w[2] for w in wrows))
report("the witnesses use 416 ordered pairs (U, V), sigma between -16 and 16, |Delta| in {4, 8, 12, 16, 32, 48, 80, 512}",
       pairs == 416 and sig == (-16, 16) and dets == [4, 8, 12, 16, 32, 48, 80, 512],
       "pairs %d, sigma %s, |Delta| %s" % (pairs, sig, dets))
same = sum(w.same_block for w in wits)
report("of the 541 witnesses %d have U and V in the same block; in the others the block of U is the earlier" % same,
       all(w.U["blk"] <= w.V["blk"] for w in wits))
slack = (max(F(abs(w.zI) + abs(w.Delta), 1024 * w.V["beta"]) for w in wits),
         max(F(abs(w.zJ) + abs(w.Delta), 1024 * w.U["beta"]) for w in wits))
print("     (W2): largest (|z_I| + |Delta|)/(1024 beta_V) = %.4f, largest (|z_J| + |Delta|)/(1024 beta_U) = %.4f"
      % (float(slack[0]), float(slack[1])))

# ------------------------------------------------------------------ (T2)
masks = [w.classes(5) for w in wits]
bad = 0
for (chi, ids) in profs:
    acc = np.zeros((480, 480), dtype=bool)
    for k in ids:
        acc |= masks[k]
    bad += int(acc.sum()) != chi
report("(T2) for each of the 1318 lists, chi = number of classes modulo 480 in the union of the C_w (t = 5; by "
       "Lemma classes, tested in test_c, the same for every t = 5 mod 480)", bad == 0, "%d lists differ" % bad)
lens = [len(p[1]) for p in profs]
report("the lists have at most 59 and together 29227 members", max(lens) == 59 and sum(lens) == 29227,
       "max %d, total %d, min %d" % (max(lens), sum(lens), min(lens)))
report("chi <= 480^2 for every list", all(0 < p[0] <= 480 ** 2 for p in profs),
       "min %d, max %d, %d distinct values" % (min(p[0] for p in profs), max(p[0] for p in profs), len({p[0] for p in profs})))
report("every list is used by a trapezoid and every witness by a list",
       {T[6] for T in traps} == set(range(1318)) and {k for p in profs for k in p[1]} == set(range(541)))

# ------------------------------------------------------------------ (T3)
report("every trapezoid: integer vertices, 0 <= x0 < x1 <= 518400, 0 <= y0 <= y0' <= 259200, 0 <= y1 <= y1' <= 259200",
       all(M.trap_ok(T) for T in traps))
by_list = {}
for T in traps:
    by_list.setdefault(T[6], []).append(T)
npairs = 0
bad = 0
for pid, Ts in by_list.items():
    arr = np.array(Ts, dtype=np.int64)
    x0, x1, y0l, y1l, y0h, y1h = (arr[:, c] for c in range(6))
    for k in profs[pid][1]:
        w = wits[k]
        npairs += len(Ts)
        good = w.in_Q(x0, y0l) & w.in_Q(x0, y0h) & w.in_Q(x1, y1l) & w.in_Q(x1, y1h)
        bad += int((~good).sum())
report("(T3) for every trapezoid T and every witness w of its list the four vertices of T lie in Q_w",
       bad == 0, "%d pairs (T, w), %d fail" % (npairs, bad))
report("the number of pairs (T, w) is 70869", npairs == 70869)
tri = sum(1 for T in traps if T[2] == T[4] or T[3] == T[5])
print("     %d of the trapezoids have a vertical side of length 0" % tri)

# ------------------------------------------------------------------ (T4)
arr = np.array(traps, dtype=np.int64)
X0, X1, Y0L, Y1L, Y0H, Y1H = (arr[:, c] for c in range(6))
DX = X1 - X0
over = bad = 0
for a in range(len(traps)):
    b = np.arange(a + 1, len(traps))
    lo = np.maximum(X0[a], X0[b])
    hi = np.minimum(X1[a], X1[b])
    sel = b[lo < hi]                                     # ranges with more than one common point
    if len(sel) == 0:
        continue
    over += len(sel)
    lo, hi = np.maximum(X0[a], X0[sel]), np.minimum(X1[a], X1[sel])

    def upper_times(i, x):      # DX[i] * (height of the upper edge of trapezoid i at x)
        return Y0H[i] * DX[i] + (Y1H[i] - Y0H[i]) * (x - X0[i])

    def lower_times(i, x):
        return Y0L[i] * DX[i] + (Y1L[i] - Y0L[i]) * (x - X0[i])

    a_below = np.ones(len(sel), dtype=bool)
    b_below = np.ones(len(sel), dtype=bool)
    for x in (lo, hi):                                   # the edges are affine: the two ends of the common part suffice
        a_below &= upper_times(a, x) * DX[sel] <= lower_times(sel, x) * DX[a]
        b_below &= upper_times(sel, x) * DX[a] <= lower_times(a, x) * DX[sel]
    bad += int((~(a_below | b_below)).sum())
report("(T4) for any two trapezoids the ranges have at most one common point, or over the common part the upper "
       "edge of one is nowhere above the lower edge of the other", bad == 0, "%d pairs with overlapping ranges, %d fail" % (over, bad))
report("the number of pairs of trapezoids whose ranges have more than one point in common is 106471", over == 106471)
loop = 0
for a, T in enumerate(traps):                           # the loop of the Lean file, on its sorted table
    for U in traps[a + 1:]:
        if T[1] <= U[0]:
            break
        loop += 1
report("the table is sorted by x0, and the loop of the formal proof compares the same 106471 pairs",
       all(traps[k][0] <= traps[k + 1][0] for k in range(len(traps) - 1)) and loop == 106471, str(loop))

# ------------------------------------------------------------------ (T5) and the mean
W = sum(profs[T[6]][0] * M.area2(T) for T in traps)
report("(T5) W = sum of chi_T * 2 area(T) = 43940436099955200", W == 43940436099955200, str(W))
a2 = sum(M.area2(T) for T in traps)
R2 = 2 * 518400 * 259200
mean = F(W, 480 ** 2 * R2)
report("the trapezoids cover 47/48 of R (sum of areas; they do not overlap by (T4))", F(a2, R2) == F(47, 48), str(F(a2, R2)))
report("mean over R of chi_T/480^2 (0 outside the trapezoids) = 0.70966...; half of it is 127142465567/358318080000",
       str(float(mean))[:7] == "0.70966" and mean / 2 == F(127142465567, 358318080000), "%.10f" % float(mean))
report("area(R) = 45^2 * 11520^2 / 2 and 21600 = 45 * 480; R = [0, 45*11520] x [0, 45*5760]",
       518400 * 259200 * 2 == 45 ** 2 * 11520 ** 2 and 21600 == 45 * 480 and 518400 == 45 * 11520 and 259200 == 45 * 5760)

# ------------------------------------------------------------------ the count at actual t (arithmetic on the table)
for t in (485, 4805, 48005):
    s = sum(profs[T[6]][0] * M.nu_exact(T, t) for T in traps)
    lhs = 2 * 21600 ** 2 * s
    rhs = W * t * t - 3282 * 480 ** 2 * 233280000000 * t
    N = 11520 * t
    print("     t = %d (N = %d): sum_T chi_T nu_T(t) = %d = %.6f N^2 ; (W t^2 - 2*21600^2 * sum)/t = %.4e ; the bound "
          "of (lower:eq:count) allows %.4e" % (t, N, s, s / N / N, (W * t * t - lhs) / t, 3282 * 480 ** 2 * 233280000000))
    report("t = %d: 2*21600^2 * sum_T chi_T nu_T(t) >= W t^2 - 3282*480^2*kappa_0*t" % t, lhs >= rhs)

# ------------------------------------------------------------------ the Lean statement and the cell checks named in the text
src = open(os.path.join(LEAN, LT.MAIN), encoding="utf-8").read()
report("the Lean statement: 358318080000 * distinctSumCount n pi + 10^26 * n >= 127142465567 * (n * n)",
       "358318080000 * distinctSumCount n π + 100000000000000000000000000 * n ≥ 127142465567 * (n * n)" in src)
report("the constant 72752902963201000 of trapTiles_area_lower and the sum 43940436099955200 of cert_weighted_area are in the source",
       "2 * 466560000 * (trapTiles T t).length + 72752902963201000 * t" in src
       and "weightedAreaSum trapTable = 43940436099955200" in src and 466560000 == 21600 ** 2)
report("the source has cert_segTable_ok (cells against the 35 rows) and cert_cell_fwd_*/cert_cell_bwd_* (cells against a table of the inverse)",
       "theorem cert_segTable_ok : segTableConsistent = true" in src and "cert_cell_fwd_0" in src and "cert_cell_bwd_15" in src
       and len(d["cells"]) == 2880)
report("no sorry, no native_decide outside comments", not re.search(r"^[^-\n]*\b(sorry|native_decide)\b", re.sub(r"/-.*?-/", "", src, flags=re.S), re.M))

# ================================================================== the small file
print("--- erdos34_lower_1371049_3888000.lean")
sm = LT.read_small(os.path.join(LEAN, LT.SMALL))
ssrc = open(os.path.join(LEAN, LT.SMALL), encoding="utf-8").read()
report("small file: 11 progressions, 72 witnesses, 96 lists, 235 trapezoids",
       (len(sm["fams"]), len(sm["wits"]), len(sm["profs"]), len(sm["traps"])) == (11, 72, 96, 235))
Ws = sum(sm["profs"][T[6]][0] * (T[1] - T[0]) * ((T[4] - T[2]) + (T[5] - T[3])) for T in sm["traps"])
report("small file: sum of chi_T * 2 area(T) = 758135255040 (as in its cert_weighted_area); divided by 2*120^2*8640^2 "
       "it is 1371049/3888000, in lowest terms, > 0.3526",
       Ws == 758135255040 and "weightedAreaSum trapTable = 758135255040" in ssrc
       and F(Ws, 2 * 120 ** 2 * 8640 ** 2) == F(1371049, 3888000) and math.gcd(1371049, 3888000) == 1
       and F(1371049, 3888000) > F(3526, 10000), "%.10f" % (1371049 / 3888000))
report("small file: squares of side 120 (crt120, residues modulo 120; chi <= 120^2)",
       "def crt120" in ssrc and max(p[0] for p in sm["profs"]) == 120 ** 2)
report("small file: the Lean statement 3888000 * distinctSumCount n pi + 12000000000000000 * n >= 1371049 * (n * n), "
       "and 12000000000000000 = 1.2 * 10^16",
       "3888000 * distinctSumCount n π + 12000000000000000 * n ≥ 1371049 * (n * n)" in ssrc and 12000000000000000 == 12 * 10 ** 15)
report("1371049/3888000 < 127142465567/358318080000", F(1371049, 3888000) < F(127142465567, 358318080000))


def pi_small_paper(n):
    """the arrangement described after Proposition lower:prop:small"""
    t = n // 8640
    m = 1080 * t
    N = 8 * m
    out = []
    for i in range(m):
        out += [4 * (m - i) - 2, 4 * i + 4]
    for i in range(m):
        out += [4 * m + 4 * (m - i) - 2, 4 * m + 4 * i + 4]
    for i in range(m):
        a, b, c, dd = 4 * (m - i) - 1, 4 * m + 4 * i + 1, 4 * i + 1, 8 * m - 4 * i - 1
        if 2 * i < m:
            out += [b, a, dd, c]
        elif 9 * i < 8 * m:
            out += [dd, c, b, a]
        else:
            out += [a, b, dd, c]
    out += list(range(N + 1, n + 1))
    return out


def pi_small_lean(n):
    """def pi3Phase (n p : Nat) of the small Lean file, line by line"""
    t = n // 8640
    m = 1080 * t
    out = []
    for p in range(n):
        if p < 2 * m:
            i = p // 2
            out.append(4 * (m - 1 - i) + 2 if p % 2 == 0 else 4 * i + 4)
        elif p < 4 * m:
            q = p - 2 * m
            i = q // 2
            out.append(4 * m + 4 * (m - 1 - i) + 2 if q % 2 == 0 else 4 * m + 4 * i + 4)
        elif p < 8 * m:
            q = p - 4 * m
            j = q // 4
            r = q % 4
            v0 = 4 * (m - 1 - j) + 3
            v1 = 4 * m + 4 * j + 1
            v2 = 4 * j + 1
            v3 = 4 * m + 4 * (m - 1 - j) + 3
            if j < 540 * t:
                out.append(v1 if r == 0 else v0 if r == 1 else v3 if r == 2 else v2)
            elif j < 960 * t:
                out.append(v3 if r == 0 else v2 if r == 1 else v1 if r == 2 else v0)
            else:
                out.append(v0 if r == 0 else v1 if r == 1 else v3 if r == 2 else v2)
        else:
            out.append(p + 1)
    return out


good = True
for n in (1, 100, 8639, 8640, 8641, 17280, 30000, 86400):
    a, b = pi_small_paper(n), pi_small_lean(n)
    t = n // 8640
    m = 1080 * t
    good &= a == b and sorted(a) == list(range(1, n + 1))
    good &= all(a[4 * m + 2 * k] + a[4 * m + 2 * k + 1] == 8 * m for k in range(2 * m))
    good &= all(x % 2 == 0 for x in a[:4 * m]) and all(x % 2 == 1 for x in a[4 * m:8 * m])
report("small file: the arrangement described in the text equals pi3Phase entry for entry, is a permutation, has its "
       "odd entries in adjacent pairs of sum N after the even entries (n = 1, 100, 8639, 8640, 8641, 17280, 30000, 86400)", good)
# the 11 progressions of the small file: famPos = pbase*m + pslope*idx + poff, famVal = A m^2 + B m + C + (D m + E) idx,
# for loS*t <= idx < hiS*t (m = 1080 t), against the prefix sums of the arrangement described in the text
good = True
for t in (1, 2, 3):
    n = 8640 * t + 17
    m = 1080 * t
    a = pi_small_paper(n)
    Pp = [0]
    for x in a:
        Pp.append(Pp[-1] + x)
    seen = [0] * (8 * m)
    for (fid, grp, A, B, C, D, E, loS, hiS, pb, ps, po) in sm["fams"]:
        for idx in range(loS * t, hiS * t):
            pos = pb * m + ps * idx + po
            seen[pos] += 1
            good &= Pp[pos] == A * m * m + B * m + C + (D * m + E) * idx
    good &= all(c == 1 for c in seen)
report("small file: the 11 rows of famOfId are arithmetic progressions that contain each of P_0, ..., P_{N-1} of the "
       "arrangement exactly once (n = 8640 t + 17, t = 1, 2, 3)", good)
print("ALL PASS" if ok else "SOME CHECK FAILED")

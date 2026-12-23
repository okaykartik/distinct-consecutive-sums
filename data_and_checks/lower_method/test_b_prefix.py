#!/usr/bin/env python3
"""test_b_prefix.py -- Lemma lower:lem:prog and Table lower:tab:prog of lower_new.tex on the actual arrangement.

Run:  python3 -I test_b_prefix.py /path/to/lean/dir > test_b_prefix.log

For n = 57600 (t = 5), n = 5587200 (t = 485) and n = 5600000 (t = 485, with a tail):
(1) the five formulas of the first display, at every index;
(2) for each of the 35 rows of Table tau: lambda = lambda_0 + 16 (-1)^delta i for the pair k = 8 (v_0 t + i) + j,
    and P_{4m+2k+1} = H(H+1) + 2H(8 v_0 t + j) + mu_0 + (16H + 16 (-1)^(delta+omega)) i, for all 0 <= i < l t;
(3) the 40 progressions in the form U_i = a_U + (beta_U H + e_U) i = P_{p_U t + s_U i + o_U}, a_U = A t H + B t + C
    (paperdef.progressions), at every index; the positions cover 0..N-1 exactly once; position blocks;
(4) the same 40 progressions against the 40 rows of famOfId of the Lean file (Lean: A' t^2 + B t + C + (D t + E) i
    at position pbase t + pslope i + poff, with i < hiS t).
The arrangement is the one built from the printed definition (paperdef.pi_paper).  Tests, not proofs.
"""
import sys, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import leantables as LT
import paperdef as PD

LEAN = sys.argv[1]
ok = True


def report(name, cond, detail=""):
    global ok
    ok &= bool(cond)
    print(("PASS " if cond else "FAIL ") + name + ("  [" + detail + "]" if detail else ""))


fams = LT.read(os.path.join(LEAN, LT.MAIN))["fams"]
rows = PD.tau_rows()
progs = PD.progressions()

for n in (57600, 5587200, 5600000):
    t, m, N = PD.params(n)
    H = N // 2
    pi = PD.pi_paper(n)
    P = np.concatenate(([0], np.cumsum(pi)))          # P[p] = sum of the first p entries (int64; max about 1.6e13)
    assert H == 4 * m == 5760 * t and int(P[-1]) == n * (n + 1) // 2
    i = np.arange(m)
    k = np.arange(2 * m)
    f1 = (bool((P[2 * i] == (H + 2) * i).all()) and bool((P[2 * i + 1] == H - 2 + (H - 2) * i).all())
          and bool((P[4 * m + 2 * k] == H * (H + 1) + 2 * H * k).all())
          and bool((P[2 * m + 2 * i] == m * (H + 2) + (3 * H + 2) * i).all())
          and bool((P[2 * m + 2 * i + 1] == m * (H + 2) + 2 * H - 2 + (3 * H - 2) * i).all()))
    report("n = %d, t = %d: the five formulas of the first display, all indices" % (n, t), f1)
    good = True
    seen_k = np.zeros(2 * m, dtype=np.int64)
    for (j, vlo, vhi, c, kind, const, dl, om) in rows:
        v0, ell = vlo, vhi - vlo + 1
        b0 = v0 + const if kind == "+" else const - v0
        lam0 = 16 * b0 * t + PD.RHO[c] if dl == 0 else 16 * (b0 + 1) * t - 16 + PD.RHO[c]
        mu0 = lam0 if om == 0 else N - lam0
        ii = np.arange(ell * t)
        kk = 8 * (v0 * t + ii) + j
        seen_k[kk] += 1
        first, second = pi[4 * m + 2 * kk], pi[4 * m + 2 * kk + 1]
        lam = np.minimum(first, second)
        good &= bool((lam == lam0 + 16 * (-1) ** dl * ii).all())
        good &= bool((first == mu0 + 16 * (-1) ** (dl + om) * ii).all())
        good &= bool((P[4 * m + 2 * kk + 1]
                      == H * (H + 1) + 2 * H * (8 * v0 * t + j) + mu0 + (16 * H + 16 * (-1) ** (dl + om)) * ii).all())
    report("n = %d: the 35 rows: lambda, first entry and P_{4m+2k+1} as in the lemma, all i < l t" % n, good)
    report("n = %d: every k < 2m belongs to exactly one row and one i" % n, bool((seen_k == 1).all()))
    cover = np.zeros(N, dtype=np.int64)
    good = True
    blk_ok = True
    for U in progs:
        ii = np.arange(U["L"] * t)
        pos = U["p"] * t + U["s"] * ii + U["o"]
        val = U["A"] * t * H + U["B"] * t + U["C"] + (U["beta"] * H + U["e"]) * ii
        cover[pos] += 1
        good &= bool((P[pos] == val).all())
        lo, hi = [(0, 2 * m), (2 * m, 4 * m), (4 * m, 8 * m)][U["blk"]]
        blk_ok &= bool(((pos >= lo) & (pos < hi)).all())
        blk_ok &= U["beta"] >= 1 and U["o"] >= 0
    report("n = %d: the 40 progressions U_i = a_U + (beta_U H + e_U) i = P_{p_U t + s_U i + o_U}, all indices" % n,
           good and len(progs) == 40)
    report("n = %d: their positions cover 0, ..., N-1 exactly once; each lies in its block" % n,
           bool((cover == 1).all()) and blk_ok)

# (4) against famOfId:  id grp A B C D E loS hiS pbase pslope poff
same = len(fams) == 40
for U, f in zip(progs, fams):
    fid, grp, A, B, C, D, E, loS, hiS, pb, ps, po = f
    same &= (5760 * U["A"], U["B"], U["C"], 5760 * U["beta"], U["e"], 0, U["L"], U["p"], U["s"], U["o"], U["blk"]) \
        == (A, B, C, D, E, loS, hiS, pb, ps, po, grp)
report("the 40 progressions of the paper, in the order (five, then the rows of tau by (j, v)), are the 40 rows of "
       "famOfId of the Lean file", same)
vals = dict(beta=sorted({U["beta"] for U in progs}), e=sorted({U["e"] for U in progs}),
            s=sorted({U["s"] for U in progs}), omax=max(U["o"] for U in progs))
report("differences are H+-2, 3H+-2, 2H, 16H+-16", vals["beta"] == [1, 2, 3, 16] and vals["e"] == [-16, -2, 0, 2, 16]
       and {(U["beta"], U["e"]) for U in progs} == {(1, 2), (1, -2), (3, 2), (3, -2), (2, 0), (16, 16), (16, -16)}, str(vals))
print("ALL PASS" if ok else "SOME CHECK FAILED")

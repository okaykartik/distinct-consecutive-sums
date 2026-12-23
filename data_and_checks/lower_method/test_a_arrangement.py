#!/usr/bin/env python3
"""test_a_arrangement.py -- Definition def:family and Lemma lower:lem:perm of lower_new.tex against the Lean source.

Run:  python3 -I test_a_arrangement.py /path/to/lean/dir > test_a_arrangement.log

(1) Table tau as PRINTED in lower_new.tex (parsed from the .tex file) against segTable and against the 2880 cells
    of the Lean file.
(2) The statements used in the proof of Lemma lower:lem:perm (a): sources tile, images tile, and the list of
    image intervals printed in the proof is the list computed from the table.
(3) pi_n built from the printed definition equals piT8G360 (transcribed from the Lean source, with the Lean cell
    table) entry for entry, and is a permutation, at several n, among them n = 57600, 57601, 60000 and n with
    t = 485.
These are tests of a transcription, not proofs.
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


d = LT.read(os.path.join(LEAN, LT.MAIN))
cells, segs = d["cells"], d["segs"]
rows = PD.tau_rows()
report("the printed table has 35 rows; the Lean file has 35 segments and 2880 cells",
       len(rows) == 35 and len(segs) == 35 and len(cells) == 2880)

# (1a) printed rows against segTable <tr, g0, len, fam, h0, dir, ori>, in the order (j, v)
segs_sorted = sorted(segs, key=lambda s: (s[0], s[1]))
same = True
for r, s in zip(rows, segs_sorted):
    j, vlo, vhi, c, kind, const, dl, om = r
    b0 = vlo + const if kind == "+" else const - vlo
    same &= (j, vlo, vhi - vlo + 1, c, b0, dl, om) == s
    same &= (kind == "-") == (dl == 1)            # caption: delta = 1 exactly in the rows where b decreases
report("each printed row equals the corresponding row of segTable (track, first column, length, class, first b, "
       "delta, omega), and delta = 1 exactly in the rows printed as 'const - v'", same)
report("segTable is listed in the Lean file in the order (track, first column)", segs == segs_sorted)

# (1b) printed table against the 2880 cells  getCell(j*360 + v) = <fam, h, dir, ori>
C, B, D, O, cnt = PD.tau_cells(rows)
cellarr = np.array(cells, dtype=np.int64).reshape(8, 360, 4)
report("every (j, v) lies in exactly one printed row", bool((cnt == 1).all()))
report("tau(j, v) from the printed rows equals the Lean cell <fam, h, dir, ori> at index 360 j + v, all 2880 cells",
       bool((cellarr[:, :, 0] == C).all() and (cellarr[:, :, 1] == B).all()
            and (cellarr[:, :, 2] == D).all() and (cellarr[:, :, 3] == O).all()))

# (2) proof of Lemma perm (a)
src_ok = all(sorted((r[1], r[2]) for r in rows if r[0] == j)[0][0] == 0
             and sorted((r[1], r[2]) for r in rows if r[0] == j)[-1][1] == 359
             and all(a[1] + 1 == b[0] for a, b in zip(sorted((r[1], r[2]) for r in rows if r[0] == j),
                                                      sorted((r[1], r[2]) for r in rows if r[0] == j)[1:]))
             for j in range(8))
report("for each j the column ranges are consecutive intervals from 0 to 359", src_ok)
img = []
for (j, vlo, vhi, c, kind, const, dl, om) in rows:
    e1 = vlo + const if kind == "+" else const - vlo
    e2 = vhi + const if kind == "+" else const - vhi
    img.append((c, min(e1, e2), max(e1, e2), j))
img.sort()
printed = sorted(PD.img_rows())
report("the 35 intervals printed in the proof of the lemma are the images of the 35 rows (class, interval, track)",
       printed == img, "%d printed" % len(printed))
img_ok = all([x for x in img if x[0] == c][0][1] == 0 and [x for x in img if x[0] == c][-1][2] == 359
             and all(a[2] + 1 == b[1] for a, b in zip([x for x in img if x[0] == c], [x for x in img if x[0] == c][1:]))
             for c in range(8))
report("for each c the image intervals are consecutive intervals from 0 to 359", img_ok)
pairs = set(zip(C.ravel().tolist(), B.ravel().tolist()))
report("(j, v) -> (c, b) is a bijection of {0..7} x {0..359}", len(pairs) == 2880
       and pairs == {(c, b) for c in range(8) for b in range(360)})
exc = np.zeros((4, 360), dtype=bool)
exc[0, 240:300] = True
same_rows = (B[:4] == B[4:]) & (D[:4] == D[4:]) & (O[:4] == O[4:])
report("tracks j and j+4 (j < 4): same b, delta, omega and another class c in every column, except exactly in the "
       "columns 240..299 of the tracks 0 and 4", bool((same_rows == ~exc).all()) and bool((C[:4] != C[4:])[~exc].all()))
report("rho_c: the eight odd residues modulo 16", sorted(PD.RHO) == [1, 3, 5, 7, 9, 11, 13, 15], str(PD.RHO))

# (3) the arrangement
for n in (1, 16, 57599, 57600, 57601, 60000, 5587199, 5587200, 5600000, 11116800):
    a = PD.pi_paper(n)
    b = PD.pi_lean(n, cells)
    t = 0 if n < 57600 else PD.params(n)[0]
    eq = len(a) == n and len(b) == n and bool((a == b).all())
    perm = bool((np.sort(a) == np.arange(1, n + 1)).all())
    extra = ""
    if n >= 57600:
        t, m, N = PD.params(n)
        lam = np.minimum(a[4 * m:8 * m:2], a[4 * m + 1:8 * m:2])
        shape = (bool((a[:4 * m] % 2 == 0).all()) and bool((np.sort(a[:4 * m]) == np.arange(2, N + 1, 2)).all())
                 and bool((a[4 * m:8 * m:2] + a[4 * m + 1:8 * m:2] == N).all())
                 and bool((np.sort(lam) == np.arange(1, N // 2, 2)).all())
                 and N <= n < N + 5529600 and t % 480 == 5)
        extra = "; first 4m entries = even numbers up to N, odd pairs of sum N, the lambda = odd numbers below N/2: %s" % shape
        eq &= shape
    report("n = %d (t = %d): printed definition = Lean definition entry for entry: %s; permutation: %s%s"
           % (n, t, bool((a == b).all()), perm, extra), eq and perm)

print("ALL PASS" if ok else "SOME CHECK FAILED")

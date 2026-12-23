#!/usr/bin/env python3
"""fig_three_densities.py -- Figure "three densities" (writes fig_three_densities.pdf).

One permutation pi of 1..16 and the three sets of values pi(i), 2 pi(i)+1, 3 pi(i)+1 (Definition def:S(3) with
(A,B) = (1,0), (2,1), (3,1)).  For each: the n+1 = 17 prefix sums in their interval {0,..,N}, N = A n(n+1)/2 + B n,
drawn to one scale, and under it, for every integer s in [1, N], a bar whose height is the number of runs with sum s.
pi is the first arrangement for n = 16 in the project's list of arrangements whose values 2 pi(i)+1 have all run
sums distinct (sequences/odd_perfect.txt of the archive; Table tab:perfect of the draft counts 165 of them up to
reversal).  It is typed in below and checked here: the script stops unless the 136 run sums of 2 pi + 1 are distinct.
All counts printed in the figure are computed here.      usage: python3 fig_three_densities.py"""
import os
from collections import Counter
from fractions import Fraction as F
from figstyle import plt, save, TEXTWIDTH, BLUE, VERM, GREEN, INK, GREY, LIGHT

HERE = os.path.dirname(os.path.abspath(__file__))
pi = (1, 2, 13, 9, 12, 7, 6, 14, 16, 15, 10, 8, 4, 5, 11, 3); n = len(pi)
assert sorted(pi) == list(range(1, n + 1))
ROWS = []
for (A, B, name) in ((1, 0, r"\pi(i)"), (2, 1, r"2\pi(i)+1"), (3, 1, r"3\pi(i)+1")):
    X = [0]
    for v in pi: X.append(X[-1] + A * v + B)
    N = X[-1]; assert N == A * n * (n + 1) // 2 + B * n
    r = Counter(X[j] - X[i] for i in range(n + 1) for j in range(i + 1, n + 1))
    ROWS.append(dict(A=A, B=B, name=name, X=X, N=N, r=r, distinct=len(r), ratio=F((n + 1) ** 2, N + 1)))
    print("values %d pi + %d: N + 1 = %d, (n+1)^2/(N+1) = %s = %.4f, runs %d, distinct sums %d, largest multiplicity %d"
          % (A, B, N + 1, ROWS[-1]["ratio"], float(ROWS[-1]["ratio"]), sum(r.values()), len(r), max(r.values())))
assert ROWS[1]["distinct"] == n * (n + 1) // 2 and ROWS[1]["N"] + 1 == (n + 1) ** 2      # the middle row is a Sidon set

H = 3.25                                    # inches; the vertical unit of the drawing is one inch
fig = plt.figure(figsize=(TEXTWIDTH, H))
ax = fig.add_axes([0, 0, 1, 1]); ax.axis("off")
NMAX = ROWS[-1]["N"]
ax.set_xlim(-78, NMAX + 16); ax.set_ylim(0, H)
U = 0.105                                   # height of one run in the bars
for k, R in enumerate(ROWS):
    top = H - 0.02 - 1.10 * k
    X, N, r = R["X"], R["N"], R["r"]
    head = (r"values $%s$:  $%d$ prefix sums among $N+1=%d$ integers,  $(n+1)^2/(N+1)=%s$;   $%d$ runs, $%d$ distinct sums"
            % (R["name"], n + 1, N + 1, ("%.2f" % float(R["ratio"])) if R["ratio"] != 1 else "1", sum(r.values()), R["distinct"]))
    ax.text(-78, top - 0.03, head, ha="left", va="top", fontsize=8.5)
    yp = top - 0.38                         # the prefix sums
    ax.plot([0, N], [yp, yp], color=INK, lw=0.6)
    for x in X: ax.plot([x, x], [yp - 0.055, yp + 0.055], color=INK, lw=1.1, solid_capstyle="butt")
    y0 = top - 0.90                         # base line of the bars
    ax.plot([0, N], [y0, y0], color=GREY, lw=0.4)
    for s, m in r.items():                  # the run sums: a bar of height m at s
        ax.plot([s, s], [y0, y0 + U * m], color=(VERM if m > 1 else BLUE), lw=(1.0 if m > 1 else 0.55), solid_capstyle="butt")
    ax.text(N + 3, yp, r"$%d$" % N, ha="left", va="center", fontsize=7.5, color=GREY)
    ax.text(-3, yp, r"$0$", ha="right", va="center", fontsize=7.5, color=GREY)
    ax.text(-14, yp, "prefix sums", ha="right", va="center", fontsize=7.5, color=GREY)
    ax.text(-14, y0 + U, "runs with\nthe sum $s$", ha="right", va="center", fontsize=7.5, color=GREY, linespacing=1.0)
# key for the bars, in the free corner at the upper right
kx = 205; ky = H - 0.02 - 0.90
ax.plot([kx, kx], [ky, ky + U], color=BLUE, lw=0.8, solid_capstyle="butt"); ax.text(kx + 6, ky + U / 2, "one run has this sum", va="center", fontsize=7.5)
ax.plot([kx, kx], [ky + 0.25, ky + 0.25 + 2 * U], color=VERM, lw=1.2, solid_capstyle="butt"); ax.text(kx + 6, ky + 0.25 + U, "two or three runs have it (height = number)", va="center", fontsize=7.5)
save(fig, os.path.join(HERE, "fig_three_densities.pdf"))

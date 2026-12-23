#!/usr/bin/env python3
"""fig_prefix_runs.py -- Figure "prefix sums and runs" (writes fig_prefix_runs.pdf).

The example of the introduction and of Example count:ex:four: pi = (2,4,1,3).
Upper line: the prefix sums P_0..P_4 = 0,2,6,7,10 of the values pi(i); a run is the segment between two of them
and its sum is the length of the segment; the runs (4) and (1,3) have the same sum 4.
Lower line, same unit of length: the prefix sums Q_k = 2 P_k + k = 0,5,14,17,24 of the values 2 pi(i) + 1; the
same two runs have the sums 9 and 10, and all ten differences are distinct.
Every number in the figure is computed here from pi; the script stops if a count differs from the draft's
(9 and 10 distinct sums).      usage: python3 fig_prefix_runs.py"""
import os
import numpy as np
from figstyle import plt, save, TEXTWIDTH, BLUE, VERM, INK, GREY, LIGHT

HERE = os.path.dirname(os.path.abspath(__file__))
pi = (2, 4, 1, 3); n = len(pi)
P = [0]
for v in pi: P.append(P[-1] + v)
Q = [2 * P[k] + k for k in range(n + 1)]
def sums(X): return [X[j] - X[i] for i in range(n + 1) for j in range(i + 1, n + 1)]
assert P == [0, 2, 6, 7, 10] and Q == [0, 5, 14, 17, 24]
assert len(sums(P)) == 10 and len(set(sums(P))) == 9 and len(set(sums(Q))) == 10
assert P[2] - P[1] == P[4] - P[2] == 4 and Q[2] - Q[1] == 9 and Q[4] - Q[2] == 10

fig = plt.figure(figsize=(TEXTWIDTH, 2.35))
ax = fig.add_axes([0, 0, 1, 1]); ax.axis("off")
ax.set_xlim(-7.4, 24.9); ax.set_ylim(-1.25, 4.15)
YT, YB = 2.55, 0.0                        # the two lines


def line(y, X, name, col, runs, gaps):
    N = X[-1]
    ax.plot([0, N], [y, y], color=INK, lw=0.8, zorder=1)
    for t in range(N + 1):                                    # every integer of the interval
        ax.plot([t, t], [y - 0.07, y + 0.07], color=GREY, lw=0.5, zorder=1)
    ax.plot(X, [y] * len(X), "o", color=INK, ms=4.6, zorder=3)
    for k, x in enumerate(X):
        ax.text(x, y - 0.25, "%d" % x, ha="center", va="top", fontsize=8.5)
    for k in range(n):                                        # the gaps = the entries
        ax.text((X[k] + X[k + 1]) / 2, y + 0.13, str(gaps[k]), ha="center", va="bottom", fontsize=8, color=GREY)
    for (i, j, lab, ls) in runs:                              # a run = the segment from X_i to X_j
        c = (X[i] + X[j]) / 2; r = (X[j] - X[i]) / 2; t = np.linspace(0, np.pi, 80)
        ax.plot(c + r * np.cos(t), y + 0.52 + 0.55 * np.sin(t), color=col, lw=1.3, ls=ls, zorder=2)
        for x in (X[i], X[j]): ax.plot([x, x], [y + 0.40, y + 0.52], color=col, lw=1.3, zorder=2)
        ax.text(c, y + 1.14, lab, ha="center", va="bottom", fontsize=8.5, color=INK)


line(YT, P, "P", VERM, [(1, 2, r"$4$", "-"), (2, 4, r"$1+3=4$", "--")], pi)
line(YB, Q, "Q", BLUE, [(1, 2, r"$9$", "-"), (2, 4, r"$3+7=10$", "--")], [2 * v + 1 for v in pi])

for y, ent, pre in ((YT, r"entries $\pi(i)$", r"prefix sums $P_k$"), (YB, r"entries $2\pi(i)+1$", r"prefix sums $Q_k=2P_k+k$")):
    ax.text(-0.7, y + 0.13, ent, ha="right", va="bottom", fontsize=8, color=GREY)
    ax.text(-0.7, y - 0.25, pre, ha="right", va="top", fontsize=8.5)
    ax.text(-0.7, y + 1.14, "sum of a run", ha="right", va="bottom", fontsize=8.5)
ax.text(12.2, YT + 0.62, r"$5$ points among $%d$ integers" % (P[-1] + 1), ha="left", va="center")
ax.text(12.2, YT + 0.12, r"$10$ runs, $%d$ distinct sums" % len(set(sums(P))), ha="left", va="center")
ax.text(12.2, YT - 0.38, r"the two marked runs have the same sum", ha="left", va="center", fontsize=8, color=GREY)
ax.text(24.85, YB - 0.95, r"$5$ points among $%d=5^2$ integers; $10$ runs, $%d$ distinct sums" % (Q[-1] + 1, len(set(sums(Q)))),
        ha="right", va="center")
save(fig, os.path.join(HERE, "fig_prefix_runs.pdf"))

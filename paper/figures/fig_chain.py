#!/usr/bin/env python3
"""fig_chain.py -- Figure "the chain with multiplier -2" (writes fig_chain.pdf and fig_chain.log).

The chain of Definition def:chain for the prime p (default 61: m = 60, h = 30, n = 120).
Upper panel: the orbit w(u-1)/p of -2, u in Z/m; the level c(u) is 2 where the point is above 1/2 and 1 where it
is below (Theorem thm:evenlaw(a)); the second half of the period is the mirror image of the first, because
w(u+h) = p - w(u).
Lower panel: for every cut of the chain, the number of runs of even length minus the number of distinct pairs
(length, sum) among them, COUNTED HERE by direct enumeration of the runs of the cut permutation; and the formula
h(h-1)/2 + e(e-1)/2 of Theorem thm:evenlaw(c).  The script stops if the two differ at any cut, if a cut is not a
permutation of 1..n, or if the least value is not h(h-1)/2 = n^2/32 - n/8.
usage: python3 fig_chain.py [p]"""
import os, sys
from figstyle import plt, save, TEXTWIDTH, BLUE, VERM, GREEN, INK, GREY, LIGHT

HERE = os.path.dirname(os.path.abspath(__file__))
p = int(sys.argv[1]) if len(sys.argv) > 1 else 61
m = p - 1; h = m // 2; n = 2 * m
w = [pow(p - 2, u, p) for u in range(m)]                       # w(u) = (-2)^u mod p
assert sorted(w) == list(range(1, p)), "-2 is not a primitive root modulo %d" % p
W = lambda u: w[u % m]
c = [(W(u) + 2 * W(u - 1)) // p for u in range(m)]             # the level
assert all((W(u) + 2 * W(u - 1)) % p == 0 for u in range(m))
assert all(c[u] in (1, 2) and (c[u] == 1) == (2 * W(u - 1) < p) and c[(u + h) % m] == 3 - c[u] for u in range(m))
chain = [0] * n
for t in range(m):
    chain[2 * t] = m + W(t); chain[2 * t + 1] = m + 1 - W(t - 1)
assert sorted(chain) == list(range(1, n + 1))


def even_loss(perm):
    """runs of even length minus distinct (length, sum) pairs among them, by enumeration"""
    P = [0]
    for v in perm: P.append(P[-1] + v)
    runs = 0; pairs = set()
    for L in range(2, n + 1, 2):
        for i in range(0, n - L + 1):
            runs += 1; pairs.add((L, P[i + L] - P[i]))
    return runs - len(pairs)


def formula(cut):
    s = cut // 2; r = (s + h) % m if cut % 2 == 0 else s
    e = sum(1 if c[u % m] == c[r] else -1 for u in range(s, s + h + 1))
    return h * (h - 1) // 2 + e * (e - 1) // 2, e


rows = []; log = ["p = %d, m = %d, h = %d, n = %d;  h(h-1)/2 = %d = n^2/32 - n/8" % (p, m, h, n, h * (h - 1) // 2),
                  "cut before position\tcounted\tformula\te"]
for cut in range(n):
    perm = chain[cut:] + chain[:cut]
    counted = even_loss(perm); f, e = formula(cut)
    assert counted == f, (cut, counted, f)
    rows.append((cut, counted, e)); log.append("%d\t%d\t%d\t%d" % (cut, counted, f, e))
assert min(r[1] for r in rows) == h * (h - 1) // 2 and 32 * h * (h - 1) // 2 == n * n - 4 * n
log.append("the count equals the formula at all %d cuts; least %d (at %d cuts), greatest %d" % (
    n, min(r[1] for r in rows), sum(r[1] == h * (h - 1) // 2 for r in rows), max(r[1] for r in rows)))
print(log[0]); print(log[-1])
open(os.path.join(HERE, "fig_chain.log"), "w").write("\n".join(log) + "\n")

fig = plt.figure(figsize=(TEXTWIDTH, 3.7))
ax1 = fig.add_axes([0.105, 0.585, 0.755, 0.385]); ax2 = fig.add_axes([0.105, 0.115, 0.755, 0.40], sharex=ax1)
us = list(range(m)); y = [W(u - 1) / p for u in us]
ax1.axhline(0.5, color=GREY, lw=0.6, ls="--")
ax1.axvline(h - 0.5, color=LIGHT, lw=0.6)
ax1.plot([u for u in us if c[u] == 2], [y[u] for u in us if c[u] == 2], "o", color=VERM, ms=4.2, mec=INK, mew=0.5)
ax1.plot([u for u in us if c[u] == 1], [y[u] for u in us if c[u] == 1], "o", color="white", ms=4.2, mec=INK, mew=0.8)
ax1.set_ylim(0, 1); ax1.set_yticks([0, 0.5, 1]); ax1.set_yticklabels(["$0$", "$1/2$", "$1$"])
ax1.set_ylabel(r"$w(u-1)/p$"); ax1.set_xlim(-1, m)
ax1.annotate("level $c(u)=2$\n(filled)", xy=(1.015, 0.75), xycoords="axes fraction", ha="left", va="center", fontsize=8)
ax1.annotate("level $c(u)=1$\n(open)", xy=(1.015, 0.25), xycoords="axes fraction", ha="left", va="center", fontsize=8)
ax1.annotate(r"$u=h$", xy=(h - 0.5, 1.0), xycoords=("data", "axes fraction"), xytext=(0, 2), textcoords="offset points",
             ha="center", va="bottom", fontsize=8, color=GREY)
ax1.tick_params(labelbottom=False)

base = h * (h - 1) // 2
ax2.axhline(base, color=GREY, lw=0.6, ls="--")
ev = [(r[0] // 2, r[1]) for r in rows if r[0] % 2 == 0]; od = [(r[0] // 2, r[1]) for r in rows if r[0] % 2 == 1]
ax2.plot([s for s, _ in ev], [v for _, v in ev], "-", color=BLUE, lw=0.6)
ax2.plot([s for s, _ in od], [v for _, v in od], "-", color=GREY, lw=0.6)
ax2.plot([s for s, _ in ev], [v for _, v in ev], "s", color=BLUE, ms=3.6, mec=INK, mew=0.4, label="cut before position $2s$")
ax2.plot([s for s, _ in od], [v for _, v in od], "D", color="white", ms=3.4, mec=INK, mew=0.7, label="cut before position $2s+1$")
top = max(r[1] for r in rows)
ax2.set_ylim(base - 0.07 * (top - base) - 1, top + 0.25 * (top - base))
ax2.set_ylabel("loss among runs\nof even length")
ax2.set_xlabel(r"$u$ (upper panel) and $s$ (lower panel), modulo $m=%d$" % m)
ax2.annotate("$h(h-1)/2$\n$=n^2/32-n/8$\n$=%d$" % base, xy=(1.015, (base - ax2.get_ylim()[0]) / (ax2.get_ylim()[1] - ax2.get_ylim()[0])),
             xycoords="axes fraction", ha="left", va="center", fontsize=8)
ax2.legend(loc="upper center", ncol=2, frameon=False, handletextpad=0.3, columnspacing=1.5, borderaxespad=0.1)
ax2.set_xticks(range(0, m + 1, 10))
save(fig, os.path.join(HERE, "fig_chain.pdf"))

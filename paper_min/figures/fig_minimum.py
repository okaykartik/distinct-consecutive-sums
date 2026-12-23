#!/usr/bin/env python3
"""fig_minimum.py -- Figure "the minimum: what is known" (writes fig_minimum.pdf and fig_minimum.log).

Horizontal: n (logarithmic).  Vertical: a number of distinct run sums divided by n^2 (logarithmic), so that a bound
of the form c n^theta is a straight line of slope theta - 2.  Drawn:
  * n(n+1)/2, the number of runs (the trivial upper bound for g);
  * (n+1) sqrt(n/8), the lower bound of Theorem thm:minlower (exponent 3/2);
  * g(n) for n <= 12: Table small:tab:values of the draft (exact enumeration; typed in below);
  * the base-3 digit-additive permutation of Theorem thm:digit(iii) at n = 2*3^k: its exact number of distinct run
    sums for k <= KMAX, COUNTED HERE (the permutation is built from Definition def:digit), and the two upper bounds
    8^k + 7^k + 2*3^k - 1 (Theorem thm:digit) and a_k + 7^k - 1 + 2*3^k (Proposition prop:recursion);
  * Korsky's announced bound 31^k + 35^k + 2*6^k at n = 2*6^k (cited in the draft; not checked by us);
  * the base-16 bound 4*132.8647^k + 2*16^k at n = 2*16^k (Theorem thm:base16, formal proof).
The script stops if the permutation built here is not the example printed in the draft (n = 18), if a count
exceeds a bound, or if a count differs from the project's stored value (k = 2..5: 96, 678, 4950, 36491).
usage: python3 fig_minimum.py [KMAX]      (default 8: n = 13122, about 86 million runs, under a minute)"""
import os, sys, math
import numpy as np
from figstyle import plt, save, TEXTWIDTH, BLUE, VERM, GREEN, INK, GREY, LIGHT

HERE = os.path.dirname(os.path.abspath(__file__))
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8


def digit_additive(b, k, rho, e):
    """Definition def:digit of the draft"""
    B = b ** k; out = []
    for j in range(B):
        d = [(j // b ** i) % b for i in range(k)]
        t = 0
        while t < k and d[t] == b - 1: t += 1
        x = 1 + sum(rho[d[i]] * b ** i for i in range(k))
        y = 2 * B if t == k else 2 * B - b ** (t + 1) + e[d[t]] * b ** t - sum(rho[d[i]] * b ** i for i in range(t + 1, k))
        out += [x, y]
    return out


def distinct_run_sums(p):
    n = len(p); P = np.concatenate(([0], np.cumsum(np.array(p, dtype=np.int64))))
    seen = np.zeros(int(P[-1]) + 1, dtype=bool)
    for i in range(n): seen[P[i + 1:] - P[i]] = True
    return int(seen.sum())


RHO, E = (2, 0, 1), (1, 2)
assert digit_additive(3, 2, RHO, E) == [9, 10, 7, 11, 8, 12, 3, 16, 1, 17, 2, 15, 6, 13, 4, 14, 5, 18]     # the draft's example
a = [1, 8]
while len(a) <= KMAX: a.append(9 * a[-1] - 12 * a[-2])
STORED = {2: 96, 3: 678, 4: 4950, 5: 36491}               # sequences/digit_additive_counts.csv of the archive, column S34
log = ["k\tn\tdistinct run sums (counted here)\tbound of thm:digit\tbound of prop:recursion\truns n(n+1)/2\tlower bound (n+1)sqrt(n/8)"]
B3 = []
for k in range(1, KMAX + 1):
    p = digit_additive(3, k, RHO, E); n = len(p); assert sorted(p) == list(range(1, n + 1))
    s = distinct_run_sums(p); b1 = 8 ** k + 7 ** k + 2 * 3 ** k - 1; b2 = a[k] + 7 ** k - 1 + 2 * 3 ** k
    assert s <= b2 <= b1 and (k not in STORED or STORED[k] == s) and 8 * s * s >= (n + 1) * (n * n + n + 2)
    B3.append((n, s, b1, b2)); log.append("%d\t%d\t%d\t%d\t%d\t%d\t%.1f" % (k, n, s, b1, b2, n * (n + 1) // 2, (n + 1) * math.sqrt(n / 8)))
    print(log[-1], flush=True)
open(os.path.join(HERE, "fig_minimum.log"), "w").write("\n".join(log) + "\n")

G = [1, 3, 5, 7, 10, 13, 17, 20, 25, 30, 33, 39]            # g(1..12), Table small:tab:values of the draft
XMAX = 2e9
fig = plt.figure(figsize=(TEXTWIDTH, 3.5))
ax = fig.add_axes([0.085, 0.125, 0.60, 0.855])
ax.set_xscale("log"); ax.set_yscale("log"); ax.set_xlim(3, XMAX); ax.set_ylim(1e-5, 1.0)
nn = np.logspace(math.log10(3), math.log10(XMAX), 300)
ax.plot(nn, nn * (nn + 1) / 2 / nn ** 2, color=GREY, lw=0.8)
ax.plot(nn, (nn + 1) * np.sqrt(nn / 8) / nn ** 2, color=INK, lw=1.3)
ax.plot(range(4, 13), [G[n - 1] / n ** 2 for n in range(4, 13)], "o", color=INK, ms=2.6)
# Korsky (cited), n = 2*6^k
kk = [k for k in range(1, 12) if 2 * 6 ** k <= XMAX]
ax.plot([2 * 6 ** k for k in kk], [(31 ** k + 35 ** k + 2 * 6 ** k) / (2 * 6 ** k) ** 2 for k in kk], "-x", color=GREY, lw=0.8, ms=4, mew=0.9)
# base 3: the two bounds for every k in range, the exact counts for k <= KMAX
kk = [k for k in range(1, 20) if 2 * 3 ** k <= XMAX]
while len(a) <= max(kk): a.append(9 * a[-1] - 12 * a[-2])
ax.plot([2 * 3 ** k for k in kk], [(8 ** k + 7 ** k + 2 * 3 ** k - 1) / (2 * 3 ** k) ** 2 for k in kk], ":", color=GREEN, lw=1.0)
ax.plot([2 * 3 ** k for k in kk], [(a[k] + 7 ** k - 1 + 2 * 3 ** k) / (2 * 3 ** k) ** 2 for k in kk], "-", color=GREEN, lw=1.0)
ax.plot([n for n, s, _, _ in B3], [s / n ** 2 for n, s, _, _ in B3], "o", color=GREEN, ms=4.2, mec=INK, mew=0.5)
# base 16 (Lean), n = 2*16^k
kk = [k for k in range(1, 9) if 2 * 16 ** k <= XMAX]
y16 = [(4 * 132.8647 ** k + 2 * 16 ** k) / (2 * 16 ** k) ** 2 for k in kk]
ax.plot([2 * 16 ** k for k in kk], y16, "-s", color=BLUE, lw=1.0, ms=4, mec=INK, mew=0.5)
cmp = []
for k in kk:                                 # the base-16 bound against the base-3 bound at the two neighbouring sizes 2*3^j
    n16 = 2 * 16 ** k; j = int(math.floor(math.log(n16 / 2, 3) + 1e-12))
    while len(a) <= j + 1: a.append(9 * a[-1] - 12 * a[-2])
    b3 = lambda i: (a[i] + 7 ** i - 1 + 2 * 3 ** i) / (2 * 3 ** i) ** 2
    cmp.append("base 16, k = %d, n = %d: bound/n^2 = %.5f (runs/n^2 = %.5f);  base 3 at n = %d: %.5f, at n = %d: %.5f"
               % (k, n16, y16[k - 1], (n16 + 1) / (2 * n16), 2 * 3 ** j, b3(j), 2 * 3 ** (j + 1), b3(j + 1)))
open(os.path.join(HERE, "fig_minimum.log"), "a").write("\n".join(cmp) + "\n"); print("\n".join(cmp))
ax.set_xlabel(r"$n$"); ax.set_ylabel(r"number of distinct run sums, divided by $n^2$")
ax.grid(True, which="major", color="#E6E6E6", lw=0.4); ax.set_axisbelow(True)


def lab(yend, ylab, text):
    """a label in the right margin at height ylab, joined by a thin line to the end of its curve at height yend"""
    ax.annotate(text, xy=(XMAX, yend), xytext=(XMAX * 2.2, ylab), ha="left", va="center", fontsize=8, color=INK,
                annotation_clip=False, linespacing=1.05, arrowprops=dict(arrowstyle="-", lw=0.4, color=GREY, shrinkA=1, shrinkB=1))


e3 = math.log(8, 3); er = math.log((9 + math.sqrt(33)) / 2, 3); e6 = math.log(35, 6); e16 = math.log(132.8647, 16)
print("exponents: log_6 35 = %.5f, log_3 8 = %.5f, log_3((9+sqrt33)/2) = %.5f, log_16 132.8647 = %.6f" % (e6, e3, er, e16))
assert e6 < 1.9843 and e3 < 1.8928 and er < 1.8185 and e16 < 1.763454
k3 = max(k for k in range(1, 20) if 2 * 3 ** k <= XMAX); n3 = 2 * 3 ** k3
k6 = max(k for k in range(1, 12) if 2 * 6 ** k <= XMAX)
lab(0.5, 0.62, "all runs, $n(n+1)/2$")
lab((31 ** k6 + 35 ** k6 + 2 * 6 ** k6) / (2 * 6 ** k6) ** 2, 0.20, "Korsky (announced), $n=2\\cdot6^k$:\nexponent $\\log_6 35<1.9843$")
lab((8 ** k3 + 7 ** k3 + 2 * 3 ** k3 - 1) / n3 ** 2, 0.042, "base 3, $n=2\\cdot3^k$, counting tuples\n(dotted): exponent $\\log_3 8<1.8928$")
lab((a[k3] + 7 ** k3 - 1 + 2 * 3 ** k3) / n3 ** 2, 0.0075, "base 3, counting values (line):\nexponent $<1.8185$; circles:\nthe exact count for $k\\leq%d$" % KMAX)
lab(y16[-1], 0.00095, "base 16, $n=2\\cdot16^k$ (squares),\nformal proof:\nexponent $<1.7635$")
ax.text(1.5e5, 6e-5, "lower bound $(n+1)\\sqrt{n/8}$:\nexponent $3/2$", fontsize=8, ha="right", va="center", linespacing=1.35)
ax.annotate("exact $g(n)$,\n$4\\leq n\\leq12$", xy=(6.3, G[5] / 36), xytext=(3.6, 0.012), fontsize=8, ha="left", va="center", linespacing=1.05,
            arrowprops=dict(arrowstyle="-", lw=0.4, color=GREY, shrinkA=1, shrinkB=3))
save(fig, os.path.join(HERE, "fig_minimum.pdf"))

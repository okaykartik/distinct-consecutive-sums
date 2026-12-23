#!/usr/bin/env python3
"""fig_ceilings.py -- Figure "the ceilings C_K" (writes fig_ceilings.pdf).

C_K is the largest value of the counting bound C(J) over the 2^K layouts J with K equal levels (Definition
proofs:def:layout, Table tab:levels of the draft).  The values are read from ceilings_exact.tsv, which
recompute_owner_chart.py writes (exact rational arithmetic; for K <= 12 over every layout, for K >= 13 a
floating-point pass over every layout followed by exact arithmetic on the layouts within 1e-9 of the best); if the
file is missing, K <= 16 is computed here.  The script stops if K <= 12 differs from the table of the draft.
Left: C_K for all K computed, the reference value 13/32, and the terms 13/32 - C_K that the second proposal of Remark rem:proposals
(Remark rem:proposals) adds up: K = 1, 3, 4, ..., 8, not K = 2.   Right: the same from K = 4 on, magnified.
The dotted line 0.40757... is the number C_infinity of Proposition open:prop:limit of the paper (the value of the bound at the stationary profile).
Set SHOW_LIMIT = False to leave it out.
usage: python3 fig_ceilings.py"""
import os
from fractions import Fraction as F
from figstyle import plt, save, TEXTWIDTH, BLUE, VERM, GREEN, INK, GREY, LIGHT
import levels as LV

HERE = os.path.dirname(os.path.abspath(__file__))
SHOW_LIMIT = True
CINF = 0.40757765921634482            # recompute_owner_chart.py, part C
TABLE = {1: F(3, 8), 2: F(25, 64), 3: F(85, 216), 4: F(103, 256), 5: F(649, 1600), 6: F(10529, 25920),
         7: F(8913, 21952), 8: F(1817, 4480), 9: F(527, 1296), 10: F(4071, 10000), 11: F(13007, 31944),
         12: F(433303, 1064448)}
path = os.path.join(HERE, "ceilings_exact.tsv")
if os.path.exists(path):
    CK = {int(l.split("\t")[0]): F(l.split("\t")[1]) for l in open(path).read().split("\n")[1:] if l}
else:
    CK = {K: LV.exhaustive(K)[0] for K in range(1, 17)}
assert all(CK[K] == TABLE[K] for K in TABLE)
KS = sorted(CK); REF = F(13, 32)
V = F(13, 32) - sum(REF - CK[K] for K in (1, 3, 4, 5, 6, 7, 8))
assert V == F(63443263, 177811200) == F(3, 8) - sum(REF - CK[K] for K in range(3, 9))
assert all(REF - CK[K] > 0 for K in range(1, 9)) and all(REF - CK[K] < 0 for K in KS if K >= 9)
print("K = 1 .. %d;  13/32 - sum over K = 1,3,...,8 of (13/32 - C_K) = %s;  largest C_K: %.8f at K = %d"
      % (KS[-1], V, float(max(CK.values())), max(CK, key=CK.get)))

fig = plt.figure(figsize=(TEXTWIDTH, 2.75))
axL = fig.add_axes([0.085, 0.16, 0.375, 0.80]); axR = fig.add_axes([0.575, 0.16, 0.335, 0.80])
tab = [K for K in KS if K <= 12]; new = [K for K in KS if K > 12]

# ---- left: all K
axL.axhline(float(REF), color=GREY, lw=0.7, ls="--")
if SHOW_LIMIT: axL.axhline(CINF, color=GREY, lw=0.7, ls=":")
for K in (1, 3, 4, 5, 6, 7, 8): axL.plot([K, K], [float(CK[K]), float(REF)], color=VERM, lw=2.2, solid_capstyle="butt", zorder=2)
axL.plot([2, 2], [float(CK[2]), float(REF)], color=GREY, lw=0.8, ls=(0, (2, 2)), zorder=2)
axL.plot(tab, [float(CK[K]) for K in tab], "o", color=INK, ms=3.6, zorder=3)
axL.plot(new, [float(CK[K]) for K in new], "o", color="white", mec=INK, mew=0.7, ms=3.6, zorder=3)
axL.set_xlim(0, KS[-1] + 1); axL.set_ylim(0.372, 0.4105)
axL.set_xticks([1, 4, 8, 12, 16, 20, 24]); axL.set_yticks([0.375, 0.38, 0.39, 0.40])
axL.set_yticklabels(["$3/8$", "$0.38$", "$0.39$", "$0.40$"])
axL.set_xlabel("$K$, the number of levels"); axL.set_ylabel("$C_K$")
axL.text(KS[-1] + 0.8, float(REF) - 0.0007, "$13/32$", ha="right", va="top", fontsize=8)
axL.annotate("the terms $\\frac{13}{32}-C_K$\nof the proposed sum:\n$K=1,3,\\ldots,8$", xy=(3.15, 0.3995), xytext=(9.5, 0.3835), fontsize=8,
             ha="left", va="center", linespacing=1.15, arrowprops=dict(arrowstyle="-", lw=0.4, color=GREY, shrinkA=2, shrinkB=1))
axL.annotate("$K=2$:\nnot counted", xy=(2.05, 0.3975), xytext=(2.9, 0.3765), fontsize=8, ha="left", va="center", linespacing=1.15,
             arrowprops=dict(arrowstyle="-", lw=0.4, color=GREY, shrinkA=1, shrinkB=1))

# ---- right: K >= 4, in units of 1/1000 above 13/32
u = lambda K: 1000 * float(CK[K] - REF)
axR.axhline(0, color=GREY, lw=0.7, ls="--")
if SHOW_LIMIT:
    axR.axhline(1000 * (CINF - float(REF)), color=GREY, lw=0.7, ls=":")
    axR.annotate("$0.40757\\ldots$", xy=(1.02, (1000 * (CINF - float(REF)) + 4.3) / 6.0), xycoords="axes fraction", fontsize=8, ha="left", va="center")
for K in (4, 5, 6, 7, 8): axR.plot([K, K], [u(K), 0], color=VERM, lw=2.2, solid_capstyle="butt", zorder=2)
kz = [K for K in KS if K >= 4]
axR.plot(kz, [u(K) for K in kz], "-", color=LIGHT, lw=0.6, zorder=1)
axR.plot([K for K in kz if K <= 12], [u(K) for K in kz if K <= 12], "o", color=INK, ms=3.6, zorder=3)
axR.plot([K for K in kz if K > 12], [u(K) for K in kz if K > 12], "o", color="white", mec=INK, mew=0.7, ms=3.6, zorder=3)
axR.set_xlim(3, KS[-1] + 1); axR.set_ylim(-4.3, 1.7)
axR.set_xticks([4, 8, 12, 16, 20, 24]); axR.set_yticks([-4, -3, -2, -1, 0, 1])
axR.set_xlabel("$K$"); axR.set_ylabel("$1000\\,(C_K-\\frac{13}{32})$")
axR.annotate("$13/32$", xy=(1.02, 4.3 / 6.0), xycoords="axes fraction", fontsize=8, ha="left", va="center")
axR.text(24.6, -2.55, "filled: $K\\leq12$\nopen: $13\\leq K\\leq24$", ha="right", va="center", fontsize=8, linespacing=1.15)
save(fig, os.path.join(HERE, "fig_ceilings.pdf"))

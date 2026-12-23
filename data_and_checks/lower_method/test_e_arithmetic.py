#!/usr/bin/env python3
"""test_e_arithmetic.py -- the arithmetic of the paragraph "The constant" of lower_new.tex, from the sum W to the
inequality (lower:eq:fin).  Exact integers and fractions.

Run:  python3 -I test_e_arithmetic.py > test_e_arithmetic.log
"""
from fractions import Fraction as F
import math

ok = True


def report(name, cond, detail=""):
    global ok
    ok &= bool(cond)
    print(("PASS " if cond else "FAIL ") + name + ("  [" + detail + "]" if detail else ""))


W = 43940436099955200
a, b = 127142465567, 358318080000
kappa0 = 2 * 21600 ** 2 * 250
report("kappa_0 = 2 * 21600^2 * 250 = 233280000000", kappa0 == 233280000000, str(kappa0))
report("W = 345600 * 127142465567 and 2 * 21600^2 * 11520^2 = 345600 * 358318080000",
       W == 345600 * a and 2 * 21600 ** 2 * 11520 ** 2 == 345600 * b)
report("345600 divides 11520^2, so (lower:eq:count) times 11520^2/345600 has integer coefficients",
       11520 ** 2 % 345600 == 0, "11520^2/345600 = %d" % (11520 ** 2 // 345600))
# (lower:eq:count): 2*21600^2 |S| >= W t^2 - 3282*480^2*kappa0*t.  Times 11520^2/345600, with N = 11520 t:
#   b |S| >= a N^2 - (11520/345600) * 3282*480^2*kappa0 * N
K1 = F(11520, 345600) * 3282 * 480 ** 2 * kappa0
report("K_1 = (11520/345600) * 3282 * 480^2 * kappa_0 is an integer below 5.9 * 10^18",
       K1.denominator == 1 and K1 < F(59, 10) * 10 ** 18, "K_1 = %d = %.5e" % (K1, float(K1)))
lhs_coeff = F(11520 ** 2, 345600)
report("the three terms of (lower:eq:count) times 11520^2/345600 are those of (lower:eq:N)",
       lhs_coeff * 2 * 21600 ** 2 == b and lhs_coeff * W == a * 11520 ** 2
       and lhs_coeff * 3282 * 480 ** 2 * kappa0 == K1 * 11520)
tail = a * 11059200
K2 = K1 + tail
report("K_2 = K_1 + 127142465567 * 11059200 < 7.3 * 10^18 <= 10^26; the tail term is below 1.5 * 10^18",
       K2 < F(73, 10) * 10 ** 18 and K2 <= 10 ** 26 and tail < F(15, 10) * 10 ** 18,
       "K_2 = %d = %.5e, tail term %.5e" % (K2, float(K2), float(tail)))
report("11059200 = 2 * 5529600 and 5529600 = 480 * 11520; (n - 5529600)^2 >= n^2 - 11059200 n",
       11059200 == 2 * 5529600 and 5529600 == 480 * 11520)
report("for n < 5529600: 127142465567 n < 127142465567 * 5529600 < 7.1 * 10^17 <= K_2",
       a * 5529600 < F(71, 10) * 10 ** 17 and a * 5529600 <= K2, "%.5e" % float(a * 5529600))
# the range of n for a given t
good = True
for n in (57600, 57601, 5529599, 5529600, 5587199, 5587200, 10 ** 7, 10 ** 9 + 7, 10 ** 15 + 3):
    t = 480 * ((n - 57600) // 5529600) + 5
    N = 11520 * t
    good &= t % 480 == 5 and N <= n < N + 5529600
    if n >= 5529600:
        good &= 0 <= n - 5529600 < N and N * N >= n * n - 11059200 * n
report("t = 5 mod 480, N <= n < N + 5529600, and N^2 >= n^2 - 11059200 n for n >= 5529600 (sample of n)", good)
report("the fraction: gcd(127142465567, 358318080000) = 1; it exceeds 0.3548312",
       math.gcd(a, b) == 1 and F(a, b) > F(3548312, 10 ** 7), "%.13f" % (a / b))
# the formal constant, for comparison
kap = 72752902963201000
K1f = F(11520, 345600) * 3282 * 480 ** 2 * kap
report("with the formal constant 72752902963201000 in the place of kappa_0 the same two steps give a linear term "
       "below 10^26 (the term of Theorem thm:lower)", K1f + tail <= 10 ** 26 and kappa0 <= kap,
       "%.5e" % float(K1f + tail))
print("     the inequality 358318080000 |S| + K_2 n >= 127142465567 n^2 is void for n <= K_2/127142465567 = %d"
      % (K2 // a))
print("ALL PASS" if ok else "SOME CHECK FAILED")

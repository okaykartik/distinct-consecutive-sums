# Coordinator's own check of Section 2 of draft v2: the window count, the constants of its corollary, and the
# bounds of the parity profile.  Exact (fractions).  The enumeration over all permutations is verify_sec2_enum.c.
import random
from fractions import Fraction as F
from math import comb, isqrt
random.seed(5); viol = tests = 0
for _ in range(3000):
    N = random.randint(3, 120); m = random.randint(2, min(N + 1, 14)); Q = sorted(random.sample(range(N + 1), m))
    D = len({Q[j] - Q[i] for i in range(m) for j in range(i + 1, m)}); ell = comb(m, 2) - D
    for u in range(2, N + 3):
        tests += 1
        if F(u - 1) * ell < F(m * m * u * u, 2 * (N + u)) - F(m * u, 2) - F(u * (u - 1), 2): viol += 1
print('window proposition: instances', tests, 'violations', viol)
# corollary (a): ((3 - 2 sqrt 2)/4) n^2 - n - 1 is positive from n = 25 on:  (3n^2 - 4n - 4)^2 > 8 n^4  and 3n^2-4n-4 > 0
first = next(n for n in range(1, 200) if 3 * n * n - 4 * n - 4 > 0 and (3 * n * n - 4 * n - 4) ** 2 > 8 * n ** 4)
print('corollary (a): the bound is positive first at n =', first)
# sqrt(2)/2 - 1/4 < 0.4572  <=>  sqrt 2 < 1.4144  <=>  2 < 1.4144^2 ;  and > 0.4571
print('sqrt(2)/2 - 1/4 lies in (0.4571, 0.4572):', F(14142, 10000) ** 2 < 2 < F(14144, 10000) ** 2)
# corollary (b): N + 1 - (n+1)^2 for A >= 2, coprime B
ok = True
for A in range(2, 9):
    for B in range(0, 12):
        from math import gcd
        if gcd(A, B) != 1: continue
        for n in range(1, 60):
            N = A * n * (n + 1) // 2 + B * n
            d = N + 1 - (n + 1) ** 2
            ok &= d >= 0 and ((d == 0) == ((A, B) == (2, 1)) or n == 1 and d == 0 and A + B == 3)
print('corollary (b): (n+1)^2 <= N+1 for A >= 2, with equality for (A,B) = (2,1) (and trivially at n = 1 when A+B = 3):', ok)
# parity profile: the two bounds and the claims after the proposition
okb = True
for n in range(1, 400):
    m = (n + 1) // 2; a = m // 2 + 1; b = (m + 1) // 2
    Te1 = n * (n + 1) // 4 + b * (n + 1 - b); Te0 = n * (n + 1) // 4 + a * (n + 1 - a)
    okb &= Te0 >= Te1 and F(Te0) <= F(7 * n * n, 16) + F(9 * n, 8) and F(Te1) >= F(7 * n * n, 16) + F(n - 1, 2)
    if n % 4 == 0: okb &= F(Te1) == F(7 * n * n, 16) + F(n, 2) and F(Te0) == F(7 * n * n, 16) + n
print('parity profile: second value is the larger, at most 7n^2/16 + 9n/8, at least 7n^2/16 + (n-1)/2; exact values for 4 | n:', okb)
print('e1 = 0 bound below the number of runs for n in', [n for n in range(1, 40) if n*(n+1)//4 + (((n+1)//2+1)//2)*(n+1-((n+1)//2+1)//2) < comb(n+1,2)][:6], '...')
print('e0 = 0 bound below the number of runs for n in', [n for n in range(1, 40) if n*(n+1)//4 + (((n+1)//2)//2+1)*(n-((n+1)//2)//2) < comb(n+1,2)][:6], '...')

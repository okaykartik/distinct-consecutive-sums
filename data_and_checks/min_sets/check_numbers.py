# Every decimal printed in min_new.tex, by exact integer or rational arithmetic (no floating point in the checks).
# Run (in this directory):  python3 check_numbers.py > check_numbers.log
import sys
from fractions import Fraction
from math import isqrt, log

ok = True


def req(cond, msg):
    global ok
    print('  %-96s %s' % (msg, 'ok' if cond else 'FAIL'))
    if not cond:
        ok = False


def log_between(x_num, x_den, base, lo, hi, D=10000):
    """lo/D < log_base(x_num/x_den) < hi/D, by integer powers."""
    return (x_num ** D > base ** lo * x_den ** D) and (x_num ** D < base ** hi * x_den ** D)


print('exponents')
req(log_between(150, 1, 16, 18072, 18073), '1.8072 < log_16 150 < 1.8073   (float: %.6f)' % (log(150) / log(16)))
req(log_between(28, 1, 43, 8859, 8860), '0.8859 < log_43 28 < 0.8860, so 1.8859 < 1 + log_43 28 < 1.8860   (float: %.6f)' % (1 + log(28) / log(43)))
# c = log(43/28)/log 43 = 1 - log_43 28
req(log_between(43, 28, 43, 1140, 1141), '0.1140 < log(43/28)/log 43 < 0.1141   (float: %.6f)' % (log(43 / 28) / log(43)))
req(log_between(43 ** 1, 28, 43, 114050, 114060, D=1000000), '0.114050 < log(43/28)/log 43 < 0.114060 (the paper of Ruzsa and Solymosi prints 0.11406)')
# lambda' = 4 + 2 sqrt 2: 6.82842 < lambda' < 6.82843
req(282842 ** 2 < 8 * 10 ** 10 < 282843 ** 2, '2.82842 < 2 sqrt 2 < 2.82843, so 6.82842 < 4 + 2 sqrt 2 < 6.82843')
req(682842 ** 10000 > 3 ** 17486 * 10 ** 50000 and 682843 ** 10000 < 3 ** 17487 * 10 ** 50000,
    '1.7486 < log_3 (4 + 2 sqrt 2) < 1.7487   (float: %.6f)' % (log(4 + 2 * 2 ** 0.5) / log(3)))
# alpha' = 1/2 + 1/sqrt 2 < 1.21  <=>  1/sqrt 2 < 0.71  <=>  1 < 0.71^2 * 2 = 1.0082
req(Fraction(71, 100) ** 2 * 2 > 1, '1/2 + 1/sqrt 2 < 1.21')
req(log_between(35, 1, 6, 19842, 19843), '1.9842 < log_6 35 < 1.9843, so 0.0157 < 2 - log_6 35 < 0.0158   (float: %.6f)' % (2 - log(35) / log(6)))
# lambda = (9 + sqrt 33)/2: 7.37228 < lambda < 7.37229 (as in the paper)
req((2 * 737228 - 900000) ** 2 < 33 * 10 ** 10 < (2 * 737229 - 900000) ** 2, '7.37228 < (9 + sqrt 33)/2 < 7.37229')
req(737228 ** 10000 > 3 ** 18184 * 10 ** 50000 and 737229 ** 10000 < 3 ** 18185 * 10 ** 50000,
    '1.8184 < log_3 lambda < 1.8185, so 0.1815 < 2 - log_3 lambda < 0.1816')
req(1328647 ** 500000 < 10 ** 2000000 * 16 ** 881727 and 1328647 ** 1000000 > 10 ** 4000000 * 16 ** 1763453,
    '1.763453 < theta = log_16 132.8647 < 1.763454, so 0.236546 < 2 - theta < 0.236547')

# five decimals of log_3 (4 + 2 sqrt 2): 6.828427 < lambda' < 6.828428
req(2828427 ** 2 < 8 * 10 ** 12 < 2828428 ** 2, '6.828427 < 4 + 2 sqrt 2 < 6.828428')
req(6828427 ** 100000 > 3 ** 174865 * 10 ** 600000 and 6828428 ** 100000 < 3 ** 174866 * 10 ** 600000,
    '1.74865 < log_3 (4 + 2 sqrt 2) < 1.74866')
req(Fraction(17487, 10000) + Fraction(2513, 10000) == 2 and Fraction(18073, 10000) + Fraction(1927, 10000) == 2,
    '2 - 1.7487 = 0.2513 and 2 - 1.8073 = 0.1927')

print('constants of the closed estimates')
# 2^1.5 > 2.82: 2^3 = 8 > 2.82^2 = 7.9524
req(8 > Fraction(282, 100) ** 2, '2^(3/2) > 2.82')
req(Fraction(822, 100) / Fraction(282, 100) < 3, '8.22 / 2.82 < 3     (difference set, base 3)')
req(Fraction(521, 100) / Fraction(282, 100) < 2, '5.21 / 2.82 < 2     (sumset, base 3)')
req(Fraction(3) / Fraction(282, 100) < 2, '3 / 2.82 < 2        (sumset, base 16)')

print('the Sidon set of Ruzsa and Solymosi')
S = [0, 1, 3, 7, 12, 22, 30]
req(len({x - y for x in S for y in S}) == 43 and len({x + y for x in S for y in S}) == 28,
    '{0,1,3,7,12,22,30} has 43 differences and 28 sums')

print('sizes: the number of sums and of runs')
for n in (6, 18, 54, 32, 512, 8192):
    print('  n = %5d: |A| = %5d, |A|(|A|+1)/2 = %9d, n(n+1)/2 = %9d' % (n, n + 1, (n + 1) * (n + 2) // 2, n * (n + 1) // 2))

print('RESULT:', 'PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)

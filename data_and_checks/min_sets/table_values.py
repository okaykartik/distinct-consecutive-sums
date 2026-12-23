# The entries of the table of exact counts in min_new.tex that are not printed by test_paper_patterns.py:
# the bound 8*132.8647^k + 2n + 1 for |A-A| in base 16 (exact rational, and rounded down), the largest
# possible values |A|^2-|A|+1 of |A-A| and |A|(|A|+1)/2 of |A+A|, and the ratios quoted in the text.
# Run (in this directory):  python3 table_values.py > table_values.log
from fractions import Fraction
print('base 16: bound 8*132.8647^k + 2n + 1 for |A-A|')
for k in (1, 2, 3):
    n = 2 * 16 ** k
    v = Fraction(8 * 1328647 ** k, 10 ** (4 * k)) + 2 * n + 1
    print('  k=%d n=%d: exact %s = %s, rounded down %d' % (k, n, v, float(v), v.numerator // v.denominator))
print('largest possible values for a set of |A| = n+1 integers: |A-A| <= |A|^2-|A|+1, |A+A| <= |A|(|A|+1)/2')
for b, ks in ((3, range(1, 9)), (16, range(1, 4))):
    for k in ks:
        n = 2 * b ** k; m = n + 1
        print('  base %2d k=%d n=%5d |A|=%5d  |A|^2-|A|+1=%10d  |A|(|A|+1)/2=%10d' % (b, k, n, m, m * m - m + 1, m * (m + 1) // 2))
# exact counts from test_paper_patterns.log
S3 = [15, 96, 678, 4950, 36491, 269059, 1979393, 14524617]
AA3 = [24, 130, 794, 5049, 32566, 211261, 1374907, 8971761]
print('base 3: ratios of consecutive exact counts (|A-A|, |A+A|)')
for k in range(1, 8):
    print('  k=%d -> %d: %.4f  %.4f' % (k, k + 1, (2 * S3[k] + 1) / (2 * S3[k - 1] + 1), AA3[k] / AA3[k - 1]))

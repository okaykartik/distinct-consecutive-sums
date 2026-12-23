"""Witness for Erdős #34 with constant 4717/13824 ~ 0.3412182 (exact counts: for m == 1 mod 216,
S = (4717/54) m^2 + (343/54) m + 8/27, n = 16m; fit on m = 649, 1081, 1513 predicts m = 1945, 2377 exactly).
Even blocks as in the 6277/18432 design (perfect even-sum coverage); odd lanes re-split between B0 and B1.
n = 16m (+ alternating tail), period i (0 <= i < m):
  B0: 16m-7-8i, 3+8i,      8m+5+8i,  8m-1-8i
  B1: 8m+3+8i,  8m-7-8i,   16m-1-8i, 5+8i
  B2: 16m-2-8i, 4+8i,      16m-6-8i, 8+8i
  B3: 8m-2-8i,  8m+4+8i,   8m-6-8i,  8m+8+8i
Leading-order classes: m not== 0 (mod 3) give 4717/13824; m == 0 gives 0.3313440.
Usage: python -I witness_4717.py n [n2 ...]
"""
import sys


def witness(n):
    m = n // 16
    if m > 1 and m % 3 == 0:
        m -= 1
    p = []
    for i in range(m): p += [16 * m - 7 - 8 * i, 3 + 8 * i, 8 * m + 5 + 8 * i, 8 * m - 1 - 8 * i]
    for i in range(m): p += [8 * m + 3 + 8 * i, 8 * m - 7 - 8 * i, 16 * m - 1 - 8 * i, 5 + 8 * i]
    for i in range(m): p += [16 * m - 2 - 8 * i, 4 + 8 * i, 16 * m - 6 - 8 * i, 8 + 8 * i]
    for i in range(m): p += [8 * m - 2 - 8 * i, 8 * m + 4 + 8 * i, 8 * m - 6 - 8 * i, 8 * m + 8 + 8 * i]
    tail = list(range(16 * m + 1, n + 1)); lo, hi = 0, len(tail) - 1
    while lo <= hi:
        p.append(tail[hi]); hi -= 1
        if lo <= hi: p.append(tail[lo]); lo += 1
    assert sorted(p) == list(range(1, n + 1))
    return p, m


def distinct_sums(p):
    seen, ending = 0, 0
    for x in p:
        ending = (ending << x) | (1 << x)
        seen |= ending
    return seen.bit_count()


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        n = int(arg); p, m = witness(n); S = distinct_sums(p)
        print(n, m, S, f"{S / n / n:.6f}")

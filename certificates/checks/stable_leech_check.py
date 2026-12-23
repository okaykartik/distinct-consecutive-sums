#!/usr/bin/env python3
"""
Exact reproducible audit for lean_oe/StableLeech.lean (METH-103 ✓, CNT-24 ✓).

Verifies:
  1. High-precision (50-digit Decimal) optimal Leech single-cosine constant:
       x0 = first positive root of tan(x) = x  ≈ 4.493409457909064...
       sin(x0)/x0 = -1/sqrt(1 + x0^2)          ≈ -0.2172336282112217...
       c_opt = 2 + 2/sqrt(1 + x0^2)            ≈ 2.4344672564224433... < 2.43447
     Confirming that the earlier prose value 2.43447 was upward-rounded (false),
     while 2434467/1000000 = 2.434467 is true to all 6 decimal places, and the
     gap-blind ceiling is 3565533/8000000 = 0.445691625 < 0.445692 < 0.44635.
  2. Exact Fraction verification of all 13 Pythagorean squaring steps s_0..s_13
     (R = 2^13 = 8192, tw = 17141/62500000, delta = 10^-11, alpha = 434467/1000000)
     and the master certificate Im(psi(s_13)) + 8191*delta + 2*R*tw^3 <= -alpha*R*tw.
  3. Direct finite-set checks of all Lean theorems (bochner_diffMult_identity,
     stable_leech_dirichlet, dirichlet_kernel_leech_bound, stable_leech_bound,
     leech_1956_erdos170_bound, partial_diff_ceiling, gap_blind_erdos34_ceiling,
     gap_blind_erdos34_perm_ceiling) on:
       - Wichmann complete sparse rulers W(r, 2r) for r = 2..15 (Erdos #170, h = 0),
       - B6 x Singer partial difference bases for q = 2, 3, 5, 7, 11 (approaching 31/72),
       - Permutations of {1..n} (increasing, snake, random) verifying exact equality
         distinctSumCount == posDiffCount(prefix_sums, n(n+1)/2) and strict slacks.

Pure Python 3 standard library only (`python3 -I`).
"""

from decimal import Decimal, getcontext
from fractions import Fraction as Fr
import math
import random


def sin_dec(x: Decimal) -> Decimal:
    t = x
    s = x
    x2 = x * x
    for k in range(1, 65):
        t = -t * x2 / ((2 * k) * (2 * k + 1))
        s += t
    return s


def cos_dec(x: Decimal) -> Decimal:
    t = Decimal(1)
    s = Decimal(1)
    x2 = x * x
    for k in range(1, 65):
        t = -t * x2 / ((2 * k - 1) * (2 * k))
        s += t
    return s


def psi_fr(t: Fr):
    d = 1 + t * t
    return ((1 - t * t) / d, (2 * t) / d)


def qc_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def qc_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def qc_normsq(a):
    return a[0] * a[0] + a[1] * a[1]


def wichmann_ruler(r: int, s: int):
    """Wichmann complete sparse ruler W(r, s) of marks M = 4r + s + 3."""
    gaps = (
        [1] * r
        + [r + 1]
        + [2 * r + 1] * r
        + [4 * r + 3] * s
        + [2 * r + 2] * (r + 1)
        + [1] * r
    )
    marks = [0]
    for g in gaps:
        marks.append(marks[-1] + g)
    return marks


def gf_singer(q: int):
    """Construct a Singer planar difference set mod v = q^2 + q + 1 for prime q."""
    # Find primitive cubic polynomial x^3 - c2 x^2 - c1 x - c0 over GF(q)
    v = q * q + q + 1
    order = q**3 - 1

    def poly_mul(a, b, c):
        # Multiply polynomials of deg < 3 mod (x^3 - (c0 + c1 x + c2 x^2))
        res = [0] * 5
        for i in range(3):
            for j in range(3):
                res[i + j] = (res[i + j] + a[i] * b[j]) % q
        for deg in (4, 3):
            coef = res[deg]
            if coef:
                for k in range(3):
                    res[deg - 3 + k] = (res[deg - 3 + k] + coef * c[k]) % q
                res[deg] = 0
        return (res[0], res[1], res[2])

    def poly_pow(base, exp, c):
        res = (1, 0, 0)
        b = base
        e = exp
        while e > 0:
            if e & 1:
                res = poly_mul(res, b, c)
            b = poly_mul(b, b, c)
            e >>= 1
        return res

    # Prime factors of order
    tmp = order
    pf = []
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            pf.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        pf.append(tmp)

    gen_c = None
    for c0 in range(1, q):
        for c1 in range(q):
            for c2 in range(q):
                c = (c0, c1, c2)
                if poly_pow((0, 1, 0), order, c) != (1, 0, 0):
                    continue
                if all(poly_pow((0, 1, 0), order // p, c) != (1, 0, 0) for p in pf):
                    gen_c = c
                    break
            if gen_c is not None:
                break
        if gen_c is not None:
            break
    assert gen_c is not None, f"No primitive cubic found for prime q={q}"

    cur = (1, 0, 0)
    D = []
    for k in range(v):
        if cur[2] == 0:
            D.append(k)
        cur = poly_mul(cur, (0, 1, 0), gen_c)
    assert len(D) == q + 1
    return D, v


def diff_stats(A, N):
    A_sorted = sorted(A)
    assert len(set(A_sorted)) == len(A_sorted)
    assert all(0 <= x <= N for x in A_sorted)
    mult = [0] * (N + 1)
    m = len(A_sorted)
    for i in range(m):
        ai = A_sorted[i]
        for j in range(i + 1, m):
            mult[A_sorted[j] - ai] += 1
    pos = sum(1 for d in range(1, N + 1) if mult[d] > 0)
    holes = N - pos
    return mult, pos, holes


def dirichlet_re_float(theta: float, N: int) -> float:
    # Re(sum_{d=1}^N e^{i d theta}) = (sin((N + 1/2) theta) / (2 sin(theta/2))) - 1/2
    if abs(theta) < 1e-15:
        return float(N)
    return math.sin((N + 0.5) * theta) / (2.0 * math.sin(0.5 * theta)) - 0.5


def main():
    print("=== Part 1: Exact Leech Single-Cosine Optimum (50-digit Decimal) ===")
    getcontext().prec = 55
    lo, hi = Decimal("4.49"), Decimal("4.50")
    for _ in range(190):
        mid = (lo + hi) / 2
        if sin_dec(mid) - mid * cos_dec(mid) < 0:
            hi = mid
        else:
            lo = mid
    x0 = (lo + hi) / 2
    val_min = sin_dec(x0) / x0
    c_opt = Decimal(2) - Decimal(2) * val_min
    gap_blind_opt = (Decimal(6) - c_opt) / Decimal(8)
    print(f"  x0 (tan x = x)      = {str(x0)[:36]}")
    print(f"  sin(x0)/x0          = {str(val_min)[:36]}")
    print(f"  2 + 2/sqrt(1+x0^2)  = {str(c_opt)[:36]}")
    print(f"  2.43447 - c_opt     = {Decimal('2.43447') - c_opt:.18f}  (> 0 => 2.43447 is FALSE)")
    print(f"  c_opt - 2.434467    = {c_opt - Decimal('2.434467'):.18f}  (> 0 => 2.434467 is TRUE)")
    print(f"  gap-blind analytic  = {str(gap_blind_opt)[:36]}")
    print(f"  Lean gap-blind cert = 3565533/8000000 = {3565533 / 8000000:.10f} < 0.445692 < Konieczny 0.44635")
    assert c_opt < Decimal("2.43447")
    assert c_opt > Decimal("2.434467")

    print("\n=== Part 2: Exact Rational 13-Step Squaring Chain (matching StableLeech.lean) ===")
    R = 8192
    tw = Fr(17141, 62500000)
    delta = Fr(1, 10**11)
    alpha = Fr(434467, 1000000)
    s_chain = [
        tw,
        Fr(13712801, 25000000000),
        Fr(109702441, 100000000000),
        Fr(109702573, 50000000000),
        Fr(109703101, 25000000000),
        Fr(219410427, 25000000000),
        Fr(438854657, 25000000000),
        Fr(877979863, 25000000000),
        Fr(1758128127, 25000000000),
        Fr(14134931059, 100000000000),
        Fr(1442309921, 5000000000),
        Fr(15732178783, 25000000000),
        Fr(208374028883, 100000000000),
        Fr(-24940236443, 20000000000),
    ]
    max_ns = Fr(0)
    for k in range(13):
        ns = qc_normsq(qc_sub(qc_mul(psi_fr(s_chain[k]), psi_fr(s_chain[k])), psi_fr(s_chain[k + 1])))
        assert ns <= delta * delta, f"step {k} exceeded delta^2"
        if ns > max_ns:
            max_ns = ns
    z13 = psi_fr(s_chain[13])
    assert z13[1] == Fr(-997609457720000000000, 1022015393832745292249)
    lhs_cert = z13[1] + 8191 * delta + 2 * R * (tw**3)
    rhs_cert = -(alpha * R * tw)
    assert lhs_cert <= rhs_cert
    assert (2 + alpha) * (R - 1) + 2 <= 20000
    print(f"  All 13 steps verified: max |psi(s_k)^2 - psi(s_{{k+1}})|^2 = {float(max_ns):.3e} <= 1e-22")
    print(f"  psi(s_13).im = -997609457720000000000 / 1022015393832745292249 = {float(z13[1]):.12f}")
    print(f"  Master certificate margin (rhs - lhs) = {float(rhs_cert - lhs_cert):.3e} > 0  [PASS]")
    print(f"  Constant budget: (2 + alpha)*(R - 1) + 2 = {float((2 + alpha)*(R - 1) + 2):.4f} <= 20000  [PASS]")

    print("\n=== Part 3: Wichmann Complete Sparse Rulers W(r, 2r) (Erdos #170, h = 0) ===")
    x0_f = float(x0)
    for r in [2, 3, 5, 8, 12, 15]:
        A = wichmann_ruler(r, 2 * r)
        N = A[-1]
        M = len(A)
        _, pos, holes = diff_stats(A, N)
        assert holes == 0 and pos == N
        assert 2434467 * N <= 1000000 * (M * M) + 20000000000
        # Exact Dirichlet check at theta = x0 / N:
        K = dirichlet_re_float(x0_f / N, N)
        margin = M * M + 4 * holes - 2 * N + 2 * K
        assert margin >= -1e-9
        print(f"  W({r:2d},{2*r:2d}): M={M:3d}, N={N:5d}, h=0, M^2/N={M*M/N:.6f} >= 2.434467, dirichlet_margin={margin:9.3f}")

    print("\n=== Part 4: B6 x Singer Partial Difference Bases (gap-blind lower witness -> 31/72) ===")
    B6 = [0, 1, 4, 10, 12, 17]
    for q in [2, 3, 5, 7, 11]:
        D, v = gf_singer(q)
        A = [v * x + d for x in B6 for d in D]
        n = 6 * (q + 1) - 1
        T = n * (n + 1) // 2
        _, pos, holes = diff_stats(A, T)
        assert pos == (31 * v - 1) // 2
        M = len(A)
        assert M == n + 1
        assert 2434467 * T <= 1000000 * (M * M + 4 * holes) + 20000000000
        assert 4000000 * pos <= 1000000 * (M * M) + 1565533 * T + 20000000000
        assert 8000000 * pos <= 3565533 * n * n + 5565533 * n + 40002000000
        K = dirichlet_re_float(x0_f / T, T)
        margin = M * M + 4 * holes - 2 * T + 2 * K
        assert margin >= -1e-9
        print(
            f"  q={q:2d} (v={v:3d}, n={n:2d}, T={T:4d}): pos={pos:4d} "
            f"({pos/(n*n):.6f} -> 31/72=0.430556), h={holes:4d}, dirichlet_margin={margin:9.2f}"
        )

    print("\n=== Part 5: Permutations of {1..n} (exact prefix bijection & gap-blind ceiling) ===")
    rng = random.Random(20261216)
    cases = []
    for n in [40, 80, 120]:
        inc = list(range(1, n + 1))
        snake = []
        for i in range(n // 2):
            snake.extend([i + 1, n - i])
        rnd = list(range(1, n + 1))
        rng.shuffle(rnd)
        cases.extend([(f"inc_{n}", inc), (f"snake_{n}", snake), (f"rand_{n}", rnd)])
    for label, pi in cases:
        n = len(pi)
        T = n * (n + 1) // 2
        # Direct consecutive run sums
        S_set = set()
        for i in range(n):
            acc = 0
            for j in range(i, n):
                acc += pi[j]
                S_set.add(acc)
        S = len(S_set)
        # Prefix sums
        A = [0]
        for x in pi:
            A.append(A[-1] + x)
        _, pos, holes = diff_stats(A, T)
        assert S == pos
        assert 8000000 * S <= 3565533 * n * n + 5565533 * n + 40002000000
        assert 1000000 * S <= 445692 * n * n + 695692 * n + 5000250000
        K = dirichlet_re_float(x0_f / T, T)
        margin = (n + 1) ** 2 + 4 * holes - 2 * T + 2 * K
        assert margin >= -1e-9
        if n == 120:
            print(
                f"  {label:10s}: n={n:3d}, T={T:4d}, S=pos={S:4d} ({S/(n*n):.6f} <= 0.445692), "
                f"dirichlet_margin={margin:9.2f}"
            )

    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()

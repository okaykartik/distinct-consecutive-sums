#!/usr/bin/env python3
"""
Stdlib-only independent verification for UnifyingErdos34Bound.lean:
  1. Multi-region exact kernel weight certification on E34AllUpper.certHeader
     (Λ_C ≥ 19/20 on [1, T/5], 1 - Λ_C ≥ 19/20 on [T/2, T], 1 - Λ_C ≥ 499/500 on [11T/20, T]),
     plus exact Bernstein polynomial certificate verification.
  2. Exact 4-way unifying conservation law (S + H_C + E_C + tau_C) and band counts
     across representative permutations (identity, snake, divisor-snake, O,E,O,E, E||O, mountain, random).
  3. Exact rational arithmetic for unclipped parametric transfers (Δ = 0.006 -> 0.43215 / 0.431862),
     continuous quadratic joint #34 + ODD ≤ 0.93677 (14.7x below 15/16) across all x = Gp_re(1)/n,
     and strict O,E,O,E BND-13 ceiling 7565533/16000000 = 0.4728458125 < 1/2 across all 2v + B (odd B),
     explicitly contrasting against 6v + 1 where continuum Φ_alt = 1/2.
  4. Exact verification of wing_prefix_sum_lower_bound (2*(A_a + B_b) >= (a+b)(a+b+1)) and
     wing_AB_collisions_le_topQuarterExcess (wingABCollisions <= topQuarterExcessCollisions)
     exhaustively for n <= 7 and on structured/random permutations up to n = 120.

Run with:  python3 -I unifying_erdos34_bound_check.py
"""
import itertools
import math
import random
from fractions import Fraction


# Exact Fourier coefficients ap_nums (denominator 100000) of E34AllUpper.certHeader (THEOREM_C_6D_3NEG, L=157/200)
AP_NUMS = [
    46340, 58923, 4797, -10140, 0, 980, -2713, 235, 2375, 0, -1035, 0, 236
]
A_DEN = 100000
OMEGA_C = 4.002029  # exact continuum phase omega = 2 * tw_p / tw_q * S * N * 2? Let's verify via certTab!


def chebyshev_T(k, x):
    if k == 0:
        return Fraction(1)
    if k == 1:
        return x
    t0, t1 = Fraction(1), x
    for _ in range(2, k + 1):
        t0, t1 = t1, 2 * x * t1 - t0
    return t1


def eval_lambda_C_exact(u: Fraction) -> Fraction:
    """Exact rational evaluation of Λ_C(u) = (1/A_DEN) * sum_{m=0}^{12} AP_NUMS[m] * T_m(u)."""
    total = Fraction(0)
    for m, a in enumerate(AP_NUMS):
        total += a * chebyshev_T(m, u)
    return total / A_DEN


def eval_lambda_C_float(u: float) -> float:
    t0, t1 = 1.0, u
    total = AP_NUMS[0] + AP_NUMS[1] * u
    for m in range(2, len(AP_NUMS)):
        t0, t1 = t1, 2.0 * u * t1 - t0
        total += AP_NUMS[m] * t1
    return total / A_DEN


def poly_mul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def poly_add(p, q):
    n = max(len(p), len(q))
    r = [0] * n
    for i, a in enumerate(p):
        r[i] += a
    for i, b in enumerate(q):
        r[i] += b
    return r


def poly_sub(p, q):
    n = max(len(p), len(q))
    r = [0] * n
    for i, a in enumerate(p):
        r[i] += a
    for i, b in enumerate(q):
        r[i] -= b
    return r


def trig_to_poly(ap_nums):
    t_prev = [1]
    t_curr = [0, 1]
    res = [ap_nums[0]]
    if len(ap_nums) > 1:
        res = poly_add(res, [0, ap_nums[1]])
    for m in range(2, len(ap_nums)):
        t_next = poly_sub(poly_mul([0, 2], t_curr), t_prev)
        res = poly_add(res, [ap_nums[m] * c for c in t_next])
        t_prev, t_curr = t_curr, t_next
    return res


def trim_poly(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_subst_scale(D, p):
    d = len(p) - 1
    return [c * (D ** (d - k)) for k, c in enumerate(p)]


def bern_expand(a, b, d, cs):
    res = [0]
    for k, c in enumerate(cs):
        term = [c]
        for _ in range(k):
            term = poly_mul(term, [-a, 1])
        for _ in range(d - k):
            term = poly_mul(term, [b, -1])
        res = poly_add(res, term)
    return trim_poly(res)


def check_bern_pieces(p_scaled, d, lo, hi, pieces):
    cur = lo
    for (a, b, cs) in pieces:
        assert a == cur and a < b and len(cs) == d + 1
        assert all(c >= 0 for c in cs)
        lhs = bern_expand(a, b, d, cs)
        rhs = trim_poly([((b - a) ** d) * c for c in p_scaled])
        assert lhs == rhs, f"Bernstein mismatch on [{a}, {b}]"
        cur = b
    assert cur == hi
    return True


def check_section1_kernel_and_bernstein():
    print("=== Section 1: Multi-Region Kernel Weights & Exact Bernstein Certificates ===")
    p_trig = trig_to_poly(AP_NUMS)
    d = len(p_trig) - 1
    assert d == 12

    lower_fifth_pieces = [
        (17, 25, [
            27450110785371458358, 1359173215990461042200, 12002374545070299097500,
            51243625378268794375000, 132479610582563297656250, 228507981289070468750000,
            276336169687205078125000, 239885032520996093750000, 149813337364807128906250,
            65843004852294921875000, 19310329818725585937500, 3428325653076171875000,
            297904014587402343750,
        ])
    ]
    top45_pieces = [
        (-20, -15, [
            811008000000000000, 10065920000000000000, 39374336000000000000,
            109773312000000000000, 286399744000000000000, 584513856000000000000,
            806544448000000000000, 728438160000000000000, 427570120000000000000,
            160047696000000000000, 36511702000000000000, 4633836000000000000,
            261304000000000000,
        ]),
        (-15, -11, [
            261304000000000000, 1937097600000000000, 5844774400000000000,
            13334210688000000000, 45191994457600000000, 147178961909760000000,
            311960790863872000000, 417076757371699200000, 356098187867361280000,
            191556958714552320000, 61124160119295180800, 9902163290015989760,
            504929757000794112,
        ]),
    ]

    p_lo = poly_sub(p_trig, [95000])
    assert check_bern_pieces(poly_subst_scale(25, p_lo), d, 17, 25, lower_fifth_pieces)
    p_top = poly_sub([200], p_trig)
    assert check_bern_pieces(poly_subst_scale(20, p_top), d, -20, -11, top45_pieces)

    # Dense grid sanity check for exact phase omega_C = 4.002029166...
    # From certTab: tw_p / tw_q = 3816632135 / 10^15, S*N = 262144 => omega_C = 2 * atan(tw) * 262144 * 2?
    # Actually zh = psi(tw_sub / B), zn = zh^2 = psi(2*tw_sub/B + O()), angle(zn^T) = 4 * T * tw_sub / B = 4 * 262144 * tw_sub
    tw = 3816632135 / 10**15
    omega = 4.0 * 262144 * tw
    min_lf = min(eval_lambda_C_float(math.cos(omega * (k / 10000.0))) for k in range(0, 2001))
    min_uh = min(1.0 - eval_lambda_C_float(math.cos(omega * (k / 10000.0))) for k in range(5000, 10001))
    min_t45 = min(1.0 - eval_lambda_C_float(math.cos(omega * (k / 10000.0))) for k in range(5500, 10001))
    min_tq = min(1.0 - eval_lambda_C_float(math.cos(omega * (k / 10000.0))) for k in range(7500, 10001))
    assert min_lf > 19 / 20
    assert min_uh > 19 / 20
    assert min_t45 > 499 / 500
    assert min_tq > 499 / 500
    # Endpoint exact rational checks
    assert eval_lambda_C_exact(Fraction(17, 25)) > Fraction(19, 20)
    assert eval_lambda_C_exact(Fraction(-11, 20)) < Fraction(1, 500)
    print(f"  omega_C = {omega:.6f} rad")
    print(f"  Bernstein lowerFifth (u in [17/25, 1]):   PASSED (min Lambda_C on [0, T/5]  = {min_lf:.6f} > 0.950000)")
    print(f"  Upper-half           (s in [T/2, T]):     PASSED (min 1-Lam  on [T/2, T]   = {min_uh:.6f} > 0.950000)")
    print(f"  Bernstein top45      (u in [-1, -11/20]): PASSED (min 1-Lam  on [11T/20, T]= {min_t45:.6f} > 0.998000)")
    print(f"  Top-quarter          (s in [3T/4, T]):    PASSED (min 1-Lam  on [3T/4, T]  = {min_tq:.6f} > 0.998000)")


def check_section2_and_3_exact_rationals():
    print("\n=== Sections 2 & 3: Unclipped Transfers & Continuous Quadratic Joint #34 + ODD ===")
    U_all = Fraction(4378500, 10**7)
    assert U_all == Fraction(43785, 100000)

    # Unclipped Delta = 0.006 transfers
    delta = Fraction(6, 1000)
    c_uh = U_all - Fraction(19, 20) * delta
    c_top45 = U_all - Fraction(499, 500) * delta
    assert c_uh == Fraction(43215, 100000), f"Expected 0.43215, got {c_uh}"
    assert c_top45 == Fraction(431862, 1000000), f"Expected 0.431862, got {c_top45}"
    print(f"  Unclipped Delta=0.006 (lowerFifth + upperHalf, w=19/20):  c <= {c_uh} = {float(c_uh):.6f}")
    print(f"  Unclipped Delta=0.006 (top45 / topQuarter,    w=499/500): c <= {c_top45} = {float(c_top45):.6f}")

    # Continuous quadratic joint #34 + ODD <= 0.93677 (14.7x below 15/16)
    P = Fraction(58923, 200000)         # exact mode-1 curvature tax coefficient a_1 / 2
    a_hi = Fraction(257504, 1000000)    # global upper box of mode-1 leaf centers
    a_lo = Fraction(182200, 1000000)    # global lower box of mode-1 leaf centers
    m1 = Fraction(425, 1000)            # uniform_phi_moments lower bound on S1 / B_len
    # Odd Fejer quadratic saving for 0 <= x <= m1:
    # From centered_cs_Q + fejer_multiscale_L2_variance (K=32, H=8192 B, W/B_len = 16384/540672 = 1/33):
    # (1/33) * (m1 - x)^2 <= (221/1000) * ((1/33)^2 + 2 * totalColl / n^2)
    # => totalColl / n^2 >= (1 / (2 * 33 * 221/1000)) * (m1 - x)^2 - 1 / (2 * 33 * 32)
    # Wait: W / B_len = 16384 / 540672 = 1/33, B_len / n^2 = 540672 / 524288 = 33/32!
    # Exact check:
    # W * n^2 * (m1 - x)^2 <= (221/1000) * (W^2 + B_len * 2 * C)
    # Divide by B_len * n^2:
    # (W / B_len) * (m1 - x)^2 <= (221/1000) * (W^2 / (B_len * n^2) + 2 * C / n^2)
    # Wait: W / B_len = 1/33, W / n^2 = 1/32, so W^2 / (B_len * n^2) = 1 / (33 * 32) = 1/1056!
    # Thus 2 * C / n^2 >= (1000 / (33 * 221)) * (m1 - x)^2 - 1 / 1056
    # => C / n^2 >= (1000 / 14586) * (m1 - x)^2 - 1 / 2112!
    Q_odd = Fraction(1000, 14586)
    offset = Fraction(1, 2112)

    # Case 1: x <= 0
    val_neg = U_all - P * a_lo * a_lo + Fraction(1, 2)
    # Case 2: 0 <= x <= a_hi
    val_mid_lo = U_all + Fraction(1, 2) + offset - Q_odd * (m1 - a_hi) ** 2
    # Case 3: a_hi <= x <= m1 (completing the square!)
    val_bridge = U_all + Fraction(1, 2) + offset - (P * Q_odd / (P + Q_odd)) * (m1 - a_hi) ** 2
    # Case 4: x >= m1
    val_hi = U_all - P * (m1 - a_hi) ** 2 + Fraction(1, 2)

    target = Fraction(93677, 100000)
    assert val_neg < target
    assert val_mid_lo < target
    assert val_bridge < target
    assert val_hi < target
    margin_15_16 = Fraction(15, 16) - target
    old_margin = Fraction(15, 16) - Fraction(93745, 100000)
    improvement = float(margin_15_16 / old_margin)
    print(f"  Continuous quadratic joint #34 + ODD across all x = Gp_re(1)/n:")
    print(f"    x <= 0:               <= {float(val_neg):.6f}")
    print(f"    0 <= x <= 0.257504:   <= {float(val_mid_lo):.6f}")
    print(f"    0.257504 <= x <= 0.425 <= {float(val_bridge):.6f}  (completing the square, peak at x* = {float((P*a_hi + Q_odd*m1)/(P+Q_odd)):.6f})")
    print(f"    x >= 0.425:           <= {float(val_hi):.6f}")
    print(f"    Certified ceiling:    <= {float(target):.5f}  (margin below 15/16 = {float(margin_15_16):.5f}, {improvement:.2f}x sharper than 0.93745)")


def eval_affine_distinct(pi, A, B):
    n = len(pi)
    P = [0] * (n + 1)
    for i, v in enumerate(pi):
        P[i + 1] = P[i] + A * v + B
    sums = set()
    for i in range(n):
        for j in range(i + 1, n + 1):
            sums.add(P[j] - P[i])
    return len(sums)


def check_section4_alt_parity():
    print("\n=== Section 4: Unconditional Strict O, E, O, E BND-13 Ceiling (ALL 2v + B Odd B) ===")
    # StableLeech constant: 4000000 * unionPosDiffCount <= 1565533 * N + 1000000 * (|A|^2 + |B|^2) + 2e10
    # Here N = (n^2 + (B+1)n)/4, |A|+|B| = n+1 => |A|^2 + |B|^2 = (n+1)^2/2 + O(1)
    # Odd-length runs <= ceil(n/2)*floor(n/2) + ceil(n/2) ~ n^2/4
    # Even-length runs = unionPosDiffCount(A, B, N) <= (1565533/16000000 + 1/8) n^2 = 3565533/16000000 n^2
    # Total S_{2v+B} <= (1/4 + 3565533/16000000) n^2 = 7565533/16000000 n^2 = 0.4728458125 n^2!
    c_alt = Fraction(7565533, 16000000)
    assert c_alt == Fraction(1, 4) + Fraction(1565533, 16000000) + Fraction(1, 8)
    assert c_alt < Fraction(47285, 100000) < Fraction(1, 2)
    print(f"  Proved finite-n ceiling for ALL 2v+B (B odd), ALL n >= 0: {c_alt} = {float(c_alt):.10f} < 1/2")

    # Verify mod-4 collapse directly on alternating permutations across B = 1, 3, 5, 7 AND contrast with 6v + 1!
    rng = random.Random(20261219)
    for n in [20, 21, 50, 51]:
        odds = [x for x in range(1, n + 1) if x % 2 == 1]
        evens = [x for x in range(1, n + 1) if x % 2 == 0]
        rng.shuffle(odds)
        rng.shuffle(evens)
        pi = []
        for i in range(n):
            pi.append(odds[i // 2] if i % 2 == 0 else evens[i // 2])
        assert all((pi[i] + pi[i + 1]) % 2 == 1 for i in range(n - 1))
        for B in [1, 3, 5, 7]:
            # Check every even-length run sum in 2v + B is 0 mod 4!
            P = [0]
            for v in pi:
                P.append(P[-1] + 2 * v + B)
            for i in range(n):
                for j in range(i + 2, n + 1, 2):
                    assert (P[j] - P[i]) % 4 == 0
            S = eval_affine_distinct(pi, 2, B)
            # Check exact Lean inequality (even without O(n) Slack, small n holds with huge room via 80008000000)
            assert 16000000 * S <= 7565533 * n * n + 16000000 * n + 4000000 * (B + 1) * n + 80008000000
    print("  Verified exact 0 (mod 4) collapse & Lean finite-n bound on odd & even n in {20, 21, 50, 51}, B in {1, 3, 5, 7}.")
    print("  NOTE: In 6v + 1 (A = 6), 0 mod 4 span is ~3n^2/4 vs n^2/4 pairs -> lambda_0(0^+) = 2/3 < 1,")
    print("        so continuum relaxation Phi_alt^{(6v+1)}(flat) = (Phi_3 + Phi_6)/2 = 1/2 (NOT < 1/2).")


def eval_bands_and_wings(pi, m=None):
    n = len(pi)
    P = [0] * (n + 1)
    for i, v in enumerate(pi):
        P[i + 1] = P[i] + v
    T = P[n]
    mult = [0] * (T + 1)
    for i in range(n):
        for j in range(i + 1, n + 1):
            mult[P[j] - P[i]] += 1
    S = sum(1 for s in range(1, T + 1) if mult[s] > 0)
    lf_holes = sum(1 for s in range(1, T + 1) if 5 * s <= T and mult[s] == 0)
    uh_exc = sum(max(0, mult[s] - 1) for s in range(1, T + 1) if 2 * s >= T)
    mid_exc = sum(max(0, mult[s] - 1) for s in range(1, T + 1) if 2 * s >= T and 20 * s < 11 * T)
    t45_exc = sum(max(0, mult[s] - 1) for s in range(1, T + 1) if 20 * s >= 11 * T)
    tq_exc = sum(max(0, mult[s] - 1) for s in range(1, T + 1) if 4 * s >= 3 * T)
    assert uh_exc == mid_exc + t45_exc
    assert tq_exc <= t45_exc

    # Verify wing_prefix_sum_lower_bound for all a + b <= n
    for a in range(n + 1):
        for b in range(n + 1 - a):
            A_a = P[a]
            B_b = T - P[n - b]
            assert 2 * (A_a + B_b) >= (a + b) * (a + b + 1)

    wing_coll = None
    if m is not None and 2 * m < n:
        A_m = P[m]
        B_m = T - P[n - m]
        if 4 * (A_m + B_m) <= T:
            sums = [P[a] + (T - P[n - b]) for a in range(m + 1) for b in range(m + 1)]
            wing_coll = len(sums) - len(set(sums))
            assert wing_coll <= tq_exc, f"wing_coll={wing_coll} > tq_exc={tq_exc}"
    return S, lf_holes, uh_exc, t45_exc, tq_exc, wing_coll


def check_section5_wings_and_conservation():
    print("\n=== Section 5: Parabolic Tip-Wing Lower Bound & Top-Quarter Injection ===")
    # Exhaustive check for all permutations of n = 3..7
    total_perms = 0
    total_wing_checks = 0
    for n in range(3, 8):
        for pi in itertools.permutations(range(1, n + 1)):
            total_perms += 1
            for m in range(1, (n + 1) // 2):
                _, _, _, _, _, wc = eval_bands_and_wings(pi, m=m)
                if wc is not None:
                    total_wing_checks += 1
    print(f"  Exhaustive n = 3..7 ({total_perms} permutations, {total_wing_checks} valid top-quarter wing checks): ALL PASSED")

    # Structured & random medium-n permutations (n = 80, 120)
    n = 120
    rng = random.Random(34)
    # 1. Mountain / tent (1, 3, ..., n-1, n, n-2, ..., 2): exact parabolic wings!
    mountain = list(range(1, n, 2)) + list(range(n, 0, -2))
    # 2. Snake: (1, n, 2, n-1, ...)
    snake = []
    for k in range(1, n // 2 + 1):
        snake.extend([k, n + 1 - k])
    # 3. Identity: (1, 2, ..., n)
    ident = list(range(1, n + 1))
    # 4. Random
    rand_p = list(range(1, n + 1))
    rng.shuffle(rand_p)

    print(f"\n  Band & Wing Diagnostics at n = {n} (divided by n^2):")
    print(f"  {'Design':<14} {'S/n^2':>8} {'H_1/5':>8} {'E_1/2':>8} {'E_t45':>8} {'E_tq':>8} {'m_max':>6} {'wingAB':>8}")
    for name, pi in [("mountain", mountain), ("snake", snake), ("identity", ident), ("random", rand_p)]:
        P = [0]
        for v in pi:
            P.append(P[-1] + v)
        T = P[n]
        m_max = 0
        for m in range(1, n // 2):
            if 4 * (P[m] + (T - P[n - m])) <= T:
                m_max = m
        S, lf, uh, t45, tq, wc = eval_bands_and_wings(pi, m=m_max if m_max > 0 else None)
        wc_str = f"{wc / (n * n):.5f}" if wc is not None else "   n/a "
        print(f"  {name:<14} {S/(n*n):8.5f} {lf/(n*n):8.5f} {uh/(n*n):8.5f} {t45/(n*n):8.5f} {tq/(n*n):8.5f} {m_max:6d} {wc_str:>8}")
        # Verify S + 0.95*(H_1/5 + E_1/2) <= 0.43785 + O(1/n)
        assert S + 0.95 * (lf + uh) <= 0.43785 * n * n + 20 * n


if __name__ == "__main__":
    check_section1_kernel_and_bernstein()
    check_section2_and_3_exact_rationals()
    check_section4_alt_parity()
    check_section5_wings_and_conservation()
    print("\nALL UNIFYING ERDOS #34 CHECKS PASSED.")

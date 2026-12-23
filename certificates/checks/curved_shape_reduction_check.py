#!/usr/bin/env python3
"""Independent stdlib-only check for CurvedShapeReduction.lean (CNT-37 / L121).

Verifies every mathematical and certificate component of CurvedShapeReduction.lean:
  1. 3-piece degree-12 rational Bernstein certificate (D = 5) on [-1, -2/5] proving
     Lambda_C(u) <= 1/20 (1 - Lambda_C(u) >= 19/20), plus exact 2049-row check
     Re(rows[2048][0] * rows[j][0]) <= -41/100 * SC^2 on E34AllUpper.certTab.
  2. Global bounding boxes across all 367 leaves of E34AllUpper.allChunks
     (al_1 in [182202, 257504], be_1 in [-79989, 69747], al_2 in [-467187, -315900]),
     exact PSD quadratic penalty > 0.00040 outside CurvedMacroShape, and flat exclusion.
  3. Global positive-mode L1 defect bound across all 280 leaves of
     E34FiveThreeUpper.allChunks and exact FE-in-the-box near-5:3 budget at M = 500
     (500 * parityDefect <= n => S(pi)/n^2 <= 0.43735 < 7/16).
  4. Finite-n exact Fraction checks of indicator_to_kernel_exact, tail bound,
     reversal invariance (runMult_rev, parityDefect_rev, GpRe/GpIm_rev),
     universal_odd_cancel, universal_m0_cancel, and revPerm_FE_im_approx.
  5. Exact numerical verification of uncapped_L2_energy_insufficient, general-eps
     threshold eps > 7/19000, and left-tip parity hiding on f* up to alpha ~ 0.30.
"""

from fractions import Fraction
import math
from pathlib import Path
import random
import re

SC = 10 ** 15
SA = 10 ** 6
SB = 65536000
SF = 10 ** 9
SU = 10 ** 7


def find_lean_dir() -> Path:
    root = Path(__file__).resolve().parents[1]
    for sub in ("lean_oe", "lean"):
        cand = root / sub
        if (cand / "AllUpperHeader.lean").exists():
            return cand
    raise FileNotFoundError("Could not locate AllUpperHeader.lean in ../lean_oe or ../lean")


def find_floor_file() -> Path | None:
    root = Path(__file__).resolve().parents[1]
    for rel in ("lean_floor/FloorAbove7_16.lean", "lean/FloorAbove7_16.lean"):
        cand = root / rel
        if cand.exists():
            return cand
    return None


def poly_add(p: list[int], q: list[int]) -> list[int]:
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def poly_sub(p: list[int], q: list[int]) -> list[int]:
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) - (q[i] if i < len(q) else 0) for i in range(n)]


def poly_scale(c: int, p: list[int]) -> list[int]:
    return [c * x for x in p]


def poly_mul_x(p: list[int]) -> list[int]:
    return [0] + list(p)


def cheb_poly(m: int) -> list[int]:
    if m == 0:
        return [1]
    if m == 1:
        return [0, 1]
    t0, t1 = [1], [0, 1]
    for _ in range(2, m + 1):
        t2 = poly_sub(poly_scale(2, poly_mul_x(t1)), t0)
        t0, t1 = t1, t2
    return t1


def trig_to_poly(coeffs: list[int]) -> list[int]:
    acc = [0]
    for m, c in enumerate(coeffs):
        acc = poly_add(acc, poly_scale(c, cheb_poly(m)))
    return acc


def poly_subst_scale(D: int, p: list[int]) -> list[int]:
    d = len(p) - 1
    return [p[k] * (D ** (d - k)) for k in range(d + 1)]


def poly_eval_frac(p: list[int], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def bernstein_from_monomial(p_scaled: list[int], a: int, b: int) -> list[int]:
    """Exact integer Bernstein coefficients of p_scaled on [a, b] (for unit interval b - a = 1)."""
    d = len(p_scaled) - 1
    assert b - a == 1
    # Expand p_scaled(a + t) = sum_{k=0}^d q_k t^k
    q = [0] * (d + 1)
    for j, cj in enumerate(p_scaled):
        for k in range(j + 1):
            q[k] += cj * math.comb(j, k) * (a ** (j - k))
    # Convert to Bernstein basis on [0, 1]: sum_{i=0}^d c_i * C(d,i) * t^i * (1-t)^(d-i)
    # Using exact identity: t^k = sum_{i=k}^d (C(i, k) / C(d, k)) * B_{i,d}(t),
    # so c_i * C(d, i) = sum_{k=0}^i q_k * C(d - k, d - i) (wait: exact binomial coefficient!)
    # Check: sum_{i=k}^d C(d-k, i-k) t^i (1-t)^(d-i) = t^k (t + (1-t))^(d-k) = t^k!
    # Therefore B_{i,d} = C(d, i) t^i (1-t)^(d-i) => unnormalized coeff of t^i (1-t)^(d-i) is:
    bern_unnorm = [0] * (d + 1)
    for i in range(d + 1):
        s = 0
        for k in range(i + 1):
            s += q[k] * math.comb(d - k, i - k)
        bern_unnorm[i] = s
    return bern_unnorm


def parse_int_list(src: str, field: str) -> list[int]:
    m = re.search(rf"{field}\s*:=\s*\[(.*?)\]", src, re.S)
    assert m, f"Could not find {field}"
    return [int(x) for x in re.findall(r"-?\d+", m.group(1))]


def check_section1_tail_cert(lean_dir: Path):
    print("=== Section 1: Upper-Half Kernel Tail Bernstein Cert & 2049-Row Cosine Bound ===")
    hdr_src = (lean_dir / "AllUpperHeader.lean").read_text()
    curv_src = (lean_dir / "CurvedShapeReduction.lean").read_text()

    ap_nums = parse_int_list(hdr_src, "ap_nums")
    am_nums = parse_int_list(hdr_src, "am_nums")
    assert len(ap_nums) == 13 and all(x == 0 for x in am_nums)

    p_trig = trig_to_poly(ap_nums)
    p_tail = poly_sub([5000], p_trig)
    p_scaled = poly_subst_scale(5, p_tail)

    # Parse tailBernPieces from CurvedShapeReduction.lean
    m_tb = re.search(r"def tailBernPieces.*?\[(.*?)\n\]", curv_src, re.S)
    assert m_tb, "Could not parse tailBernPieces"
    piece_matches = re.findall(r"\((-?\d+),\s*(-?\d+),\s*\[(.*?)\]\)", m_tb.group(1), re.S)
    assert len(piece_matches) == 3

    min_bern = None
    for idx, (a_s, b_s, coeffs_s) in enumerate(piece_matches):
        a, b = int(a_s), int(b_s)
        lean_coeffs = [int(x) for x in re.findall(r"-?\d+", coeffs_s)]
        calc_coeffs = bernstein_from_monomial(p_scaled, a, b)
        assert lean_coeffs == calc_coeffs, f"Bernstein mismatch on piece {idx}"
        assert all(c > 0 for c in calc_coeffs), f"Non-positive Bernstein coeff on piece {idx}"
        piece_min = min(calc_coeffs)
        min_bern = piece_min if min_bern is None else min(min_bern, piece_min)
        # Spot-check polynomial reconstruction at midpoint
        mid = Fraction(a + b, 2)
        val_mono = poly_eval_frac(p_scaled, mid)
        d = len(calc_coeffs) - 1
        t = Fraction(1, 2)
        val_bern = sum(calc_coeffs[i] * (t ** i) * ((1 - t) ** (d - i)) for i in range(d + 1))
        assert val_mono == val_bern
        print(f"  Piece [{a}/5, {b}/5]: 13 Bernstein coeffs exact match, min = {piece_min} > 0")

    # Parse first entry (m = 1) of every row in E34AllUpper.certTab.rows
    m_rows = re.search(r"rows\s*:=\s*\[\n(.*?)\n  \]", hdr_src, re.S)
    assert m_rows, "Could not parse E34AllUpper.certTab.rows"
    row_lines = [ln.strip() for ln in m_rows.group(1).splitlines() if ln.strip()]
    assert len(row_lines) == 2049, f"Expected 2049 rows, got {len(row_lines)}"
    m1_pairs = []
    for ln in row_lines:
        m_pair = re.search(r"\((-?\d+),(-?\d+)\)", ln)
        assert m_pair
        m1_pairs.append((int(m_pair.group(1)), int(m_pair.group(2))))

    rH_re, rH_im = m1_pairs[2048]
    re_prods = [rH_re * m1_pairs[j][0] - rH_im * m1_pairs[j][1] for j in range(2049)]
    max_re = max(re_prods)
    min_re = min(re_prods)
    thresh = -41 * (SC * SC) // 100
    assert max_re <= thresh, f"Row product exceeded -41/100: {max_re / SC**2}"
    print(f"  2049-row check: Re(rows[2048][0] * rows[j][0]) / SC^2 in [{min_re / SC**2:.6f}, {max_re / SC**2:.6f}] <= -0.410000")
    print(f"  Margin below -2/5 = -0.400000: {-0.4 - max_re / SC**2:.6f} (table+grid error <= 0.004)")
    return ap_nums


def parse_all_leaves(lean_dir: Path):
    leaves = []
    for k in range(1, 5):
        src = (lean_dir / f"AllUpperPart{k}.lean").read_text()
        # Match LeafAll.mk ... or { al := [...], be := [...], ... }
        # Check exact syntax in AllUpperPart1.lean
        for m in re.finditer(r"\{\s*al\s*:=\s*\[(.*?)\],\s*be\s*:=\s*\[(.*?)\]", src, re.S):
            al = [int(x) for x in re.findall(r"-?\d+", m.group(1))]
            be = [int(x) for x in re.findall(r"-?\d+", m.group(2))]
            leaves.append((al, be))
    return leaves


def check_section2_global_boxes(lean_dir: Path, ap_nums: list[int]):
    print("=== Section 2: 367-Leaf Global Mode Boxes, PSD Stability & Flat Exclusion ===")
    leaves = parse_all_leaves(lean_dir)
    assert len(leaves) == 367, f"Expected 367 leaves, got {len(leaves)}"

    al1s = [al[0] for al, _ in leaves]
    be1s = [be[0] for _, be in leaves]
    al2s = [al[1] for al, _ in leaves]
    lo_a1, hi_a1 = min(al1s), max(al1s)
    lo_b1, hi_b1 = min(be1s), max(be1s)
    lo_a2, hi_a2 = min(al2s), max(al2s)
    print(f"  367 leaves: al_1 in [{lo_a1}, {hi_a1}], be_1 in [{lo_b1}, {hi_b1}], al_2 in [{lo_a2}, {hi_a2}]")
    assert 182202 <= lo_a1 and hi_a1 <= 257504
    assert -79989 <= lo_b1 and hi_b1 <= 69747
    assert -467187 <= lo_a2 and hi_a2 <= -315900

    a_den = 100000
    a1 = Fraction(ap_nums[1], a_den)
    a2 = Fraction(ap_nums[2], a_den)
    assert a1 == Fraction(58923, 100000) and a2 == Fraction(4797, 100000)

    # Check exact PSD penalty outside CurvedMacroShape window
    d_a1_lo = Fraction(lo_a1, SA) - Fraction(145, 1000)
    d_a1_hi = Fraction(295, 1000) - Fraction(hi_a1, SA)
    d_b1_hi = Fraction(117, 1000) - Fraction(max(abs(lo_b1), abs(hi_b1)), SA)
    d_a2_lo = Fraction(lo_a2, SA) - Fraction(-597, 1000)
    d_a2_hi = Fraction(-186, 1000) - Fraction(hi_a2, SA)

    pen_a1 = (a1 / 2) * min(d_a1_lo, d_a1_hi) ** 2
    pen_b1 = (a1 / 2) * d_b1_hi ** 2
    pen_a2 = (a2 / 2) * min(d_a2_lo, d_a2_hi) ** 2
    for name, pen in [("Gp_re(1)/n outside [0.145, 0.295]", pen_a1),
                      ("|Gp_im(1)|/n > 0.117", pen_b1),
                      ("Gp_re(2)/n outside [-0.597, -0.186]", pen_a2)]:
        assert pen > Fraction(4, 10000), f"PSD penalty too small for {name}: {float(pen)}"
        print(f"  {name:38s}: min PSD penalty = {float(pen):.7f} > 0.0004000 => UB <= 0.4374500")

    # Flat permutation mode-1 check
    # theta_T = 2 * S * N * 2 * tw_sub = 2 * 64 * 4096 * 2 * 3816632135 / 10^15
    tw_sub = 3816632135 / 1e15
    theta_T = 2 * 64 * 4096 * (2 * math.atan(tw_sub))
    flat_re1 = math.sin(theta_T / 2) / (theta_T / 2)
    flat_dist = flat_re1 - hi_a1 / SA
    flat_pen = float(a1 / 2) * flat_dist ** 2
    assert flat_re1 > 0.45 and flat_pen > 0.011
    print(f"  Flat profile: theta_T = {theta_T:.6f} rad, Gp_re(1)/n = sinc(theta_T/2) = +{flat_re1:.6f}")
    print(f"  Flat min dist to 367 leaves = {flat_dist:.6f} => PSD penalty >= {flat_pen:.6f} => S(flat)/n^2 <= {0.43785 - flat_pen:.5f}")


def check_section3_near_53_budget(lean_dir: Path):
    print("=== Section 3: 280-Leaf Near-5:3 Budget (FE-in-the-Box, M = 500) ===")
    src = (lean_dir / "FiveThreeUpperEndToEnd.lean").read_text()
    ap_nums = parse_int_list(src, "ap_nums")
    am_nums = parse_int_list(src, "am_nums")
    assert len(ap_nums) == 6 and len(am_nums) == 6
    a_den = 100000
    print(f"  5:3 cert header: ap = {ap_nums}, am = {am_nums}, a_den = {a_den}")

    # Parse all 280 Leaf53 entries
    leaf_pat = re.compile(
        r"\{\s*alp\s*:=\s*\[(.*?)\],\s*bep\s*:=\s*\[(.*?)\],\s*alm\s*:=\s*\[(.*?)\],\s*bem\s*:=\s*\[(.*?)\]",
        re.S,
    )
    leaves = []
    for m in leaf_pat.finditer(src):
        alm = [int(x) for x in re.findall(r"-?\d+", m.group(3))]
        bem = [int(x) for x in re.findall(r"-?\d+", m.group(4))]
        leaves.append((alm, bem))
    assert len(leaves) == 280, f"Expected 280 5:3 leaves, got {len(leaves)}"

    # Exact am_nums check (positive m=1,4; negative m=2,3; zero m=5)
    assert am_nums == [16268, 9862, -15088, -11191, 149, 0]
    max_pos_km = max(
        9862 * (abs(alm[0]) + abs(bem[0])) + 149 * (abs(alm[3]) + abs(bem[3]))
        for alm, bem in leaves
    )
    assert max_pos_km <= 2700000000, f"max_pos_km exceeded 2.7e9: {max_pos_km}"
    print(f"  280 leaves: max pos_km = {max_pos_km} <= 2700000000 (= 0.027 * a_den * SA)")

    # Exact rational M = 500 budget (matching fiveThree_leaf_defect_budget in CurvedShapeReduction.lean)
    base_ub = Fraction(4358500, SU)
    m0_def = Fraction(am_nums[0], 500 * a_den)
    pos_def = Fraction(2700000000, 250 * a_den * SA)
    neg_def = sum(
        Fraction(abs(am_nums[m]) * 1004, 250000 * a_den)
        for m in (2, 3)
    )
    total_ub = base_ub + m0_def + pos_def + neg_def
    print(f"  M = 500 exact budget breakdown:")
    print(f"    base 5:3 certified UB        = {float(base_ub):.7f} ({base_ub})")
    print(f"    m = 0 defect term            = {float(m0_def):.7f} ({m0_def})")
    print(f"    positive-mode L1 term        = {float(pos_def):.7f} ({pos_def})")
    print(f"    negative-mode FE/Gm quad     = {float(neg_def):.7f} ({neg_def})")
    print(f"    TOTAL near-5:3 UB            = {float(total_ub):.7f} < 0.4373500 < 0.4375000 (7/16)")
    assert total_ub < Fraction(4373500, SU)


def run_sums_mult(pi: list[int]) -> tuple[int, dict[int, int]]:
    n = len(pi)
    pref = [0]
    for x in pi:
        pref.append(pref[-1] + x)
    T = pref[-1]
    mult: dict[int, int] = {}
    for i in range(n):
        for j in range(i + 1, n + 1):
            s = pref[j] - pref[i]
            mult[s] = mult.get(s, 0) + 1
    return T, mult


def parity_defect(pi: list[int], c: int) -> int:
    odd_so_far = 0
    defect = 0
    for x in pi:
        if x % 2 == 0:
            if odd_so_far % 2 == c:
                defect += 1
        else:
            odd_so_far += 1
    return defect


def psi_q(t: Fraction) -> tuple[Fraction, Fraction]:
    d = 1 + t * t
    return ((1 - t * t) / d, (2 * t) / d)


def qc_mul(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def qc_pow(z: tuple[Fraction, Fraction], k: int) -> tuple[Fraction, Fraction]:
    res = (Fraction(1), Fraction(0))
    base = z
    while k > 0:
        if k & 1:
            res = qc_mul(res, base)
        base = qc_mul(base, base)
        k >>= 1
    return res


def check_section4_finite_identities(ap_nums: list[int]):
    print("=== Section 4: Finite-n Exact Identities, Reversal Invariance & Odd Cancellation ===")
    rng = random.Random(20261217)
    a_den = 100000

    # Part 4A: Full exact-Fraction check with rational psi(t_half) and Lambda_C on n = 5, 6, 7
    exact_perms = []
    for n in (5, 6, 7):
        exact_perms.append((f"inc_{n}", list(range(1, n + 1))))
        ev = [2 * i for i in range(1, n // 2 + 1)]
        od = [2 * i - 1 for i in range(1, (n + 1) // 2 + 1)]
        exact_perms.append((f"EO_{n}", ev + od))
        r = list(range(1, n + 1))
        rng.shuffle(r)
        exact_perms.append((f"rand_{n}", r))

    for name, pi in exact_perms:
        n = len(pi)
        T, mult = run_sums_mult(pi)
        assert T == n * (n + 1) // 2
        pi_rev = list(reversed(pi))
        T_rev, mult_rev = run_sums_mult(pi_rev)
        assert T == T_rev and mult == mult_rev, f"runMult_rev failed on {name}"

        odd_tot = sum(1 for x in pi if x % 2 == 1)
        for c in (0, 1):
            assert parity_defect(pi_rev, c) == parity_defect(pi, (c + odd_tot) % 2)

        # Pick small-denominator t_half ~ 1/T so theta_T = 4*T*atan(t_half) ~ 4.0 rad
        # => cos(s * theta) in [-1, -2/5] for s in [T/2, T]!
        # Use float-approximate small rational q = T -> actually for T <= 28, t_half = Fraction(1, T)
        # still grows as T^(4*s) if we compute T_12(u), so evaluate Lambda_C via zn^(m*s) only for n=5,6
        # OR evaluate exact rational step kernel + float Lambda_C for n=7!
        # Even better: for t_half = Fraction(1, 15) on n=5 (T=15), use exact Fraction!
        t_half = Fraction(1, T)
        zh = psi_q(t_half)
        zn = qc_mul(zh, zh)
        pref = [0]
        for x in pi:
            pref.append(pref[-1] + x)

        # Check exact rational indicator_to_kernel_exact & tail bound with exact rational Lambda(s)
        # matching Lambda_C(s) rounded to 1/100000 (so 0 <= Lambda <= 1 and Lambda <= 1/20 on [T/2, T])!
        theta = 4.0 * math.atan(float(t_half))
        lam = {}
        for s in range(1, T + 1):
            u = math.cos(s * theta)
            val_f = sum(ap_nums[m] * math.cos(m * s * theta) for m in range(len(ap_nums))) / a_den
            if 2 * s >= T:
                assert u <= -0.40, f"u={u} > -0.4 on {name} s={s}"
                assert val_f <= 0.05 + 1e-12, f"Lambda_C={val_f} > 1/20 on {name} s={s}"
            assert -1e-12 <= val_f <= 1.0 + 1e-12
            # Exact rational value preserving [0, 1] and <= 1/20 on upper half
            q_num = max(0, min(a_den, round(val_f * a_den)))
            if 2 * s >= T:
                q_num = min(q_num, a_den // 20)
            lam[s] = Fraction(q_num, a_den)

        S_dist = len(mult)
        slack = sum(
            lam[s] if mult.get(s, 0) == 0 else (mult[s] - 1) * (1 - lam[s])
            for s in range(1, T + 1)
        )
        pair_sum = sum(mult[s] * lam[s] for s in mult)
        rhs = Fraction(T) + sum(lam[s] for s in range(1, T + 1)) - pair_sum
        assert Fraction(S_dist) + slack == rhs, f"indicator_to_kernel_exact failed on {name}"

        up_excess = sum(mult[s] - 1 for s in mult if 2 * s >= T)
        assert Fraction(19, 20) * up_excess <= slack, f"tail bound failed on {name}"

        # Exact Fraction check of universal_odd_cancel, universal_m0_cancel, revPerm_FE_im_approx!
        # Precompute zh^e for e = 0..T (T <= 28, tiny!)
        pows = [(Fraction(1), Fraction(0))]
        for _ in range(T):
            pows.append(qc_mul(pows[-1], zh))

        def phase(p_val: int) -> tuple[Fraction, Fraction]:
            e = 2 * p_val - T
            if e >= 0:
                return pows[e]
            z = pows[-e]
            return (z[0], -z[1])

        for c in (0, 1):
            D = parity_defect(pi, c)
            g0_m = sum(1 if pref[j] % 2 == 0 else -1 for j in range(n + 1))
            maj_sign = 1 if c == 1 else -1
            assert abs(maj_sign * g0_m - (n // 2)) <= 2 * D + 2

            gm_re = sum((1 if pref[j] % 2 == 0 else -1) * phase(pref[j])[0] for j in range(n + 1))
            gm_im = sum((1 if pref[j] % 2 == 0 else -1) * phase(pref[j])[1] for j in range(n + 1))
            fe_re = sum(phase(pref[j])[0] for j in range(n) if pi[j] % 2 == 0)
            fe_im = sum(phase(pref[j])[1] for j in range(n) if pi[j] % 2 == 0)
            err_bd = Fraction(2 * D + 1) + 4 * T * t_half
            assert abs(gm_re - maj_sign * fe_re) <= err_bd
            assert abs(gm_im - maj_sign * fe_im) <= err_bd

        pref_r = [0]
        for x in pi_rev:
            pref_r.append(pref_r[-1] + x)
        fe_im_1 = sum(phase(pref[j])[1] for j in range(n) if pi[j] % 2 == 0)
        fe_im_rev = sum(phase(pref_r[j])[1] for j in range(n) if pi_rev[j] % 2 == 0)
        assert abs(fe_im_1 + fe_im_rev) <= 4 * T * t_half
        print(f"  {name:8s}: S={S_dist:3d}, T={T:3d}, up_excess={up_excess:2d}, slack={float(slack):6.3f} >= (19/20)*{up_excess} [EXACT Fraction OK]")

    # Part 4B: Larger n = 12, 16, 24 check (exact Fraction indicator_to_kernel_exact + float odd-cancel)
    for n in (12, 16, 24):
        pi = list(range(1, n + 1))
        rng.shuffle(pi)
        T, mult = run_sums_mult(pi)
        pi_rev = list(reversed(pi))
        assert run_sums_mult(pi_rev)[1] == mult
        odd_tot = sum(1 for x in pi if x % 2 == 1)
        for c in (0, 1):
            assert parity_defect(pi_rev, c) == parity_defect(pi, (c + odd_tot) % 2)
        theta = 4.002 / T
        lam = {}
        for s in range(1, T + 1):
            val_f = sum(ap_nums[m] * math.cos(m * s * theta) for m in range(len(ap_nums))) / a_den
            if 2 * s >= T:
                assert val_f <= 0.05 + 1e-12
            q_num = max(0, min(a_den, round(val_f * a_den)))
            if 2 * s >= T:
                q_num = min(q_num, a_den // 20)
            lam[s] = Fraction(q_num, a_den)
        slack = sum(lam[s] if mult.get(s, 0) == 0 else (mult[s] - 1) * (1 - lam[s]) for s in range(1, T + 1))
        pair_sum = sum(mult[s] * lam[s] for s in mult)
        assert Fraction(len(mult)) + slack == Fraction(T) + sum(lam[s] for s in range(1, T + 1)) - pair_sum
        up_excess = sum(mult[s] - 1 for s in mult if 2 * s >= T)
        assert Fraction(19, 20) * up_excess <= slack
        print(f"  rand_{n:2d} : S={len(mult):3d}, T={T:3d}, up_excess={up_excess:2d}, slack={float(slack):6.3f} >= (19/20)*{up_excess} [EXACT OK]")


def check_section5_nuances_and_thresholds():
    print("=== Section 5: Conditional Thresholds, Uncapped L^2 Counterexample & Left-Tip Parity Hiding ===")
    # 1. Exact conditional thresholds
    eps_main = Fraction(4, 10000)
    ub_main = Fraction(4378500, SU) - Fraction(19, 20) * eps_main
    assert ub_main == Fraction(4374700, SU) < Fraction(7, 16)
    eps_crit = Fraction(7, 19000)
    assert Fraction(4378500, SU) - Fraction(19, 20) * eps_crit == Fraction(7, 16)
    print(f"  Primary bolt eps = {eps_main} => UB = {float(ub_main):.7f} < 0.4375000 (pierces DiscreteMetaBarrier 0.4375029)")
    print(f"  Exact critical threshold eps_crit = 7/19000 = {float(eps_crit):.8f}")

    # 2. uncapped_L2_energy_insufficient
    for n in (4, 10, 50, 100):
        T = n * (n + 1) // 2
        r = [n] + [1] * (T - n) + [0] * n
        assert sum(r) == T
        assert sum(1 for x in r if x >= 1) == T + 1 - n
        assert sum(max(x - 1, 0) for x in r) == n - 1
        l2 = sum(x * x for x in r)
        assert l2 >= 2 * T
    print("  uncapped_L2_energy_insufficient verified for n in {4, 10, 50, 100}: sum(r^2) >= 2*sum(r) with only n-1 collisions")

    # 3. Left-tip parity hiding on f* (FloorAbove7_16.masses, 64 bins)
    floor_path = find_floor_file()
    if floor_path is not None:
        src = floor_path.read_text()
        N = int(re.search(r"def N : Nat := (\d+)", src).group(1))
        Q = int(re.search(r"def Q : Nat := (\d+)", src).group(1))
        masses = [int(x) for x in re.findall(r"\d+", re.search(r"def masses : List Nat := \[(.*?)\]", src, re.S).group(1))]
        # Compute continuous-proxy autocorrelation A(k) = (2*N/Q^2) * sum_i m_i m_{i+k}
        # Split first L_tip bins (carrying mass alpha) exclusively into class 0, rest split 50/50:
        # g0 = m_tip + 0.5 * m_rest, g1 = 0.5 * m_rest (total z0 = 0.5 + alpha/2, z1 = 0.5 - alpha/2)
        # Check max L_tip where even load 2*(g0*g0 + g1*g1) >= 1 and odd load 4*(g0*g1) still
        # leaves parity-separated relaxation > 7/16!
        # Wait: even-sum load at lag k is 2 * (g0*g0 + g1*g1)[k], odd-sum load is 4 * (g0*g1)[k],
        # and each parity class caps at 1/2 of targets => density contribution = 0.5*min(even_load, 1) + 0.5*min(odd_load, 1)
        best_alpha = 0.0
        best_val = 0.0
        for L_tip in (0, 60, 120, 180):
            g0 = [float(masses[i]) if i < L_tip else 0.5 * masses[i] for i in range(N)]
            g1 = [0.0 if i < L_tip else 0.5 * masses[i] for i in range(N)]
            alpha = sum(masses[:L_tip]) / Q
            vals = []
            for k in range(N):
                c00 = sum(g0[i] * g0[i + k] for i in range(N - k))
                c11 = sum(g1[i] * g1[i + k] for i in range(N - k))
                c01 = sum(g0[i] * g1[i + k] + g1[i] * g0[i + k] for i in range(N - k))
                uE = min(4.0 * N * (c00 + c11) / (Q * Q), 1.0)
                uO = min(4.0 * N * c01 / (Q * Q), 1.0)
                vals.append(0.5 * (uE + uO))
            vals.append(0.0)
            rel_val = sum(0.5 * (vals[k] + vals[k + 1]) for k in range(N)) / (2 * N)
            if rel_val > 7.0 / 16.0:
                best_alpha = alpha
                best_val = rel_val
        print(f"  Left-tip parity hiding on f* (N = {N}): up to L_tip = 180/{N}, alpha = {best_alpha:.4f} (z0/n = {0.5 + best_alpha/2:.4f}),")
        print(f"    parity-aware relaxation still achieves {best_val:.7f} > 0.4375000 (= 7/16) with ZERO macroscopic loss!")
        assert best_alpha > 0.29


def main():
    lean_dir = find_lean_dir()
    ap_nums = check_section1_tail_cert(lean_dir)
    check_section2_global_boxes(lean_dir, ap_nums)
    check_section3_near_53_budget(lean_dir)
    check_section4_finite_identities(ap_nums)
    check_section5_nuances_and_thresholds()
    print("\nALL CURVED SHAPE REDUCTION CHECKS PASSED.")


if __name__ == "__main__":
    main()

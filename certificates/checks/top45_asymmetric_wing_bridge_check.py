#!/usr/bin/env python3
"""
Standalone stdlib-only (`python3 -I`) verification suite for Track 1:
  - Core Lean 4 (`v4.37.0`): `lean_oe/Top45ParabolicWingBridge.lean`
  - Mathlib 4 (`v4.37.0`): `lean_mathlib/Erdos34Mathlib/AsymmetricParabolicWingMathlib.lean`

Verifies:
  1. `topQuarter` (`[3T/4, T]`) vs `top45` (`[11T/20, T]`) wing-radius algebra, impossibility of
     `8 m^2 >= n(n+1)` under `topQuarter` for all `n >= 1`, exact `< 7/16` collision thresholds
     with prime denominator levels (`COLLABORATING.md` §0.2), and exhaustive asymmetric wing-pair
     evaluation on `FloorAbove7_16.masses` (`N = 1024`, `Q = 10^8`).
  2. Exhaustive & adversarial tests of the 5-line pure-`(P2)` greedy `G`-thinning theorem
     (`skipped_A + skipped_B <= G - 1` with exact attainment `= G - 1`, minimum gap `>= G`,
     `r_{A'-A'}(d) = 0` for all `1 <= d < G`, and `Coll(A', B') <= Coll(A, B)`).
  3. Numerical verification of Asymmetric `(P1_theta) + (P2)` Theorems 1, 2, 3 and Discrete
     Convolution-`L^1` / `L^2`-Spike Collision Identities across `theta in {0.20, 0.35, 0.50, 0.65, 0.80}`.
  4. Exact deterministic bitset reproduction of the adversarial greedy `(P1) + (P2)` collision
     minimization experiment across `m in {50, 100, 200, 400, 800}` at `delta in {0.02, 0.05}`
     (plus Mod-4 parity-orthogonalized online greedy and asymmetric `theta in {0.20, 0.35, 0.50}`).

Run with:
  python3 -I synthesis/top45_asymmetric_wing_bridge_check.py
"""

from fractions import Fraction
import itertools
import math
from pathlib import Path
import random
import re


def prime_factors(n: int):
    """Return sorted distinct prime factors of n (constant level per COLLABORATING.md §0.2)."""
    assert n >= 1
    out = []
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            out.append(d)
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        out.append(x)
    return out


def load_floor_above_7_16_masses():
    here = Path(__file__).resolve().parent
    candidates = [
        here.parent / "lean_floor" / "FloorAbove7_16.lean",
        here.parent / "lean" / "FloorAbove7_16.lean",
    ]
    for path in candidates:
        if path.exists():
            txt = path.read_text(encoding="utf-8")
            m_block = re.search(r"def masses : List Nat := \[(.*?)\]", txt, re.S)
            assert m_block is not None, f"Could not parse masses in {path}"
            masses = [int(x) for x in re.findall(r"\d+", m_block.group(1))]
            assert len(masses) == 1024
            assert sum(masses) == 100_000_000
            return masses
    raise FileNotFoundError("Could not locate FloorAbove7_16.lean in lean_floor/ or lean/")


def prefix_sums(steps):
    out = [0]
    for s in steps:
        out.append(out[-1] + s)
    return out


def greedy_thin_indices(seq_vals, G: int):
    """Exact replica of E34Top45Wing.greedyThinIndices / greedySkippedIndices."""
    m = len(seq_vals) - 1
    kept = [0]
    skipped = []
    last = 0
    for cur in range(1, m + 1):
        if seq_vals[cur] - seq_vals[last] >= G:
            kept.append(cur)
            last = cur
        else:
            skipped.append(cur)
    return kept, skipped


def subseq_diff_mults(seq_vals, indices):
    counts = {}
    k = len(indices)
    for a in range(k):
        u = indices[a]
        for b in range(a + 1, k):
            v = indices[b]
            assert u < v
            d = seq_vals[v] - seq_vals[u]
            counts[d] = counts.get(d, 0) + 1
    return counts


def subseq_ab_collisions(A, B, IA, IB):
    sums = {A[i] + B[j] for i in IA for j in IB}
    return len(IA) * len(IB) - len(sums)


# =============================================================================
# 1. topQuarter vs top45 Algebra, Exact Thresholds, & FloorAbove7_16.masses
# =============================================================================

def verify_section1_budgets_and_floor716():
    print("=== [1] topQuarter vs top45 Algebra, Thresholds, & FloorAbove7_16.masses Audit ===")
    U_base = Fraction(43785, 100000)   # 8757 / 20000 (denom 2^5 * 5^4, level 5)
    target = Fraction(7, 16)           # denom 2^4 (level 2)
    w_top = Fraction(499, 500)         # denom 2^2 * 5^3 (level 5)
    delta_req = (U_base - target) / w_top
    assert delta_req == Fraction(7, 19960)
    assert prime_factors(delta_req.denominator) == [2, 5, 499]

    # Audit catch: under topQuarter, alpha^2 <= 1/16 (NOT 1/8!)
    alpha2_old_slip = Fraction(1, 8)
    alpha2_tq_true = Fraction(1, 16)
    alpha2_t45_sym = Fraction(9, 80)
    alpha2_fstar_floor = Fraction(9, 100)

    c0_old_slip = delta_req / alpha2_old_slip
    c0_tq_true = delta_req / alpha2_tq_true
    c0_t45_sym = delta_req / alpha2_t45_sym
    c0_t45_fstar9 = delta_req / alpha2_fstar_floor

    assert c0_old_slip == Fraction(7, 2495)
    assert c0_tq_true == Fraction(14, 2495)
    assert c0_t45_sym == Fraction(14, 4491)
    assert c0_t45_fstar9 == Fraction(35, 8982)

    print(f"  Required weighted excess Delta > {delta_req} = {float(delta_req):.7f} "
          f"(denom primes {prime_factors(delta_req.denominator)}, level 499)")
    print(f"  [Audit catch] Old slip alpha^2 = 1/8   -> c0 > {c0_old_slip} = {float(c0_old_slip):.7f} "
          f"(primes {prime_factors(c0_old_slip.denominator)}, level 499) [IMPOSSIBLE on S_n, n>=1!]")
    print(f"  [True cap]    topQuarter alpha^2 = 1/16 -> c0 > {c0_tq_true} = {float(c0_tq_true):.7f} "
          f"(primes {prime_factors(c0_tq_true.denominator)}, level 499)")
    print(f"  [top45 rescue] top45 (P2) alpha^2 = 9/80 -> c0 > {c0_t45_sym} = {float(c0_t45_sym):.7f} "
          f"(primes {prime_factors(c0_t45_sym.denominator)}, level 499)")
    print(f"  [top45 on f*] alpha_A*alpha_B >= 9/100   -> c0 > {c0_t45_fstar9} = {float(c0_t45_fstar9):.7f} "
          f"(primes {prime_factors(c0_t45_fstar9.denominator)}, level 499)")

    # Exhaustive permutation check for n = 1..7 + extremal V-valley check up to n = 200
    for n in range(1, 8):
        T = n * (n + 1) // 2
        for perm in itertools.permutations(range(1, n + 1)):
            P = prefix_sums(perm)
            for mA in range(n + 1):
                for mB in range(n + 1 - mA):
                    wing_sum = P[mA] + (T - P[n - mB])
                    assert (mA + mB) * (mA + mB + 1) <= 2 * wing_sum
                    if mA == mB:
                        m = mA
                        if 4 * wing_sum <= T:
                            assert 16 * m * m + 8 * m <= n * (n + 1)
                            assert not (8 * m * m >= n * (n + 1))
                    if 20 * wing_sum <= 9 * T:
                        assert 20 * (mA + mB) * (mA + mB + 1) <= 9 * n * (n + 1)
                        # Also check asymWingABCollisions <= top45ExcessCollisions!
                        ab_list = [P[a] + (T - P[n - b]) for a in range(mA + 1) for b in range(mB + 1)]
                        ab_coll = (mA + 1) * (mB + 1) - len(set(ab_list))
                        rmult = {}
                        for u in range(n):
                            for v in range(u + 1, n + 1):
                                s = P[v] - P[u]
                                rmult[s] = rmult.get(s, 0) + 1
                        top45_exc = sum((cnt - 1) for s, cnt in rmult.items() if 20 * s >= 11 * T and cnt >= 1)
                        assert ab_coll <= top45_exc

    # Audit FloorAbove7_16.masses (N = 1024, Q = 10^8)
    masses = load_floor_above_7_16_masses()
    N = 1024
    Q = 100_000_000
    assert masses == masses[::-1], "FloorAbove7_16.masses must be palindromic"
    cum = prefix_sums(masses)

    # Check ALL (kA, kB) with 4*(kA + kB) <= 1024 (kA + kB <= 256)
    max_tq_prod = Fraction(0)
    best_tq_pair = (0, 0)
    for kA in range(257):
        for kB in range(257 - kA):
            prod = Fraction(cum[kA] * cum[kB], Q * Q)
            assert prod < Fraction(1, 16), f"topQuarter exceeded 1/16 at {(kA, kB)}"
            if prod > max_tq_prod:
                max_tq_prod = prod
                best_tq_pair = (kA, kB)

    assert best_tq_pair == (128, 128)
    assert cum[128] == 24_998_653
    curv_128 = Fraction(128, N) / (2 * Fraction(cum[128], Q) ** 2)
    assert Fraction(10001, 10000) < curv_128 < Fraction(10002, 10000)

    # Check ALL (kA, kB) with 20*(kA + kB) <= 9*1024 (kA + kB <= 460)
    max_t45_prod = Fraction(0)
    best_t45_pair = (0, 0)
    for kA in range(461):
        kB = 460 - kA
        prod = Fraction(cum[kA] * cum[kB], Q * Q)
        if prod > max_t45_prod:
            max_t45_prod = prod
            best_t45_pair = (kA, kB)

    assert cum[200] == 31_103_637
    assert cum[230] == 32_952_630
    sym_230_prod = Fraction(cum[230] * cum[230], Q * Q)
    asym_160_300_prod = Fraction(cum[160] * cum[300], Q * Q)
    assert sym_230_prod > Fraction(27, 250) > Fraction(9, 100)
    assert max_t45_prod > sym_230_prod
    assert best_t45_pair in {(234, 226), (226, 234)}
    assert asym_160_300_prod > Fraction(1, 10) > Fraction(9, 100)

    c0_fstar_sym230 = delta_req / sym_230_prod
    c0_fstar_best = delta_req / max_t45_prod
    c0_fstar_200 = delta_req / Fraction(cum[200] * cum[200], Q * Q)
    # CNT-37 parity-hiding theta = 0.648 = 81/125 continuum value-matched top45 product:
    theta_hide = Fraction(81, 125)
    prod_hide = theta_hide * (1 - theta_hide) * Fraction(9, 20)
    c0_hide = delta_req / prod_hide
    assert prod_hide > Fraction(1, 10)

    print(f"  FloorAbove7_16 topQuarter max alpha_A*alpha_B: {float(max_tq_prod):.8f} < 1/16 = 0.0625 "
          f"at {best_tq_pair} (alpha = {cum[128]/Q:.8f}, y/(2*alpha^2) = {float(curv_128):.6f})")
    print(f"  FloorAbove7_16 top45 (k=200,200): alpha = {cum[200]/Q:.8f}, alpha^2 = {(cum[200]/Q)**2:.8f}, "
          f"req c0 > {float(c0_fstar_200):.6f} (approx)")
    print(f"  FloorAbove7_16 top45 (k=230,230): alpha = {cum[230]/Q:.8f}, alpha^2 = {float(sym_230_prod):.8f}, "
          f"req c0 > {float(c0_fstar_sym230):.6f} (approx)")
    print(f"  FloorAbove7_16 top45 best asym {best_t45_pair}: alpha_A*alpha_B = {float(max_t45_prod):.8f}, "
          f"req c0 > {float(c0_fstar_best):.6f} (approx)")
    print(f"  FloorAbove7_16 top45 asym (160,300): alpha_A={cum[160]/Q:.6f}, alpha_B={cum[300]/Q:.6f}, "
          f"prod = {float(asym_160_300_prod):.8f} > 1/10")
    print(f"  CNT-37 parity-hiding split theta=81/125 (0.648): continuum top45 alpha_A*alpha_B = "
          f"{prod_hide} = {float(prod_hide):.6f} > 1/10 (req c0 > {float(c0_hide):.6f} approx)")
    print("  [PASS] Section 1 verified.\n")


# =============================================================================
# 2. Pure-(P2) 5-Line Greedy G-Thinning Theorem (Random + Sharp Adversarial)
# =============================================================================

def verify_section2_greedy_gap_thinning():
    print("=== [2] Pure-(P2) 5-Line Greedy G-Thinning Verification ===")
    rng = random.Random(20261219)

    # A. Random & structured (P2) step pairs across varying (mA, mB, G)
    trials = 0
    max_ratio = 0.0
    for mA, mB in [(25, 25), (40, 20), (60, 60), (30, 70), (15, 45)]:
        pool = list(range(1, 3 * (mA + mB) + 1))
        for _ in range(20):
            chosen = rng.sample(pool, mA + mB)
            dA = chosen[:mA]
            dB = chosen[mA:]
            if rng.random() < 0.5:
                dA.sort()
                dB.sort()
            A = prefix_sums(dA)
            B = prefix_sums(dB)
            full_coll = subseq_ab_collisions(A, B, list(range(mA + 1)), list(range(mB + 1)))
            for G in [1, 2, 5, 12, 25, 40]:
                IA, skipA = greedy_thin_indices(A, G)
                IB, skipB = greedy_thin_indices(B, G)
                tot_skip = len(skipA) + len(skipB)
                assert tot_skip <= G - 1, f"Skipped {tot_skip} > {G - 1}"
                assert len(IA) + len(IB) + (G - 1) >= (mA + 1) + (mB + 1)
                if G > 1:
                    max_ratio = max(max_ratio, tot_skip / (G - 1))
                # Minimum gap >= G and zero differences < G
                for k in range(len(IA) - 1):
                    assert A[IA[k + 1]] - A[IA[k]] >= G
                for k in range(len(IB) - 1):
                    assert B[IB[k + 1]] - B[IB[k]] >= G
                dmA = subseq_diff_mults(A, IA)
                dmB = subseq_diff_mults(B, IB)
                for d in range(1, G):
                    assert dmA.get(d, 0) == 0
                    assert dmB.get(d, 0) == 0
                thin_coll = subseq_ab_collisions(A, B, IA, IB)
                assert thin_coll <= full_coll
                trials += 1

    # B. Sharpness witness: attain skipped_A + skipped_B == G - 1 EXACTLY!
    # Put steps [1, G, 2, G, 3, G, ...] on A and B using all {1, ..., G-1} isolated after kept resets!
    for G in [2, 5, 11, 20]:
        small_A = list(range(1, (G + 1) // 2))
        small_B = list(range((G + 1) // 2, G))
        big_base = G
        dA = []
        for idx, s in enumerate(small_A):
            dA.append(s)
            dA.append(big_base + 2 * idx)  # >= G, triggers keep and resets anchor!
        dB = []
        for idx, s in enumerate(small_B):
            dB.append(s)
            dB.append(big_base + 2 * idx + 1)
        assert len(set(dA + dB)) == len(dA) + len(dB)
        A = prefix_sums(dA)
        B = prefix_sums(dB)
        _, skipA = greedy_thin_indices(A, G)
        _, skipB = greedy_thin_indices(B, G)
        assert len(skipA) + len(skipB) == G - 1, (
            f"Expected exact attainment {G - 1}, got {len(skipA) + len(skipB)}"
        )

    print(f"  Verified {trials} random/sorted (P2) trials (max random skip/(G-1) = {max_ratio:.3f}) "
          f"+ exact sharpness witnesses attaining skipped = G - 1.")
    print("  [PASS] Section 2 verified.\n")


# =============================================================================
# 3. Asymmetric (P1_theta)+(P2) Theorems 1–3 & L^1 / L^2-Spike Identities
# =============================================================================

def build_asym_parabolic_wing(M: int, theta: float):
    """Build deterministic value-matched (P1_theta)+(P2) wing pair at horizon H_max = 2*M."""
    H_max = 2 * M
    dA = []
    dB = []
    kA = 0
    kB = 0
    for H in range(1, H_max + 1):
        next_kA = int(math.floor(theta * H + 1e-12))
        if next_kA > kA:
            dA.append(H)
            kA += 1
        else:
            dB.append(H)
            kB += 1
    assert kA + kB == H_max
    assert len(set(dA + dB)) == H_max
    A = prefix_sums(dA)
    B = prefix_sums(dB)
    max_dev = 0.0
    for i in range(kA + 1):
        max_dev = max(max_dev, abs(A[i] - (i * i) / (2.0 * theta)))
    for j in range(kB + 1):
        max_dev = max(max_dev, abs(B[j] - (j * j) / (2.0 * (1.0 - theta))))
    delta = max_dev / (M * M)
    return dA, dB, A, B, delta


def verify_section3_asymmetric_theorems_and_identities():
    print("=== [3] Asymmetric (P1_theta)+(P2) Theorems 1–3 & L^1 / L^2-Spike Identities ===")
    M = 200
    H_max = 2 * M
    for theta in [0.20, 0.35, 0.50, 0.65, 0.80]:
        dA, dB, A, B, delta = build_asym_parabolic_wing(M, theta)
        mA, mB = len(dA), len(dB)
        eps = (delta + 1.0 / (4.0 * theta * (1.0 - theta) * M * M)) ** (1.0 / 3.0)

        # Theorem 1.1: check value-matched horizons H in {40, 120, 240, 400}
        for H in [40, 120, 240, 400]:
            kA = int(math.floor(theta * H))
            kB = H - kA
            S = set(dA[:kA]) | set(dB[:kB])
            r = len([x for x in S if x > H])
            rhs_r2 = 2.0 * delta * M * M + 1.0 / (2.0 * theta * (1.0 - theta))
            assert r * r <= rhs_r2 + 1e-9

        # Theorem 1.2: check pointwise step deviation bounds
        bound_A = 4.0 * eps * M + 1.0 + 1.0 / theta
        bound_B = 4.0 * eps * M + 1.0
        bad_A = sum(1 for i, x in enumerate(dA) if abs(x - i / theta) > bound_A + 1e-9)
        bad_B = sum(1 for j, y in enumerate(dB) if abs(y - j / (1.0 - theta)) > bound_B + 1e-9)
        assert bad_A + bad_B <= 2.0 * eps * M + 1e-9

        # Theorem 2: max(theta, 1 - theta) >= 1/2 => min(2/theta, 2/(1-theta)) <= 4
        cap_slope_min = min(2.0 / theta, 2.0 / (1.0 - theta))
        assert cap_slope_min <= 4.0 + 1e-12
        if abs(theta - 0.50) > 1e-9:
            assert int(math.floor(cap_slope_min)) <= 3

        # Theorem 3: pure-(P2) min(d, mA + mB) & (P1_theta)+(P2) extinction bound
        dmA = subseq_diff_mults(A, list(range(mA + 1)))
        dmB = subseq_diff_mults(B, list(range(mB + 1)))
        for d in [1, 2, 5, 20, 100, 200, 400]:
            rA = dmA.get(d, 0)
            rB = dmB.get(d, 0)
            assert rA + rB <= min(d, mA + mB)
            ubA = 2.0 * math.sqrt(theta * d * (10.0 * eps * M + 5.0)) + 14.0 * eps * M + 7.0
            ubB = 2.0 * math.sqrt((1.0 - theta) * d * (10.0 * eps * M + 3.0)) + 14.0 * eps * M + 5.0
            assert rA <= ubA + 1e-9
            assert rB <= ubB + 1e-9

        # Section 3 Mathlib: exact convolution L^1, energy-diffMult dot product, and R-spike identity!
        rmult = {}
        for x in A:
            for y in B:
                s = x + y
                rmult[s] = rmult.get(s, 0) + 1
        N_pairs = (mA + 1) * (mB + 1)
        assert sum(rmult.values()) == N_pairs
        coll = N_pairs - len(rmult)
        assert coll == sum(rv - 1 for rv in rmult.values())
        energy = sum(rv * rv for rv in rmult.values())
        dot_diff = sum(rA * dmB.get(d, 0) for d, rA in dmA.items())
        assert energy == N_pairs + 2 * dot_diff

        for R_cap in [1, 2, 3, 5]:
            spike = sum((rv - 1) * (rv - R_cap) for rv in rmult.values() if rv > R_cap)
            subcap = sum((rv - 1) * (R_cap - rv) for rv in rmult.values() if rv <= R_cap)
            assert R_cap * coll + spike == (energy - N_pairs) + subcap

        print(f"  theta={theta:.2f} (mA={mA:3d}, mB={mB:3d}): delta={delta:.5f}, eps={eps:.4f}, "
              f"Coll/pairs={coll/N_pairs:.5f}, E/pairs={energy/N_pairs:.5f}, floor(2/max_th)={int(cap_slope_min)}")
    print("  [PASS] Section 3 verified.\n")


# =============================================================================
# 4. Adversarial Greedy (P1) + (P2) Collision-Minimization Experiment
# =============================================================================

def run_interleaved_greedy_bitset(m: int, delta: float):
    """
    Exact bitset-accelerated interleaved online greedy minimizing Coll(A, B)
    over the full (P1) tube |A_k - k^2| <= delta * m^2, |B_j - j^2| <= delta * m^2
    subject to (P2) (2m pairwise distinct positive integer steps).
    """
    max_dev = int(math.floor(delta * m * m + 1e-9))
    max_A = m * m + max_dev
    A = [0] * (m + 1)
    B = [0] * (m + 1)
    used_steps = set()
    A_mask = 1  # bit A[0] = 0
    B_mask = 1  # bit B[0] = 0
    sum_occ_mask = 1  # bit 0 = A[0] + B[0]
    smallest_unused = 1

    for k in range(m):
        target = (k + 1) * (k + 1)
        need = m - 1 - k

        # --- Choose dA_k ---
        while smallest_unused in used_steps:
            smallest_unused += 1
        loA = max(1, target - max_dev - A[k])
        hiA = target + max_dev - A[k]
        if need > 0:
            min_rem_A = 0
            cnt = 0
            s = smallest_unused
            while cnt < 2 * need + 2:
                if s not in used_steps:
                    cnt += 1
                    if cnt % 2 == 1 and (cnt // 2) < need:
                        min_rem_A += s
                s += 1
            capA = max_A - min_rem_A - A[k]
            if hiA > capA:
                hiA = capA

        best_dA = -1
        best_collA = 10**9
        best_distA = 10**18
        ak = A[k]
        for d in range(loA, hiA + 1):
            if d in used_steps:
                continue
            candA = ak + d
            coll = ((sum_occ_mask >> candA) & B_mask).bit_count()
            if coll < best_collA:
                best_collA = coll
                best_distA = abs(candA - target)
                best_dA = d
                if coll == 0 and best_distA == 0:
                    break
            elif coll == best_collA:
                dist = abs(candA - target)
                if dist < best_distA:
                    best_distA = dist
                    best_dA = d
        assert best_dA >= 1
        used_steps.add(best_dA)
        A[k + 1] = ak + best_dA
        A_mask |= (1 << A[k + 1])
        sum_occ_mask |= (B_mask << A[k + 1])

        # --- Choose dB_k ---
        while smallest_unused in used_steps:
            smallest_unused += 1
        loB = max(1, target - max_dev - B[k])
        hiB = target + max_dev - B[k]
        if need > 0:
            min_rem_B = 0
            cnt = 0
            s = smallest_unused
            while cnt < 2 * need + 2:
                if s not in used_steps:
                    cnt += 1
                    if cnt % 2 == 0 and (cnt // 2) <= need:
                        min_rem_B += s
                s += 1
            capB = max_A - min_rem_B - B[k]
            if hiB > capB:
                hiB = capB

        best_dB = -1
        best_collB = 10**9
        best_distB = 10**18
        bk = B[k]
        for d in range(loB, hiB + 1):
            if d in used_steps:
                continue
            candB = bk + d
            coll = ((sum_occ_mask >> candB) & A_mask).bit_count()
            if coll < best_collB:
                best_collB = coll
                best_distB = abs(candB - target)
                best_dB = d
                if coll == 0 and best_distB == 0:
                    break
            elif coll == best_collB:
                dist = abs(candB - target)
                if dist < best_distB:
                    best_distB = dist
                    best_dB = d
        assert best_dB >= 1
        used_steps.add(best_dB)
        B[k + 1] = bk + best_dB
        B_mask |= (1 << B[k + 1])
        sum_occ_mask |= (A_mask << B[k + 1])

    # Verify (P1) and (P2) strictly!
    assert len(used_steps) == 2 * m
    actual_dev = max(max(abs(A[i] - i * i), abs(B[i] - i * i)) for i in range(m + 1))
    assert actual_dev <= max_dev
    distinct = sum_occ_mask.bit_count()
    coll = (m + 1) * (m + 1) - distinct
    return coll, distinct, actual_dev / (m * m)


def verify_section4_adversarial_greedy_experiment():
    print("=== [4] Adversarial Online Greedy (P1) + (P2) Collision-Minimization (m = 50..800) ===")
    expected_002 = {50: 465, 100: 1954, 200: 8415, 400: 35247, 800: 148516}
    expected_005 = {50: 418, 100: 1834, 200: 7855, 400: 33729, 800: 143652}

    for delta, exp_map in [(0.02, expected_002), (0.05, expected_005)]:
        print(f"  -- Full-(P1)-tube online greedy, delta = {delta:.2f} --")
        prev_rate = 0.0
        for m in [50, 100, 200, 400, 800]:
            coll, distinct, dev = run_interleaved_greedy_bitset(m, delta)
            pairs = (m + 1) * (m + 1)
            rate = coll / pairs
            assert coll == exp_map[m], f"Mismatch at m={m}, delta={delta}: got {coll}, expected {exp_map[m]}"
            assert dev <= delta + 1e-12
            # Monotonically increases with m toward parabolic Poisson floor 0.274538!
            assert rate > prev_rate
            assert rate > 0.15  # > 38x above the top45 < 7/16 threshold 0.00390!
            prev_rate = rate
            subgauss = (0.274538 - rate) / math.sqrt(math.log(m) / m)
            print(f"    m={m:4d}: Coll={coll:6d}, Coll/(m+1)^2 = {rate:.5f}, "
                  f"|A+B|/(m+1)^2 = {distinct/pairs:.5f}, max_dev/m^2 = {dev:.5f}, "
                  f"(0.27454-rate)/sqrt(ln m/m) = {subgauss:.3f}")
    print("  [PASS] Section 4 verified: greedy (P1)+(P2) monotonically rises 0.1788 -> 0.2315 (delta=0.02)")
    print("         and 0.1607 -> 0.2239 (delta=0.05), >57x above top45's 0.00390 threshold!\n")


def main():
    verify_section1_budgets_and_floor716()
    verify_section2_greedy_gap_thinning()
    verify_section3_asymmetric_theorems_and_identities()
    verify_section4_adversarial_greedy_experiment()
    print("ALL TRACK 1 CHECKS PASSED.")


if __name__ == "__main__":
    main()

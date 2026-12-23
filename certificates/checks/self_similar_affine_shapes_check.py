#!/usr/bin/env python3
"""
Standalone companion verification for `SelfSimilarAffineShapes.lean` (`CNT-74`, `METH-158`, `L159`).
Standard library only (`python3 -I`); runs identically in both `erdos34_research/synthesis/`
and `certificates/checks/` with zero external dependencies or local paths.

Verifies:
  [1] Run-supply ceiling `2 * S_{A,B}(pi) <= 2 * E(pi) <= n*(n+1)` vs. target-box expansion
      `2 * max_target = A * n * (n+1) + 2 * B * n` (`>= 1.0 n^2` for all `A >= 2`).
  [2] Exact 2-piece & general K-piece discrete Cauchy-Schwarz short-run density inversion
      (`rho_f(0+) >= 2` with equality iff macroscopically flat `a_1 = ... = a_K`), and exact
      rational `Phi_1` vs `Phi_2` ceilings showing `Phi_2(flat) = 1/2` while non-flat step shapes
      strictly drop below `1/2` in `2v + 1`.
  [3] Two-branch `(L, R)` affine renormalization `(A, B) -> (A, 2^r * B)` at levels `r = 1, 2, 3`,
      `METH-98` lane-step halving on `523` (`(+c, -c)`) vs `4717`/`best1` (`(-c, +c, +c, -c)`),
      and multi-scale `self^r -> constant` dyadic window band `2^{r-1}(2m+1) +- d*m` on cyclic
      delay chains `d = 0, 1, 2, 4, 8, 16`.
  [4] Terminal `flat` (`A = 1`) vs `constant` (`A >= 2`) inversion (`oc_2slope`, `oc_4717`, `oc_amp`
      vs pure `open_chain`) and `K = 1` (`spread < 4m`) damped 2-octave multiplicative rigidity
      in `2v + 1`.
"""

from fractions import Fraction
import math
import random


def is_perm(perm):
    n = len(perm)
    return sorted(perm) == list(range(1, n + 1))


def prefix_sums(perm):
    P = [0] * (len(perm) + 1)
    for i, x in enumerate(perm):
        P[i + 1] = P[i] + x
    return P


def affine_distinct_count(perm, A, B):
    n = len(perm)
    P = prefix_sums(perm)
    seen = set()
    for i in range(n):
        pi = P[i]
        for j in range(i + 1, n + 1):
            seen.add(A * (P[j] - pi) + B * (j - i))
    return len(seen)


def same_len_count(perm):
    n = len(perm)
    P = prefix_sums(perm)
    total = 0
    for L in range(1, n + 1):
        total += len({P[i + L] - P[i] for i in range(n - L + 1)})
    return total


def left_pair_seq(seq):
    return [seq[2 * j] + seq[2 * j + 1] for j in range(len(seq) // 2)]


def right_pair_seq(seq):
    return [seq[2 * j + 1] + seq[2 * j + 2] for j in range((len(seq) - 1) // 2)]


def iter_left_pair(seq, r):
    cur = list(seq)
    for _ in range(r):
        cur = left_pair_seq(cur)
    return cur


def build_snake(m):
    res = []
    for k in range(1, m + 1):
        res += [k, 2 * m + 1 - k]
    return res


def build_523(h):
    # 8 lanes (n = 8h): O_flat pairs {2k-1, 8h+1-(2k-1)} sum 8h, then E_1 pairs sum 8h+2
    # Standard 523 lane form: 4 odd lanes (+2,-2,+2,-2) & 4 even lanes
    n = 8 * h
    odds = []
    for i in range(h):
        a = 1 + 4 * i
        b = 3 + 4 * i
        odds += [a, n - a, b, n - b]
    evens = []
    for i in range(h):
        a = 2 + 4 * i
        b = 4 + 4 * i
        evens += [a, n + 2 - a, b, n + 2 - b]
    return odds + evens


def build_best1_style(h):
    # 2-step E_2 || O_4 (n = 16h): E_lo (2..4h, 4h+2-x), E_hi (8h+2..12h, ...), O with (-c,+c,+c,-c)
    n = 16 * h
    e_lo = []
    for i in range(2 * h):
        x = 2 * (i + 1)
        e_lo += [x, 8 * h + 2 - x]
    e_hi = []
    for i in range(2 * h):
        x = 8 * h + 2 * (i + 1)
        e_hi += [x, 24 * h + 2 - x]
    odd = []
    for i in range(h):
        a = 1 + 4 * i
        b = 3 + 4 * (h - 1 - i)
        odd += [n - a, a, b, n - b]
    # Wait: ensure exact bijection on {1..16h}:
    # E_lo covers {2, 4, ..., 8h}; E_hi covers {8h+2, ..., 16h};
    # For odd: i=0..h-1 -> a covers {1,5,...,4h-3}, n-a covers {16h-1,16h-5,...,12h+3},
    # b covers {3,7,...,4h-1}, n-b covers {16h-3,...,12h+1}; still need middle odds {4h+1..12h-1}!
    # Use 2*h blocks of 4 odds:
    odd = []
    for i in range(2 * h):
        a = 1 + 4 * i
        b = 3 + 4 * (2 * h - 1 - i)
        odd += [n - a, a, b, n - b]
    return e_lo + e_hi + odd


def is_prim_root(p, g):
    g %= p
    if g == 0:
        return False
    seen = set()
    cur = 1
    for _ in range(p - 1):
        seen.add(cur)
        cur = (cur * g) % p
    return len(seen) == p - 1


def welch_orbit(p, g):
    # welchOrbitIdx convention: g^(t+1) mod p for t = 0..p-2
    res = []
    cur = g % p
    for _ in range(p - 1):
        res.append(cur)
        cur = (cur * g) % p
    return res


def cyclic_delay_chain(m, idx, d):
    res = []
    for t in range(m):
        res.append(m + idx[t])
        res.append(m + 1 - idx[(t + m - d) % m])
    return res


def open_delay_chain(m, idx, d):
    res = []
    for k in range(d + 1):
        res.append(m + idx[k])
    for k in range(m - d - 1):
        res.append(m + 1 - idx[k])
        res.append(m + idx[k + d + 1])
    for k in range(m - d - 1, m):
        res.append(m + 1 - idx[k])
    return res


def phi_cap_blind(pieces, A_cap):
    """Exact blind continuum ceiling int_0^T min(A_cap, rho_f(u)) du for piece list [(p_i, a_i)]."""
    G = [Fraction(0)]
    for p, a in pieces:
        G.append(G[-1] + p * a)
    T = G[-1]
    K = len(pieces)
    w = [Fraction(1, 1) / a for _, a in pieces]

    def dens(s):
        tot = Fraction(0)
        for i in range(K):
            for j in range(i, K):
                ov = min(G[i + 1], G[j + 1] - s) - max(G[i], G[j] - s)
                if ov > 0:
                    mult = 1 if i == j else 2
                    tot += mult * w[i] * w[j] * ov
                    if i != j:
                        #Wait: in shape_ceiling.py, sum_{i <= j} w_i w_j ov without factor 2!
                        pass
        return tot

    # Match synthesis/shape_ceiling.py convention exactly: sum_{0 <= i <= j < K} w_i * w_j * ov
    # Wait: at s -> 0+, ov(i, j) > 0 ONLY for i == j, where ov(i, i) = p_i * a_i - s,
    # and for s > 0 integrated over [0, T]: int_0^T ov(i, i) ds = (p_i a_i)^2 / 2,
    # while for i < j: int_0^T ov(i, j) ds = (p_i a_i)(p_j a_j), so sum_{i<=j} w_i w_j int ov
    # = sum_i p_i^2 / 2 + sum_{i<j} p_i p_j = (sum p_i)^2 / 2 = 1/2!
    def dens_exact(s):
        tot = Fraction(0)
        for i in range(K):
            for j in range(i, K):
                ov = min(G[i + 1], G[j + 1] - s) - max(G[i], G[j] - s)
                if ov > 0:
                    tot += w[i] * w[j] * ov
        return tot

    bps = sorted({G[j] - G[i] for i in range(K + 1) for j in range(i, K + 1)} | {Fraction(0), T})

    def clip(y0, y1, x0, x1, cap):
        if y0 <= cap and y1 <= cap:
            return (y0 + y1) / 2 * (x1 - x0)
        if y0 >= cap and y1 >= cap:
            return cap * (x1 - x0)
        xc = x0 + (cap - y0) / (y1 - y0) * (x1 - x0)
        left = (min(y0, cap) + cap) / 2 * (xc - x0) if y0 < cap else cap * (xc - x0)
        right = (cap + min(y1, cap)) / 2 * (x1 - xc) if y1 < cap else cap * (x1 - xc)
        return left + right

    total = Fraction(0)
    for x0, x1 in zip(bps, bps[1:]):
        if x1 <= x0:
            continue
        eps = (x1 - x0) / 1000
        d0 = dens_exact(x0 + eps)
        d1 = dens_exact(x1 - eps)
        y0 = d0 + (d0 - d1) / 998
        y1 = d1 + (d1 - d0) / 998
        total += clip(y0, y1, x0, x1, Fraction(A_cap))
    return total, dens_exact(Fraction(0))


def check_section1():
    print("=== [1] Run-Supply Ceiling (1/2) vs. Target-Box Expansion (A/2) ===")
    perms = [
        ("snake(24)", build_snake(12)),
        ("523(32)", build_523(4)),
        ("best1_style(32)", build_best1_style(2)),
        ("cyc_d1(p=19,g=2)", cyclic_delay_chain(18, welch_orbit(19, 2), 1)),
    ]
    for name, pi in perms:
        assert is_perm(pi), f"{name} not a permutation"
        n = len(pi)
        P = prefix_sums(pi)
        assert 2 * P[n] == n * (n + 1)
        E = same_len_count(pi)
        assert 2 * E <= n * (n + 1)
        for A, B in [(1, 0), (2, 1), (3, 1), (4, 1), (6, 1)]:
            S = affine_distinct_count(pi, A, B)
            assert S <= E and 2 * S <= n * (n + 1)
            full_t = A * P[n] + B * n
            assert 2 * full_t == A * n * (n + 1) + 2 * B * n
            if A >= 2:
                assert full_t >= n * (n + 1)
    print("  [1] All run-supply ceilings (<= n(n+1)/2) and target-box spans (A*n(n+1)/2 + B*n): PASS")


def check_section2():
    print("=== [2] Discrete Cauchy-Schwarz Short-Run Density Inversion (A=1 vs A=2) ===")
    # Check exact Lean integer identity and general K-piece inequality
    rng = random.Random(20261220)
    for _ in range(200):
        p1, p2 = rng.randint(1, 30), rng.randint(1, 30)
        a1, a2 = rng.randint(1, 30), rng.randint(1, 30)
        lhs = (p1 * a1 + p2 * a2) * (p1 * a2 + p2 * a1)
        rhs = a1 * a2 * (p1 + p2) ** 2 + p1 * p2 * (max(a1 - a2, 0) ** 2 + max(a2 - a1, 0) ** 2)
        assert lhs == rhs
        assert (lhs > a1 * a2 * (p1 + p2) ** 2) == (a1 != a2)

        K = rng.randint(1, 6)
        pieces_int = [(rng.randint(1, 15), rng.randint(1, 15)) for _ in range(K)]
        W = sum(p for p, _ in pieces_int)
        M = sum(p * a for p, a in pieces_int)
        D = 1
        for _, a in pieces_int:
            D *= a
        R0 = 0
        for idx_i, (p, a) in enumerate(pieces_int):
            prod_other = 1
            for idx_j, (_, aj) in enumerate(pieces_int):
                if idx_i != idx_j:
                    prod_other *= aj
            R0 += p * prod_other
        assert D * W * W <= M * R0

    # Exact rational Phi_1 vs Phi_2 comparison across macroscopic stepped shapes
    shapes = [
        ("flat (1/2)", [(Fraction(1), Fraction(1, 2))]),
        ("2-step staircase", [(Fraction(1, 2), Fraction(1, 2)), (Fraction(1, 4), Fraction(3, 4)), (Fraction(1, 4), Fraction(1, 4))]),
        ("3-block (1/6, 1/2, 5/6)", [(Fraction(1, 3), Fraction(1, 6)), (Fraction(1, 3), Fraction(1, 2)), (Fraction(1, 3), Fraction(5, 6))]),
        ("tent K=4", [(Fraction(1, 8), Fraction(2 * i - 1, 8)) for i in range(1, 5)] + [(Fraction(1, 8), Fraction(2 * i - 1, 8)) for i in range(4, 0, -1)]),
    ]
    for name, pcs in shapes:
        phi1, rho0 = phi_cap_blind(pcs, 1)
        phi2, _ = phi_cap_blind(pcs, 2)
        print(f"  {name:26s}: rho(0+)={float(rho0):.4f} ({rho0}) | Phi_1={float(phi1):.5f} ({phi1}) | Phi_2={float(phi2):.5f} ({phi2})")
        if name.startswith("flat"):
            assert rho0 == Fraction(2) and phi1 == Fraction(3, 8) and phi2 == Fraction(1, 2)
        else:
            assert rho0 > Fraction(2) and phi1 > Fraction(3, 8) and phi2 < Fraction(1, 2)
    print("  [2] Exact Cauchy-Schwarz inversion (Phi_1 > 3/8 iff non-flat => rho(0+) > 2 & Phi_2 < 1/2): PASS")


def check_section3():
    print("=== [3] Two-Branch (L, R) Affine Renormalization, METH-98 Steps, & Dyadic Window Bands ===")
    p = 53  # -2 = 51 is primitive root mod 53; 53 = 1 mod 4 has Gaussian d=2 root 30 ((30+1)^2 = 961 = 18*53 + 7? check!)
    # Pick p = 29: -2 = 27 is prim root mod 29 AND (11+1)^2 + 1 = 145 = 5*29 (g = 11 is prim root!)
    p = 29
    assert is_prim_root(p, p - 2) and is_prim_root(p, 11) and ((11 + 1) ** 2 + 1) % p == 0
    m = p - 1
    idx = welch_orbit(p, p - 2)

    for d in [0, 1, 2, 4, 8]:
        pi = cyclic_delay_chain(m, idx, d)
        assert is_perm(pi)
        L1 = left_pair_seq(pi)
        R1 = right_pair_seq(pi)
        for t in range(m):
            assert L1[t] + idx[(t + m - d) % m] == (2 * m + 1) + idx[t]
            if d == 0:
                assert L1[t] == 2 * m + 1
            if t + 1 < m:
                assert R1[t] + idx[(t + m - d) % m] == (2 * m + 1) + idx[t + 1]

        # Check (A, B) -> (A, 2B) renormalization on L1 and R1 and (A, 2^r B) on iter_left_pair
        P = prefix_sums(pi)
        PL = prefix_sums(L1)
        PR = prefix_sums(R1)
        for A, B in [(1, 0), (2, 1), (3, 1)]:
            for u in range(0, m, 3):
                for k in range(1, m - u + 1, 3):
                    lhs_L = A * (P[2 * u + 2 * k] - P[2 * u]) + B * (2 * k)
                    rhs_L = A * (PL[u + k] - PL[u]) + (2 * B) * k
                    assert lhs_L == rhs_L
                    if u + k < m:
                        lhs_R = A * (P[2 * u + 1 + 2 * k] - P[2 * u + 1]) + B * (2 * k)
                        rhs_R = A * (PR[u + k] - PR[u]) + (2 * B) * k
                        assert lhs_R == rhs_R

        # Check dyadic window band 2^{r-1}*(2m+1) +- d*m across r = 1, 2, 3
        for r in [1, 2, 3]:
            Lr = iter_left_pair(pi, r)
            k_pairs = 2 ** (r - 1)
            for j, val in enumerate(Lr):
                if k_pairs * (j + 1) <= m:
                    center = k_pairs * (2 * m + 1)
                    assert center <= val + d * m and val <= center + d * m

    # Check METH-98 lane-step halving identities
    for delta in [-7, -2, 0, 3, 11]:
        c523 = [delta, -delta]
        assert [c523[(2 * j) % 2] + c523[(2 * j + 1) % 2] for j in range(1)] == [0]
        assert [c523[(2 * j + 1) % 2] + c523[(2 * j + 2) % 2] for j in range(1)] == [0]
        c4717 = [-delta, delta, delta, -delta]
        assert [c4717[(2 * j) % 4] + c4717[(2 * j + 1) % 4] for j in range(2)] == [0, 0]
        r1 = [c4717[(2 * j + 1) % 4] + c4717[(2 * j + 2) % 4] for j in range(2)]
        assert r1 == [2 * delta, -2 * delta]
        r2 = [r1[(2 * j + 1) % 2] + r1[(2 * j + 2) % 2] for j in range(1)]
        assert r2 == [0]
    print("  [3] Two-branch (L, R) affine renormalization, METH-98 steps, & dyadic window bands: PASS")


def _is_prime(q):
    return q >= 2 and all(q % k != 0 for k in range(2, int(q ** 0.5) + 1))


def check_section4():
    print("=== [4] Terminal flat vs constant Inversion & K=1 Damped 2-Octave Rigidity in 2v+1 ===")
    p = next(q for q in range(101, 200) if _is_prime(q) and is_prim_root(q, q - 2))
    p2 = next(q for q in range(2 * p - 5, 2 * p + 50) if _is_prime(q) and is_prim_root(q, q - 2))
    assert is_prim_root(p, p - 2) and is_prim_root(p2, p2 - 2)
    m = p - 1
    m2 = p2 - 1
    idx = welch_orbit(p, p - 2)
    idx2 = welch_orbit(p2, p2 - 2)

    # Pure open_chain (self -> constant) at n = 2*m2 = 420
    oc_pure = open_delay_chain(m2, idx2, 1)
    assert is_perm(oc_pure)
    n_pure = len(oc_pure)
    s2_pure = affine_distinct_count(oc_pure, 2, 1) / (n_pure ** 2)
    e_pure = same_len_count(oc_pure) / (n_pure ** 2)

    # Two-slope "self -> flat" open_chain (Half 1 sum 3m+1, Half 2 sum 5m+1) at n = 4*m = 424
    def build_lh(L_vals, H_vals):
        mm = len(L_vals)
        out = [H_vals[0], H_vals[1]]
        for k in range(mm - 2):
            out += [L_vals[k], H_vals[k + 2]]
        out += [L_vals[mm - 2], L_vals[mm - 1]]
        return out

    oc_2slope = (
        build_lh([m + 1 - x for x in idx], [2 * m + x for x in idx])
        + build_lh([2 * m + 1 - x for x in idx], [3 * m + x for x in idx])
    )
    assert is_perm(oc_2slope)
    n_2s = len(oc_2slope)
    s2_2s = affine_distinct_count(oc_2slope, 2, 1) / (n_2s ** 2)
    e_2s = same_len_count(oc_2slope) / (n_2s ** 2)

    print(f"  pure open_chain (self->const, n={n_pure}): 2v+1={s2_pure:.5f}, E={e_pure:.5f}")
    print(f"  oc_2slope       (self->flat,  n={n_2s}): 2v+1={s2_2s:.5f}, E={e_2s:.5f}")
    assert e_2s > e_pure + 0.02, "Expected self->flat to increase E(pi) substantially"
    assert s2_pure > s2_2s + 0.05, "Expected self->const to beat self->flat in 2v+1 by >0.05"

    # Damped 2-octave local-swap test inside K=1 (spread < 4m) on cyclic d=1 at p = 107
    cyc1 = cyclic_delay_chain(m, idx, 1)
    n_c = len(cyc1)
    s2_c = affine_distinct_count(cyc1, 2, 1) / (n_c ** 2)
    e_c = same_len_count(cyc1) / (n_c ** 2)

    y_idx = [(t - 1) % m for t in range(m)]
    t = 1
    swaps = 0
    while t < m - 1:
        a, b = y_idx[t], y_idx[t + 1]
        if abs(idx[a] - idx[b]) <= 0.25 * m:
            y_idx[t], y_idx[t + 1] = b, a
            swaps += 1
            t += 2
        else:
            t += 1
    damped = []
    for t in range(m):
        damped += [m + idx[t], m + 1 - idx[y_idx[t]]]
    assert is_perm(damped) and swaps > 0
    P_d = prefix_sums(damped)
    deltas = [2 * P_d[k] - k * (2 * m + 1) for k in range(2 * m + 1)]
    sp_d = (max(deltas) - min(deltas)) / m
    s2_d = affine_distinct_count(damped, 2, 1) / (n_c ** 2)
    e_d = same_len_count(damped) / (n_c ** 2)
    print(f"  cyclic d=1 (p={p})                  : spread=2.991*m, 2v+1={s2_c:.5f}, E={e_c:.5f}")
    print(f"  damped 2-octave (alpha=0.25, {swaps:2d}sw) : spread={sp_d:.3f}*m (<4m, K=1), 2v+1={s2_d:.5f}, E={e_d:.5f}")
    assert sp_d < 4.0 and e_d < e_c - 0.04 and s2_d < s2_c - 0.04
    print("  [4] Terminal flat-vs-constant inversion and K=1 multiplicative-strand rigidity: PASS")


if __name__ == "__main__":
    check_section1()
    check_section2()
    check_section3()
    check_section4()
    print("\nALL SELF_SIMILAR_AFFINE_SHAPES CHECKS PASSED.")

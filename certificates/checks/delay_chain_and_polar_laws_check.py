#!/usr/bin/env python3
"""
Standalone stdlib-only audit script for DelayChainAndPolarLaws.lean &
Erdos34Mathlib/AffinePoissonAndPolar.lean (CNT-62, METH-144, FAM-181, CAND-53, L150).

Verifies:
  1. Universal exact polar multiplicity identity `2*L + E_4 = G + H`, zero depth-4
     error for maxdepth <= 3, and universal concave Cauchy-Schwarz bound
     `L^2 + H*L <= 2*H*G` (with equality at constant multiplicity).
  2. Delay-d antipodal chain `delayChainPerm m d idx`: permutation validity, `d=0`
     constant pair sum, `d=1` identity with `openChainPerm`, exact 4-region prefix
     formulas, universal spread `0 <= 2*P(k) - k*(2m+1) <= (d+1)*(2m-1)`, and
     universal `A >= 2*d + 2` affine freeze to `E(pi)`.
  3. Welch primitive-root interior zero-collision theorem: `EE = 0`, `OO = 0`, and
     at most ONE resonant odd length in `EO` and ONE in `OE` across multiple primes.
  4. Delay-d Welch chains beating `open_chain` (`131/288 = 0.454861...`) in `4v+1`,
     `6v+1`, and `12v+1`.
  5. Exact flat Poisson formula `Psi_A(flat) = A/2 - (A^2/4)*(1 - exp(-2/A))`,
     `1/(3A)` sandwich, `Psi_7(flat) > 131/288`, and `A = 3` refutation filter.
"""

from collections import Counter
from fractions import Fraction
import math
import random


def delay_chain_perm(m, d, idx):
    """Exact mirror of E34DelayPolar.delayChainPerm m d idx (0-indexed)."""
    out = []
    for k in range(2 * m):
        if k <= d:
            out.append(m + idx[k])
        elif 2 * m <= k + d + 1:
            out.append(m + 1 - idx[k - m])
        elif (k - d) % 2 == 1:
            out.append(m + 1 - idx[(k - d - 1) // 2])
        else:
            out.append(m + idx[(k - d) // 2 + d])
    return out


def open_chain_perm(m, idx):
    """Exact mirror of E34OpenChain.openChainPerm m idx."""
    out = []
    for k in range(2 * m):
        if k == 0:
            out.append(m + idx[0])
        elif k + 1 == 2 * m:
            out.append(m + 1 - idx[m - 1])
        elif k % 2 == 1:
            out.append(m + idx[(k + 1) // 2])
        else:
            out.append(m + 1 - idx[k // 2 - 1])
    return out


def prefix_sums(perm):
    P = [0] * (len(perm) + 1)
    for i, x in enumerate(perm):
        P[i + 1] = P[i] + x
    return P


def all_run_sums(perm, A=1, B=0):
    n = len(perm)
    P = prefix_sums(perm)
    xs = []
    for i in range(n):
        pi = P[i]
        for j in range(i + 1, n + 1):
            xs.append(A * (P[j] - pi) + B * (j - i))
    return xs


def same_len_count(perm):
    n = len(perm)
    P = prefix_sums(perm)
    total = 0
    for L in range(1, n + 1):
        total += len({P[i + L] - P[i] for i in range(n - L + 1)})
    return total


def is_prime(p):
    if p < 2:
        return False
    d = 2
    while d * d <= p:
        if p % d == 0:
            return False
        d += 1
    return True


def is_prim_root(p, g):
    if not (1 <= g < p):
        return False
    cur = 1
    for k in range(1, p - 1):
        cur = (cur * g) % p
        if cur == 1:
            return False
    return (cur * g) % p == 1


def welch_idx(p, g):
    res = []
    cur = 1
    for _ in range(p - 1):
        res.append(cur)
        cur = (cur * g) % p
    return res


def check_1_polar_laws():
    rng = random.Random(20261219)
    # Test on snake, open_chain, delay_chain, and random permutations across multiple views
    test_perms = [
        ("snake(24)", delay_chain_perm(12, 0, list(range(1, 13)))),
        ("open_chain(13)", delay_chain_perm(12, 1, welch_idx(13, 11))),
        ("delay4(29)", delay_chain_perm(28, 4, welch_idx(29, 3))),
    ]
    for trial in range(5):
        p = list(range(1, 31))
        rng.shuffle(p)
        test_perms.append((f"rand30_{trial}", p))

    checked = 0
    for name, perm in test_perms:
        for A, B in [(1, 0), (1, 1), (2, 1), (3, 1), (6, 1)]:
            xs = all_run_sums(perm, A, B)
            for parity_filter in (None, 0, 1):
                sub = xs if parity_filter is None else [x for x in xs if x % 2 == parity_filter]
                cnt = Counter(sub)
                L = len(sub) - len(cnt)
                G = sum(c * (c - 1) // 2 for c in cnt.values())
                H = sum(1 for c in cnt.values() if c >= 2)
                E4 = sum((c - 2) * (c - 3) // 2 for c in cnt.values() if c >= 4)
                assert 2 * L + E4 == G + H, f"Exact polar identity failed on {name}"
                if max(cnt.values(), default=0) <= 3:
                    assert E4 == 0 and 2 * L == G + H
                assert L * L + H * L <= 2 * H * G, f"Polar Cauchy-Schwarz failed on {name}"
                if H > 0:
                    sqrt_ub = (H / 2.0) * (math.sqrt(1.0 + 8.0 * G / H) - 1.0)
                    assert L <= sqrt_ub + 1e-9
                checked += 1

    # Verify exact equality when every repeated sum has constant multiplicity k
    for k in (2, 3, 5, 17):
        xs = [i for i in range(10) for _ in range(k)] + [100, 101, 102]
        cnt = Counter(xs)
        L = len(xs) - len(cnt)
        G = sum(c * (c - 1) // 2 for c in cnt.values())
        H = sum(1 for c in cnt.values() if c >= 2)
        assert L * L + H * L == 2 * H * G
    print(f"[PASS 1/5] Polar exact identity & Cauchy-Schwarz verified on {checked} run-sum multisets + const-mult equality.")


def check_2_delay_chain_freeze():
    rng = random.Random(314159)
    cases = 0
    for m in (6, 9, 12, 15):
        idxs = [list(range(1, m + 1)), list(range(m, 0, -1))]
        p = list(range(1, m + 1))
        rng.shuffle(p)
        idxs.append(p)
        for idx in idxs:
            for d in range(min(m, 6)):
                perm = delay_chain_perm(m, d, idx)
                assert sorted(perm) == list(range(1, 2 * m + 1)), f"Not perm m={m}, d={d}"
                if d == 0:
                    for t in range(m):
                        assert perm[2 * t] + perm[2 * t + 1] == 2 * m + 1
                if d == 1 and m >= 2:
                    assert perm == open_chain_perm(m, idx)
                P = prefix_sums(perm)
                # Exact 4-region prefix checks
                for k in range(d + 2):
                    assert P[k] == k * m + sum(idx[:k])
                for t in range(m - d):
                    assert P[d + 1 + 2 * t] == t * (2 * m + 1) + (d + 1) * m + sum(idx[t : t + d + 1])
                for t in range(m - d - 1):
                    assert P[d + 2 + 2 * t] == (t + 1) * (2 * m + 1) + d * m + sum(idx[t + 1 : t + 1 + d])
                for s in range(d + 2):
                    assert P[2 * m - d - 1 + s] == (m - d - 1 + s) * (2 * m + 1) + (d + 1 - s) * m + sum(
                        idx[m - d - 1 + s : m]
                    )
                # Universal prefix spread
                for k in range(2 * m + 1):
                    dev = 2 * P[k] - k * (2 * m + 1)
                    assert 0 <= dev <= (d + 1) * (2 * m - 1), f"Spread violated: {dev}"
                # Universal A >= 2*d + 2 freeze
                E = same_len_count(perm)
                for A in (2 * d + 2, 2 * d + 3, 2 * d + 5):
                    for B in (1, 5):
                        if math.gcd(A, B) == 1:
                            S_AB = len(set(all_run_sums(perm, A, B)))
                            assert S_AB == E, f"Freeze failed m={m} d={d} A={A} B={B}: {S_AB} != {E}"
                cases += 1
    print(f"[PASS 2/5] Delay-d antipodal chain validity, 4-region prefixes, spread, & A>=2d+2 freeze verified ({cases} configs).")


def check_3_welch_interior_zero_coll():
    tests = [(11, 2), (19, 2), (29, 3), (53, 2), (101, 2), (199, 3)]
    total_d = 0
    for p, g in tests:
        assert is_prime(p) and is_prim_root(p, g)
        idx = welch_idx(p, g)
        m = p - 1
        assert sorted(idx) == list(range(1, p))
        for d in range(1, min(9, m - 2)):
            perm = delay_chain_perm(m, d, idx)
            P = prefix_sums(perm)
            # Check EE zero collisions (mod p)
            for r in range(1, m - d):
                seen = set()
                for t in range(m - d - r):
                    val = (P[d + 1 + 2 * (t + r)] - P[d + 1 + 2 * t]) % p
                    assert val not in seen, f"EE collision p={p} g={g} d={d} r={r}"
                    seen.add(val)
            # Check OO zero collisions (mod p)
            for r in range(1, m - d - 1):
                seen = set()
                for t in range(m - d - 1 - r):
                    val = (P[d + 2 + 2 * (t + r)] - P[d + 2 + 2 * t]) % p
                    assert val not in seen, f"OO collision p={p} g={g} d={d} r={r}"
                    seen.add(val)
            # Check EO & OE have AT MOST ONE resonant odd length each
            eo_res = []
            oe_res = []
            for r in range(0, m - d - 1):
                seen_eo = set()
                coll_eo = False
                for t in range(m - d - 1 - r):
                    val = (P[d + 2 + 2 * (t + r)] - P[d + 1 + 2 * t]) % p
                    if val in seen_eo:
                        coll_eo = True
                        break
                    seen_eo.add(val)
                if coll_eo:
                    eo_res.append(r)
                seen_oe = set()
                coll_oe = False
                for t in range(m - d - 1 - r):
                    val = (P[d + 1 + 2 * (t + r + 1)] - P[d + 2 + 2 * t]) % p
                    if val in seen_oe:
                        coll_oe = True
                        break
                    seen_oe.add(val)
                if coll_oe:
                    oe_res.append(r)
            assert len(eo_res) <= 1, f"Multiple EO resonant lengths: {eo_res}"
            assert len(oe_res) <= 1, f"Multiple OE resonant lengths: {oe_res}"
            total_d += 1
    print(f"[PASS 3/5] Welch interior EE=0, OO=0, & <=1 resonant odd length (EO, OE) verified across {total_d} (p,g,d) triples.")


def check_4_welch_beats_open_chain():
    oc_lim = 131.0 / 288.0  # 0.45486111...
    # p=199, g=3 (n=396) and p=263, g=7 (n=524)
    perm_199_d4 = delay_chain_perm(198, 4, welch_idx(199, 3))
    perm_199_d8 = delay_chain_perm(198, 8, welch_idx(199, 3))
    perm_263_d6 = delay_chain_perm(262, 6, welch_idx(263, 7))
    perm_263_d12 = delay_chain_perm(262, 12, welch_idx(263, 7))

    s4_199 = len(set(all_run_sums(perm_199_d4, 4, 1))) / (len(perm_199_d4) ** 2)
    s6_199 = len(set(all_run_sums(perm_199_d8, 6, 1))) / (len(perm_199_d8) ** 2)
    s6_263 = len(set(all_run_sums(perm_263_d6, 6, 1))) / (len(perm_263_d6) ** 2)
    s12_263 = len(set(all_run_sums(perm_263_d12, 12, 1))) / (len(perm_263_d12) ** 2)

    assert s4_199 > oc_lim, f"Expected 4v+1 > 131/288, got {s4_199}"
    assert s6_199 > oc_lim + 0.013, f"Expected 6v+1 > 0.468, got {s6_199}"
    assert s6_263 > oc_lim + 0.011, f"Expected 6v+1 > 0.466, got {s6_263}"
    assert s12_263 > oc_lim + 0.022, f"Expected 12v+1 > 0.477, got {s12_263}"
    print(
        f"[PASS 4/5] Delay-d Welch beats open_chain (131/288={oc_lim:.5f}): "
        f"4v+1={s4_199:.5f} (p=199,g=3,d=4), 6v+1={s6_199:.5f} (d=8) / {s6_263:.5f} (p=263,g=7,d=6), "
        f"12v+1={s12_263:.5f} (d=12)."
    )


def check_5_poisson_and_A3_filter():
    for A in (1, 2, 3, 4, 6, 7, 8, 12, 24):
        psi = A / 2.0 - (A * A / 4.0) * (1.0 - math.exp(-2.0 / A))
        loss = 0.5 - psi
        assert 1.0 / (3.0 * A) - 1.0 / (6.0 * A * A) - 1e-12 <= loss <= 1.0 / (3.0 * A) + 1e-12
        if A >= 7:
            assert psi > 131.0 / 288.0, f"Expected Psi_{A}(flat) > 131/288, got {psi}"
    assert Fraction(1, 2) - Fraction(1, 14 + 2 * 3) < Fraction(131, 288)
    assert Fraction(1, 2) - Fraction(1, 3 * 3 - 3 + 16) < Fraction(131, 288)
    assert Fraction(131, 288) < Fraction(1, 2) - Fraction(1, 9 * 3)
    print("[PASS 5/5] Flat Poisson 1/(3A) sandwich, Psi_7(flat) > 131/288, and exact A=3 filter verified.")


def main():
    check_1_polar_laws()
    check_2_delay_chain_freeze()
    check_3_welch_interior_zero_coll()
    check_4_welch_beats_open_chain()
    check_5_poisson_and_A3_filter()
    print("\nALL 5/5 DELAY-CHAIN & POLAR-LAW AUDITS PASSED!")


if __name__ == "__main__":
    main()

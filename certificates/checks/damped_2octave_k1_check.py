#!/usr/bin/env python3
"""
Standalone companion verification for `lean/DampedTwoOctaveK1.lean`.
Standard library only (`python3 -I`).

Verifies:
  [1] Linear-combination collapse of Welch orbits:
      (c1 * g^(t+k) + c2 * g^t) mod p == g^(t+s) mod p (or 0 if p | c1*g^k + c2).
  [2] Exact (-2) geometric-sum identity: 3 * sum_{j=0}^d (-2)^j == 1 - (-2)^(d+1),
      with multipliers (1, -1, 3, -5) at d = (0, 1, 2, 3).
  [3] K = 1 single-step equality S_{2,1} + cross_1 == E for cyclic delay chains d = 0, 1, 2
      at p = 13 (g = 11 = -2 mod 13, n = 24), plus p = 53, 101 confirming d = 2 stays in K = 1
      and strictly loses to d = 1.
  [4] Finite-n K = 1 witness `k1Witness24` (spread = 51 < 52, S_{2,1} = 275 > 263,
      288 * 275 > 127 * 24^2).
"""


def is_prime(q):
    return q >= 2 and all(q % k != 0 for k in range(2, int(q ** 0.5) + 1))


def is_prim_root(p, g):
    g %= p
    if g == 0:
        return False
    cur = 1
    for step in range(1, p):
        cur = (cur * g) % p
        if cur == 1:
            return step == p - 1
    return False


def welch_orbit(p, g):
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


def prefix_sums(perm):
    P = [0] * (len(perm) + 1)
    for i, x in enumerate(perm):
        P[i + 1] = P[i] + x
    return P


def spread_minmax(perm):
    n = len(perm)
    P = prefix_sums(perm)
    ds = [2 * P[k] - k * (n + 1) for k in range(n + 1)]
    return min(ds), max(ds), max(ds) - min(ds)


def counts_2v1(perm):
    n = len(perm)
    P = prefix_sums(perm)
    by_len = {}
    all_aff = set()
    for L in range(1, n + 1):
        sL = {2 * (P[i + L] - P[i]) + L for i in range(n - L + 1)}
        by_len[L] = sL
        all_aff |= sL
    E = sum(len(s) for s in by_len.values())
    cross1 = sum(len(by_len[L] & by_len[L + 2]) for L in range(1, n - 1))
    return len(all_aff), E, cross1


def check_section1():
    print("=== [1] Linear 2-Octave Welch Collapse ===")
    for p in [13, 29, 53]:
        g = p - 2
        assert is_prim_root(p, g)
        # Build discrete log table g^s mod p
        dlog = {}
        cur = 1
        for s in range(p - 1):
            dlog[cur] = s
            cur = (cur * g) % p
        for k in [1, 2]:
            for c1 in range(1, 6):
                for c2 in range(1, 6):
                    coeff = (c1 * pow(g, k, p) + c2) % p
                    if coeff == 0:
                        for t in range(p - 1):
                            assert (c1 * pow(g, t + k, p) + c2 * pow(g, t, p)) % p == 0
                    else:
                        s = dlog[coeff]
                        for t in range(p - 1):
                            lhs = (c1 * pow(g, t + k, p) + c2 * pow(g, t, p)) % p
                            rhs = pow(g, t + s, p)
                            assert lhs == rhs
    print("  [1] All linear combinations collapse to 0 or pure shift: PASS")


def check_section2():
    print("=== [2] Exact (-2) Geometric-Sum Multiplier Law ===")
    s = 0
    for d in range(25):
        s += (-2) ** d
        assert 3 * s == 1 - (-2) ** (d + 1)
    expected = [1, -1, 3, -5]
    cur = 0
    for d, exp in enumerate(expected):
        cur += (-2) ** d
        assert cur == exp
    print("  [2] 3 * sum_{j=0}^d (-2)^j == 1 - (-2)^(d+1) and (1, -1, 3, -5): PASS")


def check_section3():
    print("=== [3] Cyclic Delay Chains d=0,1,2 in K=1 (g = -2 mod p) ===")
    # Exact p=13 witnesses matching DampedTwoOctaveK1.lean
    idx13 = welch_orbit(13, 11)
    expected_13 = {
        0: (0, 23, 234, 234, 0),
        1: (0, 35, 263, 271, 8),
        2: (0, 39, 260, 263, 3),
    }
    for d, (dmin, dmax, exp_s, exp_e, exp_c1) in expected_13.items():
        pi = cyclic_delay_chain(12, idx13, d)
        assert sorted(pi) == list(range(1, 25))
        mn, mx, sp = spread_minmax(pi)
        assert (mn, mx) == (dmin, dmax) and sp < 52
        S, E, c1 = counts_2v1(pi)
        assert (S, E, c1) == (exp_s, exp_e, exp_c1)
        assert S + c1 == E
        print(f"  p=13 d={d}: spread=[{mn}, {mx}] (width={sp}<52), S={S}, E={E}, cross1={c1}")

    # Larger primes confirming g=-2, d=2 stays in K=1 and strictly loses to d=1
    for p in [53, 101]:
        assert is_prime(p) and is_prim_root(p, p - 2)
        m = p - 1
        idx = welch_orbit(p, p - 2)
        s1, e1, c1_1 = counts_2v1(cyclic_delay_chain(m, idx, 1))
        s2, e2, c1_2 = counts_2v1(cyclic_delay_chain(m, idx, 2))
        _, _, sp1 = spread_minmax(cyclic_delay_chain(m, idx, 1))
        _, _, sp2 = spread_minmax(cyclic_delay_chain(m, idx, 2))
        assert sp1 < 4 * m + 4 and sp2 < 4 * m + 4
        assert s1 + c1_1 == e1 and s2 + c1_2 == e2
        assert s2 < s1
        print(f"  p={p}: d=1 (sp={sp1}, S={s1}) > d=2 (sp={sp2}, S={s2}), both K=1 (<{4*m+4})")
    print("  [3] Exact K=1 single-step equality and d=2 < d=1 hierarchy: PASS")


def check_section4():
    print("=== [4] Finite-n K=1 Witness k1Witness24 ===")
    w = [2, 13, 7, 19, 24, 4, 9, 22, 1, 8, 16, 20, 5, 17, 15, 23, 10, 11, 18, 12, 6, 21, 14, 3]
    assert len(w) == 24 and sorted(w) == list(range(1, 25))
    mn, mx, sp = spread_minmax(w)
    assert (mn, mx) == (-32, 19) and sp == 51 < 52
    S, E, c1 = counts_2v1(w)
    assert S == 275 and E == 278 and c1 == 3 and S + c1 == E
    assert S > 263 and 288 * S > 127 * 24 * 24
    print(f"  k1Witness24: spread=[{mn}, {mx}] (width={sp}<52), S={S}, E={E}, cross1={c1}, 288*S={288*S} > {127*24*24}")
    print("  [4] k1Witness24 certified: PASS")


if __name__ == "__main__":
    check_section1()
    check_section2()
    check_section3()
    check_section4()
    print("\nALL DAMPED_TWO_OCTAVE_K1 CHECKS PASSED.")

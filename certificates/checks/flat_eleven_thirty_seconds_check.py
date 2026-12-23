#!/usr/bin/env python3
"""
Stdlib-only companion audit for lean/FlatElevenThirtySeconds.lean (CNT-42, FAM-173).
Independently checks all structural identities, O_flat || E_1 zero-E>O-piling, A/B disjointness,
C_even/C_odd upper-half bounds, conditional 11/32 inequalities, 3v+1 parity inversion,
B=4 <-> B=0 twin-block shift, and exact rational record comparisons.
"""
import random
from fractions import Fraction as F


def make_flat_oe_seq(t, ox, ey):
    n = 4 * t
    seq = []
    for a in range(t):
        seq.append(ox[a])
        seq.append(n - ox[a])
    for b in range(t):
        seq.append(ey[b])
        seq.append(n + 2 - ey[b])
    return seq


def prefix_sums(seq):
    P = [0]
    for x in seq:
        P.append(P[-1] + x)
    return P


def main():
    rng = random.Random(20261217)

    # 1. Random O_flat || E_1 instances: test pre_O/E formulas, pre_odd_iff, eo_flat_no_EO_piling,
    #    ab_runs_disjoint_and_lt_tn, c_even_lt_tn_of_lt, c_odd_lt_tn_of_le
    tested = 0
    for t in (4, 8, 12, 16):
        n = 4 * t
        for _ in range(15):
            # Pick one representative from each odd complementary pair {2k+1, n-2k-1}
            ox = [2 * k + 1 if rng.randrange(2) == 0 else n - (2 * k + 1) for k in range(t)]
            rng.shuffle(ox)
            # Pick one representative from each even complementary pair {2k+2, n-2k}
            ey = [2 * k + 2 if rng.randrange(2) == 0 else n + 2 - (2 * k + 2) for k in range(t)]
            rng.shuffle(ey)
            seq = make_flat_oe_seq(t, ox, ey)
            assert sorted(seq) == list(range(1, n + 1))
            P = prefix_sums(seq)
            for a in range(t + 1):
                assert P[2 * a] == a * n
            for a in range(t):
                assert P[2 * a + 1] == a * n + ox[a]
            for b in range(t + 1):
                assert P[2 * t + 2 * b] == t * n + b * (n + 2)
            for b in range(t):
                assert P[2 * t + 2 * b + 1] == t * n + b * (n + 2) + ey[b]
            for k in range(n + 1):
                assert (P[k] % 2 == 1) == (k < 2 * t and k % 2 == 1)

            # E>O runs: verify all inside O and strictly distinct (a(s) <= 1)
            eo_sums = set()
            for i in range(n):
                if P[i] % 2 != 0:
                    continue
                for j in range(i + 1, n + 1):
                    if P[j] % 2 != 1:
                        continue
                    assert i < 2 * t and j < 2 * t and i % 2 == 0 and j % 2 == 1
                    s = P[j] - P[i]
                    assert s < t * n
                    assert s not in eo_sums
                    eo_sums.add(s)
            assert len(eo_sums) == t * (t + 1) // 2

            # B runs: verify injective, < t*n, and disjoint from A (eo_sums)
            b_sums = set()
            for a in range(t):
                for a2 in range(a + 1, t + 1):
                    s = P[2 * a2] - P[2 * a + 1]
                    assert s < t * n
                    assert s not in b_sums and s not in eo_sums
                    b_sums.add(s)
            assert len(b_sums) == t * (t + 1) // 2

            # C_even and C_odd upper-half threshold checks
            for a in range(t):
                for b in range(t):
                    if b < a:
                        assert P[2 * t + 2 * b] - P[2 * a + 1] < t * n
                    if b + 2 <= a:
                        assert P[2 * t + 2 * b + 1] - P[2 * a + 1] < t * n

            # Verify conditional 11/32 identity & contrapositive directly on counts
            ev_set = set()
            oe_mult = {}
            for i in range(n):
                for j in range(i + 1, n + 1):
                    s = P[j] - P[i]
                    if (P[i] & 1) == (P[j] & 1):
                        ev_set.add(s)
                    elif (P[i] & 1) == 1:
                        oe_mult[s] = oe_mult.get(s, 0) + 1
            ev = len(ev_set)
            od_keys = eo_sums | set(oe_mult.keys())
            od = len(od_keys)
            odd_runs = t * (3 * t + 1)
            odd_loss = odd_runs - od
            pairs = sum(c * (c - 1) // 2 for c in oe_mult.values())
            same = sum(max(0, c - 1) for c in oe_mult.values())
            piled = pairs - same
            both = sum(1 for s in eo_sums if s in oe_mult)
            assert odd_loss + piled == pairs + both
            if odd_loss >= t * (t - 1) // 2 and ev <= 3 * t * t + 2 * t:
                assert 32 * (ev + od) <= 11 * n * n + 28 * n
            tested += 1
    print(f"Section 1 (random O_flat || E_1 geometry, zero E>O piling, 11/32 reduction): {tested} cases OK")

    # 2. Mod-3 parity inversion & B=4 <-> B=0 twin-block shift
    for v in range(200):
        assert (3 * v + 1) % 2 == (v + 1) % 2
        assert (6 * v + 1) % 2 == 1 and (6 * v + 5) % 2 == 1
    for n in (32, 64, 128):
        for x0 in range(1, n - 4, 2):
            for x1 in range(5, n, 2):
                y0, y1 = n - 4 - x0, n + 4 - x1
                x0p, x1p = x0 + 4, x1 - 4
                assert x0 + y0 == n - 4 and x1 + y1 == n + 4
                assert x0p + y0 == n and x1p + y1 == n
                assert x0 + y0 + x1 + y1 == 2 * n == x0p + y0 + x1p + y1
                assert x0p % 4 == x0 % 4 and x1p % 4 == x1 % 4
    print("Section 2 (3v+1 parity inversion, 6v+1/5 oddness, B=4<->B=0 twin shift): OK")

    # 3. Exact rational record comparisons (FAM-173)
    v_chain = [
        F(523, 1536), F(6277, 18432), F(4717, 13824),
        F(75665, 221184), F(11225, 32768), F(75889, 221184),
        F(50641, 147456), F(1620533, 4718592), F(11, 32),
    ]
    for a, b in zip(v_chain, v_chain[1:]):
        assert a < b
    gap_4717 = F(11, 32) - F(4717, 13824)
    gap_g16 = F(11, 32) - F(1620533, 4718592)
    assert gap_4717 == F(35, 13824) and gap_g16 == F(1483, 4718592)
    assert gap_g16 * 8 < gap_4717
    red_pct = float((gap_4717 - gap_g16) / gap_4717) * 100.0
    aff_2v = [F(3, 8), F(1169, 3072), F(589, 1536), F(474541, 1228800), F(2850689, 7372800)]
    aff_3v = [F(3, 8), F(437, 1152), F(589, 1536), F(3569, 9216), F(2, 5), F(185317, 460800), F(4121, 10240), F(185533, 460800)]
    aff_6v = [F(2, 5), F(92717, 230400), F(3713, 9216), F(1861, 4608)]
    for chain in (aff_2v, aff_3v, aff_6v):
        for a, b in zip(chain, chain[1:]):
            assert a < b
    print(f"Section 3 (exact flat cut rational chains; gap reduction vs 4717 = {red_pct:.3f}% > 87.5%): OK")
    print("ALL FLAT_ELEVEN_THIRTY_SECONDS CHECKS PASSED.")


if __name__ == "__main__":
    main()

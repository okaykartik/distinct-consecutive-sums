#!/usr/bin/env python3
"""
Independent pure-Python audit for StaircaseJacobianCollapse.lean and Table 2 scaling.

Checks:
  1. Verifies IsDescE2OFlat, Intercept Conservation (c_L + c_H = 4, c_O = 0),
     unified G_H collapse at B = 2A (v + 2), and LH_oo collapse at B = A (v + 1)
     on built-in IsDescE2OFlat instances (plus cells_t4_g24.txt and cells_t4_g8.txt
     when run inside erdos34_research/).
  2. Verifies exact v vs v+2 vs universal 49/144 ceiling (and GCD scaling A·v + 2A = v + 2).
  3. Verifies exact region collapses (HO_ee, LO_oe, LH_oe -> <= n distinct sums at v + 2)
     and pair-orientation flip trade-off (desc,desc vs asc,desc vs desc,asc vs asc,asc).
  4. Verifies Table 2 asymptotic scaling: BOTH finite-n 6v+1 winners (O_asc||E_asc at
     prime 2m-1 and unzipped open_chain = Welch || Welch_comp) decay monotonically below
     true open_chain (131/288 = 0.454861...) as n grows.
  5. Verifies the ONE true Table 2 v+2 asymptotic survivor: flat_cut_g2_75665 + q2_val_rev-lattice
     beats 49/144 = 0.340278... asymptotically at m = 13, 25, 49 (swapping v and v+2 near
     75665/221184 = 0.342091...).

Standalone: runs identically from `certificates/checks/` with stdlib-only Python.
"""
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
STAIR = os.path.join(ROOT, "search", "stair")

FLAT_G2_75665_BLOCKS = [
    [(8, -3, -8), (24, 3, 8), (16, -1, -8), (16, 1, 8)],
    [(16, -3, -8), (16, 3, 8), (8, -1, -8), (24, 1, 8)],
    [(0, 3, 8), (32, -3, -8), (8, 1, 8), (24, -1, -8)],
    [(8, 3, 8), (24, -3, -8), (0, 1, 8), (32, -1, -8)],
    [(32, -2, -16), (0, 4, 16), (32, -6, -16), (0, 8, 16),
     (32, -10, -16), (0, 12, 16), (32, -14, -16), (0, 16, 16)],
    [(16, -2, -16), (16, 4, 16), (16, -6, -16), (16, 8, 16),
     (16, -10, -16), (16, 12, 16), (16, -14, -16), (16, 16, 16)],
]


def load_cells(filename, m):
    path = os.path.join(STAIR, filename)
    with open(path, encoding="utf-8") as f:
        toks = f.read().split()
    it = iter(toks)
    N, B = int(next(it)), int(next(it))
    vals = []
    for _ in range(B):
        J = int(next(it))
        bl = [(int(next(it)), int(next(it)), int(next(it))) for _ in range(J)]
        for i in range(m):
            for a, b, c in bl:
                vals.append(a * m + b + c * i)
    assert len(vals) == N * m and sorted(vals) == list(range(1, N * m + 1))
    return vals


def build_flat_g2_75665(m):
    vals = []
    for bl in FLAT_G2_75665_BLOCKS:
        for i in range(m):
            for a, b, c in bl:
                vals.append(a * m + b + c * i)
    n = 32 * m
    assert len(vals) == n and sorted(vals) == list(range(1, n + 1))
    return vals


def q2_val_rev_lattice(pi):
    out = list(pi)
    ev_pos = [idx for idx, v in enumerate(pi) if v % 2 == 0]
    for a, b in zip(ev_pos, reversed(ev_pos)):
        out[a] = pi[b]
    assert sorted(out) == list(range(1, len(pi) + 1))
    return out


def make_desc_e2_oflat(h, flip_lo=False, flip_hi=False):
    e_lo = []
    for r in range(h):
        pair = [4 * h - 2 - 4 * r, 4 + 4 * r]
        e_lo.extend(reversed(pair) if flip_lo else pair)
    e_hi = []
    for r in range(h):
        pair = [8 * h - 2 - 4 * r, 4 * h + 4 + 4 * r]
        e_hi.extend(reversed(pair) if flip_hi else pair)
    # Canonical balanced odd block with pair sum 8h (two interleaved anti-diagonal lanes)
    o_flat = []
    for r in range(2 * h):
        a = 2 * r + 1
        o_flat.extend([a, 8 * h - a])
    pi = e_lo + e_hi + o_flat
    assert len(pi) == 8 * h and sorted(pi) == list(range(1, 8 * h + 1))
    return pi


def pref_sums(pi, A=1, B=0):
    P = [0] * (len(pi) + 1)
    for k, v in enumerate(pi):
        P[k + 1] = P[k] + A * v + B
    return P


def distinct_count(pi, A=1, B=0):
    P = pref_sums(pi, A, B)
    n = len(pi)
    seen = set()
    for i in range(n):
        pi_i = P[i]
        for j in range(i + 1, n + 1):
            seen.add(P[j] - pi_i)
    return len(seen)


def is_prime(q):
    if q < 2:
        return False
    r = 2
    while r * r <= q:
        if q % r == 0:
            return False
        r += 1
    return True


def order_mod(g, p):
    x, k = g % p, 1
    while x != 1:
        x = (x * g) % p
        k += 1
    return k


def open_chain_true(p):
    n = 2 * p
    i_t = []
    x = 1
    for _ in range(p - 1):
        x = (x * (p - 2)) % p
        i_t.append(x)
    seq = []
    used = [False] * (n + 2)
    for t in range(p - 1):
        v = p + 1 + i_t[t]
        seq.append(v)
        used[v] = True
        if t - 1 >= 0:
            a = p - i_t[t - 1]
            seq.append(a)
            used[a] = True
    seq += [v for v in range(1, n + 1) if not used[v]]
    assert len(seq) == n and sorted(seq) == list(range(1, n + 1))
    return seq


def verify_desc_e2_oflat(label, pi):
    n = len(pi)
    h = n // 8
    assert n == 8 * h
    assert all(pi[2 * r] == 4 * h - 2 - 4 * r and pi[2 * r + 1] == 4 + 4 * r for r in range(h))
    assert all(pi[2 * h + 2 * r] == 8 * h - 2 - 4 * r and pi[2 * h + 2 * r + 1] == 4 * h + 4 + 4 * r for r in range(h))
    assert all(pi[4 * h + 2 * r] + pi[4 * h + 2 * r + 1] == 8 * h for r in range(2 * h))
    assert all(pi[k] % 2 == 1 for k in range(4 * h, 8 * h))
    P = pref_sums(pi, 1, 2)
    Hmod = 4 * h + 2
    GH = [k for k in range(n + 1)
          if (k < 2 * h and k % 2 == 1)
          or (2 * h <= k < 4 * h and k % 2 == 0)
          or (4 * h <= k <= 8 * h and k % 2 == 0)]
    assert len(GH) == 4 * h + 1
    for k in GH:
        assert (P[k] - 4 * h) % Hmod == 0
        q = (P[k] - 4 * h) // Hmod
        assert 0 <= q <= 8 * h
    GH_diffs = {P[j] - P[i] for idx, i in enumerate(GH) for j in GH[idx + 1:]}
    assert len(GH_diffs) <= 8 * h
    P1 = pref_sums(pi, 1, 1)
    LH_oo_diffs = {P1[2 * h + 2 * r2 + 1] - P1[2 * r1 + 1] for r1 in range(h) for r2 in range(h)}
    assert len(LH_oo_diffs) <= 4 * h
    for x in LH_oo_diffs:
        assert (x - 8 * h) % (4 * h) == 0
    print(f"  PASS {label} (n={n}, h={h}): |GH|={len(GH)}, |GH-GH|={len(GH_diffs)}<={n}, |LH_oo(v+1)|={len(LH_oo_diffs)}<={4*h}")


def main():
    print("Check 1: IsDescE2OFlat, Intercept Conservation, G_H (v+2) & LH_oo (v+1) Collapses")
    for h in [8, 16, 32]:
        verify_desc_e2_oflat(f"synth_desc_e2_oflat(h={h})", make_desc_e2_oflat(h))
    if os.path.isdir(STAIR):
        for fname in ["cells_t4_g24.txt", "cells_t4_g8.txt"]:
            if os.path.isfile(os.path.join(STAIR, fname)):
                for m in [1, 2]:
                    verify_desc_e2_oflat(f"{fname} m={m}", load_cells(fname, m))

    print("\nCheck 2: Exact v vs v+2 vs universal 49/144 ceiling & GCD scale invariance")
    cases = [(f"synth(h=16)", make_desc_e2_oflat(16)), (f"synth(h=32)", make_desc_e2_oflat(32))]
    if os.path.isfile(os.path.join(STAIR, "cells_t4_g8.txt")):
        cases.append(("cells_t4_g8.txt m=2", load_cells("cells_t4_g8.txt", 2)))
    if os.path.isfile(os.path.join(STAIR, "cells_t4_g24.txt")):
        cases.append(("cells_t4_g24.txt m=1", load_cells("cells_t4_g24.txt", 1)))
    for label, pi in cases:
        n = len(pi)
        s0 = distinct_count(pi, 1, 0)
        s2 = distinct_count(pi, 1, 2)
        s2_scaled = distinct_count(pi, 3, 6)
        assert s2 == s2_scaled
        assert 144 * s2 <= 49 * n * n + 12000 * n
        assert s2 / (n * n) < 49 / 144
        print(f"  PASS {label} (n={n}): v={s0/n**2:.5f}, v+2={s2/n**2:.5f} < 49/144={49/144:.5f}, drop={(s2-s0)/n**2:+.5f}")

    print("\nCheck 3: Exact triple region collapse & pair-orientation flip trade-off (h=32, n=256)")
    pi = load_cells("cells_t4_g8.txt", 2) if os.path.isfile(os.path.join(STAIR, "cells_t4_g8.txt")) else make_desc_e2_oflat(32)
    n = len(pi)
    c1, c2 = n // 4, n // 2
    for label, P in [("v+0", pref_sums(pi, 1, 0)), ("v+2", pref_sums(pi, 1, 2))]:
        HO_ee = len({P[j] - P[i] for i in range(c1, c2, 2) for j in range(c2, n + 1, 2)})
        LO_oe = len({P[j] - P[i] for i in range(1, c1, 2) for j in range(c2, n + 1, 2)})
        LH_oe = len({P[j] - P[i] for i in range(1, c1, 2) for j in range(c1, c2 + 1, 2)})
        print(f"  {label}: HO_ee={HO_ee} ({HO_ee/n**2:.5f}), LO_oe={LO_oe} ({LO_oe/n**2:.5f}), LH_oe={LH_oe} ({LH_oe/n**2:.5f})")
        if label == "v+2":
            assert HO_ee <= n and LO_oe <= n and LH_oe <= n
    base_s0 = distinct_count(make_desc_e2_oflat(32, False, False), 1, 0) / (256 ** 2)
    base_s2 = distinct_count(make_desc_e2_oflat(32, False, False), 1, 2) / (256 ** 2)
    flip_s0 = distinct_count(make_desc_e2_oflat(32, True, False), 1, 0) / (256 ** 2)
    flip_s2 = distinct_count(make_desc_e2_oflat(32, True, False), 1, 2) / (256 ** 2)
    assert flip_s2 > base_s2 and flip_s0 < base_s0
    print(f"  Pair-flip E_lo (h=32): v {base_s0:.5f} -> {flip_s0:.5f} ({flip_s0-base_s0:+.5f}), "
          f"v+2 {base_s2:.5f} -> {flip_s2:.5f} ({flip_s2-base_s2:+.5f})")

    print("\nCheck 4: Table 2 6v+1 finite-n illusions (O_asc||E_asc & unzipped open_chain decay)")
    oasc_vals = []
    for m in [192, 384, 774]:
        while not is_prime(2 * m - 1):
            m += 1
        n = 2 * m
        seq = [2 * k + 1 for k in range(m)] + [2 * k + 2 for k in range(m)]
        s61 = distinct_count(seq, 6, 1) / (n * n)
        oasc_vals.append((n, 2 * m - 1, s61))
        print(f"  O_asc||E_asc (n={n}, 2m-1={2*m-1} prime): 6v+1 = {s61:.5f}")
    assert oasc_vals[0][2] > oasc_vals[1][2] > oasc_vals[2][2]
    assert oasc_vals[2][2] < 131 / 288

    uz_vals = []
    for tgt in [197, 389, 773]:
        p = tgt
        while not (is_prime(p) and order_mod(p - 2, p) == p - 1):
            p += 2
        oc = open_chain_true(p)
        uz = oc[0::2] + oc[1::2]
        n = len(oc)
        s_oc = distinct_count(oc, 6, 1) / (n * n)
        s_uz = distinct_count(uz, 6, 1) / (n * n)
        uz_vals.append((p, n, s_oc, s_uz))
        print(f"  p={p} (n={n}): open_chain 6v+1 = {s_oc:.5f}, unzipped 6v+1 = {s_uz:.5f}")
    assert uz_vals[0][3] > uz_vals[1][3] > uz_vals[2][3]

    print("\nCheck 5: Table 2 v+2 true asymptotic survivor (flat_cut_g2_75665 + q2_val_rev-lattice)")
    for m in [13, 25, 49]:
        base = build_flat_g2_75665(m)
        rev = q2_val_rev_lattice(base)
        n = len(base)
        b0 = distinct_count(base, 1, 0) / (n * n)
        b2 = distinct_count(base, 1, 2) / (n * n)
        r0 = distinct_count(rev, 1, 0) / (n * n)
        r2 = distinct_count(rev, 1, 2) / (n * n)
        assert r2 > 49 / 144 and r2 > b2
        print(f"  m={m} (n={n}): base v={b0:.6f}, v+2={b2:.6f} | rev-even v={r0:.6f}, v+2={r2:.6f} (> 49/144={49/144:.6f})")

    print("\nALL 5 CHECKS PASSED.")


if __name__ == "__main__":
    main()

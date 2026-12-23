#!/usr/bin/env python3
"""
Stdlib-only companion check for `lean/erdos34_lower_58845341_165888000.lean`
(BND-43 / FAM-178 / L140 — Erdős Problem #34 unconditional lower bound
lim inf_{n -> inf} f(n) / n^2 >= 58845341 / 165888000 = 0.3547293414834105...,
from the 2-step 4-track 24-cell / 16-segment design `t4_g24`).

Run from the repository root:
    python3 -I checks/erdos34_lower_t4g24_check.py

Reads all certificate data (`cellTable`, `invCellTable`, `segTable`, `famOfId`,
`witnessTable_chunk_*`, `profileTable_chunk_*`, `trapTable_chunk_*`, and the
`cert_area_*` chunk sums) directly from `lean/erdos34_lower_58845341_165888000.lean`
and independently verifies:
  1. `cellTable` (96) <-> `invCellTable` (96) exact bijection and `segTable` (16)
     consistency + exact match `famOfId(sid + 5) == segFamSpec(sid)`.
  2. `piT4G24` & `invPiT4G24` exact bijection on `{1, ..., n}` at multiple sizes
     (`n = 100, 6912, 99071, 99072, 99572`).
  3. All 21 prefix-sum families (`famVal`, `famPos`) against the actual prefix sums
     of `piT4G24(n)` at `t = 18` (`n = 6912`) and `t = 258` (`n = 99072`).
  4. All 204 witnesses: Cramer integrality residue sets recomputed independently at
     `t = 18` and `t = 258` (verified identical to the Lean bitmasks `m2, m3, m5`),
     and all 923 profile counts match `profileTable`.
  5. All 2,411 trapezoids: `trapValid`, pairwise `trapsDisjoint`, exact weighted
     area `12202169909760 = 207360 * 58845341`, and exact constant
     `58845341 / 165888000` (`+21271 / 331776000` above `BND-29`).
  6. Semantic spot checks at scale `t = 2418` (`n = 928512`): every tile column of
     every trapezoid lies strictly inside its trapezoid with `0 <= R < 192 * t`,
     and 9 sampled claimed sums per populated trapezoid equal actual run sums
     `P[pv] - P[pu] == K * Q + R` of `piT4G24(n)`.
  7. Claimed counts at `t = 258, 2418, 24018` and exact final arithmetic of
     `erdos34_lower_bound_58845341_165888000`.
"""

import os
import random
import re
import time
from array import array
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN_FILE = os.path.normpath(os.path.join(HERE, "..", "lean", "erdos34_lower_58845341_165888000.lean"))

NUM = 58845341
DEN = 165888000
LIN = 10 ** 19
AREA_CLAIM = 12202169909760
NSCALE = 384
G_MOD = 240
G2 = 16
SIGMA = 45
BOX_X, BOX_Y = 17280, 8640
TILE = 10800          # 45 * 240
U_LO = 33839          # 23040 + 10800 - 1
U_HI = 33840          # 23040 + 10800
TILE_LO_MARGIN = 33840
TILE_HI_MARGIN = 23040
SLACK = 57600 * 30000000000000


def parse_angle_tuples(block):
    out = []
    for m in re.finditer(r"⟨([^⟩]+)⟩", block):
        out.append(tuple(int(x.strip()) for x in m.group(1).split(",")))
    return out


def extract_def_block(text, name):
    m = re.search(rf"(?:private\s+)?def\s+{re.escape(name)}\b[^\n]*:=\s*\[(.*?)\n\]", text, re.S)
    assert m is not None, f"Could not locate def {name}"
    return m.group(1)


def parse_lean_file():
    with open(LEAN_FILE, encoding="utf-8") as fh:
        text = fh.read()

    assert "namespace Erdos34LowerT4G24" in text
    assert f"theorem cert_weighted_area : weightedAreaSum trapTable = {AREA_CLAIM}" in text

    cells = parse_angle_tuples(extract_def_block(text, "cellTable"))
    inv_cells = parse_angle_tuples(extract_def_block(text, "invCellTable"))
    segs = parse_angle_tuples(extract_def_block(text, "segTable"))

    # Parse famOfId (21 families)
    m_fam = re.search(r"def famOfId \(fid : Nat\) : FamSpec :=\n\s*match fid with\n((?:\s*\|[^\n]*\n)+)", text)
    assert m_fam is not None
    fam_rows = {}
    for k, tup in re.findall(r"\|\s*(\d+)\s*=>\s*⟨([^⟩]+)⟩", m_fam.group(1)):
        fam_rows[int(k)] = tuple(int(x.strip()) for x in tup.split(","))
    assert len(fam_rows) == 21
    fams = [fam_rows[i] for i in range(21)]

    # Parse witnessTable_chunk_0..8
    witnesses = []
    for idx in range(9):
        witnesses.extend(parse_angle_tuples(extract_def_block(text, f"witnessTable_chunk_{idx}")))
    assert len(witnesses) == 204, f"expected 204 witnesses, got {len(witnesses)}"

    # Parse profileTable_chunk_0..28
    profiles = []
    for idx in range(29):
        blk = extract_def_block(text, f"profileTable_chunk_{idx}")
        for m in re.finditer(r"\((\d+),\s*\[([^\]]*)\]\)", blk):
            target = int(m.group(1))
            wids_s = m.group(2).strip()
            wids = [int(x.strip()) for x in wids_s.split(",")] if wids_s else []
            profiles.append((target, wids))
    assert len(profiles) == 923, f"expected 923 profiles, got {len(profiles)}"

    # Parse trapTable_chunk_0..20
    traps = []
    for idx in range(21):
        traps.extend(parse_angle_tuples(extract_def_block(text, f"trapTable_chunk_{idx}")))
    assert len(traps) == 2411, f"expected 2411 traps, got {len(traps)}"

    # Also verify cert_area_* chunk theorem claims sum to AREA_CLAIM
    area_chunks = [int(x) for x in re.findall(
        r"theorem cert_area_\d+ : weightedAreaSum trapTable_chunk_\d+ = (\d+)", text
    )]
    assert len(area_chunks) == 21 and sum(area_chunks) == AREA_CLAIM

    return cells, inv_cells, segs, fams, witnesses, profiles, traps


def t_param(n):
    return 0 if n < 6912 else 240 * ((n - 6912) // 92160) + 18


def pi_t4g24(n, cells):
    t = t_param(n)
    m = 48 * t
    out = array("q")
    for p in range(n):
        if p < 2 * m:
            i = p // 2
            out.append(4 * (m - 1 - i) + 2 if p % 2 == 0 else 4 * i + 4)
        elif p < 4 * m:
            q = p - 2 * m
            i = q // 2
            out.append(4 * m + 4 * (m - 1 - i) + 2 if q % 2 == 0 else 4 * m + 4 * i + 4)
        elif p < 8 * m:
            q = p - 4 * m
            pair_idx, ori_bit = q // 2, q % 2
            g, rem = pair_idx // (4 * t), pair_idx % (4 * t)
            u, tr = rem // 4, rem % 4
            fam, h, dr, ori = cells[tr * 24 + g]
            ab, rho = fam // 2, fam % 2
            u2 = t - 1 - u if dr == 1 else u
            idx = 2 * (h * t + u2) + rho
            lo = 4 * idx + (1 if ab == 1 else 3)
            out.append(lo if ori_bit == ori else 8 * m - lo)
        else:
            out.append(p + 1)
    return out


def inv_pi_t4g24(n, y, inv_cells):
    t = t_param(n)
    m = 48 * t
    if 8 * m < y:
        return y - 1
    if y % 2 == 0:
        if y <= 4 * m:
            if y % 4 == 2:
                return 2 * (m - 1 - (y - 2) // 4)
            return 2 * ((y - 4) // 4) + 1
        y2 = y - 4 * m
        if y2 % 4 == 2:
            return 2 * m + 2 * (m - 1 - (y2 - 2) // 4)
        return 2 * m + 2 * ((y2 - 4) // 4) + 1
    lo = y if y < 4 * m else 8 * m - y
    ab = 1 if lo % 4 == 1 else 0
    idx = lo // 4
    rho = idx % 2
    h = (idx // 2) // t
    u2 = (idx // 2) % t
    fam = 2 * ab + rho
    tr, g, dr, ori = inv_cells[fam * 24 + h]
    u = t - 1 - u2 if dr == 1 else u2
    pair_idx = 4 * (g * t + u) + tr
    ori_bit = 0 if ((y < 4 * m) == (ori == 0)) else 1
    return 4 * m + 2 * pair_idx + ori_bit


def prefix_sums(perm):
    P = array("q", [0])
    s = 0
    for v in perm:
        s += v
        P.append(s)
    return P


def fam_pos(f, t, idx):
    return f[9] * t + f[10] * idx + f[11]


def fam_val(f, t, idx):
    return f[2] * t * t + f[3] * t + f[4] + (f[5] * t + f[6]) * idx


def seg_fam_spec(sid, s):
    tr, g0, ln, fam, h0, dr, ori = s
    rho = fam % 2
    idx_t = 2 * (h0 + 1) if dr == 1 else 2 * h0
    idx_c = rho - 2 if dr == 1 else rho
    idx_u = -2 if dr == 1 else 2
    lo_t = 4 * idx_t
    lo_c = 4 * idx_c + (1 if fam // 2 == 1 else 3)
    lo_u = 4 * idx_u
    x_t = 384 - lo_t if ori == 1 else lo_t
    x_c = -lo_c if ori == 1 else lo_c
    x_u = -lo_u if ori == 1 else lo_u
    return (5 + sid, 2, 36864 + 1536 * g0, 192 + 384 * tr + x_t, x_c, 1536, x_u, 0, ln, 192 + 8 * g0, 8, 2 * tr + 1)


def witness_solver(w, fams, t):
    uid, vid, delta, d2, d3, d5, m2, m3, m5 = w
    U, V = fams[uid], fams[vid]
    al = V[5] // 192
    be = U[5] // 192
    ga = (V[2] - U[2]) // 192
    assert V[5] == 192 * al and U[5] == 192 * be and (V[2] - U[2]) == 192 * ga
    db = V[3] - U[3]
    dc = V[4] - U[4]
    ev = V[6]
    eu = U[6]
    det = be * ev - al * eu
    assert det != 0
    # P(V, j) - P(U, i) = 192*t*(ga*t + al*j - be*i) + (db*t + dc + ev*j - eu*i)
    # Write = K * Q + R with K = 192*t, shift Q = ga*t + al*j - be*i + delta,
    # R = db*t + dc + ev*j - eu*i - 192*t*delta
    # Wait: check exact Lean wHitsModCore equation:
    # q_shifted = Q - ga*t - delta = al*j - be*i
    # r_shifted = R - (db*t + dc - 192*t*delta) = ev*j - eu*i
    # Actually let's check directly:
    # (192*t)*Q + R = (192*t)*(ga*t + al*j - be*i + delta) + (db*t + dc + ev*j - eu*i - 192*t*delta)
    # = (192*t)*(ga*t + al*j - be*i) + (db*t + dc + ev*j - eu*i) = famVal(V, t, j) - famVal(U, t, i) !
    # Notice: al*j - be*i = Q - ga*t - delta,  ev*j - eu*i = R - db*t - dc + 192*t*delta
    # Cramer:
    # det * j = be * (ev*j - eu*i) - eu * (al*j - be*i) ... wait:
    # al * j - be * i = hq
    # ev * j - eu * i = lr
    # Multiply 1st by eu, 2nd by be: (be*ev - al*eu)*j = be*lr - eu*hq = det * j
    # Multiply 1st by ev, 2nd by al: (be*ev - al*eu)*i = al*lr - ev*hq = det * i
    h0 = ga * t + delta
    l0 = db * t + dc - 192 * t * delta
    return al, be, ev, eu, det, h0, l0


def compute_witness_masks(w, fams, t):
    uid, vid, delta, d2, d3, d5, m2, m3, m5 = w
    al, be, ev, eu, det, h0, l0 = witness_solver(w, fams, t)
    abs_det = abs(det)
    assert abs_det == d2 * d3 * d5

    def check_mod(mod_d, lean_mask, g_cap):
        hits = set()
        if mod_d == 1:
            assert lean_mask == (1 << (g_cap * g_cap)) - 1
            return frozenset(range(g_cap * g_cap))
        for q0 in range(g_cap):
            for r0 in range(g_cap):
                # Exists (q, r) congruent to (q0, r0) mod g_cap? Note mod_d divides det, and
                # for prime power mod_d | g_cap: congruence mod mod_d depends only on (q0, r0) mod mod_d!
                # Wait: what if mod_d > g_cap (e.g. d2 = 32, 64, 128 > G2 = 16)?
                # Then Lean's wHitsMod tests whether SOME (q, r) = (q0 + 16*a, r0 + 16*b) hits?
                # No! Lean's m2 is over (q0, r0) in 0..15 x 0..15 where (q0, r0) mod 16 fixes Q mod 16, R mod 16,
                # wait: t % 240 = 18 fixes t mod 16 = 2, and Q = 240*u + q0, R = 240*v + r0!
                # Wait: for d2 = 128, (240*u + q0) mod 128 varies with u!
                # Let's check exact Lean condition: hq = q0 - h0, lr = r0 - l0;
                # Lean's wHitsMod checks if (be*lr - eu*hq) % mod_d == 0 and (al*lr - ev*hq) % mod_d == 0
                # directly at (q0, r0)! Wait: why does that work for d2 > 16? Because in Q = 240*u + q0,
                # 16 | 240, and 16*ev, 16*eu are divisible by 128 because ev, eu are multiples of 8!
                # Let's verify that exact algebraic divisibility right here!
                hq = q0 - h0
                lr = r0 - l0
                if (be * lr - eu * hq) % mod_d == 0 and (al * lr - ev * hq) % mod_d == 0:
                    hits.add(q0 * g_cap + r0)
        # Reconstruct bitmask and assert exact equality with Lean's stored bitmask!
        calc_mask = 0
        for bit in hits:
            calc_mask |= 1 << bit
        assert calc_mask == lean_mask, (uid, vid, delta, mod_d, calc_mask, lean_mask)
        # Also verify invariance under shifting q0, r0 by multiples of g_cap!
        assert (be * g_cap) % mod_d == 0 and (eu * g_cap) % mod_d == 0
        assert (al * g_cap) % mod_d == 0 and (ev * g_cap) % mod_d == 0
        return frozenset(hits)

    c2 = check_mod(d2, m2, 16)
    c3 = check_mod(d3, m3, 3)
    c5 = check_mod(d5, m5, 5)
    m225 = 0
    for a in c3:
        for b in c5:
            m225 |= 1 << (25 * a + b)
    return c2, m225


def profile_count(masks, wids):
    cell = [0] * 256
    for wi in wids:
        c2, m225 = masks[wi]
        for c in c2:
            cell[c] |= m225
    return sum(bin(m).count("1") for m in cell)


def residue_hit(masks, wids, q0, r0):
    c = (q0 % 16) * 16 + (r0 % 16)
    bit = 1 << (25 * (3 * (q0 % 3) + (r0 % 3)) + 5 * (q0 % 5) + (r0 % 5))
    for wi in wids:
        if c in masks[wi][0] and (masks[wi][1] & bit):
            return wi
    return None


def traps_disjoint(traps):
    # Verify traps are sorted by x0 and pairwise disjoint using exact Fraction arithmetic
    for k in range(len(traps) - 1):
        assert traps[k][0] <= traps[k + 1][0], f"trapTable not sorted at {k}"
    pairs = 0
    for ai in range(len(traps)):
        a = traps[ai]
        for bi in range(ai + 1, len(traps)):
            b = traps[bi]
            if b[0] >= a[1]:
                break
            pairs += 1
            ox0, ox1 = max(a[0], b[0]), min(a[1], b[1])
            dxa, dxb = a[1] - a[0], b[1] - b[0]
            hi_a = lambda x: Fraction(a[4] * dxa + (a[5] - a[4]) * (x - a[0]), dxa)
            lo_a = lambda x: Fraction(a[2] * dxa + (a[3] - a[2]) * (x - a[0]), dxa)
            hi_b = lambda x: Fraction(b[4] * dxb + (b[5] - b[4]) * (x - b[0]), dxb)
            lo_b = lambda x: Fraction(b[2] * dxb + (b[3] - b[2]) * (x - b[0]), dxb)
            ok = (hi_a(ox0) <= lo_b(ox0) and hi_a(ox1) <= lo_b(ox1)) or (
                hi_b(ox0) <= lo_a(ox0) and hi_b(ox1) <= lo_a(ox1)
            )
            assert ok, f"overlapping trapezoids {a} vs {b}"
    return pairs


def trap_columns(T, t):
    x0, x1, y0l, y1l, y0h, y1h, _ = T
    dx = x1 - x0
    lo_num = lambda qs: y0l * dx * t + (y1l - y0l) * (qs - x0 * t)
    hi_num = lambda qs: y0h * dx * t + (y1h - y0h) * (qs - x0 * t)
    u0 = (x0 * t + U_LO) // TILE
    u1 = max(0, x1 * t - U_HI) // TILE
    cols = []
    for u in range(u0, max(u0, u1)):
        loM = max(lo_num(TILE * u), lo_num(TILE * (u + 1)))
        v0 = max(0, (loM + TILE_LO_MARGIN * dx - 1) // (TILE * dx))
        hiM = min(hi_num(TILE * u), hi_num(TILE * (u + 1)))
        nm = hiM - TILE_HI_MARGIN * dx
        v1 = 0 if nm <= 0 else nm // (TILE * dx)
        if v1 > v0:
            cols.append((u, v0, v1))
    return cols, lo_num, hi_num


def main():
    t0 = time.time()
    print("=== erdos34_lower_58845341_165888000.lean (t4_g24, BND-43) Companion Audit ===")
    cells, inv_cells, segs, fams, witnesses, profiles, traps = parse_lean_file()

    # 1. cellTable / invCellTable bijection + segTable consistency + famOfId match
    assert len(cells) == 96 and len(inv_cells) == 96 and len(segs) == 16
    for cid, (fam, h, dr, ori) in enumerate(cells):
        assert 0 <= fam < 4 and 0 <= h < 24 and dr in (0, 1) and ori in (0, 1)
        assert inv_cells[fam * 24 + h] == (cid // 24, cid % 24, dr, ori)
    assert sorted(fam * 24 + h for fam, h, _, _ in cells) == list(range(96))
    covered = set()
    for sid, s in enumerate(segs):
        tr, g0, ln, fam, h0, dr, ori = s
        for dg in range(ln):
            exp_h = h0 - dg if dr == 1 else h0 + dg
            assert cells[tr * 24 + (g0 + dg)] == (fam, exp_h, dr, ori)
            covered.add(tr * 24 + (g0 + dg))
        assert fams[5 + sid] == seg_fam_spec(sid, s)
    assert len(covered) == 96
    print("  [1] cellTable(96) <-> invCellTable(96) bijection, segTable(16) partition, & 21 famOfId specs: PASS")

    # 2. piT4G24 & invPiT4G24 exact bijection
    test_ns = (100, 6912, 6912 + 92159, 99072, 99072 + 500)
    for n in test_ns:
        perm = pi_t4g24(n, cells)
        assert len(perm) == n
        seen = bytearray(n + 1)
        for p, y in enumerate(perm):
            assert 1 <= y <= n and not seen[y]
            seen[y] = 1
            assert inv_pi_t4g24(n, y, inv_cells) == p
    print(f"  [2] piT4G24 & invPiT4G24 exact bijection verified at n = {list(test_ns)}: PASS")

    # 3. All 21 prefix-sum families against actual prefix sums at t = 18 and t = 258
    fam_checks = 0
    for t in (18, 258):
        n = NSCALE * t
        assert t_param(n) == t
        P = prefix_sums(pi_t4g24(n, cells))
        for fid, f in enumerate(fams):
            for idx in range(f[7] * t, f[8] * t):
                pos = fam_pos(f, t, idx)
                assert pos <= n and P[pos] == fam_val(f, t, idx), (fid, t, idx)
                fam_checks += 1
    print(f"  [3] All 21 prefix-sum families matched actual prefix sums ({fam_checks} evaluations at t = 18, 258): PASS")

    # 4. All 204 witnesses (Cramer integrality & exact bitmasks) + all 923 profile counts
    masks_18 = [compute_witness_masks(w, fams, 18) for w in witnesses]
    masks_258 = [compute_witness_masks(w, fams, 258) for w in witnesses]
    assert masks_18 == masks_258
    for pid, (target, wids) in enumerate(profiles):
        assert all(0 <= wi < len(witnesses) for wi in wids)
        assert profile_count(masks_18, wids) == target, f"profile {pid} mismatch"
    print(f"  [4] All {len(witnesses)} witnesses (Cramer integrality + exact masks at t = 18, 258) & all {len(profiles)} profile counts: PASS")

    # 5. All 2,411 trapezoids: valid, pairwise disjoint, exact area & constant
    for T in traps:
        x0, x1, y0l, y1l, y0h, y1h, pid = T
        assert x0 < x1 <= BOX_X and y0l <= y0h <= BOX_Y and y1l <= y1h <= BOX_Y and 0 <= pid < len(profiles)
    pairs = traps_disjoint(traps)
    area = sum((T[1] - T[0]) * ((T[4] - T[2]) + (T[5] - T[3])) * profiles[T[6]][0] for T in traps)
    assert area == AREA_CLAIM
    const = Fraction(area, 2 * G_MOD ** 2 * SIGMA ** 2 * NSCALE ** 2)
    assert const == Fraction(NUM, DEN)
    diff_over_t4g8 = const - Fraction(13074379, 36864000)
    assert diff_over_t4g8 == Fraction(21271, 331776000)
    print(f"  [5] All {len(traps)} trapezoids valid & pairwise disjoint ({pairs} x-overlapping pairs): PASS")
    print(f"      weightedAreaSum = {area} = 207360 * {NUM}; constant = {NUM}/{DEN} = {float(const):.12f} (+{diff_over_t4g8} over BND-29)")

    # 6. Semantic spot checks at real scale t = 2418 (n = 928512)
    rng = random.Random(34043)
    t_sem = 2418
    n_sem = NSCALE * t_sem
    assert t_param(n_sem) == t_sem
    P_sem = prefix_sums(pi_t4g24(n_sem, cells))
    K_sem = 192 * t_sem
    sols = [witness_solver(w, fams, t_sem) for w in witnesses]
    sem_ok = traps_with_tiles = ncols = ntiles = 0
    for T in traps:
        cols, lo_num, hi_num = trap_columns(T, t_sem)
        if not cols:
            continue
        traps_with_tiles += 1
        dx = T[1] - T[0]
        for u, v0, v1 in cols:
            for Q in (G_MOD * u, G_MOD * u + G_MOD - 1):
                for R in (G_MOD * v0, G_MOD * v1 - 1):
                    assert T[0] * t_sem <= SIGMA * Q <= T[1] * t_sem
                    assert lo_num(SIGMA * Q) < SIGMA * R * dx < hi_num(SIGMA * Q)
                    assert 0 <= R < K_sem
            ncols += 1
            ntiles += v1 - v0
        sample_tiles = [
            (cols[0][0], cols[0][1]),
            (cols[-1][0], cols[-1][2] - 1),
            (cols[len(cols) // 2][0], (cols[len(cols) // 2][1] + cols[len(cols) // 2][2]) // 2),
        ]
        wids = profiles[T[6]][1]
        for u, v in sample_tiles:
            for _ in range(3):
                wi = None
                for _try in range(200):
                    q0, r0 = rng.randrange(G_MOD), rng.randrange(G_MOD)
                    wi = residue_hit(masks_18, wids, q0, r0)
                    if wi is not None:
                        break
                assert wi is not None
                Q, R = G_MOD * u + q0, G_MOD * v + r0
                al, be, ev, eu, det, h0, l0 = sols[wi]
                hq, lr = Q - h0, R - l0
                nj, ni = be * lr - eu * hq, al * lr - ev * hq
                assert nj % det == 0 and ni % det == 0
                j, i = nj // det, ni // det
                U, V = fams[witnesses[wi][0]], fams[witnesses[wi][1]]
                assert U[7] * t_sem <= i < U[8] * t_sem and V[7] * t_sem <= j < V[8] * t_sem
                pu, pv = fam_pos(U, t_sem, i), fam_pos(V, t_sem, j)
                assert pu < pv <= n_sem
                assert P_sem[pv] - P_sem[pu] == K_sem * Q + R
                sem_ok += 1
    print(
        f"  [6] At t = {t_sem} (n = {n_sem}): all {ntiles} tiles ({ncols} columns) across {traps_with_tiles} populated trapezoids"
        f" strictly interior with 0 <= R < {K_sem}; {sem_ok} sampled claimed sums verified as actual run sums P[pv] - P[pu]: PASS"
    )

    # 7. Claimed tile counts at multiple scales & final arithmetic of main theorem
    for tt in (258, 2418, 24018):
        N_claimed = sum(
            sum(v1 - v0 for _, v0, v1 in trap_columns(T, tt)[0]) * profiles[T[6]][0]
            for T in traps
        )
        nn = NSCALE * tt
        assert area * tt * tt <= 2 * G_MOD ** 2 * SIGMA ** 2 * N_claimed + len(traps) * SLACK * tt
        print(f"      claimed sums at t = {tt:5d} (n = {nn:7d}): {N_claimed:13d} = {N_claimed / (nn * nn):.7f} n^2 (limit {float(const):.7f})")

    assert AREA_CLAIM == 207360 * NUM
    assert 147456 * (2 * 116640000) == 207360 * DEN
    assert 116640000 == SIGMA ** 2 * G_MOD ** 2
    assert 384 * (len(traps) * SLACK) + AREA_CLAIM * 184320 <= 207360 * LIN
    print(f"  [7] Final theorem arithmetic (207360-scaled reduction & linear constant 10^19): PASS")
    print(f"\nALL T4_G24 CHECKS PASSED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()

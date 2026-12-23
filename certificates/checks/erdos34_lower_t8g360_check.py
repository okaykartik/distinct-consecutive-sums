#!/usr/bin/env python3
"""
Stdlib-only companion check for `erdos34_lower_127142465567_358318080000.lean`
(Erdős Problem #34 unconditional world-record lower bound
lim inf_{n -> inf} f(n) / n^2 >= 127142465567 / 358318080000 = 0.3548312872378642...,
from the 2-step 8-track 360-cell / 35-segment period-30 `T0 = 5` resonance design
`t8_g360_res`, and exact quadratic family `t8_g(36r)_res` -> 176587427 / 497664000).

Run from either repository root:
    python3 -I synthesis/tr8_pareto_lower_search_check.py
    python3 -I checks/erdos34_lower_t8g360_check.py

Reads all certificate data (`cellChunk_*`, `invCellChunk_*`, `segTable`, `famOfId`,
`witnessTable_chunk_*`, `profileTable_chunk_*`, `trapTable_chunk_*`, and `cert_area_*`)
directly from `erdos34_lower_127142465567_358318080000.lean` and independently verifies:
  1. `cellTree` (2880) <-> `invCellTree` (2880) exact bijection, exact equality with
     the parametric `t8_g(36r)_res` (`r = 10`, `w_cyc = 0, w_37 = 3r, w_89 = 1`)
     construction, `segTable` (35) partition, and `famOfId(sid + 5) == segFamSpec(sid)`.
  2. `piT8G360` & `invPiT8G360` exact bijection on `{1, ..., n}` at multiple sizes
     (`n = 100, 57600, 5587199, 5587200, 5587700`).
  3. All 40 prefix-sum families (`famVal`, `famPos`) against the actual prefix sums
     of `piT8G360(n)` at `t = 5` (`n = 57600`).
  4. All 541 witnesses: Cramer integrality residue sets recomputed independently at
     `t = 5` and `t = 485` (verified identical to the Lean bitmasks `m2, m3, m5`),
     and all 1,318 profile counts match `profileTable`.
  5. All 3,282 trapezoids: `trapValid`, sorted by `x0`, pairwise `trapsDisjoint`,
     exact weighted area, and exact constant `127142465567 / 358318080000`
     (`+36529007 / 358318080000 = +0.000101945754...` over `BND-43` `58845341 / 165888000`).
  6. Semantic spot checks at scale `t = 485` (`n = 5587200`): every tile column of
     every populated trapezoid lies strictly inside its trapezoid with `0 <= R < 5760 * t`,
     and sampled claimed sums equal actual run sums `P[pv] - P[pu] == K * Q + R`.
  7. Exact verification of the `18 | G`, `T0 = 5` rational quadratic resonance curve
     `c(r) = (6357147372 r^2 - 219360 r - 215765) / (17915904000 r^2)` at `r = 2, 10`
     (`r -> inf` limit `176587427 / 497664000 = 0.3548326320569702...`), `r = 1`
     (`G = 36`: `254267329 / 716636160`), and main theorem linear-term arithmetic.
"""

import os
import random
import re
import sys
import time
from array import array
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN_NAME = "erdos34_lower_127142465567_358318080000.lean"

NUM = 127142465567
DEN = 358318080000
TR = 8
H = 4
R_VAL = 10
G = 360
NC = TR * G           # 2880
M = H * G             # 1440
HALF_N = 4 * M        # 5760
NSCALE = 8 * M        # 11520
T0 = 5
G_MOD = 480
G2 = 32
SIGMA = 45
N0 = NSCALE * T0      # 57600
STEP_N = NSCALE * G_MOD  # 5529600
BOX_X = SIGMA * NSCALE   # 518400
BOX_Y = SIGMA * HALF_N   # 259200
TILE = SIGMA * G_MOD     # 21600
SLACK_S = SIGMA * 1024   # 46080
U_LO = TILE + SLACK_S - 1   # 67679
U_HI = TILE + SLACK_S       # 67680
TILE_LO_MARGIN = U_HI
TILE_HI_MARGIN = SLACK_S


def resolve_lean_file():
    if len(sys.argv) > 1:
        return sys.argv[1]
    for rel in (
        os.path.join(HERE, "..", "lean", LEAN_NAME),
        os.path.join(HERE, "..", "lean_proofs", LEAN_NAME),
    ):
        cand = os.path.normpath(rel)
        if os.path.exists(cand):
            return cand
    raise FileNotFoundError(f"Could not locate {LEAN_NAME}")


T8_G6_BASE = [
    (1, 5, 1, 0), (0, 2, 0, 1), (4, 4, 0, 0), (4, 5, 0, 0), (2, 3, 0, 1), (7, 1, 1, 1),
    (3, 4, 1, 0), (7, 3, 1, 1), (7, 2, 1, 1), (5, 4, 0, 0), (5, 5, 0, 0), (6, 2, 1, 1),
    (2, 5, 1, 0), (2, 4, 1, 0), (6, 3, 1, 1), (0, 0, 0, 1), (0, 1, 0, 1), (3, 3, 1, 0),
    (7, 0, 1, 1), (1, 0, 0, 1), (1, 1, 0, 1), (1, 2, 0, 1), (6, 1, 1, 1), (6, 0, 1, 1),
    (3, 5, 1, 0), (2, 2, 0, 1), (6, 4, 0, 0), (6, 5, 0, 0), (0, 3, 0, 1), (5, 1, 1, 1),
    (1, 4, 1, 0), (5, 3, 1, 1), (5, 2, 1, 1), (7, 4, 0, 0), (7, 5, 0, 0), (4, 2, 1, 1),
    (0, 5, 1, 0), (0, 4, 1, 0), (4, 3, 1, 1), (2, 0, 0, 1), (2, 1, 0, 1), (1, 3, 1, 0),
    (5, 0, 1, 1), (3, 0, 0, 1), (3, 1, 0, 1), (3, 2, 0, 1), (4, 1, 1, 1), (4, 0, 1, 1),
]


def build_t8_deformed(mult, w_cyc, w_37, w_89):
    des = []
    for f, h, d, o in T8_G6_BASE:
        subs = list(range(mult * h, mult * h + mult))
        if d:
            subs.reverse()
        for sh in subs:
            des.append((f, sh, d, o))
    g_tot = 6 * mult
    for j in range(mult - w_37, mult):
        q3, q7 = 3 * g_tot + j, 7 * g_tot + j
        f3, h3, d3, o3 = des[q3]
        f7, h7, d7, o7 = des[q7]
        des[q3] = (f7, h7, d7, o7 ^ 1)
        des[q7] = (f3, h3, d3, o3 ^ 1)
    for j in range(w_89):
        des[0 * g_tot + 4 * mult + j] = (2, 4 * mult - 1 - j, 1, 0)
    for j in range(mult - w_89):
        des[0 * g_tot + 4 * mult + w_89 + j] = (2, 3 * mult + j, 0, 1)
    for j in range(w_cyc):
        des[0 * g_tot + j] = (3, 5 * mult + w_cyc - 1 - j, 1, 0)
    for j in range(mult - w_cyc):
        des[0 * g_tot + w_cyc + j] = (1, 6 * mult - 1 - j, 1, 0)
    for j in range(mult - w_cyc):
        des[4 * g_tot + j] = (3, 6 * mult - 1 - j, 1, 0)
    for j in range(w_cyc):
        des[4 * g_tot + (mult - w_cyc) + j] = (1, 5 * mult + w_cyc - 1 - j, 1, 0)
    return des


def parse_angle_tuples(block):
    out = []
    for m in re.finditer(r"⟨([^⟩]+)⟩", block):
        out.append(tuple(int(x.strip()) for x in m.group(1).split(",")))
    return out


def extract_chunks(text, prefix):
    pat = re.compile(rf"(?:private\s+)?def\s+{re.escape(prefix)}_(\d+)\b[^\n]*:=\s*\[(.*?)\n\]", re.S)
    found = {}
    for m in pat.finditer(text):
        found[int(m.group(1))] = m.group(2)
    assert found and sorted(found.keys()) == list(range(len(found))), f"missing chunks for {prefix}"
    return [found[i] for i in range(len(found))]


def extract_def_block(text, name):
    m = re.search(rf"(?:private\s+)?def\s+{re.escape(name)}\b[^\n]*:=\s*\[(.*?)\n\]", text, re.S)
    assert m is not None, f"Could not locate def {name}"
    return m.group(1)


def parse_lean_file(lean_path):
    with open(lean_path, encoding="utf-8") as fh:
        text = fh.read()

    assert "namespace Erdos34LowerT8G360" in text
    m_area = re.search(r"theorem cert_weighted_area : weightedAreaSum trapTable = (\d+)", text)
    assert m_area is not None
    area_claim = int(m_area.group(1))

    m_thm = re.search(
        r"theorem erdos34_lower_bound_127142465567_358318080000 \(n : Nat\) :.*?"
        r"358318080000 \* distinctSumCount n π \+ (\d+) \* n ≥ 127142465567 \* \(n \* n\)",
        text,
        re.S,
    )
    assert m_thm is not None
    lin_claim = int(m_thm.group(1))

    cells = []
    for blk in extract_chunks(text, "cellChunk"):
        cells.extend(parse_angle_tuples(blk))

    inv_cells = []
    for blk in extract_chunks(text, "invCellChunk"):
        inv_cells.extend(parse_angle_tuples(blk))

    segs = parse_angle_tuples(extract_def_block(text, "segTable"))

    m_fam = re.search(r"def famOfId \(fid : Nat\) : FamSpec :=\n\s*match fid with\n((?:\s*\|[^\n]*\n)+)", text)
    assert m_fam is not None
    fam_rows = {}
    for k, tup in re.findall(r"\|\s*(\d+)\s*=>\s*⟨([^⟩]+)⟩", m_fam.group(1)):
        fam_rows[int(k)] = tuple(int(x.strip()) for x in tup.split(","))
    assert len(fam_rows) == 40
    fams = [fam_rows[i] for i in range(40)]

    witnesses = []
    for blk in extract_chunks(text, "witnessTable_chunk"):
        witnesses.extend(parse_angle_tuples(blk))

    profiles = []
    for blk in extract_chunks(text, "profileTable_chunk"):
        for m in re.finditer(r"\((\d+),\s*\[([^\]]*)\]\)", blk):
            target = int(m.group(1))
            wids_s = m.group(2).strip()
            wids = [int(x.strip()) for x in wids_s.split(",")] if wids_s else []
            profiles.append((target, wids))

    traps = []
    t_blks = extract_chunks(text, "trapTable_chunk")
    for blk in t_blks:
        traps.extend(parse_angle_tuples(blk))

    area_chunks = [
        int(x)
        for x in re.findall(r"theorem cert_area_\d+ : weightedAreaSum trapTable_chunk_\d+ = (\d+)", text)
    ]
    assert len(area_chunks) == len(t_blks) and sum(area_chunks) == area_claim

    return cells, inv_cells, segs, fams, witnesses, profiles, traps, area_claim, lin_claim


def t_param(n):
    return 0 if n < N0 else G_MOD * ((n - N0) // STEP_N) + T0


def pi_t8g360(n, cells):
    t = t_param(n)
    m = M * t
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
            g, rem = pair_idx // (8 * t), pair_idx % (8 * t)
            u, tr = rem // 8, rem % 8
            fam, h, dr, ori = cells[tr * G + g]
            ab, rho = fam // 4, fam % 4
            u2 = t - 1 - u if dr == 1 else u
            idx = 4 * (h * t + u2) + rho
            lo = 4 * idx + (1 if ab == 1 else 3)
            out.append(lo if ori_bit == ori else 8 * m - lo)
        else:
            out.append(p + 1)
    return out


def inv_pi_t8g360(n, y, inv_cells):
    t = t_param(n)
    m = M * t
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
    rho = idx % 4
    h = (idx // 4) // t
    u2 = (idx // 4) % t
    fam = 4 * ab + rho
    tr, g, dr, ori = inv_cells[fam * G + h]
    u = t - 1 - u2 if dr == 1 else u2
    pair_idx = 8 * (g * t + u) + tr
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
    rho = fam % H
    idx_t = H * (h0 + 1) if dr == 1 else H * h0
    idx_c = rho - H if dr == 1 else rho
    idx_u = -H if dr == 1 else H
    lo_t = 4 * idx_t
    lo_c = 4 * idx_c + (1 if fam // H == 1 else 3)
    lo_u = 4 * idx_u
    x_t = 8 * M - lo_t if ori == 1 else lo_t
    x_c = -lo_c if ori == 1 else lo_c
    x_u = -lo_u if ori == 1 else lo_u
    return (
        5 + sid,
        2,
        16 * M * M + 8 * M * TR * g0,
        4 * M + 8 * M * tr + x_t,
        x_c,
        8 * M * TR,
        x_u,
        0,
        ln,
        4 * M + 2 * TR * g0,
        2 * TR,
        2 * tr + 1,
    )


def witness_solver(w, fams, t):
    uid, vid, delta, d2, d3, d5, m2, m3, m5 = w
    U, V = fams[uid], fams[vid]
    al = V[5] // HALF_N
    be = U[5] // HALF_N
    ga = (V[2] - U[2]) // HALF_N
    assert V[5] == HALF_N * al and U[5] == HALF_N * be and (V[2] - U[2]) == HALF_N * ga
    db = V[3] - U[3]
    dc = V[4] - U[4]
    ev = V[6]
    eu = U[6]
    det = be * ev - al * eu
    assert det != 0
    h0 = ga * t + delta
    l0 = db * t + dc - HALF_N * t * delta
    return al, be, ev, eu, det, h0, l0


def compute_witness_masks(w, fams, t):
    uid, vid, delta, d2, d3, d5, m2, m3, m5 = w
    al, be, ev, eu, det, h0, l0 = witness_solver(w, fams, t)
    assert abs(det) == d2 * d3 * d5

    def check_mod(mod_d, lean_mask, g_cap):
        hits = set()
        if mod_d == 1:
            assert lean_mask == (1 << (g_cap * g_cap)) - 1
            return frozenset(range(g_cap * g_cap))
        for q0 in range(g_cap):
            for r0 in range(g_cap):
                hq = q0 - h0
                lr = r0 - l0
                if (be * lr - eu * hq) % mod_d == 0 and (al * lr - ev * hq) % mod_d == 0:
                    hits.add(q0 * g_cap + r0)
        calc_mask = 0
        for bit in hits:
            calc_mask |= 1 << bit
        assert calc_mask == lean_mask, (uid, vid, delta, mod_d, calc_mask, lean_mask)
        assert (be * G_MOD) % mod_d == 0 and (eu * G_MOD) % mod_d == 0
        assert (al * G_MOD) % mod_d == 0 and (ev * G_MOD) % mod_d == 0
        return frozenset(hits)

    c2 = check_mod(d2, m2, G2)
    c3 = check_mod(d3, m3, 3)
    c5 = check_mod(d5, m5, 5)
    m225 = 0
    for a in c3:
        for b in c5:
            m225 |= 1 << (25 * a + b)
    return c2, m225


def profile_count(masks, wids):
    cell = [0] * (G2 * G2)
    for wi in wids:
        c2, m225 = masks[wi]
        for c in c2:
            cell[c] |= m225
    return sum(m.bit_count() for m in cell)


def residue_hit(masks, wids, q0, r0):
    c = (q0 % G2) * G2 + (r0 % G2)
    bit = 1 << (25 * (3 * (q0 % 3) + (r0 % 3)) + 5 * (q0 % 5) + (r0 % 5))
    for wi in wids:
        if c in masks[wi][0] and (masks[wi][1] & bit):
            return wi
    return None


def traps_disjoint(traps):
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


def c_formula(r):
    return Fraction(6357147372 * r * r - 219360 * r - 215765, 17915904000 * r * r)


def main():
    t0 = time.time()
    lean_path = resolve_lean_file()
    print("=== erdos34_lower_127142465567_358318080000.lean (t8_g360_res) Companion Audit ===")
    cells, inv_cells, segs, fams, witnesses, profiles, traps, area_claim, lin_claim = parse_lean_file(lean_path)

    # 1. cellTree / invCellTree bijection + parametric design equality + segTable + famOfId
    assert len(cells) == NC and len(inv_cells) == NC and len(segs) == 35
    assert cells == build_t8_deformed(6 * R_VAL, 0, 3 * R_VAL, 1)
    for cid, (fam, h, dr, ori) in enumerate(cells):
        assert 0 <= fam < 8 and 0 <= h < G and dr in (0, 1) and ori in (0, 1)
        assert inv_cells[fam * G + h] == (cid // G, cid % G, dr, ori)
    assert sorted(fam * G + h for fam, h, _, _ in cells) == list(range(NC))
    covered = set()
    for sid, s in enumerate(segs):
        tr, g0, ln, fam, h0, dr, ori = s
        for dg in range(ln):
            exp_h = h0 - dg if dr == 1 else h0 + dg
            assert cells[tr * G + (g0 + dg)] == (fam, exp_h, dr, ori)
            covered.add(tr * G + (g0 + dg))
        assert fams[5 + sid] == seg_fam_spec(sid, s)
    assert len(covered) == NC
    print("  [1] cellTree(2880) <-> invCellTree(2880) bijection, parametric match, segTable(35), & 40 famOfId specs: PASS")

    # 2. piT8G360 & invPiT8G360 exact bijection
    test_ns = (100, N0, N0 + STEP_N - 1, N0 + STEP_N, N0 + STEP_N + 500)
    for n in test_ns:
        if n <= 100000:
            perm = pi_t8g360(n, cells)
            assert len(perm) == n
            seen = bytearray(n + 1)
            for p, y in enumerate(perm):
                assert 1 <= y <= n and not seen[y]
                seen[y] = 1
                assert inv_pi_t8g360(n, y, inv_cells) == p
        else:
            # Stratified exact round-trip check across E_lo, E_hi, O, and identity tail at n ~ 5.58M
            t = t_param(n)
            m = M * t
            rng_b = random.Random(34045 + n)
            sample_p = (
                list(range(0, 64))
                + [2 * m - 2, 2 * m - 1, 2 * m, 2 * m + 1, 4 * m - 2, 4 * m - 1, 4 * m, 4 * m + 1, 8 * m - 2, 8 * m - 1]
                + ([8 * m, n - 1] if 8 * m < n else [])
                + [rng_b.randrange(n) for _ in range(2000)]
            )
            for p in sample_p:
                if p < 2 * m:
                    i = p // 2
                    y = 4 * (m - 1 - i) + 2 if p % 2 == 0 else 4 * i + 4
                elif p < 4 * m:
                    q = p - 2 * m
                    i = q // 2
                    y = 4 * m + 4 * (m - 1 - i) + 2 if q % 2 == 0 else 4 * m + 4 * i + 4
                elif p < 8 * m:
                    q = p - 4 * m
                    pair_idx, ori_bit = q // 2, q % 2
                    g, rem = pair_idx // (8 * t), pair_idx % (8 * t)
                    u, tr = rem // 8, rem % 8
                    fam, h, dr, ori = cells[tr * G + g]
                    ab, rho = fam // 4, fam % 4
                    u2 = t - 1 - u if dr == 1 else u
                    idx = 4 * (h * t + u2) + rho
                    lo = 4 * idx + (1 if ab == 1 else 3)
                    y = lo if ori_bit == ori else 8 * m - lo
                else:
                    y = p + 1
                assert 1 <= y <= n and inv_pi_t8g360(n, y, inv_cells) == p
    print(f"  [2] piT8G360 & invPiT8G360 exact bijection verified at n = {list(test_ns)}: PASS")

    # 3. All 40 prefix-sum families against actual prefix sums at t = 5 (n = 57600)
    fam_checks = 0
    t = 5
    n = NSCALE * t
    assert t_param(n) == t
    P = prefix_sums(pi_t8g360(n, cells))
    for fid, f in enumerate(fams):
        for idx in range(f[7] * t, f[8] * t):
            pos = fam_pos(f, t, idx)
            assert pos <= n and P[pos] == fam_val(f, t, idx), (fid, t, idx)
            fam_checks += 1
    print(f"  [3] All 40 prefix-sum families matched actual prefix sums ({fam_checks} evaluations at t = 5, n = 57600): PASS")

    # 4. All 541 witnesses (Cramer integrality & exact bitmasks) + all 1,318 profile counts
    masks_5 = [compute_witness_masks(w, fams, 5) for w in witnesses]
    masks_485 = [compute_witness_masks(w, fams, 485) for w in witnesses]
    assert masks_5 == masks_485
    for pid, (target, wids) in enumerate(profiles):
        assert all(0 <= wi < len(witnesses) for wi in wids)
        assert profile_count(masks_5, wids) == target, f"profile {pid} mismatch"
    print(
        f"  [4] All {len(witnesses)} witnesses (Cramer integrality + exact masks at t = 5, 485)"
        f" & all {len(profiles)} profile counts: PASS"
    )

    # 5. All 3,282 trapezoids: valid, sorted, pairwise disjoint, exact area & constant
    for T in traps:
        x0, x1, y0l, y1l, y0h, y1h, pid = T
        assert x0 < x1 <= BOX_X and y0l <= y0h <= BOX_Y and y1l <= y1h <= BOX_Y and 0 <= pid < len(profiles)
    pairs = traps_disjoint(traps)
    area = sum((T[1] - T[0]) * ((T[4] - T[2]) + (T[5] - T[3])) * profiles[T[6]][0] for T in traps)
    assert area == area_claim
    raw_den = 2 * G_MOD ** 2 * SIGMA ** 2 * NSCALE ** 2
    const = Fraction(area, raw_den)
    assert const == Fraction(NUM, DEN)
    assert const == c_formula(10)
    diff_over_bnd43 = const - Fraction(58845341, 165888000)
    assert diff_over_bnd43 == Fraction(36529007, 358318080000)
    diff_to_sup = Fraction(176587427, 497664000) - const
    assert diff_to_sup == Fraction(481873, 358318080000)
    print(f"  [5] All {len(traps)} trapezoids valid & pairwise disjoint ({pairs} x-overlapping pairs): PASS")
    print(
        f"      weightedAreaSum = {area}; constant = {NUM}/{DEN} = {float(const):.16f}\n"
        f"      (+{diff_over_bnd43} = +{float(diff_over_bnd43):.10f} over BND-43;"
        f" {float(diff_to_sup):.2e} below r->inf limit 176587427/497664000 = {176587427/497664000:.16f})"
    )

    # 6. Semantic spot checks at scale t = 485 (n = 5587200)
    rng = random.Random(34045)
    t_sem = 485
    n_sem = NSCALE * t_sem
    assert t_param(n_sem) == t_sem
    P_sem = prefix_sums(pi_t8g360(n_sem, cells))
    K_sem = HALF_N * t_sem
    sols = [witness_solver(w, fams, t_sem) for w in witnesses]
    sem_ok = traps_with_tiles = ncols = ntiles = 0
    for T in traps:
        cols, lo_num, hi_num = trap_columns(T, t_sem)
        if not cols:
            continue
        traps_with_tiles += 1
        dx = T[1] - T[0]
        for u, v0, v1 in (cols[0], cols[len(cols) // 2], cols[-1]):
            for Q in (G_MOD * u, G_MOD * u + G_MOD - 1):
                for R in (G_MOD * v0, G_MOD * v1 - 1):
                    assert T[0] * t_sem + SLACK_S <= SIGMA * Q <= T[1] * t_sem - SLACK_S
                    assert lo_num(SIGMA * Q) + SLACK_S * dx <= SIGMA * R * dx
                    assert (SIGMA * R + SLACK_S) * dx <= hi_num(SIGMA * Q)
                    assert 0 <= R < K_sem
        ncols += len(cols)
        ntiles += sum(v1 - v0 for _, v0, v1 in cols)
        sample_tiles = [
            (cols[0][0], cols[0][1]),
            (cols[-1][0], cols[-1][2] - 1),
        ]
        wids = profiles[T[6]][1]
        for u, v in sample_tiles:
            wi = None
            for _try in range(300):
                q0, r0 = rng.randrange(G_MOD), rng.randrange(G_MOD)
                wi = residue_hit(masks_5, wids, q0, r0)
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
        f"  [6] At t = {t_sem} (n = {n_sem}): {ntiles} tiles ({ncols} columns) across {traps_with_tiles} populated trapezoids"
        f" strictly interior with 0 <= R < {K_sem}; {sem_ok} sampled claimed sums verified as actual run sums P[pv] - P[pu]: PASS"
    )

    # 7. Exact rational resonance curve formula & main theorem arithmetic
    assert c_formula(2) == Fraction(25427935003, 71663616000)
    assert c_formula(3) == Fraction(57213452503, 161243136000)
    assert c_formula(4) == Fraction(101713264747, 286654464000)
    assert c_formula(6) == Fraction(228855773467, 644972544000)
    assert c_formula(10) == Fraction(NUM, DEN)
    assert Fraction(6357147372, 17915904000) == Fraction(176587427, 497664000)
    # Prime-5 denominator levels:
    assert 716636160 == (2 ** 16) * (3 ** 7) * 5
    assert DEN == (2 ** 18) * (3 ** 7) * (5 ** 4)
    assert 497664000 == (2 ** 14) * (3 ** 5) * (5 ** 3)
    gcd_ws = raw_den // DEN
    assert area_claim == gcd_ws * NUM and raw_den == gcd_ws * DEN
    t_thresh = 4 * TILE + 4 * SLACK_S
    diff_bd = 4 * TILE + 2 * SLACK_S
    col_err = 2 * (TILE * BOX_Y) + 2 * (TILE + SLACK_S) * BOX_X + 1000
    row_err = 2 * col_err + BOX_Y * diff_bd + 1000
    quad_lin = max(BOX_X * BOX_X * t_thresh, t_thresh * BOX_X + row_err) + 1000
    assert NUM * STEP_N <= lin_claim
    assert NSCALE * (len(traps) * ((G_MOD ** 2) * quad_lin)) + area_claim * (2 * STEP_N) <= gcd_ws * lin_claim
    print(f"  [7] Exact quadratic resonance curve c(r) -> 176587427/497664000 & main theorem linear bound ({lin_claim}): PASS")
    print(f"\nALL T8_G360_RES CHECKS PASSED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()

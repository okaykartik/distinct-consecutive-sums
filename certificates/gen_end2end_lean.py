#!/usr/bin/env python3
"""Pure-Python Stdlib Generator for Zero-AnalyticBridge Core Lean 4 End-to-End Upper Bounds.

Generates self-contained Core Lean 4 certificate modules importing `FourierEndToEnd`:
  - `erdos34_research/lean_oe/AllUpperEndToEnd.lean`      (scope `ALL`)
  - `erdos34_research/lean_oe/FiveThreeUpperEndToEnd.lean` (scope `5:3`, < 7/16)

Every single check in `FourierKantorovich.lean`, `FourierCertEngine.lean`, and
`FourierEndToEnd.lean` is mirrored in exact Python integer arithmetic and asserted
before emitting Lean, guaranteeing 100% pass rate on Lean kernel `by decide`.

Run with `python3 -I erdos34_research/secant_cert/gen_end2end_lean.py ...`.
"""
import argparse
import heapq
import json
import math
import os
import sys
import time
from fractions import Fraction

SC = 10**15
SF = 10**9
SX = 10**6
SSL = 10**6
YSHIFT = 64
TWO_SC = 2 * SC
PHI_SENTINEL = 10**22
SA = 10**6
SB = 65536000  # 2^16 * 1000
SU = 10**7


def ceil_div(a: int, b: int) -> int:
    assert b > 0
    return -((-a) // b)


def round_div(a: int, b: int) -> int:
    assert b > 0
    if a >= 0:
        return (2 * a + b) // (2 * b)
    return -((2 * (-a) + b) // (2 * b))


def isqrt_ceil(n: int) -> int:
    if n <= 0:
        return 0
    r = math.isqrt(n)
    return r if r * r == n else r + 1


# ==============================================================================
# 1. Exact Integer Polynomial & Bernstein Certificate Builder
# ==============================================================================

def poly_add(p: list[int], q: list[int]) -> list[int]:
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def poly_sub(p: list[int], q: list[int]) -> list[int]:
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) - (q[i] if i < len(q) else 0) for i in range(n)]


def poly_scale(c: int, p: list[int]) -> list[int]:
    return [c * x for x in p]


def poly_mul(p: list[int], q: list[int]) -> list[int]:
    if not p or not q:
        return []
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_pow(p: list[int], k: int) -> list[int]:
    r = [1]
    for _ in range(k):
        r = poly_mul(r, p)
    return r


def poly_trim(p: list[int]) -> list[int]:
    r = list(p)
    while r and r[-1] == 0:
        r.pop()
    return r


def trig_to_poly(cs: list[int]) -> list[int]:
    """Exact mirror of `FourierKantorovich.trigToPoly`."""
    T = [[1], [0, 1]]
    while len(T) < len(cs):
        a, b = T[-1], T[-2]
        nxt = poly_sub([0] + [2 * x for x in a], b)
        T.append(nxt)
    out = []
    for k, c in enumerate(cs):
        if c != 0:
            out = poly_add(out, poly_scale(c, T[k]))
    return out


def poly_subst_scale(D: int, p: list[int]) -> list[int]:
    """Exact mirror of `polySubstScale D p`: coeff i multiplied by D^(d - i)."""
    d = len(p) - 1
    return [p[i] * (D ** (d - i)) for i in range(len(p))]


def bern_coeffs_int(p_scaled: list[int], a: int, b: int) -> list[int]:
    """Exact integer cs[k] s.t. sum cs[k] (b-x)^(d-k) (x-a)^k = (b-a)^d * p_scaled(x)."""
    d = len(p_scaled) - 1
    h = b - a
    assert h > 0
    q = [0] * (d + 1)
    for i, c in enumerate(p_scaled):
        if c == 0:
            continue
        for j in range(i + 1):
            q[j] += c * math.comb(i, j) * (a ** (i - j)) * (h ** j)
    cs = [0] * (d + 1)
    for k in range(d + 1):
        s = 0
        for j in range(k + 1):
            s += math.comb(d - j, k - j) * q[j]
        cs[k] = s
    return cs


def bern_expand(a: int, b: int, d: int, cs: list[int]) -> list[int]:
    out = []
    for k, c in enumerate(cs):
        term = poly_scale(c, poly_mul(poly_pow([b, -1], d - k), poly_pow([-a, 1], k)))
        out = poly_add(out, term)
    return out


def build_bern_cert(p: list[int], max_depth: int = 12) -> tuple[int, list[tuple[int, int, list[int]]]]:
    """Build minimal dyadic `BernCert` proving `p(u) >= 0` on `[-1, 1]`."""
    d = len(p) - 1
    intervals = []
    # Recursive DFS in left-to-right order so pieces are contiguous from -D to +D!
    def split(a: int, b: int, depth: int):
        D_cur = 1 << depth
        ps = poly_subst_scale(D_cur, p)
        cs = bern_coeffs_int(ps, a, b)
        if min(cs) >= 0:
            intervals.append((a, b, D_cur))
            return
        if depth >= max_depth:
            raise RuntimeError(f"Bernstein cert failed at [{a}/{D_cur}, {b}/{D_cur}], min={min(cs)}")
        split(2 * a, a + b, depth + 1)
        split(a + b, 2 * b, depth + 1)

    split(-1, 1, 0)
    D = max(dc for _, _, dc in intervals)
    p_scaled = poly_subst_scale(D, p)
    pieces = []
    cur = -D
    for a, b, dc in intervals:
        sc = D // dc
        aa, bb = a * sc, b * sc
        assert aa == cur and aa < bb
        cs = bern_coeffs_int(p_scaled, aa, bb)
        assert len(cs) == d + 1 and min(cs) >= 0
        assert poly_trim(bern_expand(aa, bb, d, cs)) == poly_trim(poly_scale((bb - aa) ** d, p_scaled))
        pieces.append((aa, bb, cs))
        cur = bb
    assert cur == D
    return D, pieces


# ==============================================================================
# 2. Exact Pythagorean Subdivided TrigTable & Error Weights
# ==============================================================================

def mul_sc(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    re = round_div(a[0] * b[0] - a[1] * b[1], SC)
    im = round_div(a[0] * b[1] + a[1] * b[0], SC)
    assert abs(re * SC - (a[0] * b[0] - a[1] * b[1])) <= SC
    assert abs(im * SC - (a[0] * b[1] + a[1] * b[0])) <= SC
    return (re, im)


def sq_err_sc(e: int) -> int:
    return 2 + 2 * e + (e * e // SC + 1)


def mul_err_sc(d: int, e: int) -> int:
    return 2 + d + e + (d * e // SC + 1)


def sq_err_iter(e: int, k: int) -> int:
    for _ in range(k):
        e = sq_err_sc(e)
    return e


def mul_err_iter(d: int, e: int, k: int) -> int:
    for _ in range(k):
        e = mul_err_sc(d, e)
    return e


def build_trig_table(K: int, L_num: int, L_den: int, kS: int = 6, kN: int = 11) -> dict:
    S = 1 << kS
    N = 1 << kN
    Nhalf = 1 << (kN - 1)
    # 4 * S * N * tw_sub = pi / L => tw_sub = pi * L_den / (4 * L_num * S * N)
    tw_q = 10**15
    tw_p = round((math.pi * L_den * tw_q) / (4.0 * L_num * S * N))
    assert tw_p > 0 and 10 * tw_p <= tw_q

    den = tw_q * tw_q + tw_p * tw_p
    reN = tw_q * tw_q - tw_p * tw_p
    imN = 2 * tw_p * tw_q
    p0 = (round_div(reN * SC, den), round_div(imN * SC, den))
    assert abs(p0[0] * den - reN * SC) <= den
    assert abs(p0[1] * den - imN * SC) <= den

    wpow2 = [p0]
    for _ in range(kS + 1):
        wpow2.append(mul_sc(wpow2[-1], wpow2[-1]))
    assert len(wpow2) == kS + 2
    w = wpow2[kS + 1]

    wms = [w]
    for _ in range(K - 1):
        wms.append(mul_sc(wms[-1], w))
    assert len(wms) == K

    wN_chains = []
    for m in range(K):
        ch = [wms[m]]
        for _ in range(kN):
            ch.append(mul_sc(ch[-1], ch[-1]))
        assert len(ch) == kN + 1
        wN_chains.append(ch)

    rows = [[(SC, 0)] * K]
    for _ in range(Nhalf):
        prev = rows[-1]
        rows.append([mul_sc(prev[m], wms[m]) for m in range(K)])
    assert len(rows) == Nhalf + 1

    errW = sq_err_iter(2, kS + 1)
    errWm = [mul_err_iter(errW, errW, m) for m in range(K)]  # index m-1
    errWN = [sq_err_iter(errWm[m], kN) for m in range(K)]
    errRow_Nhalf = [mul_err_iter(errWm[m], 0, Nhalf) for m in range(K)]

    return {
        "K": K, "kS": kS, "kN": kN, "S": S, "N": N, "Nhalf": Nhalf,
        "tw_p": tw_p, "tw_q": tw_q,
        "wpow2": wpow2, "wms": wms, "wN_chains": wN_chains, "rows": rows,
        "errW": errW, "errWm": errWm, "errWN": errWN, "errRow_Nhalf": errRow_Nhalf,
    }


def compute_errW_lvls(tab: dict, num_lvls: int = 4) -> list[list[int]]:
    S, N, K = tab["S"], tab["N"], tab["K"]
    tp, tq = tab["tw_p"], tab["tw_q"]
    tq3 = tq * tq * tq
    out = []
    for lvl in range(num_lvls):
        step = 1 << lvl
        ew = []
        for i in range(K):
            m = i + 1
            c1 = 2 * ((step * S * m) ** 2) * SC * tp * tp * tq
            c2 = tab["errRow_Nhalf"][i] * tq3
            c3 = 2 * (m * N * S) * SC * tp * tp * tp
            w = ceil_div(c1 + c2 + c3, tq3)
            assert w >= 0 and c1 + c2 + c3 <= w * tq3
            ew.append(w)
        out.append(ew)
    return out


def compute_integ_and_base(tab: dict, a_den: int, ap_nums: list[int], am_nums: list[int]) -> tuple[list[int], int]:
    S, N, K = tab["S"], tab["N"], tab["K"]
    tp, tq = tab["tw_p"], tab["tw_q"]
    integ_terms = []
    for i in range(K):
        m = i + 1
        ap_m = ap_nums[m]
        wN_im = tab["wN_chains"][i][tab["kN"]][1]
        sn8m = 8 * m * S * N
        denom = a_den * SC * sn8m * tp * tq * tq
        num = ap_m * wN_im * (tq ** 3) + abs(ap_m) * (tab["errWN"][i] * (tq ** 3) + (4 * m * N * S) * SC * (tp ** 3))
        it = ceil_div(num * SF, denom)
        assert num * SF <= it * denom
        integ_terms.append(it)
    am0 = am_nums[0]
    lhs = (4 * a_den - am0) * SF + 8 * a_den * sum(integ_terms)
    base_sf = ceil_div(lhs, 8 * a_den)
    assert lhs <= 8 * a_den * base_sf
    return integ_terms, base_sf


# ==============================================================================
# 3. Exact Integer Bin Envelopes, Dual Potentials & Upper Convex Hulls
# ==============================================================================

def eval_dot_row(kc: list[int], ks: list[int], row: list[tuple[int, int]]) -> tuple[int, int]:
    if not kc:
        return (0, 0)
    ec = 0
    es = 0
    for c, s, (rc, rs) in zip(kc, ks, row):
        ec += c * rc
        es += s * rs
    return (ec, es)


def stride_rows(rows: list[list[tuple[int, int]]], lvl: int) -> list[list[tuple[int, int]]]:
    step = 1 << lvl
    return rows[::step]


def bin_bounds_from_srows(srows: list[list[tuple[int, int]]], kc: list[int], ks: list[int]) -> tuple[list[int], list[int]]:
    """Returns (bHi[0..Nhalf-1], bLo[0..Nhalf-1]) at scale SF matching `checkBinsAllGo`."""
    ev0 = eval_dot_row(kc, ks, srows[0])
    hi_prev = ceil_div(ev0[0] + ev0[1], SC)
    lo_prev = ceil_div(ev0[0] - ev0[1], SC)
    b_hi = []
    b_lo = []
    for row in srows[1:]:
        ev = eval_dot_row(kc, ks, row)
        hi_cur = ceil_div(ev[0] + ev[1], SC)
        lo_cur = ceil_div(ev[0] - ev[1], SC)
        b_hi.append(hi_prev if hi_prev >= hi_cur else hi_cur)
        b_lo.append(lo_prev if lo_prev >= lo_cur else lo_cur)
        hi_prev, lo_prev = hi_cur, lo_cur
    return b_hi, b_lo


def unpack_bins(b_hi: list[int], b_lo: list[int]) -> list[int]:
    """Unpack symmetric pairs into r = 0 .. 2*Nhalf - 1."""
    # r < Nhalf -> b_lo[Nhalf - 1 - r]; r >= Nhalf -> b_hi[r - Nhalf]
    return list(reversed(b_lo)) + list(b_hi)


def pack_phi_pairs(phi: list[int]) -> list[tuple[int, int]]:
    Nhalf = len(phi) // 2
    return [(phi[Nhalf + j], phi[Nhalf - 1 - j]) for j in range(Nhalf)]


def riesz_phi_all(b_int: list[int]) -> list[int]:
    """Exact analytic Riesz dual potential (phi >= 0) for 1-class ALL! Zero gap!"""
    N = len(b_int)
    order = sorted(range(N), key=b_int.__getitem__, reverse=True)
    phi_f = [0.0] * N
    cur = 0.0
    phi_f[order[N - 1]] = 0.0
    for r in range(N - 2, -1, -1):
        diff = b_int[order[r]] - b_int[order[r + 1]]
        cur += diff / math.sqrt((r + 1) / N)
        phi_f[order[r]] = cur
    return [max(0, int(round(x))) for x in phi_f]


def riesz_phi_root53(bE_int: list[int]) -> list[int]:
    """Exact analytic E-step Riesz dual potential (phi >= 0, H_O = 0) for 5:3 root bounds!"""
    N = len(bE_int)
    Nh = N // 2
    order = sorted(range(N), key=bE_int.__getitem__, reverse=True)
    phi_f = [0.0] * N
    cur = 0.0
    for r in range(Nh - 1, -1, -1):
        diff = bE_int[order[r]] - bE_int[order[r + 1]]
        # u = (r+1)/(2N) in (0, 1/4]; slope x = 2*sqrt(u) = sqrt(2*(r+1)/N) in (0, 1]
        cur += diff / math.sqrt(2.0 * (r + 1) / N)
        phi_f[order[r]] = cur
    return [max(0, int(round(x))) for x in phi_f]


def fw_phi_53(bE_int: list[int], bO_int: list[int], max_fw: int = 24, ls_steps: int = 7) -> list[int]:
    """Frank-Wolfe 2-class dual potential shifted to phi >= 0 (exact zero objective change)."""
    M = len(bE_int)
    PhiE = [v / SF for v in bE_int]
    PhiO = [v / SF for v in bO_int]
    dx = 0.5 / M
    ordE = sorted(range(M), key=PhiE.__getitem__, reverse=True)
    ordO = sorted(range(M), key=PhiO.__getitem__, reverse=True)
    th = [0.5] * M

    def eval_J(Phi, order, Lvec, need_phi):
        U = 0.0
        Us = [0.0] * (M + 1)
        J = 0.0
        for r in range(M):
            idx = order[r]
            Un = U + Lvec[idx]
            Us[r + 1] = Un
            J += Phi[idx] * (math.sqrt(Un) - math.sqrt(U))
            U = Un
        if not need_phi:
            return J, None
        phi = [0.0] * M
        cur = Phi[order[M - 1]]
        phi[order[M - 1]] = cur
        for r in range(M - 2, -1, -1):
            u = Us[r + 1]
            dp = Phi[order[r]] - Phi[order[r + 1]]
            if u > 1e-15:
                cur += dp / (2.0 * math.sqrt(u))
            elif dp > 0.0:
                cur += dp * 1e6
            phi[order[r]] = cur
        return J, phi

    best_v = -1e18
    for _ in range(max_fw):
        LE = [t * dx for t in th]
        LO = [dx - le for le in LE]
        vE, pE = eval_J(PhiE, ordE, LE, True)
        vO, pO = eval_J(PhiO, ordO, LO, True)
        best_v = vE + vO
        diff_ord = sorted(range(M), key=lambda i: pE[i] - pO[i], reverse=True)
        th_ext = [0.0] * M
        for r in range(M // 2):
            th_ext[diff_ord[r]] = 1.0
        lo, hi = 0.0, 1.0
        for _ in range(ls_steps):
            m1 = lo + 0.381966 * (hi - lo)
            m2 = lo + 0.618034 * (hi - lo)
            LE1 = [(th[i] + m1 * (th_ext[i] - th[i])) * dx for i in range(M)]
            f1 = eval_J(PhiE, ordE, LE1, False)[0] + eval_J(PhiO, ordO, [dx - x for x in LE1], False)[0]
            LE2 = [(th[i] + m2 * (th_ext[i] - th[i])) * dx for i in range(M)]
            f2 = eval_J(PhiE, ordE, LE2, False)[0] + eval_J(PhiO, ordO, [dx - x for x in LE2], False)[0]
            if f1 < f2:
                lo = m1
            else:
                hi = m2
        al = 0.5 * (lo + hi)
        th_try = [th[i] + al * (th_ext[i] - th[i]) for i in range(M)]
        LEt = [t * dx for t in th_try]
        vt = eval_J(PhiE, ordE, LEt, False)[0] + eval_J(PhiO, ordO, [dx - x for x in LEt], False)[0]
        if vt > best_v + 1e-11:
            th = th_try
            best_v = vt
        else:
            break

    LE = [t * dx for t in th]
    LO = [dx - le for le in LE]
    _, pE = eval_J(PhiE, ordE, LE, True)
    _, pO = eval_J(PhiO, ordO, LO, True)
    diffs = sorted(pE[i] - pO[i] for i in range(M))
    lam = 0.5 * (diffs[M // 2 - 1] + diffs[M // 2])
    phi = [pE[i] if pE[i] >= pO[i] + lam else pO[i] + lam for i in range(M)]
    mn = min(phi)
    phi = [p - mn for p in phi]
    return [max(0, int(round(p * SF))) for p in phi]


def check_hull_pts_py(pts: list[tuple[int, int]]) -> int:
    """Exact mirror of `FourierCertEngine.checkHullPts`; returns `twoAreaInt`."""
    assert len(pts) >= 2 and pts[0][0] == 0 and pts[-1][0] == SX
    two_area = 0
    for k in range(len(pts) - 1):
        x0, y0 = pts[k]
        x1, y1 = pts[k + 1]
        assert x0 < x1 and y1 <= y0
        two_area += (y0 + y1) * (x1 - x0)
        if k > 0:
            xp, yp = pts[k - 1]
            assert (y0 - yp) * (x1 - x0) <= (y1 - y0) * (x0 - xp)
    return two_area


def check_hull_dom_all_py(pts: list[tuple[int, int]], b_int: list[int], phi_int: list[int]) -> None:
    """Exact mirror of `FourierCertEngine.buildHullTreeAux` + `hullDom` checked over ALL bins."""
    n = len(pts)
    vs = []
    for v in range(n):
        x, y = pts[v]
        hasL = v > 0
        dxL = x - pts[v - 1][0] if hasL else 0
        nyL = pts[v - 1][1] - y if hasL else 0
        hasR = v + 1 < n
        dxR = pts[v + 1][0] - x if hasR else 0
        nyR = y - pts[v + 1][1] if hasR else 0
        vs.append((x, y, hasL, dxL, nyL, hasR, dxR, nyR))

    for b, p in zip(b_int, phi_int):
        lo, hi = 0, n
        ok = False
        while True:
            ln = hi - lo
            if ln == 1:
                x, y, hasL, dxL, nyL, hasR, dxR, nyR = vs[lo]
                okL = (not hasL) or (p * dxL <= nyL * SX)
                okR = (not hasR) or (nyR * SX <= p * dxR)
                ok = okL and okR and (b * SX - p * x <= y * SX)
                break
            mid = lo + (ln // 2)
            x, y, hasL, dxL, nyL, hasR, dxR, nyR = vs[mid]
            if hasL and nyL * SX < p * dxL:
                hi = mid
            elif hasR and p * dxR < nyR * SX:
                lo = mid + 1
            else:
                ok = (b * SX - p * x <= y * SX)
                break
        assert ok, f"hullDom failed for b={b}, p={p}"


def build_hull_pts(b_int: list[int], phi_int: list[int], max_verts: int = 128) -> tuple[list[tuple[int, int]], int]:
    """Build exact integer non-increasing convex upper hull `pts` at `(SX, SF)`
    dominating `y = b_int[r] - phi_int[r] * (x / SX)` for all `r`, with `<= max_verts` vertices."""
    # Deduplicate by slope phi_int (keep max b_int per slope)
    best_b: dict[int, int] = {}
    for b, p in zip(b_int, phi_int):
        assert p >= 0
        prev = best_b.get(p)
        if prev is None or b > prev:
            best_b[p] = b
    # Sort by ascending slope m = -phi (i.e. descending phi!)
    lines = sorted(((-p, b) for p, b in best_b.items()), key=lambda t: t[0])

    # Exact integer upper envelope of y = b + m * (x / SX) on x in [0, SX]
    hull: list[tuple[int, int]] = []  # (m, b) with strictly increasing m
    for m, b in lines:
        while len(hull) >= 2:
            m0, b0 = hull[-2]
            m1, b1 = hull[-1]
            # x(1,2) <= x(0,1) <=> (b1 - b)/(m - m1) <= (b0 - b1)/(m1 - m0)
            if (b1 - b) * (m1 - m0) <= (b0 - b1) * (m - m1):
                hull.pop()
            else:
                break
        hull.append((m, b))

    # Extract active breakpoints in (0, SX)
    xs_set = {0, SX}
    for k in range(len(hull) - 1):
        m0, b0 = hull[k]
        m1, b1 = hull[k + 1]
        num = SX * (b0 - b1)
        den = m1 - m0  # > 0
        if 0 < num < SX * den:
            xi = (2 * num + den) // (2 * den)
            if 0 < xi < SX:
                xs_set.add(xi)
    xs = sorted(xs_set)

    # Exact O(len(xs) + len(hull)) two-pointer evaluation of upper envelope y_v = max ceil((b*SX + m*x)/SX)
    ys_tmp: list[int] = []
    hk = 0
    nh = len(hull)
    for x in xs:
        while hk + 1 < nh and hull[hk + 1][1] * SX + hull[hk + 1][0] * x >= hull[hk][1] * SX + hull[hk][0] * x:
            hk += 1
        m, b = hull[hk]
        ys_tmp.append(ceil_div(b * SX + m * x, SX))

    # O(N log N) min-heap thinning if len(xs) > max_verts
    L = len(xs)
    if L > max_verts:
        prev_i = [i - 1 for i in range(L)]
        next_i = [i + 1 for i in range(L)]
        alive = [True] * L
        ver = [0] * L
        heap: list[tuple[int, int, int]] = []

        def push_node(i: int) -> None:
            l = prev_i[i]
            r = next_i[i]
            if l < 0 or r >= L:
                return
            ver[i] += 1
            dx = xs[r] - xs[l]
            cost = (ys_tmp[l] * (xs[r] - xs[i]) + ys_tmp[r] * (xs[i] - xs[l])) - ys_tmp[i] * dx
            heapq.heappush(heap, (cost, i, ver[i]))

        for i in range(1, L - 1):
            push_node(i)

        rem = L
        while rem > max_verts and heap:
            _, i, v = heapq.heappop(heap)
            if not alive[i] or ver[i] != v:
                continue
            alive[i] = False
            rem -= 1
            l = prev_i[i]
            r = next_i[i]
            next_i[l] = r
            prev_i[r] = l
            if l > 0:
                push_node(l)
            if r < L - 1:
                push_node(r)

        pts = [(xs[i], ys_tmp[i]) for i in range(L) if alive[i]]
    else:
        pts = list(zip(xs, ys_tmp))

    # Enforce strict non-increasing y (clamp any rounding bump upward)
    for k in range(len(pts) - 2, -1, -1):
        if pts[k][1] < pts[k + 1][1]:
            pts[k] = (pts[k][0], pts[k + 1][1])

    # Enforce integer convexity via lower-hull pruning (pruning a middle point raises the piecewise-linear curve!)
    def prune_convex(p_list: list[tuple[int, int]]) -> list[tuple[int, int]]:
        st: list[tuple[int, int]] = []
        for pt in p_list:
            while len(st) >= 2:
                x0, y0 = st[-2]
                x1, y1 = st[-1]
                x2, y2 = pt
                # Convexity requires (y1 - y0)*(x2 - x1) <= (y2 - y1)*(x1 - x0)
                if (y1 - y0) * (x2 - x1) > (y2 - y1) * (x1 - x0):
                    st.pop()
                else:
                    break
            st.append(pt)
        return st

    pts = prune_convex(pts)

    # Enforce exact `hullDom` dominance for EVERY input line (b, phi) by exact minimal vertical lift!
    n = len(pts)
    vs = []
    for v in range(n):
        x, y = pts[v]
        hasL = v > 0
        dxL = x - pts[v - 1][0] if hasL else 0
        nyL = pts[v - 1][1] - y if hasL else 0
        hasR = v + 1 < n
        dxR = pts[v + 1][0] - x if hasR else 0
        nyR = y - pts[v + 1][1] if hasR else 0
        vs.append((x, y, hasL, dxL, nyL, hasR, dxR, nyR))

    max_viol = 0
    for b, p in zip(b_int, phi_int):
        lo_i, hi_i = 0, n
        while hi_i - lo_i > 1:
            mid = lo_i + (hi_i - lo_i) // 2
            x, y, hasL, dxL, nyL, hasR, dxR, nyR = vs[mid]
            if hasL and nyL * SX < p * dxL:
                hi_i = mid
            elif hasR and p * dxR < nyR * SX:
                lo_i = mid + 1
            else:
                lo_i = mid
                hi_i = mid + 1
                break
        x, y = pts[lo_i]
        viol = (b * SX - p * x) - y * SX
        if viol > max_viol:
            max_viol = viol

    if max_viol > 0:
        lift = ceil_div(max_viol, SX)
        pts = [(x, y + lift) for x, y in pts]

    two_area = check_hull_pts_py(pts)
    check_hull_dom_all_py(pts, b_int, phi_int)
    return pts, two_area


# ==============================================================================
# 3b. Pure-Nat `FlatRow`, `SplitCoeffs`, and `PhiTree` Builders & Exact Mirrors
# ==============================================================================

def shift_rows_nat(rows: list[list[tuple[int, int]]]) -> list[list[tuple[int, int]]]:
    """Exact mirror of `FourierPhiEngine.checkShiftRows` (`c + 2*SC`, `s + 2*SC`)."""
    out = []
    for row in rows:
        nrow = []
        for c, s in row:
            cn = c + TWO_SC
            sn = s + TWO_SC
            assert 0 <= cn <= 4 * SC and 0 <= sn <= 4 * SC
            nrow.append((cn, sn))
        out.append(nrow)
    return out


def build_split_coeffs(K: int, kc: list[int], ks: list[int]) -> dict:
    """Exact mirror of `FourierPhiEngine.checkSplitCoeffs`."""
    if not kc and not ks:
        return {
            "kcp": [], "kcn": [], "ksp": [], "ksn": [],
            "biasP": YSHIFT * SF * SC, "biasN": YSHIFT * SF * SC,
        }
    assert len(kc) == K and len(ks) == K
    kcp = [c if c > 0 else 0 for c in kc]
    kcn = [-c if c < 0 else 0 for c in kc]
    ksp = [s if s > 0 else 0 for s in ks]
    ksn = [-s if s < 0 else 0 for s in ks]
    l1 = sum(kcp) + sum(kcn) + sum(ksp) + sum(ksn)
    assert 2 * l1 <= YSHIFT * SF, f"L1 too large: 2*{l1} > {YSHIFT * SF}"
    sP = sum(c + s for c, s in zip(kc, ks))
    sN = sum(c - s for c, s in zip(kc, ks))
    biasP = (YSHIFT * SF - 2 * sP) * SC
    biasN = (YSHIFT * SF - 2 * sN) * SC
    assert biasP >= 0 and biasN >= 0
    return {"kcp": kcp, "kcn": kcn, "ksp": ksp, "ksn": ksn, "biasP": biasP, "biasN": biasN}


def eval_flat_dot_grid(nat_rows: list[list[tuple[int, int]]], sc: dict) -> tuple[list[int], list[int]]:
    """Exact mirror of `FourierPhiEngine.evalFlatDot` across all strided grid rows."""
    kcp, kcn, ksp, ksn = sc["kcp"], sc["kcn"], sc["ksp"], sc["ksn"]
    if not kcp:
        n = len(nat_rows)
        return [YSHIFT * SF] * n, [YSHIFT * SF] * n
    bP, bN = sc["biasP"], sc["biasN"]
    y_hi = []
    y_lo = []
    for row in nat_rows:
        ep = en = op = on_ = 0
        for cp, cn, sp, sn, (rc, rs) in zip(kcp, kcn, ksp, ksn, row):
            ep += cp * rc
            en += cn * rc
            op += sp * rs
            on_ += sn * rs
        numP = bP + ep + op - (en + on_)
        numN = bN + ep + on_ - (en + op)
        assert numP >= 0 and numN >= 0
        y_hi.append((numP + SC - 1) // SC)
        y_lo.append((numN + SC - 1) // SC)
    return y_hi, y_lo


def dual_step_sf(div_fac: int, dt: int, s: int) -> int:
    """Exact mirror of `FourierPhiEngine.dualStepSF`."""
    if s < SSL:
        return (dt * (2 * SSL - s) + div_fac * SSL - 1) // (div_fac * SSL)
    return (dt * SSL + div_fac * s - 1) // (div_fac * s)


def build_balanced_phitree(t_knots: list[int], slopes: list[int]) -> tuple:
    """Build balanced binary `PhiTree` tuple from strictly increasing knots & non-decreasing slopes."""
    m = len(slopes)
    assert len(t_knots) == m + 1 and m >= 1
    phi_lo = [0] * (m + 1)
    for i in range(m):
        dt = t_knots[i + 1] - t_knots[i]
        assert dt > 0 and slopes[i] >= 1
        if i > 0:
            assert slopes[i - 1] <= slopes[i]
        phi_lo[i + 1] = phi_lo[i] + slopes[i] * dt

    def rec(lo_i: int, hi_i: int):
        if hi_i - lo_i == 1:
            return ("leaf", t_knots[lo_i], phi_lo[lo_i], slopes[lo_i])
        mid_i = (lo_i + hi_i) // 2
        return ("node", t_knots[mid_i], rec(lo_i, mid_i), rec(mid_i, hi_i))

    return rec(0, m)


def check_phi_aux_py(div_fac: int, lo: int, hi: int, cur_phi: int, min_s: int,
                     dual_acc: int, pt: tuple) -> tuple[int, int, int]:
    """Exact mirror of `FourierPhiEngine.checkPhiAux`."""
    if pt[0] == "leaf":
        _, tLo, phiLo, s = pt
        assert lo == tLo and lo < hi and cur_phi == phiLo and min_s <= s
        dt = hi - lo
        return (cur_phi + s * dt, s, dual_acc + dual_step_sf(div_fac, dt, s))
    _, tMid, l, r = pt
    assert lo < tMid < hi
    mid_phi, mid_s, mid_dual = check_phi_aux_py(div_fac, lo, tMid, cur_phi, min_s, dual_acc, l)
    return check_phi_aux_py(div_fac, tMid, hi, mid_phi, mid_s, mid_dual, r)


def eval_phi_py(pt: tuple, y: int) -> int:
    while pt[0] == "node":
        if y <= pt[1]:
            pt = pt[2]
        else:
            pt = pt[3]
    return pt[2] + pt[3] * (y - pt[1])


def eval_phi_full_py(t0: int, tMax: int, pt: tuple, y: int) -> int:
    if y <= t0:
        return 0
    if y <= tMax:
        return eval_phi_py(pt, y)
    return PHI_SENTINEL


def sum_bins_all_phi_py(y_hi: list[int], y_lo: list[int], t0: int, tMax: int, pt: tuple) -> int:
    """Exact mirror of `FourierPhiEngine.sumBinsAllPhi`."""
    assert len(y_hi) >= 2 and len(y_lo) == len(y_hi)
    pHP = eval_phi_full_py(t0, tMax, pt, y_hi[0])
    pLP = eval_phi_full_py(t0, tMax, pt, y_lo[0])
    tot = 0
    for j in range(1, len(y_hi)):
        pHC = eval_phi_full_py(t0, tMax, pt, y_hi[j])
        pLC = eval_phi_full_py(t0, tMax, pt, y_lo[j])
        tot += (pHP if pHP >= pHC else pHC) + (pLP if pLP >= pLC else pLC)
        pHP, pLP = pHC, pLC
    assert tot < PHI_SENTINEL, f"PHI_SENTINEL triggered (tot={tot})"
    return tot


def sum_bins_53_phi_py(yE_hi: list[int], yE_lo: list[int], yO_hi: list[int], yO_lo: list[int],
                       t0E: int, tME: int, t0O: int, tMO: int, ptE: tuple, ptO: tuple) -> int:
    """Exact mirror of `FourierPhiEngine.sumBins53Phi`."""
    assert len(yE_hi) >= 2 and len(yE_hi) == len(yE_lo) == len(yO_hi) == len(yO_lo)
    pHP = max(eval_phi_full_py(t0E, tME, ptE, yE_hi[0]), eval_phi_full_py(t0O, tMO, ptO, yO_hi[0]))
    pLP = max(eval_phi_full_py(t0E, tME, ptE, yE_lo[0]), eval_phi_full_py(t0O, tMO, ptO, yO_lo[0]))
    tot = 0
    for j in range(1, len(yE_hi)):
        pHC = max(eval_phi_full_py(t0E, tME, ptE, yE_hi[j]), eval_phi_full_py(t0O, tMO, ptO, yO_hi[j]))
        pLC = max(eval_phi_full_py(t0E, tME, ptE, yE_lo[j]), eval_phi_full_py(t0O, tMO, ptO, yO_lo[j]))
        tot += (pHP if pHP >= pHC else pHC) + (pLP if pLP >= pLC else pLC)
        pHP, pLP = pHC, pLC
    assert tot < PHI_SENTINEL, f"PHI_SENTINEL triggered (tot={tot})"
    return tot


def phitree_from_hull(y_grid_hi: list[int], y_grid_lo: list[int], phi_int: list[int],
                      div_fac: int, max_verts: int = 20) -> tuple[int, int, tuple, int]:
    """Exact Legendre-dual pure-`Nat` `PhiTree` constructed from the min-heap area-optimal
    upper convex hull `pts` of `(y_all, phi_int)`."""
    Nhalf = len(y_grid_hi) - 1
    b_hi = [max(y_grid_hi[j], y_grid_hi[j + 1]) for j in range(Nhalf)]
    b_lo = [max(y_grid_lo[j], y_grid_lo[j + 1]) for j in range(Nhalf)]
    y_all = unpack_bins(b_hi, b_lo)
    y_max = max(max(y_grid_hi), max(y_grid_lo))
    pts, _ = build_hull_pts(y_all, phi_int, max_verts=max_verts)

    m = len(pts) - 1
    phis = [0.0] * (m + 2)
    for k in range(1, m + 1):
        dx = pts[k][0] - pts[k - 1][0]
        dy = pts[k - 1][1] - pts[k][1]
        phis[k] = (dy * SX) / dx

    t0 = pts[m][1]
    assert t0 >= 0, f"Negative t0={t0} (increase YSHIFT)"
    t_knots = [t0]
    slopes = []
    cur_t = t0
    prev_s = 1
    for v in range(m, 0, -1):
        dphi = phis[v] - phis[v + 1]
        if dphi <= 0.0:
            continue
        xv = pts[v][0]  # strictly in (0, SX]
        dt = int(round(dphi * xv / SX))
        if dt <= 0:
            continue
        s = max(prev_s, int(round((SSL * SX) / xv)))
        cur_t += dt
        t_knots.append(cur_t)
        slopes.append(s)
        prev_s = s

    if not slopes:
        t0 = max(0, y_max)
        t_knots = [t0, t0 + 1]
        slopes = [SSL]
    elif y_max > t_knots[-1]:
        if y_max - t_knots[-1] <= 5000:
            t_knots[-1] = y_max
        else:
            t_knots.append(y_max)
            slopes.append(max(prev_s, int(round((SSL * SX) / max(1, pts[1][0])))))

    tMax = t_knots[-1]
    assert t0 < tMax and y_max <= tMax
    pt = build_balanced_phitree(t_knots, slopes)
    _, _, dual_end = check_phi_aux_py(div_fac, t0, tMax, 0, 1, 0, pt)
    return t0, tMax, pt, dual_end


# ==============================================================================
# 4. Certificate Builders (`ALL` and `5:3`)
# ==============================================================================

def one_hot(K: int, idx: int, val: int) -> list[int]:
    out = [0] * K
    out[idx] = val
    return out


def compute_qerr(kc: list[int], ks: list[int], errW: list[int]) -> tuple[list[int], int]:
    hyp = [isqrt_ceil(c * c + s * s) for c, s in zip(kc, ks)]
    acc = sum(h * w for h, w in zip(hyp, errW))
    qerr = ceil_div(acc, SC)
    assert acc <= qerr * SC
    for c, s, h in zip(kc, ks, hyp):
        assert h >= 0 and c * c + s * s <= h * h
    return hyp, qerr


def build_root_wits_all(tab: dict, errW_lvls: list[list[int]], nat_lvls: list,
                        neg_ms: list[int], root_lo: list[int], root_hi: list[int],
                        root_lvl: int = 4) -> list[tuple[dict, dict, dict]]:
    K = tab["K"]
    out = []
    for ni, m in enumerate(neg_ms):
        wits = []
        targets = [(0, root_hi[2 * ni]), (1, -root_lo[2 * ni]), (2, root_hi[2 * ni + 1])]
        if ni == 0:
            assert root_lo[1] == 0
        else:
            assert root_lo[2 * ni + 1] == -root_hi[2 * ni + 1]
        for dir_id, bound_sb in targets:
            kc = one_hot(K, m - 1, SF if dir_id == 0 else (-SF if dir_id == 1 else 0))
            ks = one_hot(K, m - 1, SF if dir_id == 2 else 0)
            sc = build_split_coeffs(K, kc, ks)
            ok_wit = None
            for lvl in range(root_lvl, -1, -1):
                N_leaf = tab["N"] >> lvl
                _, qerr = compute_qerr(kc, ks, errW_lvls[lvl])
                y_hi, y_lo = eval_flat_dot_grid(nat_lvls[lvl], sc)
                Nhalf = len(y_hi) - 1
                b_all = unpack_bins([max(y_hi[j], y_hi[j + 1]) for j in range(Nhalf)],
                                    [max(y_lo[j], y_lo[j + 1]) for j in range(Nhalf)])
                phi_all = riesz_phi_all(b_all)
                t0, tMax, pt, dual_end = phitree_from_hull(y_hi, y_lo, phi_all, div_fac=2, max_verts=24)
                phi_sum = sum_bins_all_phi_py(y_hi, y_lo, t0, tMax, pt)
                shift_sum = t0 - YSHIFT * SF + dual_end + qerr
                lhs = (phi_sum + shift_sum * (2 * N_leaf * SSL)) * SB
                rhs = bound_sb * (2 * N_leaf * SSL * SF)
                if lhs < rhs:
                    ok_wit = {"lvl": lvl, "qErrSF": qerr, "sc": sc, "t0": t0, "tMax": tMax, "pt": pt}
                    break
            assert ok_wit is not None, f"Root witness failed for ALL mode m={m}, dir={dir_id}"
            wits.append(ok_wit)
        out.append((wits[0], wits[1], wits[2]))
    return out


def build_root_wits_53(tab: dict, errW_lvls: list[list[int]], nat_lvls: list,
                       neg_ms: list[int], root_lo: list[int], root_hi: list[int],
                       root_lvl: int = 4) -> list[tuple[dict, dict, dict]]:
    K = tab["K"]
    pt_zero = ("leaf", YSHIFT * SF, 0, 1000000000)
    assert check_phi_aux_py(4, YSHIFT * SF, YSHIFT * SF + 1, 0, 1, 0, pt_zero) == (1000000000, 1000000000, 1)
    out = []
    for ni, m in enumerate(neg_ms):
        wits = []
        targets = [(0, root_hi[2 * ni]), (1, -root_lo[2 * ni]), (2, root_hi[2 * ni + 1])]
        if ni == 0:
            assert root_lo[1] == 0
        else:
            assert root_lo[2 * ni + 1] == -root_hi[2 * ni + 1]
        for dir_id, bound_sb in targets:
            kcE = one_hot(K, m - 1, SF if dir_id == 0 else (-SF if dir_id == 1 else 0))
            ksE = one_hot(K, m - 1, SF if dir_id == 2 else 0)
            scE = build_split_coeffs(K, kcE, ksE)
            ok_wit = None
            for lvl in range(root_lvl, -1, -1):
                N_leaf = tab["N"] >> lvl
                _, qerrE = compute_qerr(kcE, ksE, errW_lvls[lvl])
                yE_hi, yE_lo = eval_flat_dot_grid(nat_lvls[lvl], scE)
                yO_hi = [YSHIFT * SF] * len(yE_hi)
                yO_lo = [YSHIFT * SF] * len(yE_lo)
                Nhalf = len(yE_hi) - 1
                bE_all = unpack_bins([max(yE_hi[j], yE_hi[j + 1]) for j in range(Nhalf)],
                                     [max(yE_lo[j], yE_lo[j + 1]) for j in range(Nhalf)])
                phi_all = riesz_phi_root53(bE_all)
                t0E, tME, ptE, dualE = phitree_from_hull(yE_hi, yE_lo, phi_all, div_fac=4, max_verts=24)
                phi_sum = sum_bins_53_phi_py(yE_hi, yE_lo, yO_hi, yO_lo,
                                             t0E, tME, YSHIFT * SF, YSHIFT * SF + 1, ptE, pt_zero)
                shift_sum = t0E + YSHIFT * SF - 2 * YSHIFT * SF + 2 * (dualE + 1) + qerrE + 0
                lhs = (phi_sum + shift_sum * (N_leaf * SSL)) * SB
                rhs = bound_sb * (2 * N_leaf * SSL * SF)
                if lhs < rhs:
                    ok_wit = {"lvl": lvl, "qErrE_SF": qerrE, "scE": scE, "t0E": t0E, "tME": tME, "ptE": ptE}
                    break
            assert ok_wit is not None, f"Root witness failed for 5:3 mode m={m}, dir={dir_id}"
            wits.append(ok_wit)
        out.append((wits[0], wits[1], wits[2]))
    return out


def build_leaf_all(tab: dict, a_den: int, ap_nums: list[int], neg_ms: list[int],
                   base_sf: int, U_num: int, errW_lvls: list[list[int]], nat_lvls: list,
                   lo: list[int], hi: list[int], nd: dict, max_lvl: int = 6) -> dict:
    K = tab["K"]
    al = [nd["al_u6"][i + 1] for i in range(K)]
    be = [nd["be_u6"][i + 1] for i in range(K)]
    lam = list(nd["lam_u6"])
    neg_map = {m: ni for ni, m in enumerate(neg_ms)}

    kc = []
    ks = []
    sum_psd = 0
    sum_neg_q = 0
    sum_lam = 0
    for i in range(K):
        m = i + 1
        ap_m = ap_nums[m]
        if m not in neg_map:
            assert ap_m >= 0
            d = a_den * SA
            c_i = round_div((-ap_m * al[i]) * SF, d)
            s_i = round_div((-ap_m * be[i]) * SF, d)
            assert abs((-ap_m * al[i]) * SF - c_i * d) <= d
            assert abs((-ap_m * be[i]) * SF - s_i * d) <= d
            kc.append(c_i)
            ks.append(s_i)
            sum_psd += ap_m * (al[i] * al[i] + be[i] * be[i])
        else:
            assert ap_m < 0
            ni = neg_map[m]
            b_m = -ap_m
            dc, ds = 2 * ni, 2 * ni + 1
            lC, uC = lo[dc], hi[dc]
            lS, uS = lo[ds], hi[ds]
            lamC, lamS = lam[dc], lam[ds]
            d = 2 * a_den * SA * SB
            numC = b_m * (lC + uC) * SA - 2 * a_den * lamC * SB
            numS = b_m * (lS + uS) * SA - 2 * a_den * lamS * SB
            c_i = round_div(numC * SF, d)
            s_i = round_div(numS * SF, d)
            assert abs(numC * SF - c_i * d) <= d
            assert abs(numS * SF - s_i * d) <= d
            kc.append(c_i)
            ks.append(s_i)
            sum_neg_q += b_m * (-lC * uC - lS * uS)
            sum_lam += (lamC * uC if lamC >= 0 else lamC * lC) + (lamS * uS if lamS >= 0 else lamS * lS)

    denom_cst = 2 * a_den * SA * SA * SB * SB
    num_cst = (sum_psd * SB * SB + sum_neg_q * SA * SA + sum_lam * (2 * a_den * SA * SB)) * SF
    cst_sf = ceil_div(num_cst, denom_cst) + 2 * K
    assert num_cst <= (cst_sf - 2 * K) * denom_cst
    sc = build_split_coeffs(K, kc, ks)

    best_ub = None
    for lvl in range(max_lvl, -1, -1):
        N_leaf = tab["N"] >> lvl
        hyp, qerr = compute_qerr(kc, ks, errW_lvls[lvl])
        y_hi, y_lo = eval_flat_dot_grid(nat_lvls[lvl], sc)
        Nhalf = len(y_hi) - 1
        b_all = unpack_bins([max(y_hi[j], y_hi[j + 1]) for j in range(Nhalf)],
                            [max(y_lo[j], y_lo[j + 1]) for j in range(Nhalf)])
        phi_all = riesz_phi_all(b_all)
        for max_v in (16, 28):
            t0, tMax, pt, dual_end = phitree_from_hull(y_hi, y_lo, phi_all, div_fac=2, max_verts=max_v)
            phi_sum = sum_bins_all_phi_py(y_hi, y_lo, t0, tMax, pt)
            shift_sum = t0 - YSHIFT * SF + dual_end + qerr
            lhs = phi_sum + (base_sf + cst_sf + shift_sum) * (2 * N_leaf * SSL)
            rhs = U_num * (200 * N_leaf * SSL)
            ub_val = lhs / (2.0 * N_leaf * SSL * SF)
            best_ub = ub_val if best_ub is None else min(best_ub, ub_val)
            if lhs <= rhs:
                return {
                    "al": al, "be": be, "lam": lam, "kc": kc, "ks": ks, "hyp": hyp,
                    "cstSF": cst_sf, "lvl": lvl, "qErrSF": qerr,
                    "sc": sc, "t0": t0, "tMax": tMax, "pt": pt, "ub": ub_val,
                }
            if ub_val > (U_num / SU) + 0.0002:
                break
    raise RuntimeError(f"Leaf ALL failed U_num={U_num} (best ub={best_ub:.7f}, id={nd['id']})")


def build_leaf_53(tab: dict, a_den: int, ap_nums: list[int], am_nums: list[int], neg_ms: list[int],
                  base_sf: int, U_num: int, errW_lvls: list[list[int]], nat_lvls: list,
                  lo: list[int], hi: list[int], nd: dict, max_lvl: int = 5) -> dict:
    K = tab["K"]
    alp = [nd["alp_u6"][i + 1] for i in range(K)]
    bep = [nd["bep_u6"][i + 1] for i in range(K)]
    alm = [nd["alm_u6"][i + 1] for i in range(K)]
    bem = [nd["bem_u6"][i + 1] for i in range(K)]
    lam = list(nd["lam_u6"])
    neg_map = {m: ni for ni, m in enumerate(neg_ms)}

    kcE, ksE, kcO, ksO = [], [], [], []
    sum_psd = 0
    sum_neg_q = 0
    sum_lam = 0
    for i in range(K):
        m = i + 1
        ap_m = ap_nums[m]
        am_m = am_nums[m]
        assert ap_m >= 0
        dO = a_den * SA
        cO_i = round_div((-ap_m * alp[i]) * SF, dO)
        sO_i = round_div((-ap_m * bep[i]) * SF, dO)
        assert abs((-ap_m * alp[i]) * SF - cO_i * dO) <= dO
        assert abs((-ap_m * bep[i]) * SF - sO_i * dO) <= dO
        kcO.append(cO_i)
        ksO.append(sO_i)
        sum_psd += ap_m * (alp[i] * alp[i] + bep[i] * bep[i])

        if m not in neg_map:
            assert am_m >= 0
            numCE = -ap_m * alp[i] - am_m * alm[i]
            numSE = -ap_m * bep[i] - am_m * bem[i]
            cE_i = round_div(numCE * SF, dO)
            sE_i = round_div(numSE * SF, dO)
            assert abs(numCE * SF - cE_i * dO) <= dO
            assert abs(numSE * SF - sE_i * dO) <= dO
            kcE.append(cE_i)
            ksE.append(sE_i)
            sum_psd += am_m * (alm[i] * alm[i] + bem[i] * bem[i])
        else:
            assert am_m < 0
            ni = neg_map[m]
            b_m = -am_m
            dc, ds = 2 * ni, 2 * ni + 1
            lC, uC = lo[dc], hi[dc]
            lS, uS = lo[ds], hi[ds]
            lamC, lamS = lam[dc], lam[ds]
            dE = 2 * a_den * SA * SB
            numCE = -2 * ap_m * alp[i] * SB + b_m * (lC + uC) * SA - 2 * a_den * lamC * SB
            numSE = -2 * ap_m * bep[i] * SB + b_m * (lS + uS) * SA - 2 * a_den * lamS * SB
            cE_i = round_div(numCE * SF, dE)
            sE_i = round_div(numSE * SF, dE)
            assert abs(numCE * SF - cE_i * dE) <= dE
            assert abs(numSE * SF - sE_i * dE) <= dE
            kcE.append(cE_i)
            ksE.append(sE_i)
            sum_neg_q += b_m * (-lC * uC - lS * uS)
            sum_lam += (lamC * uC if lamC >= 0 else lamC * lC) + (lamS * uS if lamS >= 0 else lamS * lS)

    denom_cst = 2 * a_den * SA * SA * SB * SB
    num_cst = (sum_psd * SB * SB + sum_neg_q * SA * SA + sum_lam * (2 * a_den * SA * SB)) * SF
    cst_sf = ceil_div(num_cst, denom_cst) + 2 * K
    assert num_cst <= (cst_sf - 2 * K) * denom_cst
    scE = build_split_coeffs(K, kcE, ksE)
    scO = build_split_coeffs(K, kcO, ksO)

    best_ub = None
    for lvl in range(max_lvl, -1, -1):
        N_leaf = tab["N"] >> lvl
        hypE, qerrE = compute_qerr(kcE, ksE, errW_lvls[lvl])
        hypO, qerrO = compute_qerr(kcO, ksO, errW_lvls[lvl])
        yE_hi, yE_lo = eval_flat_dot_grid(nat_lvls[lvl], scE)
        yO_hi, yO_lo = eval_flat_dot_grid(nat_lvls[lvl], scO)
        Nhalf = len(yE_hi) - 1
        bE_all = unpack_bins([max(yE_hi[j], yE_hi[j + 1]) for j in range(Nhalf)],
                             [max(yE_lo[j], yE_lo[j + 1]) for j in range(Nhalf)])
        bO_all = unpack_bins([max(yO_hi[j], yO_hi[j + 1]) for j in range(Nhalf)],
                             [max(yO_lo[j], yO_lo[j + 1]) for j in range(Nhalf)])
        for max_fw, ls_steps, max_v in [(18, 6, 16), (48, 10, 24)]:
            phi_all = fw_phi_53(bE_all, bO_all, max_fw=max_fw, ls_steps=ls_steps)
            t0E, tME, ptE, dualE = phitree_from_hull(yE_hi, yE_lo, phi_all, div_fac=4, max_verts=max_v)
            t0O, tMO, ptO, dualO = phitree_from_hull(yO_hi, yO_lo, phi_all, div_fac=4, max_verts=max_v)
            phi_sum = sum_bins_53_phi_py(yE_hi, yE_lo, yO_hi, yO_lo, t0E, tME, t0O, tMO, ptE, ptO)
            shift_sum = t0E + t0O - 2 * YSHIFT * SF + 2 * (dualE + dualO) + qerrE + qerrO
            lhs = phi_sum + (2 * (base_sf + cst_sf) + shift_sum) * (N_leaf * SSL)
            rhs = U_num * (200 * N_leaf * SSL)
            ub_val = lhs / (2.0 * N_leaf * SSL * SF)
            best_ub = ub_val if best_ub is None else min(best_ub, ub_val)
            if lhs <= rhs:
                return {
                    "alp": alp, "bep": bep, "alm": alm, "bem": bem, "lam": lam,
                    "kcE": kcE, "ksE": ksE, "hypE": hypE,
                    "kcO": kcO, "ksO": ksO, "hypO": hypO,
                    "cstSF": cst_sf, "lvl": lvl, "qErrE_SF": qerrE, "qErrO_SF": qerrO,
                    "scE": scE, "scO": scO,
                    "t0E": t0E, "tME": tME, "t0O": t0O, "tMO": tMO, "ptE": ptE, "ptO": ptO,
                    "ub": ub_val,
                }
            if ub_val > (U_num / SU) + 0.002:
                break
    raise RuntimeError(f"Leaf 5:3 failed U_num={U_num} (best ub={best_ub:.7f}, id={nd['id']})")


# ==============================================================================
# 5. Lean 4 Emitter (`PhiTree` + `FlatRow` + `by decide +kernel`)
# ==============================================================================

def fmt_list_int(xs: list[int]) -> str:
    return "[" + ",".join(str(x) for x in xs) + "]"


def fmt_list_pairs(ps: list[tuple[int, int]]) -> str:
    return "[" + ",".join(f"({a},{b})" for a, b in ps) + "]"


def fmt_flat_row(row: list[tuple[int, int]]) -> str:
    K = len(row)
    if K == 5:
        vals = " ".join(f"{c} {s}" for c, s in row)
        return f"(.r5 {vals})"
    if K == 12:
        vals = " ".join(f"{c} {s}" for c, s in row)
        return f"(.r12 {vals})"
    return f"(.gen {fmt_list_pairs(row)})"


def fmt_split_coeffs(sc: dict) -> str:
    return (
        f"⟨{fmt_list_int(sc['kcp'])},{fmt_list_int(sc['kcn'])},"
        f"{fmt_list_int(sc['ksp'])},{fmt_list_int(sc['ksn'])},"
        f"{sc['biasP']},{sc['biasN']}⟩"
    )


def fmt_phitree(pt: tuple) -> str:
    if pt[0] == "leaf":
        return f"(.leaf {pt[1]} {pt[2]} {pt[3]})"
    return f"(.node {pt[1]} {fmt_phitree(pt[2])} {fmt_phitree(pt[3])})"


def fmt_bern(D: int, pieces: list[tuple[int, int, list[int]]]) -> str:
    ps = ",".join(f"({a},{b},{fmt_list_int(cs)})" for a, b, cs in pieces)
    return f"{{ D := {D}, pieces := [{ps}] }}"


def fmt_tree(nodes: dict, nid: int, counter: list[int]) -> str:
    nd = nodes[nid]
    if nd["leaf"]:
        idx = counter[0]
        counter[0] += 1
        return f"(.leaf {idx})"
    l_str = fmt_tree(nodes, nd["left"], counter)
    r_str = fmt_tree(nodes, nd["right"], counter)
    return f"(.split {nd['dim']} {l_str} {r_str})"


def generate_lean(json_path: str, out_lean: str, mode: str, U_num: int,
                  kS: int = 6, kN: int = 11, chunk_size: int = 40,
                  max_lvl: int = 5, only_one_chunk: bool = False,
                  split_parts: int = 1):
    t0 = time.time()
    with open(json_path, "r") as f:
        cert = json.load(f)

    is53 = (mode == "53")
    a_den = cert["a_den"]
    if is53:
        ap_raw = cert["ap_nums"]
        am_raw = cert["am_nums"]
    else:
        ap_raw = cert["a_nums"]
        am_raw = [0] * len(ap_raw)

    # Trim trailing zero modes for speed!
    K_eff = max(m for m in range(len(ap_raw)) if ap_raw[m] != 0 or am_raw[m] != 0)
    ap_nums = ap_raw[:K_eff + 1]
    am_nums = am_raw[:K_eff + 1]
    neg_ms = cert["neg_ms"]
    assert all(1 <= m <= K_eff for m in neg_ms)
    assert neg_ms == sorted(set(neg_ms))
    root_lo = [v * 65536 for v in cert["root_lo_milli"]]
    root_hi = [v * 65536 for v in cert["root_hi_milli"]]
    dim = 2 * len(neg_ms)
    assert len(root_lo) == dim and len(root_hi) == dim

    print(f"[{mode}] Loading {cert['name']}: K_eff={K_eff}, L={cert['L_num']}/{cert['L_den']}, "
          f"neg_ms={neg_ms}, target U={U_num}/{SU} ({U_num/SU:.7f})", flush=True)

    # 1. Bernstein certificates
    pE = trig_to_poly([a + b for a, b in zip(ap_nums, am_nums)])
    pE1 = poly_sub([a_den], pE)
    bcE0 = build_bern_cert(pE)
    bcE1 = build_bern_cert(pE1)
    if is53:
        pO = trig_to_poly([a - b for a, b in zip(ap_nums, am_nums)])
        pO1 = poly_sub([a_den], pO)
        bcO0 = build_bern_cert(pO)
        bcO1 = build_bern_cert(pO1)
    else:
        bcO0, bcO1 = bcE0, bcE1
    print(f"  BernCert pieces: E0={len(bcE0[1])}(D={bcE0[0]}), E1={len(bcE1[1])}(D={bcE1[0]}), "
          f"O0={len(bcO0[1])}(D={bcO0[0]}), O1={len(bcO1[1])}(D={bcO1[0]})", flush=True)

    # 2. TrigTable + errW_lvls + pre-shifted pure-Nat FlatRow levels + integ/base
    tab = build_trig_table(K_eff, cert["L_num"], cert["L_den"], kS=kS, kN=kN)
    errW_lvls = compute_errW_lvls(tab, num_lvls=max_lvl + 1)
    srows_lvls = [stride_rows(tab["rows"], lvl) for lvl in range(max_lvl + 1)]
    nat_lvls = [shift_rows_nat(sr) for sr in srows_lvls]
    integ_terms, base_sf = compute_integ_and_base(tab, a_den, ap_nums, am_nums)
    print(f"  TrigTable: N={tab['N']}, S={tab['S']}, tw_p={tab['tw_p']}, base={base_sf/SF:.7f}, "
          f"natRows lvls={len(nat_lvls)}", flush=True)

    # 3. Root witnesses
    if is53:
        root_wits = build_root_wits_53(tab, errW_lvls, nat_lvls, neg_ms, root_lo, root_hi, root_lvl=max_lvl)
    else:
        root_wits = build_root_wits_all(tab, errW_lvls, nat_lvls, neg_ms, root_lo, root_hi, root_lvl=max_lvl)
    print(f"  Root witnesses: {len(root_wits)} modes x 3 dirs OK "
          f"(lvls={[w['lvl'] for trip in root_wits for w in trip]})", flush=True)

    # 4. DFS traversal of tree -> leaves in exact tree order
    nodes = {nd["id"]: nd for nd in cert["nodes"]}
    leaf_items = []  # (lo, hi, nd)
    def dfs(nid: int, lo: list[int], hi: list[int]):
        nd = nodes[nid]
        if nd["leaf"]:
            leaf_items.append((list(lo), list(hi), nd))
            return
        d = nd["dim"]
        mid = (lo[d] + hi[d]) // 2
        assert (lo[d] + hi[d]) % 2 == 0, f"Non-exact midpoint at node {nid}, dim {d}"
        loL, hiL = list(lo), list(hi); hiL[d] = mid
        loR, hiR = list(lo), list(hi); loR[d] = mid
        dfs(nd["left"], loL, hiL)
        dfs(nd["right"], loR, hiR)

    dfs(0, root_lo, root_hi)
    n_leaves = len(leaf_items)
    print(f"  Building {n_leaves} leaves (adaptive lvl in {max_lvl}..0)...", flush=True)

    built_leaves = []
    lvl_counts = [0] * (max_lvl + 1)
    max_ub = 0.0
    total_bins = 0
    limit = min(chunk_size, n_leaves) if only_one_chunk else n_leaves
    for idx in range(limit):
        lo, hi, nd = leaf_items[idx]
        if is53:
            lf = build_leaf_53(tab, a_den, ap_nums, am_nums, neg_ms, base_sf, U_num,
                               errW_lvls, nat_lvls, lo, hi, nd, max_lvl=max_lvl)
        else:
            lf = build_leaf_all(tab, a_den, ap_nums, neg_ms, base_sf, U_num,
                                errW_lvls, nat_lvls, lo, hi, nd, max_lvl=max_lvl)
        lvl_counts[lf["lvl"]] += 1
        total_bins += tab["N"] >> lf["lvl"]
        if lf["ub"] > max_ub:
            max_ub = lf["ub"]
        built_leaves.append((lo, hi, lf))
        if (idx + 1) % 100 == 0 or idx + 1 == limit:
            print(f"    {idx + 1}/{limit} done (max_ub={max_ub:.7f}, lvls={lvl_counts}, "
                  f"bins={total_bins}, dt={time.time()-t0:.1f}s)", flush=True)

    # 5. Emit Lean 4 file!
    ns = "E34FiveThreeUpper" if is53 else "E34AllUpper"
    thm_name = "five_three_upper_bound" if is53 else "all_upper_bound"
    lines = []
    lines.append("import FourierEndToEnd")
    lines.append("")
    lines.append(f"/-! Auto-generated by `gen_end2end_lean.py` from `{os.path.basename(json_path)}`.")
    lines.append(f"    Scope: {'5:3 (FixedParity)' if is53 else 'ALL (S_n)'} | Target: <= {U_num} / 10^7 = {U_num/SU:.7f}")
    lines.append(f"    Verified leaves: {len(built_leaves)} (lvl distribution: {lvl_counts}, total bins: {total_bins}, max certified leaf UB: {max_ub:.7f})")
    lines.append(f"    ZERO AnalyticBridge, ZERO Mathlib, ZERO Real, ZERO sorry, ZERO native_decide. -/")
    lines.append("")
    lines.append("set_option maxHeartbeats 16000000")
    lines.append("set_option maxRecDepth 200000")
    lines.append("set_option autoImplicit false")
    lines.append("")
    lines.append(f"namespace {ns}")
    lines.append("open E34OE E34FK E34Cert E34Phi E34EndToEnd")
    lines.append("")
    lines.append("noncomputable def certTab : TrigTable := {")
    lines.append(f"  K := {tab['K']}, kS := {tab['kS']}, kN := {tab['kN']},")
    lines.append(f"  tw_p := {tab['tw_p']}, tw_q := {tab['tw_q']},")
    lines.append(f"  wpow2 := {fmt_list_pairs(tab['wpow2'])},")
    lines.append(f"  wms := {fmt_list_pairs(tab['wms'])},")
    wnc_s = ",\n    ".join(fmt_list_pairs(ch) for ch in tab["wN_chains"])
    lines.append(f"  wN_chains := [\n    {wnc_s}\n  ],")
    lines.append("  rows := [")
    for r_idx, row in enumerate(tab["rows"]):
        comma = "," if r_idx + 1 < len(tab["rows"]) else ""
        lines.append(f"    {fmt_list_pairs(row)}{comma}")
    lines.append("  ]")
    lines.append("}")
    lines.append("")
    # Emit pre-shifted pure-Nat FlatRow levels (shared by reference across all chunks!)
    for lvl, nrows in enumerate(nat_lvls):
        lines.append(f"noncomputable def natRowsL{lvl} : List FlatRow := [")
        for r_idx, nrow in enumerate(nrows):
            comma = "," if r_idx + 1 < len(nrows) else ""
            lines.append(f"  {fmt_flat_row(nrow)}{comma}")
        lines.append("]")
    lines.append("")
    lines.append("noncomputable def certHeader : CertHeader := {")
    lines.append("  tab := certTab,")
    lines.append(f"  a_den := {a_den},")
    lines.append(f"  ap_nums := {fmt_list_int(ap_nums)},")
    lines.append(f"  am_nums := {fmt_list_int(am_nums)},")
    lines.append(f"  bcE0 := {fmt_bern(*bcE0)},")
    lines.append(f"  bcE1 := {fmt_bern(*bcE1)},")
    lines.append(f"  bcO0 := {fmt_bern(*bcO0)},")
    lines.append(f"  bcO1 := {fmt_bern(*bcO1)},")
    lines.append(f"  neg_ms := {fmt_list_int(neg_ms)},")
    lines.append(f"  root_lo := {fmt_list_int(root_lo)},")
    lines.append(f"  root_hi := {fmt_list_int(root_hi)},")
    ew_s = ", ".join(fmt_list_int(ew) for ew in errW_lvls)
    lines.append(f"  errW_lvls := [{ew_s}],")
    nr_s = ", ".join(f"natRowsL{lvl}" for lvl in range(len(nat_lvls)))
    lines.append(f"  natRows := [{nr_s}],")
    lines.append(f"  integTermsSF := {fmt_list_int(integ_terms)},")
    lines.append(f"  baseSF := {base_sf},")
    lines.append(f"  U_num := {U_num}")
    lines.append("}")
    lines.append("")
    hdr_chk = "checkHeader53" if is53 else "checkHeaderAll"
    lines.append(f"theorem h_header : {hdr_chk} certHeader = true := by decide +kernel")
    lines.append("")

    # Emit Root Witnesses
    rw_ty = "RootWit53" if is53 else "RootWitAll"
    rw_chk = "checkRoots53" if is53 else "checkRootsAll"
    def fmt_rw(w: dict) -> str:
        if is53:
            return (f"{{ lvl := {w['lvl']}, qErrE_SF := {w['qErrE_SF']}, "
                    f"scE := {fmt_split_coeffs(w['scE'])}, t0E := {w['t0E']}, tME := {w['tME']}, "
                    f"ptE := {fmt_phitree(w['ptE'])} }}")
        return (f"{{ lvl := {w['lvl']}, qErrSF := {w['qErrSF']}, "
                f"sc := {fmt_split_coeffs(w['sc'])}, t0 := {w['t0']}, tMax := {w['tMax']}, "
                f"pt := {fmt_phitree(w['pt'])} }}")

    lines.append(f"noncomputable def certRoots : List ({rw_ty} × {rw_ty} × {rw_ty}) := [")
    for i, (w0, w1, w2) in enumerate(root_wits):
        comma = "," if i + 1 < len(root_wits) else ""
        lines.append(f"  ({fmt_rw(w0)},\n   {fmt_rw(w1)},\n   {fmt_rw(w2)}){comma}")
    lines.append("]")
    lines.append(f"theorem h_roots : {rw_chk} certHeader certRoots = true := by decide +kernel")
    lines.append("")

    # Emit Chunks
    lf_ty = "Leaf53" if is53 else "LeafAll"
    ch_chk = "checkChunk53" if is53 else "checkChunkAll"
    def fmt_leaf(lo: list[int], hi: list[int], lf: dict) -> str:
        if is53:
            body = (
                f"{{ alp := {fmt_list_int(lf['alp'])}, bep := {fmt_list_int(lf['bep'])}, "
                f"alm := {fmt_list_int(lf['alm'])}, bem := {fmt_list_int(lf['bem'])}, "
                f"lam := {fmt_list_int(lf['lam'])}, "
                f"kcE := {fmt_list_int(lf['kcE'])}, ksE := {fmt_list_int(lf['ksE'])}, hypE := {fmt_list_int(lf['hypE'])}, "
                f"kcO := {fmt_list_int(lf['kcO'])}, ksO := {fmt_list_int(lf['ksO'])}, hypO := {fmt_list_int(lf['hypO'])}, "
                f"cstSF := {lf['cstSF']}, lvl := {lf['lvl']}, qErrE_SF := {lf['qErrE_SF']}, qErrO_SF := {lf['qErrO_SF']}, "
                f"scE := {fmt_split_coeffs(lf['scE'])}, scO := {fmt_split_coeffs(lf['scO'])}, "
                f"t0E := {lf['t0E']}, tME := {lf['tME']}, t0O := {lf['t0O']}, tMO := {lf['tMO']}, "
                f"ptE := {fmt_phitree(lf['ptE'])}, ptO := {fmt_phitree(lf['ptO'])} }}"
            )
        else:
            body = (
                f"{{ al := {fmt_list_int(lf['al'])}, be := {fmt_list_int(lf['be'])}, lam := {fmt_list_int(lf['lam'])}, "
                f"kc := {fmt_list_int(lf['kc'])}, ks := {fmt_list_int(lf['ks'])}, hyp := {fmt_list_int(lf['hyp'])}, "
                f"cstSF := {lf['cstSF']}, lvl := {lf['lvl']}, qErrSF := {lf['qErrSF']}, "
                f"sc := {fmt_split_coeffs(lf['sc'])}, t0 := {lf['t0']}, tMax := {lf['tMax']}, "
                f"pt := {fmt_phitree(lf['pt'])} }}"
            )
        return f"({fmt_list_int(lo)}, {fmt_list_int(hi)}, {body})"

    n_chunks = (len(built_leaves) + chunk_size - 1) // chunk_size

    def make_chunk_lines(ci: int) -> list[str]:
        sub = built_leaves[ci * chunk_size : (ci + 1) * chunk_size]
        cl = [f"noncomputable def chunk{ci} : List (List Int × List Int × {lf_ty}) := ["]
        for j, (lo, hi, lf) in enumerate(sub):
            comma = "," if j + 1 < len(sub) else ""
            cl.append(f"  {fmt_leaf(lo, hi, lf)}{comma}")
        cl.append("]")
        cl.append(f"theorem h_chunk{ci} : {ch_chk} certHeader chunk{ci} = true := by decide +kernel")
        cl.append("")
        return cl

    def make_final_lines() -> list[str]:
        fl = []
        fl.append(f"noncomputable def allChunks : List (List (List Int × List Int × {lf_ty})) := [" +
                  ", ".join(f"chunk{ci}" for ci in range(n_chunks)) + "]")
        counter = [0]
        tree_str = fmt_tree(nodes, 0, counter)
        assert counter[0] == n_leaves
        fl.append(f"noncomputable def certTree : DyadicTree := {tree_str}")
        fl.append("")
        fl.append("theorem h_cover : treeMatchesBoxes certTree certHeader.root_lo certHeader.root_hi "
                  "(allChunks.flatten.map fun x => (x.1, x.2.1)) = some [] := by decide +kernel")
        fl.append("")
        fl.append(f"theorem h_all_chunks : ∀ ch ∈ allChunks, {ch_chk} certHeader ch = true := by")
        fl.append("  intro ch hch")
        fl.append("  simp only [allChunks, List.mem_cons, List.not_mem_nil, or_false] at hch")
        if n_chunks == 1:
            fl.append("  subst hch; exact h_chunk0")
        else:
            branch_pat = " | ".join("rfl" for _ in range(n_chunks))
            fl.append(f"  rcases hch with {branch_pat}")
            for ci in range(n_chunks):
                fl.append(f"  · exact h_chunk{ci}")
        fl.append("")
        if is53:
            fl.append(f"/-- **Unconditional End-to-End Core Lean 4 `5:3` Upper Bound (`< 7/16`, ZERO `AnalyticBridge`).** -/")
            fl.append(f"theorem {thm_name} :")
            fl.append("    ∃ C : Nat, ∀ (n c : Nat) (π : Nat → Nat),")
            fl.append("      IsPerm n π → c < 2 → (∀ i, i < n → π i % 2 = 0 → oddPos π i % 2 = 1 - c) →")
            fl.append(f"      10000000 * distinctSumCount n π ≤ {U_num} * (n * n) + C * n :=")
            fl.append("  five_three_end_to_end certHeader certRoots certTree allChunks h_header h_roots h_cover h_all_chunks")
        else:
            fl.append(f"/-- **Unconditional End-to-End Core Lean 4 `ALL` Upper Bound (ZERO `AnalyticBridge`).** -/")
            fl.append(f"theorem {thm_name} :")
            fl.append("    ∃ C : Nat, ∀ (n : Nat) (π : Nat → Nat),")
            fl.append("      IsPerm n π →")
            fl.append(f"      10000000 * distinctSumCount n π ≤ {U_num} * (n * n) + C * n :=")
            fl.append("  all_end_to_end certHeader certRoots certTree allChunks h_header h_roots h_cover h_all_chunks")
        fl.append("")
        fl.append(f"#print axioms {thm_name}")
        return fl

    if split_parts <= 1 or only_one_chunk:
        for ci in range(n_chunks):
            lines.extend(make_chunk_lines(ci))
        if not only_one_chunk:
            lines.extend(make_final_lines())
        lines.append("")
        lines.append(f"end {ns}")
        lines.append("")
        with open(out_lean, "w") as f:
            f.write("\n".join(lines))
        sz_mb = os.path.getsize(out_lean) / (1024 * 1024)
        print(f"Wrote {out_lean} ({sz_mb:.2f} MB, {n_chunks} chunks, max_ub={max_ub:.7f}, "
              f"bins={total_bins}, total {time.time()-t0:.1f}s)", flush=True)
        return

    # Modular split: <stem>Header.lean, <stem>Part1..PartP.lean, and <out_lean> driver.
    out_dir = os.path.dirname(out_lean) or "."
    base_name = os.path.splitext(os.path.basename(out_lean))[0]
    stem = base_name[:-8] if base_name.endswith("EndToEnd") else base_name
    hdr_mod = f"{stem}Header"
    hdr_path = os.path.join(out_dir, f"{hdr_mod}.lean")

    hdr_lines = list(lines)
    hdr_lines.append(f"end {ns}")
    hdr_lines.append("")
    with open(hdr_path, "w") as f:
        f.write("\n".join(hdr_lines))

    # Bin-balanced contiguous partition of chunks across split_parts
    chunk_bins = [
        sum(tab["N"] >> lf["lvl"] for _, _, lf in built_leaves[ci * chunk_size : (ci + 1) * chunk_size])
        for ci in range(n_chunks)
    ]
    part_ranges: list[tuple[int, int]] = []
    cur = 0
    rem_bins = total_bins
    for pi in range(split_parts):
        if pi == split_parts - 1:
            part_ranges.append((cur, n_chunks))
            break
        target_b = rem_bins / (split_parts - pi)
        acc = 0
        nxt = cur
        while nxt < n_chunks - (split_parts - 1 - pi):
            if acc > 0 and abs((acc + chunk_bins[nxt]) - target_b) > abs(acc - target_b):
                break
            acc += chunk_bins[nxt]
            nxt += 1
        part_ranges.append((cur, nxt))
        rem_bins -= acc
        cur = nxt

    part_mods = []
    for pi, (c_lo, c_hi) in enumerate(part_ranges, start=1):
        pmod = f"{stem}Part{pi}"
        part_mods.append(pmod)
        ppath = os.path.join(out_dir, f"{pmod}.lean")
        pbins = sum(chunk_bins[c_lo:c_hi])
        plines = [
            f"import {hdr_mod}",
            "",
            f"/-! Auto-generated part {pi}/{split_parts} (`chunk{c_lo}`..`chunk{c_hi - 1}`, {pbins} bins). -/",
            "",
            "set_option maxHeartbeats 16000000",
            "set_option maxRecDepth 200000",
            "set_option autoImplicit false",
            "",
            f"namespace {ns}",
            "open E34OE E34FK E34Cert E34Phi E34EndToEnd",
            "",
        ]
        for ci in range(c_lo, c_hi):
            plines.extend(make_chunk_lines(ci))
        plines.append(f"end {ns}")
        plines.append("")
        with open(ppath, "w") as f:
            f.write("\n".join(plines))
        print(f"  Wrote {ppath} (chunks {c_lo}..{c_hi - 1}, {pbins} bins, {os.path.getsize(ppath)/1024:.0f} KB)", flush=True)

    drv_lines = [f"import {hdr_mod}"] + [f"import {pm}" for pm in part_mods] + [
        "",
        f"/-! Auto-generated end-to-end driver by `gen_end2end_lean.py` from `{os.path.basename(json_path)}`.",
        f"    Scope: {'5:3 (FixedParity)' if is53 else 'ALL (S_n)'} | Target: <= {U_num} / 10^7 = {U_num/SU:.7f}",
        f"    Verified leaves: {len(built_leaves)} across {split_parts} parts ({n_chunks} chunks, total bins: {total_bins}, max UB: {max_ub:.7f})",
        f"    ZERO AnalyticBridge, ZERO Mathlib, ZERO Real, ZERO sorry, ZERO native_decide. -/",
        "",
        "set_option maxHeartbeats 16000000",
        "set_option maxRecDepth 200000",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "open E34OE E34FK E34Cert E34Phi E34EndToEnd",
        "",
    ]
    drv_lines.extend(make_final_lines())
    drv_lines.append("")
    drv_lines.append(f"end {ns}")
    drv_lines.append("")
    with open(out_lean, "w") as f:
        f.write("\n".join(drv_lines))
    print(f"Wrote modular {out_lean} + {hdr_mod} + {split_parts} parts ({n_chunks} chunks, max_ub={max_ub:.7f}, "
          f"bins={total_bins}, total {time.time()-t0:.1f}s)", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["all", "53"], required=True)
    ap.add_argument("--json", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--u-num", type=int, required=True)
    ap.add_argument("--kS", type=int, default=6)
    ap.add_argument("--kN", type=int, default=11)
    ap.add_argument("--chunk-size", type=int, default=40)
    ap.add_argument("--max-lvl", type=int, default=5)
    ap.add_argument("--one-chunk", action="store_true")
    ap.add_argument("--split-parts", type=int, default=1)
    args = ap.parse_args()
    generate_lean(args.json, args.out, args.mode, args.u_num,
                  kS=args.kS, kN=args.kN, chunk_size=args.chunk_size,
                  max_lvl=args.max_lvl, only_one_chunk=args.one_chunk,
                  split_parts=args.split_parts)


if __name__ == "__main__":
    main()

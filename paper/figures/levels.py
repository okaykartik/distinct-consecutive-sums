"""levels.py -- the counting bound C(J) for a layout J of K equal levels (Definition proofs:def:layout of the draft),
written from that definition alone, for the figure scripts of this folder.

Coordinate u = 4 K^2 s in [0, K^2].  Level j has length 2j - 1; on each side of the odd block the levels are passed
in decreasing order, and the side's function (F for the levels in front, G for the levels of J behind) rises linearly
by K across each level and is constant afterwards.  With H = F + G - u,

    C(J) = 7/16 + m (K - m) / (4 K^2) - ( int_0^{K^2} (F + G) du + int_0^{K^2} H^+ du ) / (8 K^4),     m = |J| .

exact_C uses rational arithmetic (fractions); float_C the same in floating point; exhaustive(K) returns
max_J C(J) over all 2^K layouts: a floating-point pass over every layout, then exact arithmetic on every layout
within 1e-9 of the best floating-point value (for K <= 12 the pass itself is exact)."""
from fractions import Fraction as F


def _knots(K, levels_desc, one):
    us = [0]; vs = [0 * one]
    for j in levels_desc:
        us.append(us[-1] + 2 * j - 1); vs.append(vs[-1] + K)
    if us[-1] < K * K:
        us.append(K * K); vs.append(vs[-1])
    return us, vs


def _C(K, J, one):
    """one = Fraction(1) for exact arithmetic, 1.0 for floating point"""
    front = [j for j in range(K, 0, -1) if j not in J]; behind = sorted(J, reverse=True); m = len(behind)
    uf, vf = _knots(K, front, one); ub, vb = _knots(K, behind, one)
    pts = sorted(set(uf) | set(ub))
    i = k = 0; tot = 0 * one; pos = 0 * one; prev_u = None; prev_s = None
    for u in pts:
        while uf[i + 1] < u: i += 1
        while ub[k + 1] < u: k += 1
        f = vf[i] + (vf[i + 1] - vf[i]) * (u - uf[i]) * one / (uf[i + 1] - uf[i])
        g = vb[k] + (vb[k + 1] - vb[k]) * (u - ub[k]) * one / (ub[k + 1] - ub[k])
        s = f + g
        if prev_u is not None:
            w = u - prev_u
            tot += (prev_s + s) * w / 2                       # F + G is linear on [prev_u, u]
            ha = prev_s - prev_u; hb = s - u                  # H = F + G - u
            if ha >= 0 and hb >= 0: pos += (ha + hb) * w / 2
            elif ha > 0 or hb > 0:                            # one zero inside
                if ha > 0: pos += ha * (w * ha / (ha - hb)) / 2
                else: pos += hb * (w * hb / (hb - ha)) / 2
        prev_u, prev_s = u, s
    return (7 * one) / 16 + (m * (K - m) * one) / (4 * K * K) - (tot + pos) / (8 * K ** 4)


def exact_C(K, J):
    return _C(K, frozenset(J), F(1))


def float_C(K, J):
    return _C(K, frozenset(J), 1.0)


def classes(K, layouts):
    """one representative of each pair {J, complement of J}: the one with fewer levels, then the smaller tuple"""
    full = frozenset(range(1, K + 1))
    return sorted({min(tuple(sorted(J)), tuple(sorted(full - J)), key=lambda t: (len(t), t)) for J in layouts},
                  key=lambda t: (len(t), t))


def exhaustive(K, tol=1e-9):
    """(C_K, list of all layouts attaining it, number of layouts evaluated exactly in the second pass)"""
    full = frozenset(range(1, K + 1))
    half = 1 << (K - 1)                                        # C(J) = C(complement): level K in front suffices
    if K <= 12:
        vals = [(exact_C(K, frozenset(j + 1 for j in range(K - 1) if mask >> j & 1)), mask) for mask in range(half)]
        best = max(v for v, _ in vals); short = [mk for v, mk in vals if v == best]; n2 = len(vals)
    else:
        vals = [(float_C(K, frozenset(j + 1 for j in range(K - 1) if mask >> j & 1)), mask) for mask in range(half)]
        fb = max(v for v, _ in vals); cand = [mk for v, mk in vals if v >= fb - tol]; n2 = len(cand)
        ex = [(exact_C(K, frozenset(j + 1 for j in range(K - 1) if mk >> j & 1)), mk) for mk in cand]
        best = max(v for v, _ in ex); short = [mk for v, mk in ex if v == best]
    arg = []
    for mk in short:
        J = frozenset(j + 1 for j in range(K - 1) if mk >> j & 1); arg += [J, full - J]
    return best, arg, n2

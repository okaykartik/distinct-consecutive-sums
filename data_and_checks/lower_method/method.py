"""method.py -- the objects of subsection lower:ss:method of lower_new.tex, as integer data.

A witness is (U, V, sigma) with U, V two of the 40 progressions of paperdef.progressions().
Everything below follows the formulas PRINTED in lower_new.tex; nothing is taken from the Lean checker.
"""
from fractions import Fraction as F
import numpy as np


class Witness:
    def __init__(self, U, V, sigma):
        self.U, self.V, self.sigma = U, V, sigma
        self.Delta = U["beta"] * V["e"] - V["beta"] * U["e"]
        self.gamma = V["A"] - U["A"]
        self.d1 = V["B"] - U["B"]
        self.d0 = V["C"] - U["C"]
        self.zI = V["e"] * sigma - V["beta"] * self.d0
        self.zJ = U["e"] * sigma - U["beta"] * self.d0
        # 45 * Delta * i_w(x, y) = bV*y - eV*x + kI ;  45 * Delta * j_w(x, y) = bU*y - eU*x + kJ
        self.kI = 45 * (V["beta"] * (5760 * sigma - self.d1) + V["e"] * self.gamma)
        self.kJ = 45 * (U["beta"] * (5760 * sigma - self.d1) + U["e"] * self.gamma)
        self.same_block = U["blk"] == V["blk"]

    # ---- (W1), (W2), (W3) as printed
    def W1(self):
        U, V, D = self.U, self.V, abs(self.Delta)
        return D != 0 and (480 % D == 0 or (D == 512 and all(x % 16 == 0 for x in (U["beta"], V["beta"], U["e"], V["e"]))))

    def W2(self):
        D = abs(self.Delta)
        return abs(self.zI) + D <= 1024 * self.V["beta"] and abs(self.zJ) + D <= 1024 * self.U["beta"]

    def mu(self):
        U, V = self.U, self.V
        a = abs(U["s"] * V["beta"] - V["s"] * U["beta"])
        return a if a != 0 else abs(U["s"] * V["e"] - V["s"] * U["e"])

    def W3(self):
        U, V, D = self.U, self.V, abs(self.Delta)
        if U["blk"] < V["blk"]:
            return True
        if U["blk"] > V["blk"]:
            return False
        return abs(U["s"] * self.zI - V["s"] * self.zJ) + D * (U["o"] + V["o"] + 1) <= 1024 * self.mu()

    def admissible(self):
        return self.W1() and self.W2() and self.W3()

    # ---- formula (lower:eq:ij): exact rational indices for the point (q, r) at the parameter t
    def ij(self, q, r, t):
        H = 5760 * t
        g, d = self.gamma * t, self.d1 * t + self.d0
        qp, rp = q - g - self.sigma, r - d + self.sigma * H
        return (F(self.V["beta"] * rp - self.V["e"] * qp, self.Delta),
                F(self.U["beta"] * rp - self.U["e"] * qp, self.Delta))

    # ---- the set C_w: mask over (q mod 480, r mod 480), evaluated at representatives q + 480 a, r + 480 b
    def classes(self, t, a=0, b=0):
        H = 5760 * t
        q = (np.arange(480) + 480 * a).reshape(480, 1)
        r = (np.arange(480) + 480 * b).reshape(1, 480)
        qp = q - self.gamma * t - self.sigma
        rp = r - (self.d1 * t + self.d0) + self.sigma * H
        D = abs(self.Delta)
        return ((self.V["beta"] * rp - self.V["e"] * qp) % D == 0) & ((self.U["beta"] * rp - self.U["e"] * qp) % D == 0)

    # ---- the polygon Q_w, tested at integer points (x, y) (arrays allowed), exactly, as printed:
    #      0 <= i_w <= L_U, 0 <= j_w <= L_V, and if same block p_U + s_U i_w <= p_V + s_V j_w
    def in_Q(self, x, y):
        U, V = self.U, self.V
        sg = 1 if self.Delta > 0 else -1
        D = abs(self.Delta)
        nI = sg * (V["beta"] * y - V["e"] * x + self.kI)        # = 45 |Delta| i_w(x, y)
        nJ = sg * (U["beta"] * y - U["e"] * x + self.kJ)        # = 45 |Delta| j_w(x, y)
        okk = (0 <= nI) & (nI <= 45 * D * U["L"]) & (0 <= nJ) & (nJ <= 45 * D * V["L"])
        if self.same_block:
            okk = okk & (45 * D * U["p"] + U["s"] * nI <= 45 * D * V["p"] + V["s"] * nJ)
        return okk

    def iw(self, x, y):
        return F(self.V["beta"] * y - self.V["e"] * x + self.kI, 45 * self.Delta)

    def jw(self, x, y):
        return F(self.U["beta"] * y - self.U["e"] * x + self.kJ, 45 * self.Delta)


def edges(T):
    """T = (x0, x1, y0l, y1l, y0h, y1h, list id) as in the Lean row; returns x0, x1, (y0, y1) lower, (y0', y1') upper."""
    x0, x1, y0l, y1l, y0h, y1h, pid = T
    return x0, x1, (y0l, y1l), (y0h, y1h)


def trap_ok(T):
    x0, x1, lo, hi = edges(T)
    return 0 <= x0 < x1 <= 518400 and 0 <= lo[0] <= hi[0] <= 259200 and 0 <= lo[1] <= hi[1] <= 259200


def area2(T):
    x0, x1, lo, hi = edges(T)
    return (x1 - x0) * ((hi[0] - lo[0]) + (hi[1] - lo[1]))


def well_inside(T, q, r, t):
    """the definition printed in lower_new.tex: x0 t + 46080 <= 45 q <= x1 t - 46080 and (45q, 45r +- 46080) in tT."""
    x0, x1, lo, hi = edges(T)
    X = 45 * q
    if not (x0 * t + 46080 <= X <= x1 * t - 46080):
        return False
    dx = x1 - x0
    # lower and upper edge of tT at the abscissa X, times dx
    flo = lo[0] * dx * t + (lo[1] - lo[0]) * (X - x0 * t)
    fhi = hi[0] * dx * t + (hi[1] - hi[0]) * (X - x0 * t)
    return all(flo <= Y * dx <= fhi for Y in (45 * r - 46080, 45 * r + 46080))


def square_columns(T, t):
    """the squares S_{xi,eta} inside T at scale t, straight from the definition: the conditions are linear in q
    and in r, so it is enough to test the extreme points of the square (q = 480 xi, 480 xi + 479; r = 480 eta,
    480 eta + 479).  Returns arrays xi, eta_min, cnt: for each xi the squares are eta_min <= eta < eta_min + cnt.
    Exact integer arithmetic (numpy int64; the caller keeps the sizes in range)."""
    x0, x1, lo, hi = edges(T)
    dx = x1 - x0
    xi_min = max(0, -((-(x0 * t + 46080)) // 21600))        # 45*480*xi >= x0 t + 46080
    xi_max = (x1 * t - 46080 - 45 * 479) // 21600            # 45*(480 xi + 479) <= x1 t - 46080
    if xi_max < xi_min:
        z = np.zeros(0, dtype=np.int64)
        return z, z, z
    assert 259200 * dx * t < 2 ** 62
    xi = np.arange(xi_min, xi_max + 1, dtype=np.int64)
    XL, XR = 21600 * xi, 21600 * xi + 45 * 479
    floL = lo[0] * dx * t + (lo[1] - lo[0]) * (XL - x0 * t)
    floR = lo[0] * dx * t + (lo[1] - lo[0]) * (XR - x0 * t)
    fhiL = hi[0] * dx * t + (hi[1] - hi[0]) * (XL - x0 * t)
    fhiR = hi[0] * dx * t + (hi[1] - hi[0]) * (XR - x0 * t)
    Mx = np.maximum(floL, floR)                              # dx * (max of the lower edge of tT over the square)
    mn = np.minimum(fhiL, fhiR)                              # dx * (min of the upper edge of tT over the square)
    # need (45*480*eta - 46080) * dx >= Mx   and   (45*(480 eta + 479) + 46080) * dx <= mn
    eta_min = np.maximum(-((-(Mx + 46080 * dx)) // (21600 * dx)), 0)
    eta_max = (mn - (45 * 479 + 46080) * dx) // (21600 * dx)
    cnt = np.maximum(eta_max - eta_min + 1, 0)
    return xi, eta_min, cnt


def nu_exact(T, t):
    """the number of squares inside T at scale t"""
    return int(square_columns(T, t)[2].sum())

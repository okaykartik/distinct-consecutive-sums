#!/usr/bin/env python3
"""
Stdlib-only companion audit for lean_oe/KStepClosedForm.lean (CNT-76, Theorem 2 of the Book Proof
synthesis/two_sided_kstep_book_proof.md).  The Lean definitions are transcribed literally (integers) and:
 1. every lemma and the main identity KNnum = KNformula are rechecked for every layout of K <= 9 levels and
    every (d, L), with no condition on the layout, as in the Lean statement;
 2. under the hypotheses of the Book Proof (the top levels in front, the far crossing level below them, the
    signs of H at the two crossings), KNnum / (tau sig K) is compared with N = 96 K^3 (13/32 - C), C the ceiling
    5/16 + D + m_L m_R - integral of (Lambda - 2s)^+ integrated exactly piece by piece, for every layout of
    K <= 10 levels: this is the link between the Lean pieces and the integral, which is not in Lean;
 3. the nine instances value_K4 .. value_K12 and the level terms of OWNER_GUESS.md section 3.
Run: python3 -I kstep_closed_form_check.py
"""
from fractions import Fraction as F


def sum_z(f, N):
    return sum(f(x) for x in range(N))


def ind(b, x):
    return x if b else 0


def wd(l):
    return 2 * l + 1


def cnt(s, l):
    return sum_z(lambda x: ind(s(x), 1), l)


def wsum(s, l):
    return sum_z(lambda x: ind(s(x), wd(x)), l)


def above(s, K, l):
    return wsum(s, K) - wsum(s, l + 1)


def d16side(s, K):
    return sum_z(lambda l: ind(s(l), 2 * above(s, K, l) + wd(l)), K)


def rank_sum(s, K):
    return sum_z(lambda l: ind(s(l), (2 * cnt(s, l) + 1) * wd(l)), K)


def wtop(K, t):
    return 2 * K - 2 * t - 1


def U(K, q):
    return sum_z(lambda t: wtop(K, t), q)


def Hb(K, m, q):
    return K * (q + m) - U(K, q)


class Layout:
    def __init__(self, K, behind):
        self.K = K
        self.b = frozenset(behind)
        self.bh = lambda l: l in self.b
        self.front = lambda l: l not in self.b
        self.m = cnt(self.bh, K)
        self.S = wsum(self.bh, K)

    def hfar(self, l):
        return self.S + wsum(self.front, l) - self.K * cnt(self.front, l)

    def nsmooth(self):
        K, m = self.K, self.m
        return 9 * K * K * K - 6 * (d16side(self.front, K) + d16side(self.bh, K)) - 24 * K * m * (K - m)

    def head2(self):
        K, m = self.K, self.m
        hf = sum_z(lambda t: K * (2 * (U(K, m) - U(K, t)) - wtop(K, t)), m)
        hb = sum_z(lambda l: ind(self.bh(l), K * (2 * (U(K, m) - above(self.bh, K, l)) - wd(l))), K)
        return hf + hb - U(K, m) * U(K, m), hf, hb

    def tail2(self, d):
        K, m = self.K, self.m
        return sum_z(lambda i: (Hb(K, m, m + i) + Hb(K, m, m + i + 1)) * wtop(K, m + i), d)

    def near_sum(self, d):
        K, m = self.K, self.m
        return sum_z(lambda i: Hb(K, m, m + i) + Hb(K, m, m + i + 1), d)

    def far2(self, L):
        return sum_z(lambda l: ind(self.front(l), (self.hfar(l) + self.hfar(l + 1)) * wd(l)), L)

    def far_sum(self, L):
        return sum_z(lambda l: ind(self.front(l), self.hfar(l) + self.hfar(l + 1)), L)

    def sq_sum(self):
        return sum_z(lambda l: ind(self.bh(l), (wd(l) - 3 * (2 * cnt(self.bh, l) + 1)) ** 2), self.K)

    def kn_num(self, d, L):
        K, m = self.K, self.m
        tau = K - 2 * (m + d) - 1
        sig = K - wd(L)
        a = Hb(K, m, m + d)
        a2 = self.hfar(L)
        return (tau * sig * (K * self.nsmooth() + 6 * (self.head2()[0] + self.tail2(d) + self.far2(L) + self.S * self.S))
                + 6 * sig * (a * a * wtop(K, m + d)) + 6 * tau * (a2 * a2 * wd(L)))

    def kn_formula(self, d, L):
        K, m = self.K, self.m
        tau = K - 2 * (m + d) - 1
        sig = K - wd(L)
        a = Hb(K, m, m + d)
        a2 = self.hfar(L)
        poly = (K - 2 * m) * (K - 2 * m) * (K - 8 * m) + 2 * (K + 4 * m)
        return K * (tau * sig * (poly + 3 * self.sq_sum() + 6 * self.far_sum(L) + 6 * self.near_sum(d))
                    + 6 * tau * (a2 * a2) + 6 * sig * (a * a))


def ceiling(K, behind):
    """C = 5/16 + D + m_L m_R - integral of (Lambda - 2s)^+, exactly; levels 0-based."""
    w = F(1, 2 * K)
    front = [l for l in range(K - 1, -1, -1) if l not in behind]
    back = sorted(behind, reverse=True)
    segs = []
    for side in (front, back):
        t = F(0)
        for l in side:
            a = F(2 * l + 1, 2 * K)
            segs.append((t, t + a * w, 1 / a))
            t += a * w
    lam = lambda s: sum(r * (min(s, hi) - lo) for lo, hi, r in segs if s > lo)
    bps = sorted({F(0), F(1, 4)} | {x for lo, hi, r in segs for x in (lo, hi)})
    clip = F(0)
    for a, b in zip(bps, bps[1:]):
        fa, fb = lam(a) - 2 * a, lam(b) - 2 * b
        if fa >= 0 and fb >= 0:
            clip += (fa + fb) / 2 * (b - a)
        elif fa > 0 > fb:
            clip += fa / 2 * ((b - a) * fa / (fa - fb))
        elif fa < 0 < fb:
            clip += fb / 2 * ((b - a) * fb / (fb - fa))
    D = sum(r * (hi - lo) * (lo + hi) / 2 for lo, hi, r in segs)
    return F(5, 16) + D + F(len(back), 2 * K) * F(len(front), 2 * K) - clip


def subsets(K):
    for mask in range(2 ** K):
        yield [l for l in range(K) if mask >> l & 1]


# ---- 1: the lemmas and the identity, every layout of K <= 9, every (d, L)
n1 = 0
for K in range(0, 10):
    assert 3 * sum_z(lambda l: wd(l) * wd(l), K) == K * (4 * K * K - 1)                                   # sum_wd_sq
    for q in range(0, K + 2):
        assert U(K, q) == 2 * q * K - q * q                                                                  # U_closed
        if q < K:
            assert wtop(K, q) == wd(K - 1 - q)                                                               # wtop_eq_wd
    for beh in subsets(K):
        lay = Layout(K, beh)
        m = lay.m
        for s in (lay.bh, lay.front):
            assert d16side(s, K) == rank_sum(s, K)                                                           # D16side_eq_rankSum
        assert cnt(lay.front, K) == K - m                                                                    # cnt_front
        X2 = sum_z(lambda l: ind(lay.bh(l), wd(l) * wd(l)), K)
        Z = sum_z(lambda l: ind(lay.bh(l), (2 * cnt(lay.bh, l) + 1) ** 2), K)
        Y = rank_sum(lay.bh, K)
        assert 2 * (rank_sum(lay.front, K) + Y) == 2 * sum_z(lambda l: wd(l) ** 2, K) - 4 * m * K * K - X2 + 4 * Y + m   # smooth_prefix
        assert 3 * Z == 4 * m ** 3 - m                                                                       # zsum_closed
        assert lay.sq_sum() == X2 - 6 * Y + 9 * Z                                                            # sqSum_expand
        h2, hf, hb = lay.head2()
        assert 3 * hf == K * (6 * m * m * K - 4 * m ** 3 + m)                                                # headFront_closed
        assert hb == 2 * K * U(K, m) * m - K * Y                                                             # headBehind_closed
        assert lay.hfar(0) == lay.S                                                                          # hfar_zero
        if m == 0:
            assert lay.nsmooth() == K ** 3 + 2 * K                                                           # smooth_none
        for q in range(0, K + 2):
            assert Hb(K, m, q) == m * K - q * K + q * q                                                      # Hb_closed
            assert Hb(K, m, q + 1) == Hb(K, m, q) + K - wtop(K, q)                                           # Hb_step
        for d in range(0, K + 1):
            assert lay.tail2(d) == K * lay.near_sum(d) + Hb(K, m, m) ** 2 - Hb(K, m, m + d) ** 2             # tail_telescope
            if all(not lay.bh(l) for l in range(K) if K <= l + (m + d + 1)):
                assert lay.S <= U(K, m)                                                                      # behind_within
            for L in range(0, K + 1):
                if d == 0:
                    assert lay.hfar(L + 1) == lay.hfar(L) - ind(lay.front(L), K - wd(L))                     # hfar_step
                    assert lay.far2(L) == K * lay.far_sum(L) - lay.S ** 2 + lay.hfar(L) ** 2                 # far_telescope
                assert lay.kn_num(d, L) == lay.kn_formula(d, L)                                              # kstep_closed_form
                n1 += 1
print("Section 1 (every lemma, and KNnum = KNformula for every layout of K <= 9 levels and every d, L): %d identities OK" % n1)

# ---- 2: the pieces are the integral under the hypotheses of the Book Proof
n2 = 0
for K in range(1, 11):
    for beh in subsets(K):
        if not beh:
            continue
        lay = Layout(K, beh)
        m = lay.m
        for p in range(m, K):
            if any(lay.bh(K - 1 - t) for t in range(p + 1)):
                continue
            d = p - m
            if not (all(Hb(K, m, q) > 0 for q in range(m, p + 1)) and Hb(K, m, p + 1) <= 0):
                continue
            for L in range(0, K - 1 - p):
                if lay.bh(L):
                    continue
                if not (all(lay.hfar(l) > 0 for l in range(L + 1) if lay.front(l)) and lay.hfar(L + 1) <= 0):
                    continue
                tau = K - 2 * p - 1
                sig = K - wd(L)
                assert tau > 0 and sig > 0
                N_lean = F(lay.kn_num(d, L), tau * sig * K)
                N_true = 96 * K ** 3 * (F(13, 32) - ceiling(K, set(beh)))
                assert N_lean == N_true, (K, beh, p, L)
                n2 += 1
print("Section 2 (under the Book Proof's hypotheses KNnum/(tau sig K) is 96K^3(13/32 - C) for the exactly integrated "
      "ceiling C, every layout of K <= 10 levels): %d layouts OK" % n2)

# ---- 3: the instances
VALUES = {4: ([1], 1, 0, 0, F(24)), 5: ([1], 1, 0, 0, F(15, 2)), 6: ([1], 1, 0, 0, F(4, 5)), 7: ([1], 1, 0, 0, F(15, 2)),
          8: ([1], 1, 0, 0, F(1152, 35)), 9: ([1, 3], 2, 0, 2, F(-27)), 10: ([1, 3], 2, 0, 2, F(-408, 5)),
          11: ([1, 3], 2, 0, 0, F(-119)), 12: ([1, 3], 2, 0, 0, F(-10452, 77))}
CK = {4: F(103, 256), 5: F(649, 1600), 6: F(10529, 25920), 7: F(8913, 21952), 8: F(1817, 4480), 9: F(527, 1296)}
for K, (beh, m, d, L, N) in VALUES.items():
    lay = Layout(K, beh)
    assert lay.m == m
    tau = K - 2 * (m + d) - 1
    sig = K - wd(L)
    assert F(lay.kn_num(d, L), tau * sig * K) == N                                                           # value_K4 .. value_K12
    assert 96 * K ** 3 * (F(13, 32) - ceiling(K, set(beh))) == N
    if K in CK:
        assert F(13, 32) - N / (96 * K ** 3) == CK[K]
assert Layout(4, [1]).kn_num(0, 0) == 288
print("Section 3 (value_K4 .. value_K12: N = 24, 15/2, 4/5, 15/2, 1152/35, -27, -408/5, -119, -10452/77, each equal to "
      "the exactly integrated ceiling; C_4 .. C_9 of OWNER_GUESS section 3): OK")
print("ALL KSTEP_CLOSED_FORM CHECKS PASSED.")

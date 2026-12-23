#!/usr/bin/env python3
"""
Stdlib-only companion check for the twelve certificate and lemma files mirrored from the research
archive's `lean_proofs/` and `secant_cert/` folders (Erdos Problem #34: S(pi) = number of distinct sums of
consecutive entries of a permutation pi of 1..n; c = lim max S / n^2).  Run from the repository root:

    python3 -I checks/certificates_check.py

It reads the certificate data (tables, trees, kernels) directly from `lean/*.lean` next to this folder and
rechecks the main statement of each file with exact integer / Fraction arithmetic (and 256-bit fixed point
for cos, sin and pi).  It imports nothing from the archive.  One section per Lean file (archive claim IDs):

   1. erdos34_audit.lean           FAM-24, METH-2, METH-6, METH-7.  Real Singer sets from GF(q^3), q prime <= 13:
      the B6 x Singer count (31N - 1)/2, its violation of the permutation majorization 2L >= (m-r)(m-r+1)
      (which random permutations obey), zero-drift clones and the blockGap bijection, band overlap.
   2. erdos34_bijection_laws.lean  METH-5.  Slack identity; Laws 1-3 on real permutations and 50/50 splits;
      the tiling corollaries on real subgroup and Cantor tilings; Law 4 by brute force.
   3. erdos34_rigidity.lean        METH-15 (UNBACKED in the ledger).  The global identity on permutations; the
      local bound only under its hypothesis hsq_bound, which is checked to hold on every prefix tested.
   4. erdos34_unified_L1.lean      BND-14 cites its exact_L1_identity.  All six statements on real run-sum
      multiplicities and random vectors.
   5. erdos34_secant_soundness.lean  no ledger row.  The algebraic steps; the magic kernel's SOS identity
      checked as an exact polynomial identity, and 0 <= Lambda_A <= 1 on a grid.
   6. erdos34_strict_upper.lean    BND-9, BND-10, BND-12, METH-27, METH-28.  The four Bernstein margin
      identities as exact polynomial identities; strict slack and staircase bounds on real permutations;
      the exact value 26274253/59998250.
   7. erdos34_parity_kantorovich_soundness.lean  BND-34, METH-104 (the soundness file of the Python audit
      of P1-P4).  The finite Kantorovich dual on real permutations; trapezoid >= exact integral.
   8. erdos34_upper_cert_verified.lean  BND-3 (Theorem B), BND-4 (Theorem A), both conditional on the
      AnalyticBridge hypothesis.  Independent: kernel identities, every trig table entry, the kernel
      integrals, the tiling of the root boxes.  Re-evaluated (the file's checker transcribed, so not
      independent of its algorithm): the 10 root and 292 leaf certificates.  Not checked: the bridge.
   9. erdos34_upper_cert_tight_04379032.lean  BND-31, conditional on AnalyticBridge.  As section 8.
  10. erdos34_lower_1371049_3888000.lean   BND-2 (unconditional).
  11. erdos34_lower_492163_1393920.lean    BND-1 (unconditional).
  12. erdos34_lower_13074379_36864000.lean BND-29 (unconditional).
      Sections 10-12: the design is built from its definition and checked to be a permutation; every prefix-sum
      family against the actual prefix sums; every witness's residue set recomputed from the integrality of
      its 2x2 system (Cramer's rule), and every profile recounted; trapezoids valid and pairwise disjoint;
      the weighted area and the constant recomputed; at one real scale every tile lies strictly inside its
      trapezoid with R < K (so the claimed sums are distinct), and 9 claimed sums per trapezoid are checked to
      be actual run sums of the design; the exact S where it is computable (n = 8640, n = 1152).
      Not checked: every point of every tile against the actual design (only the samples).
"""

import itertools
import os
import random
import re
import sys
from array import array
from fractions import Fraction

sys.setrecursionlimit(100000)

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN_DIR = os.path.normpath(os.path.join(HERE, "..", "lean"))


def lean_text(name):
    with open(os.path.join(LEAN_DIR, name), encoding="utf-8") as fh:
        return fh.read()


def summary(msg):
    print("  " + msg)


def header(num, name, msg):
    print("=== Section %d: %s -- %s ===" % (num, name, msg))


# ======================================================================================================
# A small reader for Lean literal data: integers, identifiers, anonymous constructors, lists, tuples and
# constructor applications such as `(.node 5 (.leaf 1 2 3) (.leaf 4 5 6))`.
# ======================================================================================================

_TOK = re.compile(r"\u27e8|\u27e9|\(|\)|\[|\]|,|-?\d+|[A-Za-z_.][A-Za-z0-9_.']*|\+\+|:=|:")


def strip_comments(s):
    s = re.sub(r"/-.*?-/", " ", s, flags=re.S)
    return re.sub(r"--[^\n]*", " ", s)


def tokenize(s):
    return _TOK.findall(strip_comments(s))


class Parser:
    def __init__(self, toks):
        self.t = toks
        self.i = 0

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def take(self):
        tok = self.t[self.i]
        self.i += 1
        return tok

    def atom(self):
        tok = self.take()
        if tok == "\u27e8":
            items = self.seq("\u27e9")
            return ("anon", items)
        if tok == "[":
            return self.seq("]")
        if tok == "(":
            items = self.seq(")")
            if len(items) == 1:
                return items[0]
            return ("tuple", items)
        if re.fullmatch(r"-?\d+", tok):
            return int(tok)
        return ("id", tok)

    def seq(self, close):
        items = []
        if self.peek() == close:
            self.take()
            return items
        while True:
            items.append(self.expr())
            tok = self.take()
            if tok == close:
                return items
            assert tok == ",", ("expected , got", tok)

    def expr(self):
        parts = []
        while self.peek() not in (",", ")", "]", "\u27e9", None):
            if self.peek() == "++":
                self.take()
                parts.append(("concat",))
                continue
            parts.append(self.atom())
        if any(p == ("concat",) for p in parts):
            groups, cur = [], []
            for p in parts:
                if p == ("concat",):
                    groups.append(cur[0] if len(cur) == 1 else ("app", cur[0][1], cur[1:]))
                    cur = []
                else:
                    cur.append(p)
            groups.append(cur[0] if len(cur) == 1 else ("app", cur[0][1], cur[1:]))
            return ("concat", groups)
        if len(parts) == 1:
            return parts[0]
        head = parts[0]
        assert isinstance(head, tuple) and head[0] == "id", ("bad application head", head)
        return ("app", head[1], parts[1:])


_DEF_END = re.compile(r"\n(?=(?:private |noncomputable |protected )*(?:(?:def|theorem|lemma|structure|inductive|"
                      r"set_option|end|namespace|abbrev|instance)\b|#print|/-|--))")


def def_body(text, name):
    """Text after `:=` of the definition `name`, up to the next top-level command."""
    m = re.search(r"(?:^|\n)(?:private |noncomputable )*def " + re.escape(name) + r"\b[^\n]*?:=", text)
    assert m, "definition not found: " + name
    start = m.end()
    m2 = _DEF_END.search(text, start)
    end = m2.start() if m2 else len(text)
    return text[start:end]


def anon(e):
    assert e[0] == "anon", e
    return e[1]


# ======================================================================================================
# Exact bivariate integer polynomials in (S, u), for the kernel identities.
# ======================================================================================================

class Poly:
    def __init__(self, terms=None):
        self.c = {k: v for k, v in (terms or {}).items() if v}

    @staticmethod
    def const(a):
        return Poly({(0, 0): a})

    def __add__(self, o):
        o = o if isinstance(o, Poly) else Poly.const(o)
        r = dict(self.c)
        for k, v in o.c.items():
            r[k] = r.get(k, 0) + v
        return Poly(r)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.c.items()})

    def __sub__(self, o):
        return self + (-(o if isinstance(o, Poly) else Poly.const(o)))

    def __rsub__(self, o):
        return Poly.const(o) - self

    def __mul__(self, o):
        if not isinstance(o, Poly):
            return Poly({k: v * o for k, v in self.c.items()})
        r = {}
        for (a1, b1), v1 in self.c.items():
            for (a2, b2), v2 in o.c.items():
                k = (a1 + a2, b1 + b2)
                r[k] = r.get(k, 0) + v1 * v2
        return Poly(r)

    __rmul__ = __mul__

    def __pow__(self, e):
        r = Poly.const(1)
        for _ in range(e):
            r = r * self
        return r

    def __eq__(self, o):
        return self.c == (o if isinstance(o, Poly) else Poly.const(o)).c

    def ev(self, S, u):
        return sum(v * S ** a * u ** b for (a, b), v in self.c.items())


PS = Poly({(1, 0): 1})
PU = Poly({(0, 1): 1})


def bern9(cs, v1, v2):
    return sum((c * v1 ** k * v2 ** (9 - k) for k, c in enumerate(cs)), Poly())


def cheb(m, x, s):
    """Homogenised Chebyshev polynomial s^m T_m(x / s), as a Poly."""
    if m == 0:
        return Poly.const(1)
    t0, t1 = Poly.const(1), x
    for _ in range(1, m):
        # homogeneous recurrence: s^(k+1) T_(k+1) = 2 x (s^k T_k) - s^2 (s^(k-1) T_(k-1))
        t0, t1 = t1, 2 * x * t1 - s * s * t0
    return t1


# ======================================================================================================
# Shared helpers for permutations
# ======================================================================================================

def prefix(seq):
    P = [0]
    for x in seq:
        P.append(P[-1] + x)
    return P


def prefix_q(seq):
    """Prefix sums in a compact int64 array (for the long designs)."""
    P = array("q", [0])
    acc = 0
    for x in seq:
        acc += x
        P.append(acc)
    return P


def run_sum_multiplicity(p):
    """r[s] = number of runs of p with sum s, for s = 0..T."""
    P = prefix(p)
    T = P[-1]
    r = [0] * (T + 1)
    n = len(p)
    for u in range(n):
        pu = P[u]
        for v in range(u + 1, n + 1):
            r[P[v] - pu] += 1
    return r


def distinct_count(p):
    P = prefix(p)
    bm = bytearray(P[-1] + 1)
    n = len(p)
    for u in range(n):
        pu = P[u]
        for v in P[u + 1:]:
            bm[v - pu] = 1
    return sum(bm)


def is_perm(vals, n):
    return len(vals) == n and sorted(vals) == list(range(1, n + 1))


# ======================================================================================================
# Section 1: erdos34_audit.lean
# ======================================================================================================

def gf_p_singer(p):
    """A Singer difference set mod N = p^2 + p + 1 (p prime), built from a primitive cubic over GF(p)."""
    order = p ** 3 - 1
    for a in range(p):
        for b in range(p):
            for c in range(1, p):
                x = (1, 0, 0)
                ok = True
                for i in range(1, order + 1):
                    c0, c1, c2 = x
                    x = ((-c * c2) % p, (c0 - b * c2) % p, (c1 - a * c2) % p)
                    if x == (1, 0, 0):
                        ok = (i == order)
                        break
                if not ok:
                    continue
                N = p * p + p + 1
                D, x = [], (1, 0, 0)
                for i in range(N):
                    if x[2] == 0:
                        D.append(i)
                    c0, c1, c2 = x
                    x = ((-c * c2) % p, (c0 - b * c2) % p, (c1 - a * c2) % p)
                return N, D
    raise AssertionError("no primitive cubic")


def section_audit():
    header(1, "erdos34_audit.lean", "Singer / B6 x Singer audit, zero-drift clones, majorization")
    text = lean_text("erdos34_audit.lean")
    assert "namespace Erdos34Audit" in text
    B6 = [int(x) for x in re.search(r"def B6 : List Nat := \[([^\]]*)\]", text).group(1).split(",")]
    assert B6 == [0, 1, 4, 10, 12, 17]
    # two_mul_sum_inc_ge, two_mul_sum_dec_le: every subset of {1..n}, n <= 11, both orders
    cnt = 0
    for n in range(1, 12):
        for mask in range(1, 1 << n):
            xs = [i + 1 for i in range(n) if mask >> i & 1]
            ps = prefix(xs)
            for k in range(len(xs) + 1):
                assert k * (k + 1) <= 2 * ps[k]
            ds = prefix(xs[::-1])
            for k in range(len(xs) + 1):
                assert 2 * ds[k] <= k * (2 * n - k + 1)
            cnt += 1
    # B6 is a Golomb ruler (B6_golomb_exact)
    diffs = [b1 - b2 for b1 in B6 for b2 in B6 if b2 < b1]
    assert len(diffs) == 15 and len(set(diffs)) == 15 and all(1 <= d <= 17 for d in diffs)
    # Singer sets and the B6 x Singer theorems, for real Singer sets
    qs = [2, 3, 5, 7, 11, 13]
    for q in qs:
        N, D = gf_p_singer(q)
        assert N == q * q + q + 1 and len(D) == q + 1 and N % 2 == 1          # N_of_odd
        reps = [0] * N
        for u in D:
            for v in D:
                if u != v:
                    reps[(u - v) % N] += 1
        assert all(reps[r] == 1 for r in range(1, N))                          # SingerSpec
        pos = {u - v for u in D for v in D if v < u}
        for r in range(1, N):                                                  # covers_half / disjoint
            assert (r in pos) != ((N - r) in pos)
        A = sorted(b * N + d for b in B6 for d in D)
        n = len(A) - 1
        assert n == 6 * q + 5 and 2 * (18 * N - 1) <= n * (n + 1) and A[-1] <= n * (n + 1) // 2
        posdiff = {x - y for x in A for y in A if y < x}
        assert len(posdiff) == (31 * N - 1) // 2 and 2 * 15 + 31 * (N - 1) == 31 * N - 1
        # Audit 1: the six blocks (total span <= 6(N-1)) hold 6(q+1) points, against 2L >= (m-r)(m-r+1)
        L = sum(max(b * N + d for d in D) - min(b * N + d for d in D) for b in B6)
        m, r = len(A), 6
        assert 2 * L < (m - r) * (m - r + 1) and 2 * (6 * N) < (6 * q) * (6 * q + 1)
        gaps = max(A[i + 1] - A[i] for i in range(n))
        if q >= 2:
            assert gaps > n and 6 * q + 5 < 4 * N                              # violates_max_gap
    # The majorization lemma itself holds for real permutations: r intervals, m points, span L
    rng = random.Random(20261217)
    lem = 0
    for _ in range(400):
        n = rng.randint(4, 40)
        pv = list(range(1, n + 1))
        rng.shuffle(pv)
        P = prefix(pv)
        cuts = sorted(rng.sample(range(P[-1] + 2), rng.randint(2, 9)))
        L = mpts = rr = 0
        for a, b in zip(cuts[0::2], cuts[1::2]):
            inside = [x for x in P if a <= x < b]
            if inside:
                L += max(inside) - min(inside)
                mpts += len(inside)
                rr += 1
        assert 2 * L >= (mpts - rr) * (mpts - rr + 1)
        lem += 1
    for q in range(1, 300):
        assert 2 * (6 * (q * q + q + 1)) < (6 * q) * (6 * q + 1)
    # Audit 2: alternating +-r clones and the blockGap bijection
    clones = 0
    for _ in range(300):
        L2 = 2 * rng.randint(1, 12)
        r = rng.randint(0, 6)
        g = [rng.randint(r if i % 2 else 0, 40) for i in range(L2)]
        alt = [g[i] + r if i % 2 == 0 else g[i] - r for i in range(L2)]
        pa, pg = prefix(alt), prefix(g)
        assert all(pa[2 * t] == pg[2 * t] for t in range(L2 // 2 + 1))
        k = rng.randint(1, 6)
        h = rng.sample(range(1, 60), L2)
        vals = [(2 * k * h[i] + rr2) if i % 2 == 0 else (2 * k * h[i] - rr2) for rr2 in range(k) for i in range(L2)]
        assert len(set(vals)) == len(vals)                                      # alternating_clone_distinct_gaps
        m = rng.randint(1, 10)
        pi = list(range(1, 2 * m + 1))
        rng.shuffle(pi)
        allg = []
        for rr2 in range(k):
            bg = [k * pi[i] - rr2 if i % 2 == 0 else k * pi[i] - (k - 1 - rr2) for i in range(2 * m)]
            pb, pp = prefix(bg), prefix(pi)
            assert all(pb[2 * t] == k * pp[2 * t] - t * (k - 1) for t in range(m + 1))   # blockGap_zero_drift
            allg += bg
        assert sorted(allg) == list(range(1, 2 * k * m + 1))                   # blockGap_injective (a bijection)
        clones += 1
    # Audit 3: trough_bands_overlap_after_c
    for c in range(2, 40):
        for k in range(c - 1, 80):
            for n in (1, 7, 100):
                assert (k + 1) * (c - 1) * n <= k * c * n
    summary("majorization duality on all %d subsets of {1..n}, n <= 11; B6 Golomb" % cnt)
    summary("Singer sets built from GF(q^3) for q in %s: unique differences, disjoint/covering (D-D)+," % qs)
    summary("B6 x Singer has exactly (31N - 1)/2 positive differences in [0, n(n+1)/2], violates 2L >= (m-r)(m-r+1)")
    summary("(which %d random permutation tests obey) and has a gap > n; %d zero-drift clone tests; band overlap"
            % (lem, clones))


# ======================================================================================================
# Section 2: erdos34_bijection_laws.lean
# ======================================================================================================

def section_bijection():
    header(2, "erdos34_bijection_laws.lean", "slack identity, escape bounds, Laws 1-4, tiling corollaries")
    text = lean_text("erdos34_bijection_laws.lean")
    assert "namespace Erdos34Bijection" in text
    rng = random.Random(34001)
    # scalar_slack_identity and list_tail_collision_slack_identity
    for _ in range(2000):
        D, lam, r = rng.randint(-50, 50), rng.randint(-50, 50), rng.randint(0, 30)
        ind = D if r >= 1 else 0
        coll = (D - lam) * (r - 1) if r >= 1 else 0
        miss = lam if r == 0 else 0
        assert ind + coll + miss == lam + (D - lam) * r
    # Laws on real permutations: escape vertices, bad steps, single residue ceiling
    law_cases = 0
    for _ in range(300):
        n = rng.randint(2, 60)
        q = rng.randint(2, 12)
        pi = list(range(1, n + 1))
        rng.shuffle(pi)
        P = prefix(pi)
        A = set(rng.sample(range(q), rng.randint(1, q)))
        DA = {(y - x) % q for x in A for y in A}
        esc = sum(1 for x in P if x % q not in A)
        bad = sum(1 for k in range(n) if (P[k + 1] - P[k]) % q not in DA)
        assert bad <= 2 * esc                                                  # badSteps_le_two_escapeVerts
        cnts = [sum(1 for x in pi if x % q == rr) for rr in range(q)]
        clo = min(cnts)
        assert (q - len(DA)) * clo <= 2 * esc                                  # Law 1
        for u in range(q):
            assert 2 * sum(1 for x in P if x % q == u) + (q - 1) * clo <= 2 * (n + 1)   # Law 2
        law_cases += 1
    for _ in range(3000):
        N, C = rng.randint(-40, 200), rng.randint(-40, 40)
        p0 = rng.randint(-60, 260)
        p1 = N - p0
        if 4 * p0 <= 3 * N + C and 4 * p1 <= 3 * N + C:
            assert (N - C) * (3 * N + C) <= 16 * p0 * p1                       # parity_odd_pairs_floor
    # Law 3 on random 50/50 partitions of {1..2m}, with q | 2m
    two = 0
    for _ in range(300):
        q = rng.choice([4, 6, 8, 9, 10, 12, 16])
        c = rng.randint(1, 3)
        if (q * c) % 2:
            continue
        m = q * c // 2
        vals = list(range(1, 2 * m + 1))
        rng.shuffle(vals)
        a, b = vals[:m], vals[m:]
        P, Q = prefix(a), prefix(b)
        A = set(rng.sample(range(q), rng.randint(1, q)))
        B = set(rng.sample(range(q), rng.randint(1, q)))
        DA = {(y - x) % q for x in A for y in A}
        DB = {(y - x) % q for x in B for y in B}
        vA = sum(1 for x in P if x % q not in A)
        vB = sum(1 for x in Q if x % q not in B)
        chi = max(sum(1 for x in a if x % q == rr) for rr in range(q))
        assert chi <= c
        assert m <= 2 * vA + len(DA) * chi                                     # two_sided_bijection_imbalance
        clo = min(sum(1 for x in vals if x % q == rr) for rr in range(q))
        assert clo == c
        assert (q - len(DA | DB)) * clo <= 2 * (vA + vB)                       # two_sided_bijection_missing
        two += 1
    # zero_escape_forces_balanced_full_partition: every small parameter tuple
    for q in range(1, 13):
        for c in range(1, 4):
            if (q * c) % 2:
                continue
            m = q * c // 2
            for dA in range(0, q + 2):
                for dB in range(0, q + 2):
                    uAB = dA + dB - 1
                    if uAB < 0 or uAB > q:
                        continue
                    if m <= dA * c and m <= dB * c and (q - uAB) * c <= 0:
                        assert q <= 2 * dA and q <= 2 * dB and dA + dB == q + 1
    # Tiling corollaries: arithmetic implications on a grid, then on real subgroup and Cantor tilings
    for a in range(2, 8):
        for bb in range(2 * a, 20):
            qq = a * bb
            for c in range(1, 4):
                if (qq * c) % 2:
                    continue
                m = qq * c // 2
                for dA in range(0, a * (a - 1) + 2):
                    for vA in range(0, m + 1):
                        if m <= 2 * vA + dA * c:
                            assert 2 * (a - 1) * c <= 4 * vA                   # unbalanced_tiling_forced_escape
    sub = 0
    for q, H in ((12, {0, 4, 8}), (12, {0, 3, 6, 9}), (9, {0, 3, 6}), (15, {0, 5, 10}), (16, {0, 8}), (18, {0, 6, 12})):
        h, a = len(H), q // len(H)
        for c in (1, 2, 3):
            if (q * c) % 2:
                continue
            m = q * c // 2
            for _ in range(40):
                vals = list(range(1, 2 * m + 1))
                rng.shuffle(vals)
                P = prefix(vals[:m])
                vH = sum(1 for x in P if x % q not in H)
                assert m <= 2 * vH + h * c                                     # Law 3A with H - H = H
                assert (a - 2) * h * c <= 4 * vH                               # index_ge3
                sub += 1
    for q, A in ((8, {0, 1}), (10, {0, 3}), (12, {0, 5}), (14, {0, 7})):       # index 2: A = {0, x}, |A - A| <= 3
        DA = {(y - x) % q for x in A for y in A}
        assert len(DA) <= 3
        for c in (1, 2, 3):
            m = q * c // 2
            for _ in range(40):
                vals = list(range(1, 2 * m + 1))
                rng.shuffle(vals)
                P = prefix(vals[:m])
                vA = sum(1 for x in P if x % q not in A)
                assert m <= 2 * vA + len(DA) * c
                assert (q - 6) * c <= 4 * vA                                   # index2_ge8
                sub += 1
    H6 = {0, 2, 4}
    for x in (1, 3, 5):                                                        # subgroup_tiling_forced_escape_q6
        A = {0, x}
        for c in (1, 2, 3):
            m = 3 * c
            for _ in range(40):
                vals = list(range(1, 2 * m + 1))
                rng.shuffle(vals)
                P, Q = prefix(vals[:m]), prefix(vals[m:])
                vA = sum(1 for y in P if y % 6 not in A)
                vH = sum(1 for y in Q if y % 6 not in H6)
                assert 2 * c <= 4 * (vA + vH)
                sub += 1
    for r in range(2, 80):
        assert 5 * 3 ** (r - 1) <= 4 ** r                                      # cantor_base2_union_strict_lt
    for b in range(3, 25):
        for r in range(2, 25):
            assert 2 * (2 * b - 1) ** r <= b ** (2 * r)                        # cantor_base_ge3_union_strict_lt
    cant = 0
    for base, r in ((2, 2), (2, 3), (3, 2)):
        if base == 2:
            q = 4 ** r
            A = [sum(d * 4 ** i for i, d in enumerate(ds)) for ds in itertools.product([0, 1], repeat=r)]
            B = [sum(d * 4 ** i for i, d in enumerate(ds)) for ds in itertools.product([0, 2], repeat=r)]
            bound = 5 * 3 ** (r - 1)
        else:
            q = base ** (2 * r)
            A = [sum(d * base ** (2 * i) for i, d in enumerate(ds)) for ds in itertools.product(range(base), repeat=r)]
            B = [sum(d * base ** (2 * i + 1) for i, d in enumerate(ds)) for ds in itertools.product(range(base), repeat=r)]
            bound = 2 * (2 * base - 1) ** r
        assert len({(x + y) % q for x in A for y in B}) == q                   # a tiling of Z/qZ
        DA = {(x - y) % q for x in A for y in A}
        DB = {(x - y) % q for x in B for y in B}
        uAB = len(DA | DB)
        assert uAB + 1 <= bound                                                # the corollaries' hypothesis
        if base == 2:
            assert len(DA) == 3 ** r and len(DB) == 2 * 3 ** (r - 1) and uAB == 5 * 3 ** (r - 1) - 1
        As, Bs = set(A), set(B)
        for c in (1, 2):
            m = q * c // 2
            for _ in range(10):
                vals = list(range(1, 2 * m + 1))
                rng.shuffle(vals)
                P, Q = prefix(vals[:m]), prefix(vals[m:])
                vA = sum(1 for x in P if x % q not in As)
                vB = sum(1 for x in Q if x % q not in Bs)
                assert (q + 1 - bound) * c <= 2 * (vA + vB) and q + 1 - bound >= 1    # forced escape
                cant += 1
    # Law 4: energy_overlap_identity and strict_monotone_energy_split
    en = 0
    for _ in range(150):
        mP, mQ = rng.randint(1, 6), rng.randint(1, 6)
        P = sorted(rng.sample(range(0, 30), mP))
        Q = sorted(rng.sample(range(0, 30), mQ))
        E = sum(1 for k1 in range(mP) for k2 in range(mP) for l1 in range(mQ) for l2 in range(mQ)
                if P[k1] + Q[l1] == P[k2] + Q[l2])
        X = sum(1 for k1 in range(mP) for k2 in range(mP) for l1 in range(mQ) for l2 in range(mQ)
                if P[k2] - P[k1] == Q[l1] - Q[l2])
        pos = sum(1 for k1 in range(mP) for k2 in range(k1 + 1, mP) for l1 in range(mQ) for l2 in range(l1 + 1, mQ)
                  if P[k2] - P[k1] == Q[l2] - Q[l1])
        assert E == X == mP * mQ + 2 * pos
        en += 1
    summary("slack identity (2000 cases); Laws 1-2 on %d random permutations; Law 3 on %d random 50/50 splits"
            % (law_cases, two))
    summary("zero-escape and unbalanced-tiling implications on full small grids; subgroup tilings on %d walks;" % sub)
    summary("Cantor tilings (base 2, r = 2, 3; base 3, r = 2): union sizes and forced escape on %d walks; %d energy cases"
            % (cant, en))


# ======================================================================================================
# Section 3: erdos34_rigidity.lean
# ======================================================================================================

def section_rigidity():
    header(3, "erdos34_rigidity.lean", "global L2 identity, local bound under its hypothesis hsq_bound")
    text = lean_text("erdos34_rigidity.lean")
    assert "namespace Erdos34Rigidity" in text and "hsq_bound" in text
    rng = random.Random(34003)
    perms = 0
    tested = []
    for n in range(1, 8):
        tested += [list(p) for p in itertools.permutations(range(1, n + 1))]
    for _ in range(300):
        n = rng.randint(8, 70)
        p = list(range(1, n + 1))
        rng.shuffle(p)
        tested.append(p)
    hyp_ok = 0
    for p in tested:
        n = len(p)
        P = prefix(p)
        T = [m * (m + 1) // 2 for m in range(n + 1)]
        lhs = sum((p[i] - (i + 1)) ** 2 for i in range(n))
        assert lhs == 2 * sum(P[m] - T[m] for m in range(n))                   # global_L2_rigidity_identity
        for k in range(n + 1):
            sq = sum(x * x for x in p[:k]) - sum((i + 1) ** 2 for i in range(k))
            if sq <= 2 * n * (P[k] - T[k]):                                    # hsq_bound (holds for permutations)
                hyp_ok += 1
                lk = sum((p[i] - (i + 1)) ** 2 for i in range(k))
                assert lk <= 2 * sum(P[m] - T[m] for m in range(k)) + 2 * (n - k) * (P[k] - T[k])
            else:
                raise AssertionError("hsq_bound fails for a permutation prefix")
        perms += 1
    # prefix_L2_exact_identity for arbitrary integer sequences
    for _ in range(500):
        k = rng.randint(0, 30)
        pi = [rng.randint(-50, 50) for _ in range(k)]
        P = prefix(pi)
        T = [m * (m + 1) // 2 for m in range(k + 1)]
        lhs = sum((pi[i] - (i + 1)) ** 2 for i in range(k))
        rhs = (sum(x * x for x in pi) - sum((i + 1) ** 2 for i in range(k))) \
            + 2 * sum(P[m] - T[m] for m in range(k)) - 2 * k * (P[k] - T[k])
        assert lhs == rhs
    summary("identity on all permutations of n <= 7 and 300 random ones up to n = 70 (%d permutations);" % perms)
    summary("hsq_bound held on all %d prefixes, and the local bound with it; exact prefix identity on 500 integer"
            " sequences" % hyp_ok)


# ======================================================================================================
# Section 4: erdos34_unified_L1.lean
# ======================================================================================================

def section_unified():
    header(4, "erdos34_unified_L1.lean", "exact L1 identity, L-infinity duality, L2 floors, zero gap")
    text = lean_text("erdos34_unified_L1.lean")
    assert "namespace Erdos34Unified" in text
    rng = random.Random(34004)
    cases = 0
    samples = []
    for _ in range(150):                                   # multiplicities of real run sums, targets 1..T
        n = rng.randint(2, 40)
        p = list(range(1, n + 1))
        rng.shuffle(p)
        r = run_sum_multiplicity(p)[1:]
        samples.append(r)
    for _ in range(300):                                   # random multiplicity vectors with sum M
        M = rng.randint(1, 60)
        r = [0] * M
        for _ in range(M):
            r[rng.randrange(M)] += 1
        samples.append(r)
        samples.append([rng.randint(0, 2) for _ in range(M)])
    for r in samples:
        M = len(r)
        if sum(r) != M:
            continue
        S = sum(1 for x in r if x >= 1)
        assert 2 * (M - S) == sum(abs(x - 1) for x in r)                      # exact_L1_identity
        D = rng.randint(0, 100)
        lam = [rng.randint(0, D) for _ in range(M)]
        assert D * S <= sum(lam) + D * M - sum(l * x for l, x in zip(lam, r))  # agent08_from_Linf_duality
        assert 3 * M - sum(x * x for x in r) <= 2 * S                          # integer_L2_lower_bound
        phi = sum((2 * l - D) * (x - 1) for l, x in zip(lam, r))
        assert phi <= 2 * D * (M - S) <= D * sum((x - 1) ** 2 for x in r)      # unified_L1_sandwich
        if all(x <= 2 for x in r):
            lam2 = [D if x >= 2 else 0 for x in r]
            a = sum((2 * l - D) * (x - 1) for l, x in zip(lam2, r))
            assert a == 2 * D * (M - S) == D * sum((x - 1) ** 2 for x in r)  # unified_sandwich_zero_gap
            assert 3 * M - sum(x * x for x in r) == 2 * S
        cases += 1
    for k in range(-6, 12):
        for r in range(0, 60):
            assert (2 * k + 1) * r - r * r <= k * (k + 1) * (1 if r >= 1 else 0)
        if k >= 0:
            assert (2 * k + 1) * k - k * k == k * (k + 1) == (2 * k + 1) * (k + 1) - (k + 1) ** 2
    for _ in range(2000):
        L = rng.randint(0, 20)
        k = rng.randint(-5, 5)
        r = [rng.randint(-10, 10) for _ in range(L)]
        m = sum(x - k for x in r)
        assert L * m * (L - m) <= L * L * sum((x - k) ** 2 for x in r) - 2 * L * m * m + L * m * m
    summary("%d multiplicity vectors (150 from real permutations): L1 identity, duality, sandwich, zero gap;" % cases)
    summary("k-level quadratic bound with equality at r = k, k+1; rounding variance floor on 2000 cases")


# ======================================================================================================
# Section 5: erdos34_secant_soundness.lean
# ======================================================================================================

def magic_poly():
    S, u = PS, PU
    return 20 * S ** 5 + 24 * u * S ** 4 - 5 * (4 * u ** 3 * S ** 2 - 3 * u * S ** 4) \
        + (16 * u ** 5 - 20 * u ** 3 * S ** 2 + 5 * u * S ** 4)


def neg_u(poly):
    return Poly({(a, b): v * (-1) ** b for (a, b), v in poly.c.items()})


def kernel_range_on_grid(poly, deg, scale, steps):
    """min and max of poly(S, u) / scale over u in [-S, S], S = steps (exact, at every integer u)."""
    S = steps
    vals = [poly.ev(S, u) for u in range(-S, S + 1)]
    return Fraction(min(vals), scale * S ** deg), Fraction(max(vals), scale * S ** deg)


def section_secant():
    header(5, "erdos34_secant_soundness.lean", "secant/box algebra, Markov-Lukacs, magic kernel in [0, 1]")
    text = lean_text("erdos34_secant_soundness.lean")
    assert "namespace Erdos34Secant" in text
    rng = random.Random(34005)
    for _ in range(3000):
        D = rng.randint(0, 60)
        lam = rng.randint(0, D)
        r = rng.randint(0, 20)
        assert (D if r >= 1 else 0) <= lam + (D - lam) * r                     # indicator_le_linear
        a, C, S, al, be = rng.randint(0, 30), *(rng.randint(-40, 40) for _ in range(4))
        assert -a * (C * C + S * S) <= a * (al * al + be * be) - 2 * a * al * C - 2 * a * be * S
        b = rng.randint(0, 30)
        l, uu = sorted((rng.randint(-40, 40), rng.randint(-40, 40)))
        Cc = rng.randint(l, uu)
        pp, qq = rng.randint(0, 20), rng.randint(0, 20)
        assert b * Cc * Cc <= b * ((l + uu) * Cc - l * uu) + 2 * pp * (uu - Cc) + 2 * qq * (Cc - l)
    # magic kernel: exact polynomial identities, then 0 <= Lambda_A <= 1 on a fine grid
    K = poly_from_expr(def_body(text, "magicKernelNum"))
    assert K == magic_poly() == cosine_series_poly(KERNEL_A_COEFFS)
    sos = 4 * (PS - PU) * ((2 * PU * PU + PU * PS - 2 * PS * PS) ** 2 + (PS * (PU - PS)) ** 2)
    assert 40 * PS ** 5 - K == sos                                             # magic_upper_sos_id
    assert neg_u(K) == 40 * PS ** 5 - K                                        # odd symmetry
    lo, hi = kernel_range_on_grid(K, 5, 40, 20000)
    assert lo >= 0 and hi <= 1 and lo == 0 and hi == 1
    # the magic kernel is an instance of odd_poly_markov_lukacs_unit_interval: D = 20 S^5, 2P = K - D,
    # D - 2P = (S - u) Q1 with Q1 = 4 (sum of two squares) >= 0, Q2 = 0
    assert neg_u(K - 20 * PS ** 5) == -(K - 20 * PS ** 5)
    # abel_majorization_bound
    for _ in range(2000):
        n = rng.randint(0, 12)
        c = sorted((rng.randint(-20, 20) for _ in range(n + 1)), reverse=True)
        w = [rng.randint(-10, 10) for _ in range(n + 1)]
        m = list(w)
        for _ in range(rng.randint(0, 5)):          # move mass to later indices keeps the majorization
            i, j = sorted(rng.sample(range(n + 1), 2)) if n >= 1 else (0, 0)
            d = rng.randint(0, 5)
            m[i] -= d
            m[j] += d
        pm, pw = prefix(m), prefix(w)
        if all(pm[k + 1] <= pw[k + 1] for k in range(n)) and pm[n + 1] == pw[n + 1]:
            assert sum(ci * mi for ci, mi in zip(c, m)) <= sum(ci * wi for ci, wi in zip(c, w))
    summary("indicator, PSD completion and secant-box steps on 3000 random cases each; Abel majorization")
    summary("magic kernel: SOS identity and odd symmetry exact as polynomials; 0 <= Lambda_A <= 1 at all 40001 grid"
            " points (touches 0 and 1 at u = -S, S)")



# ======================================================================================================
# Section 6: erdos34_strict_upper.lean
# ======================================================================================================

KERNEL_A_COEFFS = [20, 24, 0, -5, 0, 1]                      # Lambda_A = sum a_m cos(m w s) / 40
KERNEL_B_COEFFS = [5000, 6151, 0, -1552, 0, 517, 0, -137, 0, 20]   # Lambda_B = sum a_m cos(m w s) / 10^4


def cosine_series_poly(coeffs):
    """S^d * sum_m a_m T_m(u / S), d = len(coeffs) - 1: the homogenised numerator of sum_m a_m cos(m x)."""
    d = len(coeffs) - 1
    return sum((a * cheb(m, PU, PS) * PS ** (d - m) for m, a in enumerate(coeffs)), Poly())


def bern_vectors(text, theorem_prefix):
    """The (coefficients, v1, v2, scale) of each `theorem_prefix_k` Bernstein identity in the file."""
    out = []
    pat = re.compile(r"theorem " + theorem_prefix + r"(\d) \(S u : Int\) :\s*(.*?)=\s*bern9 ([-\d ]+?)\s*\((.*?)\) \((.*?)\) :=",
                     re.S)
    for m in pat.finditer(text):
        lhs = " ".join(m.group(2).split())
        cs = [int(x) for x in m.group(3).split()]
        out.append((int(m.group(1)), lhs, cs, m.group(4).strip(), m.group(5).strip()))
    return out


def lin_poly(expr):
    """A linear form in u and S such as `4 * u - 2 * S`, `u + S`, `-u`, `S - 2 * u`."""
    e = expr.replace(" ", "")
    if e.startswith("-"):
        e = "0" + e
    res = Poly()
    for sign, term in re.findall(r"([+-]?)([^+-]+)", e):
        k = -1 if sign == "-" else 1
        if "*" in term:
            a, v = term.split("*")
            k *= int(a)
        else:
            v = term
        if v == "0":
            continue
        res = res + k * (PU if v == "u" else PS if v == "S" else Poly.const(int(v)))
    return res


def check_bernstein_pieces(text, prefix_name, K, D, shift):
    """Each identity `scale * (D * S^9 - K) [- shift S^9] = bern9(c, v1, v2)`: exact as polynomials, c >= 0,
    and the pieces v1, v2 >= 0 cover u in [-S, S] (checked at the interval ends)."""
    pieces = bern_vectors(text, prefix_name)
    assert len(pieces) == 4
    seen = []
    assert [pc[0] for pc in pieces] == [1, 2, 3, 4]
    for k, lhs, cs, v1s, v2s in pieces:
        base = ("48 * (%d * S ^ 9 - kernelBNum S u) - %d * S ^ 9" % (D, shift)) if shift \
            else ("%d * S ^ 9 - kernelBNum S u" % D)
        if lhs == base:
            scale = 1
        else:
            mm = re.fullmatch(r"(\d+) \* \((.*)\)", lhs)
            assert mm and mm.group(2) == base, lhs
            scale = int(mm.group(1))
        inner = (48 * (D * PS ** 9 - K) - shift * PS ** 9) if shift else (D * PS ** 9 - K)
        target = scale * inner
        v1, v2 = lin_poly(v1s), lin_poly(v2s)
        assert bern9(cs, v1, v2) == target, (prefix_name, k)
        assert all(c >= 0 for c in cs)
        seen.append((v1, v2))
    # the four pieces: u in [-S,0], [0,S/2], [S/2,3S/4], [3S/4,S]; on each, both forms are >= 0
    ends = [(-1, 0), (0, Fraction(1, 2)), (Fraction(1, 2), Fraction(3, 4)), (Fraction(3, 4), 1)]
    for (v1, v2), (a, b) in zip(seen, ends):
        for x in (a, b):
            assert v1.ev(1, x) >= 0 and v2.ev(1, x) >= 0
    return pieces


def min_margin_B(K, steps):
    S = steps
    vals = [K.ev(S, u) for u in range(-S, S + 1)]
    return Fraction(min(vals), 10000 * S ** 9), Fraction(max(vals), 10000 * S ** 9)


def section_strict():
    header(6, "erdos34_strict_upper.lean", "Lambda_B margin 7/480000, strict slack, staircase bound")
    text = lean_text("erdos34_strict_upper.lean")
    assert "namespace Erdos34Strict" in text
    K = poly_from_expr(def_body(text, "kernelBNum"))
    assert K == cosine_series_poly(KERNEL_B_COEFFS)                            # Theorem B's kernel
    assert neg_u(K) == 10000 * PS ** 9 - K                                      # kernelB_odd_sym
    check_bernstein_pieces(text, "margin_seg", K, 10000, 7)
    lo, hi = min_margin_B(K, 4000)
    m = Fraction(7, 480000)
    assert lo >= m and hi <= 1 - m                                             # kernelB_strict_margin, on a grid
    rng = random.Random(34006)
    # pointwise_strict_slack, strict_kernel_bound and missed_sums_are_charged on real permutations,
    # with lambda = 48 * kernelBNum(S, u_s) for pseudo-random u_s in [-S, S], D = 480000 S^9, mu = 7 S^9
    Sk = 50
    D, mu = 48 * 10000 * Sk ** 9, 7 * Sk ** 9
    perms = 0
    for _ in range(60):
        n = rng.randint(3, 45)
        p = list(range(1, n + 1))
        rng.shuffle(p)
        r = run_sum_multiplicity(p)[1:]
        M = len(r)
        lam = [48 * K.ev(Sk, rng.randint(-Sk, Sk)) for _ in range(M)]
        assert all(mu <= l <= D - mu for l in lam)
        S_ = sum(1 for x in r if x >= 1)
        Kf = sum(l + (D - l) * x for l, x in zip(lam, r))
        for l, x in zip(lam, r):
            assert D * (1 if x >= 1 else 0) + mu * abs(x - 1) <= l + (D - l) * x
        assert (D - 2 * mu) * S_ <= Kf - 2 * mu * M                             # strict_kernel_bound
        assert D * S_ + 2 * mu * (M - S_) <= Kf                                # missed_sums_are_charged
        # stair_kernel_bound with a random staircase under lambda (kernel may touch 0: use mu' = 0)
        J = rng.randint(1, 6)
        th = sorted(rng.randint(0, D) for _ in range(J))
        w = [th[0]] + [th[j] - th[j - 1] for j in range(1, J)]
        Nj = [sum(1 for l in lam if l < th[j]) for j in range(J)]
        lhs = D * S_ + sum(w[j] * ((M - S_) - Nj[j]) for j in range(J)) + mu * (M - S_)
        assert lhs <= Kf
        perms += 1
    for _ in range(3000):                                                      # stair_le
        J = rng.randint(0, 8)
        th = sorted(rng.randint(0, 100) for _ in range(J))
        x = rng.randint(0, 120)
        w = ([th[0]] + [th[j] - th[j - 1] for j in range(1, J)]) if J else []
        tot = sum(w[j] for j in range(J) if th[j] <= x)
        assert tot <= x and (J == 0 or th[-1] > x or tot == th[-1])
    for _ in range(3000):                                                      # strict_improvement
        q = rng.randint(1, 10 ** 6)
        pp = rng.randint(-10 ** 6, (q - 1) // 2)
        Dd = rng.randint(3, 10 ** 6)
        mmu = rng.randint(1, (Dd - 1) // 2)
        assert (pp * Dd - mmu * q) * q < pp * (q * (Dd - 2 * mmu))
    U = Fraction(4379188, 10 ** 7)
    improved = (U - m) / (1 - 2 * m)
    assert improved == Fraction(26274253, 59998250) and improved < Fraction(4379170, 10 ** 7) and improved < U
    summary("kernelBNum is Theorem B's cosine series; four Bernstein margin identities exact as polynomials, all")
    summary("coefficients >= 0; on a 8001-point grid Lambda_B lies in [%.7f, %.7f] (margin 7/480000 = %.7f)"
            % (float(lo), float(hi), float(m)))
    summary("strict slack, strict kernel bound, missed-sum charge and staircase bound on %d real permutations;" % perms)
    summary("(U - m)/(1 - 2m) = 26274253/59998250 = %.9f < 0.4379170 (exact)" % float(improved))


# ======================================================================================================
# Section 7: erdos34_parity_kantorovich_soundness.lean
# ======================================================================================================

def section_parity():
    header(7, "erdos34_parity_kantorovich_soundness.lean", "parity-split linear bound, finite Kantorovich dual,"
           " envelope convexity")
    text = lean_text("erdos34_parity_kantorovich_soundness.lean")
    assert "namespace Erdos34ParityKantorovich" in text
    rng = random.Random(34007)
    for _ in range(3000):
        D = rng.randint(0, 50)
        lE, lO = rng.randint(0, D), rng.randint(0, D)
        rE, rO = rng.randint(0, 9), rng.randint(0, 9)
        assert (D if rE >= 1 else 0) + (D if rO >= 1 else 0) <= lE + (D - lE) * rE + lO + (D - lO) * rO
        lP, lM = rng.randint(-30, 30), rng.randint(-30, 30)
        assert (lP + lM) * rE + (lP - lM) * rO == lP * (rE + rO) + lM * (rE - rO)
        sg = rng.choice((-1, 0, 1))
        psi, gam = rng.randint(-40, 40), rng.randint(-40, 40)
        assert sg * psi <= gam * sg + abs(psi - gam)                           # general_D_abs_bound
        a0, g = rng.randint(0, 20), rng.randint(-20, 0)
        D0 = rng.randint(0, 30)
        D1 = rng.randint(D0, 60)
        assert -a0 * D1 * D1 + 2 * g * D1 <= -a0 * D0 * D0 + 2 * g * D0           # general_D_monotone
    # kantorovich_finite_n_list_bound on random step lists, including the parity classes of real permutations
    kc = 0
    for _ in range(400):
        bins = list(range(rng.randint(1, 8)))
        PhiE = [rng.randint(-50, 50) for _ in bins]
        PhiO = [rng.randint(-50, 50) for _ in bins]
        phi = [rng.randint(-10, 10) for _ in bins]
        n = rng.randint(1, 30)
        p = list(range(1, n + 1))
        rng.shuffle(p)
        P = prefix(p)
        steps = [(P[i] % 2 == 0, p[i], rng.choice(bins)) for i in range(n)]
        pay = sum(PhiE[b] if ev else PhiO[b] for ev, g, b in steps)
        work = sum(g * phi[b] for ev, g, b in steps)
        surplus = sum(max((PhiE[r] if ev else PhiO[r]) - g * phi[r] for r in bins) for ev, g, b in steps)
        assert pay <= work + surplus
        kc += 1
    # max_affine_secant_upper, and the trapezoid rule over any partition bounds the exact integral of the envelope
    tc = 0
    for _ in range(300):
        lines = [(rng.randint(-20, 20), rng.randint(-20, 20)) for _ in range(rng.randint(1, 6))]

        def h(x):
            return max(b + s * x for s, b in lines)
        for _ in range(10):
            a, b = sorted(Fraction(rng.randint(-50, 50), rng.randint(1, 9)) for _ in range(2))
            gx = a + (b - a) * Fraction(rng.randint(0, 20), 20)
            assert (b - a) * h(gx) <= (b - gx) * h(a) + (gx - a) * h(b)
        # exact integral over [0, 1]: breakpoints of the envelope
        pts = {Fraction(0), Fraction(1)}
        for i in range(len(lines)):
            for j in range(i + 1, len(lines)):
                (s1, b1), (s2, b2) = lines[i], lines[j]
                if s1 != s2:
                    x = Fraction(b2 - b1, s1 - s2)
                    if 0 < x < 1:
                        pts.add(x)
        xs = sorted(pts)
        exact = sum((xs[k + 1] - xs[k]) * (h(xs[k]) + h(xs[k + 1])) / 2 for k in range(len(xs) - 1))
        grid = sorted({Fraction(0), Fraction(1)} | {Fraction(rng.randint(1, 99), 100) for _ in range(rng.randint(0, 6))})
        trap = sum((grid[k + 1] - grid[k]) * (h(grid[k]) + h(grid[k + 1])) / 2 for k in range(len(grid) - 1))
        assert trap >= exact
        tc += 1
    summary("parity-split indicator bound, plus/minus split, |f_-| bound, D-monotonicity on 3000 cases each;")
    summary("finite-n Kantorovich dual on %d step lists from real permutations; envelope secant bound and"
            " trapezoid >= exact integral on %d envelopes" % (kc, tc))



# ======================================================================================================
# Sections 8-9: erdos34_upper_cert_verified.lean and erdos34_upper_cert_tight_04379032.lean
# ======================================================================================================

def defs_dict(text):
    """name -> body text of every top-level `def` (one linear pass)."""
    out = {}
    for m in re.finditer(r"(?:^|\n)(?:private |noncomputable )*def ([A-Za-z_][A-Za-z0-9_.']*)\b[^\n]*?:=", text):
        start = m.end()
        m2 = _DEF_END.search(text, start)
        out[m.group(1)] = text[start:(m2.start() if m2 else len(text))]
    return out


def parse_text(s):
    return Parser(tokenize(s)).expr()


def nat_def(defs, name):
    return int(defs[name].strip())


def poly_from_expr(expr):
    e = " ".join(expr.split())
    assert re.fullmatch(r"[0-9Su*+\-^() ]+", e), e
    return eval(e.replace("^", "**"), {"__builtins__": {}}, {"S": PS, "u": PU})


# --- independent high-precision cos / sin of pi * p / q (fixed point, 2^-256) ---
_FP = 256
_ONE = 1 << _FP


def _atan_inv(k):
    x = _ONE // k
    tot, term, n, sign, k2 = x, x, 1, 1, k * k
    while term:
        term //= k2
        n += 2
        sign = -sign
        tot += sign * (term // n)
    return tot


_PI_FP = 4 * (4 * _atan_inv(5) - _atan_inv(239))


def cos_sin_pi_frac(p, q):
    """(cos, sin) of pi * p / q as fixed-point integers (error well below 2^-200)."""
    p %= 2 * q
    x = _PI_FP * p // q
    c = s = 0
    term = _ONE
    k = 0
    while term:
        if k % 4 == 0:
            c += term
        elif k % 4 == 1:
            s += term
        elif k % 4 == 2:
            c -= term
        else:
            s -= term
        k += 1
        term = term * x // (_ONE * k)
    return c, s


def within_one(entry, ST, val_fp):
    """|entry - ST * (1 + val)| <= 1, with val given in fixed point (tolerance 2^-150)."""
    exact = ST * (_ONE + val_fp)
    return abs(entry * _ONE - exact) <= _ONE + (_ONE >> 150)


# --- the file's trig trees ---
def trig_leaves(tree):
    if tree[0] == "app" and tree[1] == ".leaf":
        return [tree[2]]
    assert tree[0] == "app" and tree[1] == ".node"
    return trig_leaves(tree[2][0]) + trig_leaves(tree[2][1])


def drop_left(tree, k):
    while k > 0 and tree[1] == ".node":
        tree = tree[2][0]
        k -= 1
    return tree


# --- the file's certificate checker, transcribed from its Section 4 (re-evaluation, not independent) ---
D_FIN = 10 ** 10
PHI_SENTINEL = 10 ** 17


def cdiv(a, b):
    return (a + b - 1) // b


def eval_phi(t, y):
    while t[1] == ".node":
        tmid, l, r = t[2]
        t = l if y <= tmid else r
    tlo, philo, slope = t[2]
    return philo + slope * max(0, y - tlo)


def eval_phi_full(t0, tmax, phi, y):
    if y <= t0:
        return 0
    if y <= tmax:
        return eval_phi(phi, y)
    return PHI_SENTINEL


def check_phi_aux(lo, hi, cur, mins, dual, t, C):
    if t[1] == ".leaf":
        tlo, philo, sl = t[2]
        if lo == tlo and lo < hi and cur == philo and mins <= sl:
            dt = hi - lo
            return cur + sl * dt, sl, dual + cdiv(dt * C["S_SL"] * D_FIN, 2 * C["S_K"] * sl)
        return None
    tmid, l, r = t[2]
    if lo < tmid < hi:
        res = check_phi_aux(lo, tmid, cur, mins, dual, l, C)
        if res is None:
            return None
        return check_phi_aux(tmid, hi, res[0], res[1], res[2], r, C)
    return None


def sum_interior(cps, cns, sps, sns, biasP, biasN, t0, tmax, phi, leaves):
    tot = 0
    for lf in leaves:
        cs, ss = lf[1::2], lf[2::2]
        ep = sum(a * b for a, b in zip(cps, cs))
        en = sum(a * b for a, b in zip(cns, cs))
        op = sum(a * b for a, b in zip(sps, ss))
        on = sum(a * b for a, b in zip(sns, ss))
        yp = (max(0, (biasP + ep + op) - (en + on)) + 33554431) // 33554432
        yn = (max(0, (biasN + ep + on) - (en + op)) + 33554431) // 33554432
        tot += eval_phi_full(t0, tmax, phi, yp) + eval_phi_full(t0, tmax, phi, yn)
    return tot


def eval_riesz(K, coefs, rs, kerr, droplv, biasP, biasN, ycen, t0, tmax, phi):
    """evalRieszA / evalRieszB. coefs = [(cp, cn, sp, sn) per mode]."""
    C = K["C"]
    for (cp, cn, sp, sn), r in zip(coefs, rs):
        if (cp - cn) ** 2 + (sp - sn) ** 2 > r * r:
            return None
    res = check_phi_aux(t0, tmax, 0, 1, 0, phi, C)
    if res is None:
        return None
    dual = res[2]
    n = K["dropToN"](droplv)
    summ2r = sum(m * m * r for m, r in zip(K["modes"], rs))
    t1 = cdiv(4 * C["PI_HI"] ** 2 * K["lDen"] ** 2 * summ2r, 32 * n * n * K["lNum"] ** 2 * C["PI_SCALE"] ** 2)
    l1k = sum(sum(c) for c in coefs)
    t2 = cdiv(l1k, C["S_T"])
    t3 = cdiv(kerr * C["S_K"], D_FIN)
    dy = t1 + t2 + t3
    skc = sum(cp - cn for cp, cn, sp, sn in coefs)
    sks = sum(sp - sn for cp, cn, sp, sn in coefs)
    base = (C["BASE_SHIFT"] * C["S_K"] + dy) * C["S_T"]
    if biasP < base - (skc + sks) * C["S_T"] or biasN < base - (skc - sks) * C["S_T"]:
        return None
    if ycen < C["BASE_SHIFT"] * C["S_K"] + dy + skc or C["BASE_SHIFT"] * C["S_K"] + dy < 2 * l1k:
        return None
    cps, cns = [c[0] for c in coefs], [c[1] for c in coefs]
    sps, sns = [c[2] for c in coefs], [c[3] for c in coefs]
    sint = sum_interior(cps, cns, sps, sns, biasP, biasN, t0, tmax, phi, K["interior"][droplv])
    send = sum_interior(cps, cns, sps, sns, biasP, biasN, t0, tmax, phi, K["end"])
    sctr = eval_phi_full(t0, tmax, phi, ycen)
    sw = 2 * sctr + 2 * sint + send
    return cdiv(t0 * D_FIN, C["S_K"]) + dual + cdiv(sw * D_FIN, 4 * n * C["S_K"] * C["S_SL"])


def rat_add(a, b):
    return (a[0] * b[1] + b[0] * a[1], a[1] * b[1])


def rat_sub(a, b):
    return (a[0] * b[1] - b[0] * a[1], a[1] * b[1])


def neg_box_const(bnum, bden, iv, lam):
    d = 1000 * 2 ** iv[2]
    sec = (bnum * (-iv[0] * iv[1]), 2 * bden * d * d)
    lag = (lam * iv[1], 10 ** 6 * d) if lam >= 0 else (lam * iv[0], 10 ** 6 * d)
    return rat_add(sec, lag)


def neg_lin_coeff(bnum, bden, iv, lam):
    d = 1000 * 2 ** iv[2]
    return rat_sub((bnum * (iv[0] + iv[1]), 2 * bden * d), (lam, 10 ** 6))


def abs_diff_ceil(a, kint, SK):
    num = a[0] * SK - kint * a[1]
    return cdiv(abs(num) * D_FIN, a[1] * SK)


def iv_split(iv, right):
    lo, hi, p2 = iv
    return (lo + hi, 2 * hi, p2 + 1) if right else (2 * lo, lo + hi, p2 + 1)


def collect(tree, box, leafnames):
    """BTree2D / BTree4D collect: dyadic halving of one coordinate per split."""
    out = []
    stack = [(tree, box)]
    while stack:
        t, b = stack.pop()
        if t[1] == ".leaf":
            out.append((b, t[2][0][1]))
            continue
        dim, l, r = t[2]
        k = {("id", "false"): 0, ("id", "true"): 1}.get(dim, dim if isinstance(dim, int) else None)
        k = min(k, 3)
        if len(b) == 2:
            k = min(k, 1)
        bl = tuple(iv_split(iv, False) if i == k else iv for i, iv in enumerate(b))
        br = tuple(iv_split(iv, True) if i == k else iv for i, iv in enumerate(b))
        stack.append((r, br))
        stack.append((l, bl))
    return out


def boxes_tile(root, boxes):
    def fr(iv):
        return Fraction(iv[0], 1000 * 2 ** iv[2]), Fraction(iv[1], 1000 * 2 ** iv[2])
    rv = 1
    for iv in root:
        a, b = fr(iv)
        rv *= b - a
    tot = 0
    fb = [[fr(iv) for iv in bx] for bx in boxes]
    for bx in fb:
        v = 1
        for a, b in bx:
            assert a < b
            v *= b - a
        tot += v
    for i in range(len(fb)):
        for j in range(i + 1, len(fb)):
            assert any(fb[i][d][1] <= fb[j][d][0] or fb[j][d][1] <= fb[i][d][0] for d in range(len(root)))
    rfr = [fr(iv) for iv in root]
    for bx in fb:
        assert all(rfr[d][0] <= bx[d][0] and bx[d][1] <= rfr[d][1] for d in range(len(root)))
    return tot == rv


def section_upper(num, fname, claim):
    text = lean_text(fname)
    header(num, fname, claim)
    assert "namespace Erdos34Upper" in text
    defs = defs_dict(text)
    C = {k: nat_def(defs, k) for k in ("PI_SCALE", "PI_LO", "PI_HI", "D_TAY", "D_FIN", "S_T", "S_K", "S_SL",
                                        "BASE_SHIFT", "CST_SHIFT", "TARGET_A", "TARGET_B", "INTEG_A_HI", "INTEG_B_HI")}
    assert C["D_FIN"] == D_FIN and C["S_T"] == C["S_K"] == 2 ** 25
    # (a) kernels: exact polynomial identities, Chebyshev form, and 0 <= Lambda <= 1 on a fine grid
    KA = poly_from_expr(defs["magicKernelNum"])
    KB = poly_from_expr(defs["kernelBNum"])
    aA, aB = KERNEL_A_COEFFS, KERNEL_B_COEFFS
    assert KA == cosine_series_poly(aA) and KB == cosine_series_poly(aB)
    assert 40 * PS ** 5 - KA == 4 * (PS - PU) * ((2 * PU * PU + PU * PS - 2 * PS * PS) ** 2 + (PS * (PU - PS)) ** 2)
    assert neg_u(KA) == 40 * PS ** 5 - KA and neg_u(KB) == 10000 * PS ** 9 - KB
    check_bernstein_pieces(text, "kernelB_bern_seg", KB, 10000, 0)
    loA, hiA = kernel_range_on_grid(KA, 5, 40, 4000)
    loB, hiB = kernel_range_on_grid(KB, 9, 10000, 4000)
    assert 0 <= loA and hiA <= 1 and 0 <= loB and hiB <= 1
    # (b) trig tables against an independent high-precision cos / sin
    pA = re.search(r"trigA_tree\.checkAll (\d+) (\d+) (\d+) && trigA_end\.checkAll", text).groups()
    pB = re.search(r"trigB_tree\.checkAll (\d+) (\d+) (\d+) && trigB_end\.checkAll", text).groups()
    lNumA, lDenA, nMaxA = map(int, pA)
    lNumB, lDenB, nMaxB = map(int, pB)
    assert (lNumA, lDenA) == (3, 4) and (lNumB, lDenB) == (19, 25)
    trees = {}
    nent = 0
    for tag, modes, lNum, lDen, nMax in (("A", (1, 3, 5), lNumA, lDenA, nMaxA), ("B", (1, 3, 5, 7, 9), lNumB, lDenB, nMaxB)):
        tree = parse_text(defs["trig%s_tree" % tag])
        end = parse_text(defs["trig%s_end" % tag])
        leaves = trig_leaves(tree)
        endleaf = end[2]
        G = endleaf[0]
        assert sorted(l[0] for l in leaves) == list(range(1, G)) and G == nMax // 2
        for lf in leaves + [endleaf]:
            j = lf[0]
            for k, m in enumerate(modes):
                c, s_ = cos_sin_pi_frac(m * lDen * j, lNum * nMax)
                assert within_one(lf[1 + 2 * k], C["S_T"], c), (tag, j, m)
                assert within_one(lf[2 + 2 * k], C["S_T"], s_), (tag, j, m)
                nent += 2
        interior = {}
        for lv in range(0, 8):
            sub = drop_left(tree, lv)
            js = sorted(l[0] for l in trig_leaves(sub))
            interior[lv] = trig_leaves(sub)
            if js != [k * 2 ** lv for k in range(1, G // 2 ** lv)]:
                interior.pop(lv)
        trees[tag] = dict(interior=interior, end=[endleaf], modes=modes, lNum=lNum, lDen=lDen, G=G)
    # (c) the kernel integrals int_0^(1/2) Lambda, against INTEG_*_HI / 10^10
    integ = {}
    for tag, aDen, aa in (("A", 40, aA), ("B", 10000, aB)):
        m_ = re.search(r"checkIntegUpper (\d+) (\d+) (\d+) (\d+) \[([^\]]*)\] INTEG_%s_HI" % tag, text)
        lNum, lDen, aDen2, a0 = map(int, m_.groups()[:4])
        terms = [tuple(int(x) for x in t.split(",")) for t in re.findall(r"\((\d+, -?\d+)\)", m_.group(5))]
        assert aDen2 == aDen and a0 == aa[0] and terms == [(mm, a) for mm, a in enumerate(aa) if mm and a]
        # I = (1/aDen) (a0/2 + sum_m a_m L sin(pi m / L) / (2 pi m)), L = lNum / lDen, in fixed point
        val = a0 * _ONE // 2
        for mm, a in terms:
            c, s_ = cos_sin_pi_frac(mm * lDen, lNum)
            val += a * lNum * s_ * _ONE // (2 * mm * lDen * _PI_FP)
        Ival = Fraction(val, aDen * _ONE)
        assert Ival * D_FIN <= C["INTEG_%s_HI" % tag]
        integ[tag] = Ival
    # (d) the leaf boxes tile the root box exactly
    def dyad(e):
        return tuple(tuple(anon(iv)) for iv in anon(e))
    rootA = dyad(parse_text(defs["rootBoxA"]))
    rootB = dyad(parse_text(defs["rootBoxB"]))
    treeA = parse_text(defs["treeA"])
    treeB = parse_text(defs["treeB"])
    leavesA = collect(treeA, rootA, None)
    leavesB = collect(treeB, rootB, None)
    assert boxes_tile(rootA, [b for b, _ in leavesA]) and boxes_tile(rootB, [b for b, _ in leavesB])
    # (e) re-evaluate every root and leaf certificate with the file's checker (transcribed)
    def dropfun(name):
        m0 = re.search(r"\ndef " + name + r" : Nat \u2192 Nat\n((?:  \|[^\n]*\n)+)", text)
        body = m0.group(1)
        cases = dict((int(a), int(b)) for a, b in re.findall(r"\|\s*(\d+)\s*=>\s*(\d+)", body))
        dflt = int(re.search(r"\|\s*_\s*=>\s*(\d+)", body).group(1))
        return lambda k: cases.get(k, dflt)
    useB = "dropToNB" if re.search(r"evalRieszB[\s\S]*?let n := dropToNB dropLv", text) else "dropToN"
    KAd = dict(C=C, dropToN=dropfun("dropToN"), modes=(1, 3, 5), lNum=3, lDen=4,
               interior=trees["A"]["interior"], end=trees["A"]["end"])
    KBd = dict(C=C, dropToN=dropfun(useB), modes=(1, 3, 5, 7, 9), lNum=19, lDen=25,
               interior=trees["B"]["interior"], end=trees["B"]["end"])
    nroot = 0
    for name, Kd, nm in (("rootCertsA", KAd, 3), ("rootCertsB", KBd, 5)):
        for e in parse_text(defs[name]):
            f = anon(e)
            coefs = [tuple(f[4 * k:4 * k + 4]) for k in range(nm)]
            rs = f[4 * nm:5 * nm]
            droplv, bd, bP, bN, yc, t0, tmax, phi = f[5 * nm:]
            v = eval_riesz(Kd, coefs, rs, 0, droplv, bP, bN, yc, t0, tmax, phi)
            assert v is not None and v <= bd * (D_FIN // 1000) + C["BASE_SHIFT"] * D_FIN
            nroot += 1
    worst = {}
    for tag, leaves, Kd in (("A", leavesA, KAd), ("B", leavesB, KBd)):
        vals = []
        for box, lname in leaves:
            f = anon(parse_text(defs[lname]))
            if tag == "A":
                al1, be1, al5, be5, lC3, lS3, cst = f[:7]
                coefs = [tuple(f[7 + 4 * k:11 + 4 * k]) for k in range(3)]
                kerr, r1, r3, r5, droplv, bP, bN, yc, t0, tmax, phi = f[19:]
                rs = (r1, r3, r5)
                assert all(iv[0] <= iv[1] for iv in box)
                basepos = (17 * 20 * 10 ** 12 + 24 * (al1 ** 2 + be1 ** 2) + (al5 ** 2 + be5 ** 2), 80 * 10 ** 12)
                cs = rat_add(rat_add(basepos, neg_box_const(5, 40, box[0], lC3)), neg_box_const(5, 40, box[1], lS3))
                kR = [(-24 * al1, 40 * 10 ** 6), (-24 * be1, 40 * 10 ** 6), neg_lin_coeff(5, 40, box[0], lC3),
                      neg_lin_coeff(5, 40, box[1], lS3), (-al5, 40 * 10 ** 6), (-be5, 40 * 10 ** 6)]
            else:
                al1, be1, al5, be5, al9, be9, lC3, lS3, lC7, lS7, cst = f[:11]
                coefs = [tuple(f[11 + 4 * k:15 + 4 * k]) for k in range(5)]
                kerr = f[31]
                rs = tuple(f[32:37])
                droplv, bP, bN, yc, t0, tmax, phi = f[37:]
                assert all(iv[0] <= iv[1] for iv in box)
                basepos = (85000 * 10 ** 12 + 6151 * (al1 ** 2 + be1 ** 2) + 517 * (al5 ** 2 + be5 ** 2)
                           + 20 * (al9 ** 2 + be9 ** 2), 20000 * 10 ** 12)
                n3 = rat_add(neg_box_const(1552, 10000, box[0], lC3), neg_box_const(1552, 10000, box[1], lS3))
                n7 = rat_add(neg_box_const(137, 10000, box[2], lC7), neg_box_const(137, 10000, box[3], lS7))
                cs = rat_add(basepos, rat_add(n3, n7))
                kR = [(-6151 * al1, 10 ** 10), (-6151 * be1, 10 ** 10), neg_lin_coeff(1552, 10000, box[0], lC3),
                      neg_lin_coeff(1552, 10000, box[1], lS3), (-517 * al5, 10 ** 10), (-517 * be5, 10 ** 10),
                      neg_lin_coeff(137, 10000, box[2], lC7), neg_lin_coeff(137, 10000, box[3], lS7),
                      (-20 * al9, 10 ** 10), (-20 * be9, 10 ** 10)]
            assert cs[0] * D_FIN <= cst * cs[1]
            ks = []
            for cp, cn, sp, sn in coefs:
                ks += [cp - cn, sp - sn]
            err = sum(abs_diff_ceil(a, k, C["S_K"]) for a, k in zip(kR, ks))
            assert err <= kerr
            rfin = eval_riesz(Kd, coefs, rs, kerr, droplv, bP, bN, yc, t0, tmax, phi)
            assert rfin is not None
            tot = C["INTEG_%s_HI" % tag] + cst + rfin - (C["BASE_SHIFT"] + C["CST_SHIFT"]) * D_FIN
            assert tot <= C["TARGET_%s" % tag]
            vals.append(tot)
        worst[tag] = max(vals)
    nB = len(leavesB)
    summary("kernels A and B equal their cosine series (Chebyshev form); SOS / four Bernstein identities exact;")
    summary("on a 8001-point grid Lambda_A in [%s, %s], Lambda_B in [%.7f, %.7f]" % (loA, hiA, float(loB), float(hiB)))
    summary("trig tables: %d entries (grid 1/%d for A, 1/%d for B) within 1 unit of 2^25 (1 + cos), 2^25 (1 + sin),"
            % (nent, nMaxA, nMaxB))
    summary("by an independent 256-bit evaluation; int_0^(1/2) Lambda_A = %.10f <= %d/10^10, Lambda_B = %.10f <= %d/10^10"
            % (float(integ["A"]), C["INTEG_A_HI"], float(integ["B"]), C["INTEG_B_HI"]))
    summary("leaf boxes tile the root boxes exactly: %d (2D) and %d (4D); %d root certificates pass;"
            % (len(leavesA), nB, nroot))
    summary("re-evaluated leaf checks (file's checker, transcribed): largest certified value %d/10^10 (A, target"
            " %d/10^10), %d/10^10 (B, target %d/10^10)" % (worst["A"], C["TARGET_A"], worst["B"], C["TARGET_B"]))
    summary("NOT checked: the AnalyticBridge fields (root enclosure, leaf soundness for densities, the limit step);"
            " the headline bounds are conditional on them")
    return worst


def section_upper_verified():
    section_upper(8, "erdos34_upper_cert_verified.lean", "Theorems A (0.4382132) and B (0.4379188), given AnalyticBridge")


def section_upper_tight():
    section_upper(9, "erdos34_upper_cert_tight_04379032.lean", "Theorem B on the 1/1024 grid (0.4379032), given"
                  " AnalyticBridge")



# ======================================================================================================
# Sections 10-12: the three lower-bound certificates
# ======================================================================================================
#
# Each file proves: for every n there is a permutation pi of 1..n (an explicit design) with
#     Den * S(pi) + Lin * n >= Num * n^2.
# The proof lists trapezoids in the plane of (Q, R), the digits of a sum s = K(t) Q + R (0 <= R < K(t));
# each trapezoid carries a profile, a set of residues (Q mod G, R mod G) reached by the profile's witnesses;
# a witness (U, V, delta) writes s = P(pos_V(j)) - P(pos_U(i)) with prefix-sum families U, V that are affine in
# the index.  The count of claimed sums is ~ sum over trapezoids of area * |profile| / G^2.
# This check, independently of the file's checkers:
#   (a) builds the permutation from its definition and checks it is a permutation (several n, tails included);
#   (b) checks every family's closed form against the actual prefix sums of the permutation;
#   (c) recomputes each witness's residue set from the integrality of the solution (i, j) of its 2x2 system
#       (Cramer's rule, prime by prime) and recounts every profile;
#   (d) checks the trapezoids are valid and pairwise disjoint, recomputes the weighted area and the constant;
#   (e) at a real scale t, solves for (i, j) at sampled points of every trapezoid's tiles and checks with the
#       actual prefix sums that the claimed sum is a run sum, that the tile lies inside its trapezoid and R < K;
#   (f) counts the claimed sums at several t, and (where feasible) the exact S(pi), against them.

def flatten_ids(e):
    if isinstance(e, tuple) and e[0] == "id":
        return [e[1]]
    if isinstance(e, tuple) and e[0] in ("concat",):
        return [x for g in e[1] for x in flatten_ids(g)]
    if isinstance(e, tuple) and e[0] == "app" and e[1] == ".chunk":
        return flatten_ids(e[2][0])
    if isinstance(e, tuple) and e[0] == "app" and e[1] == ".node":
        return flatten_ids(e[2][1]) + flatten_ids(e[2][2])
    raise AssertionError(e)


def load_table(defs, name):
    body = defs[name]
    e = parse_text(body)
    if isinstance(e, list):
        return e
    if isinstance(e, tuple) and e[0] == "id" and e[1].endswith(".toList"):
        e = parse_text(defs[e[1][:-len(".toList")]])
    out = []
    for nm in flatten_ids(e):
        out += parse_text(defs[nm])
    return out


def vp(x, p):
    if x == 0:
        return 10 ** 9
    k = 0
    while x % p == 0:
        x //= p
        k += 1
    return k


class LowerFile:
    """Per-file adapter: everything the generic checks need, transcribed from the file's definitions."""

    def __init__(self, fname):
        self.text = lean_text(fname)
        self.defs = defs_dict(self.text)
        self.W = [tuple(anon(w)) for w in load_table(self.defs, "witnessTable")]
        self.Pr = [(e[1][0], e[1][1]) for e in load_table(self.defs, "profileTable")]
        self.Tr = [tuple(anon(e)) for e in load_table(self.defs, "trapTable")]

    def fam_table(self, count):
        body = re.search(r"def famOfId[^\n]*\n((?:  [^\n]*\n)+)", self.text).group(1)
        rows = {}
        for k, tup in re.findall(r"\|\s*(\d+|_)\s*=>\s*(\u27e8[^\u27e9]*\u27e9)", body):
            rows[k] = tuple(anon(parse_text(tup)))
        out = []
        for i in range(count):
            out.append(rows[str(i)] if str(i) in rows else rows["_"])
            assert out[-1][0] == i
        return out


def solver(LF, w, t):
    """The 2x2 system of witness w = (U, V, delta) at scale t: a sum s = K Q + R equals
    famval_V(j) - famval_U(i) when  alpha j - beta i = Q - h0  and  E_V j - E_U i = R - l0."""
    U, V = LF.fam(w[0]), LF.fam(w[1])
    dl = w[2]
    kap = LF.kappa
    assert U[5] % kap == 0 and V[5] % kap == 0
    al, be = V[5] // kap, U[5] // kap
    EV, EU = V[6], U[6]
    det = be * EV - al * EU
    assert det != 0
    K = LF.K(t)
    num = (V[2] - U[2]) * LF.Xsq(t)
    assert num % K == 0
    h0 = dl + num // K
    l0 = (LF.famval(V, t, 0) - LF.famval(U, t, 0)) - K * h0
    return al, be, EV, EU, det, h0, l0


def hit_sets(LF, w, t):
    """For witness w at scale t: the residue sets H2, H3, H5 on (Z/G2)^2, (Z/3)^2, (Z/5)^2 where the solution
    (i, j) of its system is integral (None = every pair)."""
    al, be, EV, EU, det, h0, l0 = sol = solver(LF, w, t)
    d = abs(det)
    x = d
    for pr in (2, 3, 5):
        while x % pr == 0:
            x //= pr
    assert x == 1, ("det has a prime factor other than 2, 3, 5", w)
    out = {}
    for pr, Gp in ((2, LF.G2), (3, 3), (5, 5)):
        e = vp(d, pr)
        if e == 0:
            out[pr] = None
            continue
        v = min(vp(al, pr), vp(EV, pr), vp(be, pr), vp(EU, pr), e)
        assert Gp % pr ** (e - v) == 0, ("residues mod G do not determine integrality", w)
        md = pr ** e
        H = set()
        for a in range(Gp):
            for b in range(Gp):
                hq, lr = a - h0, b - l0
                if (al * lr - EV * hq) % md == 0 and (be * lr - EU * hq) % md == 0:
                    H.add((a, b))
        out[pr] = frozenset(H)
    return out, sol


def profile_masks(LF, t):
    """Per witness: (set of 2-part cells hit, 225-bit mask over the (3-part, 5-part) cells hit)."""
    G2 = LF.G2
    res = []
    for w in LF.W:
        H, _ = hit_sets(LF, w, t)
        c2 = set(range(G2 * G2)) if H[2] is None else {a * G2 + b for a, b in H[2]}
        i3 = set(range(9)) if H[3] is None else {3 * a + b for a, b in H[3]}
        i5 = set(range(25)) if H[5] is None else {5 * a + b for a, b in H[5]}
        mask = 0
        for a in i3:
            for b in i5:
                mask |= 1 << (25 * a + b)
        res.append((frozenset(c2), mask, H))
    return res


def profile_count(masks, wids, G2):
    cell = [0] * (G2 * G2)
    for wi in wids:
        c2, m225 = masks[wi][0], masks[wi][1]
        for c in c2:
            cell[c] |= m225
    return sum(bin(m).count("1") for m in cell)


def residue_hit(LF, masks, wids, q0, r0):
    """First witness of the profile whose residue sets contain (q0, r0) mod G, or None."""
    G2 = LF.G2
    c = (q0 % G2) * G2 + (r0 % G2)
    bit = 1 << (25 * (3 * (q0 % 3) + r0 % 3) + 5 * (q0 % 5) + r0 % 5)
    for wi in wids:
        if c in masks[wi][0] and masks[wi][1] & bit:
            return wi
    return None


def trap_columns(LF, T, t):
    """The file's tile list of trapezoid T at scale t (trapTiles), as columns (u, v0, v1): tiles (u, v), v0 <= v < v1."""
    x0, x1, y0l, y1l, y0h, y1h, _ = T
    dx = x1 - x0
    S, a_lo, a_hi = LF.tile, LF.tile_lo_margin, LF.tile_hi_margin

    def lo_num(qs):
        return y0l * dx * t + (y1l - y0l) * (qs - x0 * t)

    def hi_num(qs):
        return y0h * dx * t + (y1h - y0h) * (qs - x0 * t)
    u0 = (x0 * t + LF.u_lo) // S
    u1 = max(0, x1 * t - LF.u_hi) // S
    cols = []
    for u in range(u0, max(u0, u1)):
        loM = max(lo_num(S * u), lo_num(S * (u + 1)))
        v0 = max(0, (loM + a_lo * dx - 1) // (S * dx))
        hiM = min(hi_num(S * u), hi_num(S * (u + 1)))
        nm = hiM - a_hi * dx
        v1 = 0 if nm <= 0 else nm // (S * dx)
        if v1 > v0:
            cols.append((u, v0, v1))
    return cols, lo_num, hi_num


def tile_count(LF, T, t):
    return sum(v1 - v0 for _, v0, v1 in trap_columns(LF, T, t)[0])


def traps_disjoint(Tr):
    order = sorted(range(len(Tr)), key=lambda k: Tr[k][0])
    pairs = 0
    for ai in range(len(order)):
        a = Tr[order[ai]]
        for bi in range(ai + 1, len(order)):
            b = Tr[order[bi]]
            if b[0] >= a[1]:
                break
            pairs += 1
            ox0, ox1 = max(a[0], b[0]), min(a[1], b[1])
            dxa, dxb = a[1] - a[0], b[1] - b[0]

            def hi_a(x):
                return Fraction(a[4] * dxa + (a[5] - a[4]) * (x - a[0]), dxa)

            def lo_a(x):
                return Fraction(a[2] * dxa + (a[3] - a[2]) * (x - a[0]), dxa)

            def hi_b(x):
                return Fraction(b[4] * dxb + (b[5] - b[4]) * (x - b[0]), dxb)

            def lo_b(x):
                return Fraction(b[2] * dxb + (b[3] - b[2]) * (x - b[0]), dxb)
            ok = (hi_a(ox0) <= lo_b(ox0) and hi_a(ox1) <= lo_b(ox1)) or (hi_b(ox0) <= lo_a(ox0) and hi_b(ox1) <= lo_a(ox1))
            assert ok, ("overlapping trapezoids", a, b)
    return pairs


def section_lower(num, LF, claim):
    header(num, LF.fname, claim)
    assert LF.namespace in LF.text
    rng = random.Random(34000 + num)
    # (a) the permutation
    for n in LF.perm_ns:
        assert is_perm(LF.perm(n), n), n
    # (b) prefix-sum families against the actual prefix sums
    fam_checks = 0
    for t in LF.fam_ts:
        n = LF.n_of_t(t)
        assert LF.tparam(n) == t
        P = prefix(LF.perm(n))
        for fid in range(LF.nfam):
            f = LF.fam(fid)
            for idx in range(f[7] * t, f[8] * t):
                pos = LF.fampos(f, t, idx)
                assert pos <= n and P[pos] == LF.famval(f, t, idx), (fid, t, idx)
                fam_checks += 1
    # (c) witness residue sets and profile counts, at the reference scale and one more (same residues)
    masks = profile_masks(LF, LF.t_ref)
    masks2 = profile_masks(LF, LF.t_ref2)
    assert [(m[0], m[1]) for m in masks] == [(m[0], m[1]) for m in masks2]
    for target, wids in LF.Pr:
        assert all(0 <= wi < len(LF.W) for wi in wids)
        assert profile_count(masks, wids, LF.G2) == target, (target, wids)
    # (d) trapezoids: valid, pairwise disjoint; weighted area and the constant
    X, Y = LF.box
    for T in LF.Tr:
        x0, x1, y0l, y1l, y0h, y1h, pid = T
        assert x0 < x1 <= X and y0l <= y0h <= Y and y1l <= y1h <= Y and pid < len(LF.Pr)
    pairs = traps_disjoint(LF.Tr)
    area = sum((T[1] - T[0]) * ((T[4] - T[2]) + (T[5] - T[3])) * LF.Pr[T[6]][0] for T in LF.Tr)
    assert area == LF.area_claim
    const = Fraction(area, 2 * LF.G ** 2 * LF.sigma ** 2 * LF.nscale ** 2)
    assert const == Fraction(LF.Num, LF.Den), (const, LF.Num, LF.Den)
    # (e) semantic spot checks at a real scale
    t = LF.t_sem
    n = LF.n_of_t(t)
    P = prefix_q(LF.perm(n))
    K = LF.K(t)
    sols = [solver(LF, w, t) for w in LF.W]
    sem = tiles_seen = traps_with_tiles = ncols = ntiles = 0
    for T in LF.Tr:
        cols, lo_num, hi_num = trap_columns(LF, T, t)
        if not cols:
            continue
        tiles = [(cols[0][0], cols[0][1]), (cols[-1][0], cols[-1][2] - 1),
                 (cols[len(cols) // 2][0], (cols[len(cols) // 2][1] + cols[len(cols) // 2][2]) // 2)]
        traps_with_tiles += 1
        dx = T[1] - T[0]
        sg, G = LF.sigma, LF.G
        for (u, v0, v1) in cols:       # every column of tiles is a rectangle; its 4 corners lie inside T
            for Q in (G * u, G * u + G - 1):
                for R in (G * v0, G * v1 - 1):
                    assert lo_num(sg * Q) < sg * R * dx < hi_num(sg * Q) and x_in(T, t, sg * Q)
                    assert 0 <= R < K
            ncols += 1
            ntiles += v1 - v0
        for (u, v) in tiles:
            tiles_seen += 1
            wids = LF.Pr[T[6]][1]
            for _ in range(3):
                for _try in range(200):
                    q0, r0 = rng.randrange(G), rng.randrange(G)
                    wi = residue_hit(LF, masks, wids, q0, r0)
                    if wi is not None:
                        break
                assert wi is not None
                Q, R = G * u + q0, G * v + r0
                al, be, EV, EU, det, h0, l0 = sols[wi]
                hq, lr = Q - h0, R - l0
                nj, ni = be * lr - EU * hq, al * lr - EV * hq
                assert nj % det == 0 and ni % det == 0
                j, i = nj // det, ni // det
                U, V = LF.fam(LF.W[wi][0]), LF.fam(LF.W[wi][1])
                assert U[7] * t <= i < U[8] * t and V[7] * t <= j < V[8] * t
                pu, pv = LF.fampos(U, t, i), LF.fampos(V, t, j)
                assert pu < pv <= n
                assert P[pv] - P[pu] == K * Q + R
                sem += 1
    # (f) claimed counts at several scales, against the exact S where it is computable
    counts = []
    for tt in LF.count_ts:
        N = sum(tile_count(LF, T, tt) * LF.Pr[T[6]][0] for T in LF.Tr)
        nn = LF.n_of_t(tt)
        assert area * tt * tt <= 2 * LF.G ** 2 * LF.sigma ** 2 * N + len(LF.Tr) * LF.slack * tt
        counts.append((tt, nn, N))
    exact = []
    for nn in LF.exact_ns:
        Sx = distinct_count(LF.perm(nn))
        tt = LF.tparam(nn)
        N = sum(tile_count(LF, T, tt) * LF.Pr[T[6]][0] for T in LF.Tr)
        assert N <= Sx
        assert LF.Den * Sx + LF.Lin * nn >= LF.Num * nn * nn                   # the main statement at this n
        exact.append((nn, Sx, N))
    LF.final_arith()
    summary("design is a permutation at n = %s; %d family values equal the actual prefix sums (t = %s)"
            % (", ".join(map(str, LF.perm_ns)), fam_checks, ", ".join(map(str, LF.fam_ts))))
    summary("%d witnesses: residue sets recomputed from Cramer integrality (same at t = %d and %d); all %d profile"
            " counts match" % (len(LF.W), LF.t_ref, LF.t_ref2, len(LF.Pr)))
    summary("%d trapezoids valid and pairwise disjoint (%d overlapping x-ranges compared); weighted area %d gives"
            % (len(LF.Tr), pairs, area))
    summary("constant exactly %d/%d = %.10f" % (LF.Num, LF.Den, LF.Num / LF.Den))
    summary("at t = %d (n = %d): all %d tiles (%d columns) of %d trapezoids lie strictly inside their trapezoid,"
            " with R < K" % (t, n, ntiles, ncols, traps_with_tiles))
    summary("(so all claimed sums are distinct); %d sampled claimed sums (9 per trapezoid) are actual run sums" % sem)
    summary("P(pos_V) - P(pos_U) of the design, with both indices in their family's range")
    for tt, nn, N in counts:
        summary("claimed sums at t = %d (n = %d): %d, i.e. %.6f n^2 (limit %.6f)" % (tt, nn, N, N / nn ** 2, LF.Num / LF.Den))
    for nn, Sx, N in exact:
        summary("exact S at n = %d: %d = %.6f n^2 >= %d claimed; the main inequality holds there" % (nn, Sx, Sx / nn ** 2, N))
    for line in LF.not_checked:
        summary(line)


def x_in(T, t, qs):
    return T[0] * t <= qs <= T[1] * t



class Lower1371049(LowerFile):
    fname = "erdos34_lower_1371049_3888000.lean"
    namespace = "namespace Erdos34Lower\n"
    Num, Den, Lin = 1371049, 3888000, 12000000000000000
    nscale, G, G2, sigma = 8640, 120, 8, 1
    box = (8640, 4320)
    tile, u_lo, u_hi, tile_lo_margin, tile_hi_margin = 120, 375, 376, 376, 256
    kappa, nfam, slack = 4, 11, 14400 * 200000000000
    area_claim = 758135255040
    perm_ns = (50, 8640, 8640 + 8639, 3 * 8640 + 11)
    fam_ts = (1, 2)
    t_ref, t_ref2, t_sem = 1, 2, 128
    count_ts = (1, 8, 64)
    exact_ns = (8640,)
    not_checked = ["not computed: the exact S at the larger n of the family (S is counted at n = 8640 only)"]

    def __init__(self):
        LowerFile.__init__(self, self.fname)
        assert re.search(r"theorem cert_weighted_area : weightedAreaSum trapTable = %d" % self.area_claim, self.text)
        self.F = self.fam_table(11)

    def tparam(self, n):
        return n // 8640

    def n_of_t(self, t):
        return 8640 * t

    def perm(self, n):
        t = n // 8640
        m = 1080 * t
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
                j, r = q // 4, q % 4
                v0, v1, v2, v3 = 4 * (m - 1 - j) + 3, 4 * m + 4 * j + 1, 4 * j + 1, 4 * m + 4 * (m - 1 - j) + 3
                if j < 540 * t:
                    out.append((v1, v0, v3, v2)[r])
                elif j < 960 * t:
                    out.append((v3, v2, v1, v0)[r])
                else:
                    out.append((v0, v1, v3, v2)[r])
            else:
                out.append(p + 1)
        return out

    def fam(self, fid):
        return self.F[fid]

    def famval(self, f, t, idx):
        m = 1080 * t
        return f[2] * m * m + f[3] * m + f[4] + (f[5] * m + f[6]) * idx

    def fampos(self, f, t, idx):
        return f[9] * 1080 * t + f[10] * idx + f[11]

    def K(self, t):
        return 4 * 1080 * t

    def Xsq(self, t):
        return (1080 * t) ** 2

    def final_arith(self):
        A = self.area_claim
        assert 135 * A == 1371049 * 8640 ** 2 and 135 * (2 * 14400) == 3888000
        assert 135 * (235 * (14400 * 200000000000)) <= 11000000000000000 * 8640
        assert 1371049 * 17280 <= 1000000000000000 and 11000000000000000 + 1000000000000000 <= self.Lin


class Lower492163(LowerFile):
    fname = "erdos34_lower_492163_1393920.lean"
    namespace = "namespace Erdos34LowerTailRev"
    Num, Den, Lin = 492163, 1393920, 21000000000000000
    nscale, G, G2, sigma = 31680, 120, 8, 1
    box = (31680, 15840)
    tile, u_lo, u_hi, tile_lo_margin, tile_hi_margin = 120, 375, 376, 376, 256
    kappa, nfam, slack = 4, 11, 14400 * 2000000000000
    area_claim = 10205491968000
    perm_ns = (100, 31680, 31680 + 31679, 2 * 31680 + 7)
    fam_ts = (1, 2)
    t_ref, t_ref2, t_sem = 1, 2, 16
    count_ts = (1, 8, 64)
    exact_ns = ()
    not_checked = ["not computed: the exact S of the design (n >= 31680 has 5 * 10^8 runs, too many here)"]

    def __init__(self):
        LowerFile.__init__(self, self.fname)
        assert re.search(r"theorem cert_weighted_area : weightedAreaSum trapTable = %d" % self.area_claim, self.text)
        self.F = self.fam_table(11)

    def tparam(self, n):
        return n // 31680

    def n_of_t(self, t):
        return 31680 * t

    def perm(self, n):
        t = n // 31680
        m = 3960 * t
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
                j, r = q // 4, q % 4
                v0, v1, v2, v3 = 4 * (m - 1 - j) + 3, 4 * m + 4 * j + 1, 4 * j + 1, 4 * m + 4 * (m - 1 - j) + 3
                if j < 1980 * t:
                    out.append((v1, v0, v3, v2)[r])
                elif j < 3600 * t:
                    out.append((v3, v2, v1, v0)[r])
                else:
                    kB = 3600 * t + m - 1 - j
                    out.append((v0, v1, 4 * kB + 1, 4 * m + 4 * (m - 1 - kB) + 3)[r])
            else:
                out.append(p + 1)
        return out

    def fam(self, fid):
        return self.F[fid]

    def famval(self, f, t, idx):
        m, m11 = 3960 * t, 360 * t
        return f[2] * m * m + f[3] * m11 + f[4] + (f[5] * m + f[6]) * idx

    def fampos(self, f, t, idx):
        return f[9] * 3960 * t + f[10] * idx + f[11]

    def K(self, t):
        return 4 * 3960 * t

    def Xsq(self, t):
        return (3960 * t) ** 2

    def final_arith(self):
        A = self.area_claim
        assert 242 * A == 5 * 492163 * 31680 ** 2 and 242 * (2 * 14400) == 5 * 1393920
        assert 242 * (366 * (14400 * 2000000000000)) <= 5 * 20000000000000000 * 31680
        assert 492163 * 63360 <= 1000000000000000 and 20000000000000000 + 1000000000000000 <= self.Lin


class LowerT4G8(LowerFile):
    fname = "erdos34_lower_13074379_36864000.lean"
    namespace = "namespace Erdos34LowerT4G8"
    Num, Den, Lin = 13074379, 36864000, 10 ** 18
    nscale, G, G2, sigma = 128, 240, 16, 45
    box = (5760, 2880)
    tile, u_lo, u_hi, tile_lo_margin, tile_hi_margin = 10800, 33839, 33840, 33840, 23040
    kappa, nfam, slack = 64, 37, 57600 * 3000000000000
    area_claim = 1355551614720
    perm_ns = (100, 1152, 1152 + 30719, 31872, 31872 + 500)
    fam_ts = (9, 249)
    t_ref, t_ref2, t_sem = 9, 249, 9609
    count_ts = (249, 2409, 24009)
    exact_ns = (1152,)
    not_checked = ["not computed: the exact S at n >= 31872 (S is counted at n = 1152 only, t = 9)"]

    def __init__(self):
        LowerFile.__init__(self, self.fname)
        chunks = [int(x) for x in re.findall(r"theorem cert_area_\d+ : weightedAreaSum trapTable_chunk_\d+ = (\d+)",
                                             self.text)]
        assert sum(chunks) == self.area_claim and len(chunks) == 24
        self.cells = [tuple(anon(c)) for c in parse_text(self.defs["cellTable"])]
        inv = [tuple(anon(c)) for c in parse_text(self.defs["invCellTable"])]
        assert len(self.cells) == 32 and len(inv) == 32
        for cid, (fam, h, dr, ori) in enumerate(self.cells):     # cellTableBijective
            assert inv[fam * 8 + h] == (cid // 8, cid % 8, dr, ori)
        assert sorted(f * 8 + h for f, h, _, _ in self.cells) == list(range(32))
        self.F = self.fam_table(5) + [self.cell_fam(c) for c in range(32)]

    def cell_fam(self, cid):
        tr, g = cid // 8, cid % 8
        fam, h, dr, ori = self.cells[cid]
        rho = fam % 2
        idx_t = 2 * (h + 1) if dr == 1 else 2 * h
        idx_c = rho - 2 if dr == 1 else rho
        idx_u = -2 if dr == 1 else 2
        lo_t, lo_c, lo_u = 4 * idx_t, 4 * idx_c + (1 if fam // 2 == 1 else 3), 4 * idx_u
        x_t = 128 - lo_t if ori == 1 else lo_t
        x_c = -lo_c if ori == 1 else lo_c
        x_u = -lo_u if ori == 1 else lo_u
        return (5 + cid, 2, 4096 + 512 * g, 64 + 128 * tr + x_t, x_c, 512, x_u, 0, 1, 64 + 8 * g, 8, 2 * tr + 1)

    def fam_table(self, count):
        body = re.search(r"def famOfId \(fid : Nat\) : FamSpec :=\n  match fid with\n((?:  \|[^\n]*\n)+)", self.text).group(1)
        rows = dict((int(k), tuple(anon(parse_text(tup)))) for k, tup in
                    re.findall(r"\|\s*(\d+)\s*=>\s*(\u27e8[^\u27e9]*\u27e9)", body))
        assert "k + 5 => cellFamSpec k" in body
        return [rows[i] for i in range(count)]

    def tparam(self, n):
        return 0 if n < 1152 else 240 * ((n - 1152) // 30720) + 9

    def n_of_t(self, t):
        assert t % 240 == 9
        return 128 * t

    def perm(self, n):
        t = self.tparam(n)
        m = 16 * t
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
                pair, ob = q // 2, q % 2
                g, rem = pair // (4 * t), pair % (4 * t)
                u, tr = rem // 4, rem % 4
                fam, h, dr, ori = self.cells[tr * 8 + g]
                ab, rho = fam // 2, fam % 2
                u2 = t - 1 - u if dr == 1 else u
                idx = 2 * (h * t + u2) + rho
                lo = 4 * idx + (1 if ab == 1 else 3)
                out.append(lo if ob == ori else 8 * m - lo)
            else:
                out.append(p + 1)
        return out

    def fam(self, fid):
        return self.F[fid]

    def famval(self, f, t, idx):
        return f[2] * t * t + f[3] * t + f[4] + (f[5] * t + f[6]) * idx

    def fampos(self, f, t, idx):
        return f[9] * t + f[10] * idx + f[11]

    def K(self, t):
        return 64 * t

    def Xsq(self, t):
        return t * t

    def final_arith(self):
        A = self.area_claim
        assert A == 103680 * 13074379 and 16384 * (2 * 116640000) == 103680 * 36864000
        assert 116640000 == 45 ** 2 * 240 ** 2
        assert 128 * (2814 * (57600 * 3000000000000)) + A * 61440 <= 103680 * self.Lin
        assert len(self.Tr) == 2814 and len(self.W) == 445 and len(self.Pr) == 1183


def section_lower_1371049():
    section_lower(10, Lower1371049(), "c >= 1371049/3888000 for every n, 3-phase O_4 design (unconditional)")


def section_lower_492163():
    section_lower(11, Lower492163(), "c >= 492163/1393920 for every n, tail-reversed 3-phase O_4 design (unconditional)")


def section_lower_t4g8():
    section_lower(12, LowerT4G8(), "c >= 13074379/36864000 for every n, t4g8 design (unconditional)")



SECTIONS = [section_audit, section_bijection, section_rigidity, section_unified, section_secant, section_strict,
            section_parity, section_upper_verified, section_upper_tight, section_lower_1371049, section_lower_492163,
            section_lower_t4g8]


def main():
    for fn in SECTIONS:
        fn()
    print()
    print("ALL CERTIFICATES CHECKS PASSED.")


if __name__ == "__main__":
    main()

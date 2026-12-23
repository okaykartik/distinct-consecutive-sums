#!/usr/bin/env python3
"""
Stdlib-only companion check for eleven maximum-side lemma files of the research archive (Erdos #34 and the odd
problem 2v + 1), mirrored unchanged as `lean/<Name>.lean`:

  BandsLoss, BoundedDrift, Checkerboard, ClassSplit, ColourCap, CrossingRuns, EOEOddUpper, FlatForm, ForcedPair,
  HiddenColours, PairSumCeiling.

Run from the repository root:  python3 -I checks/max_side_lemmas_1_check.py

Nothing is imported from the archive.  The check is independent of Lean in three ways:
  * The closed arithmetic theorems (`theorem NAME : <closed proposition> := by decide`) are read from
    `lean/<Name>.lean` and every relation in them is evaluated again with Python's exact integers and fractions, with
    Lean's semantics (Nat subtraction truncates, Nat division floors, a Rat leaf makes the whole relation Rat).  The
    number of such theorems per file is asserted, so nothing is skipped silently.
  * The parametric arithmetic lemmas (binders of type Nat or Int and hypotheses) are read the same way and tested on
    every assignment of a small box, or on random assignments with the equality hypotheses solved for one variable;
    every lemma must have satisfying cases, and the conclusion must hold in all of them.
  * The main statements about sequences and permutations are rechecked by brute force: all permutations of small n in
    each hypothesis class, random members of the class at moderate n, and the stored designs (4717, 523, 6277, best1,
    the snake, two snakes, the plain two-step, the odd block in the middle), whose constants and the parts that the
    arithmetic theorems add up are recounted from the builds.

The design builders: the lane designs use the lane coefficients of the archive's `search/design_4717_13824.txt`,
`search/design_523_1536.txt`, `search/design_6277.txt` and `search/stair/best1.txt` (value a*m + b + c*i for lane
(a, b, c), i < m); the snake and two snakes are those of `sequences/check_sequences.py`; the plain two-step (the
stacked two-step even part, `FlatForm.slice_pair`, then the odd block in pairs (k, n - k)) and the odd block in the
middle (S0 | O | rev(S1)) are rebuilt from their definitions in the ledger (FAM-124, FAM-126, FAM-158).  Each build
is checked to be a permutation and reproduces the constant the ledger states.

Limits (also stated in the log):
  * The six escape theorems of BoundedDrift.lean are implications whose hypothesis (a count above a drift-free
    ceiling) holds in none of the tested arrangements; they are exercised only through the drift bounds they are the
    contrapositives of.
  * The band split of Section 1 is rebuilt here (two equal bands of 1..T); it reproduces every part stated for seven
    of the eight designs.  The tent with four steps a side is not rebuilt.
  * Inputs that are counts of other designs or searches (t4g8, the tail-reversed 3-phase O_4, the staircase and tent
    ceilings, the per-class layers of FAM-111 and FAM-112, the 10,270 perfect arrangements, the certified constants of
    the chain) are checked as arithmetic only.
"""

import bisect
import itertools
import os
import random
import re
import sys
import time
from array import array
from fractions import Fraction as F
from functools import lru_cache

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "lean")
T0 = time.time()
RNG = random.Random(20261217)

# =====================================================================================================================
# Shared helpers: prefix sums, distinct run sums, fits on one size class
# =====================================================================================================================


def prefix(p):
    P = [0]
    for x in p:
        P.append(P[-1] + x)
    return P


def S(p):
    """distinct sums of the nonempty runs of p (E34OE.distinctSumCount on positions 0..n-1)"""
    P = prefix(p)
    n = len(p)
    if P[-1] <= 8000000:
        mark = bytearray(P[-1] + 1)
        for i in range(n):
            Pi = P[i]
            for x in P[i + 1:]:
                mark[x - Pi] = 1
        return mark.count(1)
    seen = set()
    for i in range(n):
        Pi = P[i]
        seen.update([x - Pi for x in P[i + 1:]])
    return len(seen)


def fit(vals, ns):
    """c, b, c0 of the quadratic through the first three sizes, and whether the fourth agrees"""
    d = ns[1] - ns[0]
    assert ns[2] - ns[1] == d and ns[3] - ns[2] == d
    c = F(vals[2] - 2 * vals[1] + vals[0], 2 * d * d)
    b = F(vals[1] - vals[0], d) - c * (ns[0] + ns[1])
    c0 = vals[0] - c * ns[0] ** 2 - b * ns[0]
    return c, vals[3] == c * ns[3] ** 2 + b * ns[3] + c0


def is_perm(p):
    return sorted(p) == list(range(1, len(p) + 1))


def lane(blocks, m):
    return [a * m + b + c * i for bl in blocks for i in range(m) for (a, b, c) in bl]


D523 = [((0, 1, 4), (8, -1, -4)), ((0, 3, 4), (8, -3, -4)), ((8, -2, -4), (0, 4, 4)), ((4, -2, -4), (4, 4, 4))]
D4717 = [((16, -7, -8), (0, 3, 8), (8, 5, 8), (8, -1, -8)), ((8, 3, 8), (8, -7, -8), (16, -1, -8), (0, 5, 8)),
         ((16, -2, -8), (0, 4, 8), (16, -6, -8), (0, 8, 8)), ((8, -2, -8), (8, 4, 8), (8, -6, -8), (8, 8, 8))]
D6277 = [((0, 1, 8), (16, -1, -8), (8, 3, 8), (8, -3, -8)), ((0, 3, 8), (16, -3, -8), (0, 7, 8), (16, -7, -8)),
         ((16, -2, -8), (0, 4, 8), (16, -6, -8), (0, 8, 8)), ((8, -2, -8), (8, 4, 8), (8, -6, -8), (8, 8, 8))]
DBEST1 = [((4, -2, -4), (0, 4, 4)), ((8, -2, -4), (4, 4, 4)), ((4, -1, -4), (4, 1, 4), (0, 1, 4), (8, -1, -4))]


def d523(n):
    return lane(D523, n // 8)


def d4717(n):
    return lane(D4717, n // 16)


def d6277(n):
    return lane(D6277, n // 16)


def best1(n):
    return lane(DBEST1, n // 8)


def rev_o1(p):
    """reverse the first quarter of the places (the bucket O1 of sequences/check_sequences.py)"""
    p = list(p)
    q = len(p) // 4
    p[:q] = p[:q][::-1]
    return p


def snake(n):
    out, lo, hi = [], 1, n
    while lo < hi:
        out += [lo, hi]
        lo += 1
        hi -= 1
    if lo == hi:
        out.append(lo)
    return out


def two_snakes(n):
    m = n // 4
    L, R = [], []
    for k in range(m):
        L += [4 * m - 1 - 2 * k, 1 + 2 * k]
        R += [2 + 2 * k, 4 * m - 2 * k]
    return L + R


def two_step_slices(n):
    """the stacked two-step even part: slice j holds the evens of (jW, (j + 1)W], paired (a + W - 2 - 4i, a + 4 + 4i)"""
    W = n // 2
    out = []
    for a in (0, W):
        s = []
        for i in range(W // 4):
            s += [a + W - 2 - 4 * i, a + 4 + 4 * i]
        out.append(s)
    return out


def odd_pairs_rising(n):
    out = []
    for i in range(n // 4):
        out += [1 + 2 * i, n - 1 - 2 * i]
    return out


def plain_two_step(n):
    s0, s1 = two_step_slices(n)
    return s0 + s1 + odd_pairs_rising(n)


def odd_block_middle(n):
    s0, s1 = two_step_slices(n)
    return s0 + odd_pairs_rising(n) + s1[::-1]


def odd_reading(p):
    return [2 * v + 1 for v in p]


def bands(p):
    """T - S split by parity and by two equal bands of 1..T (cut at T // 2) into
    forced odd, forced even, unforced even, unforced odd (forced = targets beyond the runs of that parity in the band,
    unforced = runs there that repeated a sum).  Returns [S, fo, fe, ue, uo]."""
    n = len(p)
    P = prefix(p)
    T = P[-1]
    cut = T // 2
    mark = bytearray(T + 1)
    for i in range(n):
        Pi = P[i]
        for x in P[i + 1:]:
            mark[x - Pi] = 1
    ev = [0]
    for x in P:
        ev.append(ev[-1] + (1 - x % 2))
    re1 = ro1 = tot_e = tot_o = 0
    for i in range(n):
        Pi = P[i]
        J = bisect.bisect_right(P, Pi + cut) - 1
        e_after = ev[n + 1] - ev[i + 1]
        e_low = ev[J + 1] - ev[i + 1]
        same_all = e_after if Pi % 2 == 0 else (n - i) - e_after
        same_lo = e_low if Pi % 2 == 0 else (J - i) - e_low
        re1 += same_lo
        ro1 += (J - i) - same_lo
        tot_e += same_all
        tot_o += (n - i) - same_all
    re2, ro2 = tot_e - re1, tot_o - ro1
    te1, to1 = cut // 2, (cut + 1) // 2
    te2, to2 = T // 2 - te1, (T + 1) // 2 - to1
    de1, do1 = mark[2:cut + 1:2].count(1), mark[1:cut + 1:2].count(1)
    de2 = mark[cut + 1 + ((cut + 1) % 2):T + 1:2].count(1)
    do2 = mark[cut + 1 + (cut % 2):T + 1:2].count(1)
    fo = max(0, to1 - ro1) + max(0, to2 - ro2)
    fe = max(0, te1 - re1) + max(0, te2 - re2)
    ue = min(te1, re1) - de1 + min(te2, re2) - de2
    uo = min(to1, ro1) - do1 + min(to2, ro2) - do2
    Sv = de1 + do1 + de2 + do2
    assert T - Sv == fo + fe + ue + uo
    return [Sv, fo, fe, ue, uo]


def parity_counts(p):
    """[distinct even sums, distinct odd sums]"""
    P = prefix(p)
    T = P[-1]
    mark = bytearray(T + 1)
    for i in range(len(p)):
        Pi = P[i]
        for x in P[i + 1:]:
            mark[x - Pi] = 1
    return [mark[2::2].count(1), mark[1::2].count(1)]


def odd_split(p):
    """FAM-94: on each odd sum s, a(s) runs E>O (even prefix sum first) and b(s) runs O>E.
    Returns [S, 2*pairs, 2*piled, both, odd loss] with pairs = sum C(a,2) + C(b,2), same = sum (a-1)^+ + (b-1)^+,
    piled = pairs - same, both = #{s : a, b > 0}, odd loss = same + both = sum (a + b - 1)^+."""
    n = len(p)
    assert n < 65535
    P = prefix(p)
    T = P[-1]
    A = array("H", bytes(2 * (T + 1)))            # at most n runs end on one sum
    B = array("H", bytes(2 * (T + 1)))
    mark = bytearray(T + 1)
    for i in range(n):
        Pi = P[i]
        if Pi % 2 == 0:
            for x in P[i + 1:]:
                s = x - Pi
                mark[s] = 1
                if x % 2:
                    A[s] += 1
        else:
            for x in P[i + 1:]:
                s = x - Pi
                mark[s] = 1
                if x % 2 == 0:
                    B[s] += 1
    pairs2 = same = both = lost = 0
    for s in range(1, T + 1, 2):
        a, b = A[s], B[s]
        if a or b:
            pairs2 += a * (a - 1) + b * (b - 1)
            same += (a - 1 if a else 0) + (b - 1 if b else 0)
            if a and b:
                both += 1
            lost += a + b - 1
    assert lost == same + both
    return [mark.count(1), pairs2, pairs2 - 2 * same, both, lost]


def class_pairs(p):
    """FAM-94's classes for an arrangement with the odd block first (n/2 places) and the even part after:
    A = E>O inside the block, B = O>E inside it, C1/C2 = O>E from the block into the first/second half of the even
    part.  Returns twice the number of pairs of runs with one odd sum, for every pair of classes."""
    n = len(p)
    half, q3 = n // 2, n // 2 + n // 4
    P = prefix(p)
    T = P[-1]
    cnt = [bytearray(T + 1) for _ in range(4)]
    for i in range(half + 1):
        Pi = P[i]
        for j in range(i + 1, n + 1):
            s = P[j] - Pi
            if s % 2 == 0:
                continue
            if j <= half:
                k = 0 if Pi % 2 == 0 else 1
            else:
                assert Pi % 2 == 1 and P[j] % 2 == 0
                k = 2 if j <= q3 else 3
            assert cnt[k][s] < 255
            cnt[k][s] += 1
    for i in range(half + 1, n + 1):          # inside the even part every run has an even sum
        assert all((P[j] - P[i]) % 2 == 0 for j in range(i + 1, n + 1))
    names = ["A", "B", "C1", "C2"]
    tab = {}
    for x in range(4):
        for y in range(x, 4):
            X, Y = cnt[x], cnt[y]
            if x == y:
                v = sum(c * (c - 1) for c in X if c > 1)
            else:
                v = 2 * sum(a * b for a, b in zip(X, Y) if a and b)
            tab[names[x] + "-" + names[y]] = v
    return tab


def fit_rows(build, ns, f):
    rows = [f(build(n)) for n in ns]
    if isinstance(rows[0], dict):
        out = {}
        for k in rows[0]:
            c, ok = fit([r[k] for r in rows], ns)
            assert ok, ("fourth size", k, ns)
            out[k] = c
        return out
    out = []
    for c in range(len(rows[0])):
        v, ok = fit([r[c] for r in rows], ns)
        assert ok, ("fourth size", c, ns)
        out.append(v)
    return out


# =====================================================================================================================
# Reading Lean statements: a small parser and evaluator with Lean's Nat / Int / Rat semantics
# =====================================================================================================================

TOKRE = re.compile(r"\s*(?:(\d+)|([^\W\d][\w']*)|(≤|≥|≠|↔|→|∧|∨|¬|"
                   r"∣|∃|∀|:=|[-+*/%^()<>=:,]))")
OPS = {"≤": "<=", "≥": ">=", "≠": "!=", "↔": "iff", "→": "->", "∧": "and",
       "∨": "or", "¬": "not", "∣": "dvd", "∃": "exists", "∀": "forall"}
RELS = ("=", "!=", "<", ">", "<=", ">=", "dvd")
ARITH_AFTER = ("+", "-", "*", "/", "%", "^") + RELS


def tokenize(s):
    out, i = [], 0
    s = s.strip()
    while i < len(s):
        m = TOKRE.match(s, i)
        if not m or m.end() == i:
            raise ValueError("cannot read the statement at position %d" % i)
        if m.group(1) is not None:
            out.append(("num", int(m.group(1))))
        elif m.group(2) is not None:
            out.append(("id", m.group(2)))
        else:
            out.append(("op", OPS.get(m.group(3), m.group(3))))
        i = m.end()
        while i < len(s) and s[i].isspace():
            i += 1
    return out


def s2_741(a, b, c):
    t = lambda x, y: max(x - y, 0)
    return t(7, a) * t(7, a) + t(4, b) * t(4, b) + t(1, c) * t(1, c) + a * a + b * b + c * c


def c3_741(a, b, c):
    t = lambda x, y: max(x - y, 0)
    return 2 * (t(7, a) * a + t(4, b) * b + t(1, c) * c)


def cap288_741(a, b, c):
    s2, c3 = s2_741(a, b, c), c3_741(a, b, c)
    return min(s2, 24) + min(max(90 - s2, 0), 48) + min(c3, 24) + min(max(54 - c3, 0), 48)


FUNCS = {"s2_741": (3, s2_741), "c3_741": (3, c3_741), "cap288_741": (3, cap288_741),
         "lv": (2, lambda r, v: 2 ** r * v + (2 ** r - 1))}      # FlatForm.lv: the value v after r splits


class Parser:
    def __init__(self, toks, varnames=()):
        self.t, self.i, self.vars = toks, 0, set(varnames)

    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else ("end", None)

    def take(self, kind=None, val=None):
        k, v = self.peek()
        if (kind and k != kind) or (val is not None and v != val):
            raise ValueError("expected %s %s, found %s %s" % (kind, val, k, v))
        self.i += 1
        return v

    def prop(self):
        a = self.impl()
        if self.peek() == ("op", "iff"):
            self.take()
            return ("iff", a, self.impl())
        return a

    def impl(self):
        a = self.disj()
        if self.peek() == ("op", "->"):
            self.take()
            return ("imp", a, self.impl())
        return a

    def disj(self):
        a = self.conj()
        if self.peek() == ("op", "or"):
            self.take()
            return ("or", a, self.disj())
        return a

    def conj(self):
        a = self.unary()
        if self.peek() == ("op", "and"):
            self.take()
            return ("and", a, self.conj())
        return a

    def unary(self):
        k, v = self.peek()
        if (k, v) == ("op", "not"):
            self.take()
            return ("not", self.unary())
        if (k, v) in (("op", "exists"), ("op", "forall")):
            self.take()
            names = []
            while self.peek()[0] == "id":
                names.append(self.take("id"))
            self.take("op", ",")
            old = set(self.vars)
            self.vars |= set(names)
            body = self.prop()
            self.vars = old
            return (v, names, body)
        return self.rel()

    def rel(self):
        save = self.i
        if self.peek() == ("op", "("):
            try:
                self.take()
                p = self.prop()
                self.take("op", ")")
                if self.peek()[1] not in ARITH_AFTER:
                    return p
            except ValueError:
                pass
            self.i = save
        a = self.add()
        k, v = self.peek()
        if k == "op" and v in RELS:
            self.take()
            return ("rel", v, a, self.add())
        raise ValueError("expected a relation, found %s %s" % (k, v))

    def add(self):
        a = self.mul()
        while self.peek() in (("op", "+"), ("op", "-")):
            o = self.take()
            a = ("bin", o, a, self.mul())
        return a

    def mul(self):
        a = self.neg()
        while self.peek() in (("op", "*"), ("op", "/"), ("op", "%")):
            o = self.take()
            a = ("bin", o, a, self.neg())
        return a

    def neg(self):
        if self.peek() == ("op", "-"):
            self.take()
            return ("neg", self.neg())
        return self.pw()

    def pw(self):
        a = self.atom()
        if self.peek() == ("op", "^"):
            self.take()
            return ("bin", "^", a, self.pw())
        return a

    def atom(self):
        k, v = self.peek()
        if k == "num":
            self.take()
            return ("num", v)
        if (k, v) == ("op", "("):
            self.take()
            e = self.add()
            if self.peek() == ("op", ":"):
                self.take()
                ty = self.take("id")
                self.take("op", ")")
                return ("asc", ty, e)
            self.take("op", ")")
            return e
        if (k, v) == ("id", "if"):
            self.take()
            cond = self.prop()
            self.take("id", "then")
            x = self.add()
            self.take("id", "else")
            return ("ite", cond, x, self.add())
        if k == "id" and v in self.vars:
            self.take()
            return ("var", v)
        if k == "id" and v in FUNCS:
            self.take()
            ar, _ = FUNCS[v]
            return ("app", v, [self.atom() for _ in range(ar)])
        raise ValueError("unexpected token %s %s" % (k, v))


def parse_prop(text, varnames=()):
    p = Parser(tokenize(text), varnames)
    tree = p.prop()
    if p.i != len(p.t):
        raise ValueError("unread tokens")
    return tree


def rel_type(e, vtypes):
    """Lean elaborates a relation in one type: Rat if a Rat leaf occurs, else Int if an Int leaf occurs, else Nat"""
    found = set()

    def walk(x):
        if x[0] == "asc":
            found.add(x[1])
            walk(x[2])
        elif x[0] == "bin":
            walk(x[2])
            walk(x[3])
        elif x[0] == "neg":
            found.add("Int")
            walk(x[1])
        elif x[0] == "app":
            for a in x[2]:
                walk(a)
        elif x[0] == "ite":
            walk(x[2])
            walk(x[3])
        elif x[0] == "var":
            found.add(vtypes.get(x[1], "Nat"))
    walk(e)
    return "Rat" if "Rat" in found else ("Int" if "Int" in found else "Nat")


def emod(a, b):
    return a if b == 0 else a % abs(b)


def ev_arith(e, ty, env, vtypes=None):
    k = e[0]
    if k == "num":
        return F(e[1]) if ty == "Rat" else e[1]
    if k == "var":
        return F(env[e[1]]) if ty == "Rat" else env[e[1]]
    if k == "asc":
        return ev_arith(e[2], ty, env, vtypes)
    if k == "neg":
        return -ev_arith(e[1], ty, env, vtypes)
    if k == "app":
        return FUNCS[e[1]][1](*[ev_arith(a, "Nat", env, vtypes) for a in e[2]])
    if k == "ite":
        return ev_arith(e[2] if truth(e[1], env, vtypes or {}) else e[3], ty, env, vtypes)
    o, a, b = e[1], ev_arith(e[2], ty, env, vtypes), ev_arith(e[3], ty, env, vtypes)
    if o == "+":
        return a + b
    if o == "*":
        return a * b
    if o == "-":
        return max(a - b, 0) if ty == "Nat" else a - b
    if o == "^":
        return a ** int(b)
    if o == "/":
        if b == 0:
            return 0
        if ty == "Rat":
            return F(a) / b
        if ty == "Nat":
            return a // b
        return (a - emod(a, b)) // b
    if o == "%":
        if ty == "Rat":
            raise ValueError("% on Rat")
        return a if b == 0 else (a % b if ty == "Nat" else emod(a, b))
    raise ValueError(o)


EX_BOUND = [120]


def truth(p, env, vtypes, stats=None):
    k = p[0]
    if k == "and":
        return truth(p[1], env, vtypes, stats) and truth(p[2], env, vtypes, stats)
    if k == "or":
        return truth(p[1], env, vtypes, stats) or truth(p[2], env, vtypes, stats)
    if k == "not":
        return not truth(p[1], env, vtypes, stats)
    if k == "imp":
        return (not truth(p[1], env, vtypes, stats)) or truth(p[2], env, vtypes, stats)
    if k == "iff":
        return truth(p[1], env, vtypes, stats) == truth(p[2], env, vtypes, stats)
    if k in ("exists", "forall"):
        names, body = p[1], p[2]
        res = (k == "forall")
        for vals in itertools.product(range(EX_BOUND[0] + 1), repeat=len(names)):
            e2 = dict(env)
            e2.update(zip(names, vals))
            t = truth(body, e2, vtypes, None)
            if k == "exists" and t:
                return True
            if k == "forall" and not t:
                return False
        return res
    _, r, a, b = p
    ty = rel_type(("bin", "+", a, b), vtypes)
    x, y = ev_arith(a, ty, env, vtypes), ev_arith(b, ty, env, vtypes)
    if stats is not None:
        stats[ty] = stats.get(ty, 0) + 1
    if r == "dvd":
        return (y == 0) if x == 0 else (y % x == 0)
    return {"=": x == y, "!=": x != y, "<": x < y, ">": x > y, "<=": x <= y, ">=": x >= y}[r]


def lean_source(name):
    src = open(os.path.join(LEAN, name + ".lean"), encoding="utf8").read()
    src = re.sub(r"/-.*?-/", " ", src, flags=re.S)
    return re.sub(r"--[^\n]*", " ", src)


def theorem_headers(name):
    """{theorem name: (binder groups, conclusion text)} for every theorem of the file"""
    src = lean_source(name)
    out = {}
    for m in re.finditer(r"^theorem\s+([A-Za-z_0-9']+)", src, re.M):
        nm, i = m.group(1), m.end()
        groups, depth, cur = [], 0, None
        while True:
            ch = src[i]
            if depth == 0 and ch in "({[":
                depth, cur = 1, ""
            elif depth > 0:
                if ch in "({[":
                    depth += 1
                elif ch in ")}]":
                    depth -= 1
                if depth == 0:
                    groups.append(cur)
                    cur = None
                else:
                    cur += ch
            elif ch == ":" and src[i + 1] != "=":
                break
            elif not ch.isspace():
                raise ValueError("theorem %s: cannot read the binders" % nm)
            i += 1
        j = i + 1
        ends = [x for x in (src.find(":=", j), src.find("\n  |", j)) if x >= 0]
        out[nm] = (groups, src[j:min(ends)])
    return out


def check_closed(name, expected, hand=()):
    """evaluate every closed theorem of lean/<name>.lean; `hand` lists the closed ones checked separately"""
    heads = theorem_headers(name)
    n_thm = n_rel = 0
    for nm, (groups, concl) in heads.items():
        if groups or nm in hand:
            continue
        stats = {}
        tree = parse_prop(concl)
        assert truth(tree, {}, {}, stats), "%s.%s is false when evaluated" % (name, nm)
        n_thm += 1
        n_rel += sum(stats.values())
    assert n_thm == expected, "%s: %d closed arithmetic theorems read, %d expected" % (name, n_thm, expected)
    return n_thm, n_rel


def box_values(vtypes, R):
    return [range(-R, R + 1) if vtypes[v] == "Int" else range(R + 1) for v in vtypes]


def check_param(name, thm, R=None, samples=2000, ex_bound=120, need=1):
    """test a parametric arithmetic lemma on a box of small values (all of them if few enough, else random ones with
    each failing equality hypothesis solved for one of its variables); returns the number of satisfying cases"""
    groups, concl = theorem_headers(name)[thm]
    vtypes, hyps = {}, []
    for g in groups:
        left, ty = g.split(":", 1)
        ty = ty.strip()
        if ty in ("Nat", "Int"):
            for v in left.split():
                vtypes[v] = ty
        else:
            hyps.append(ty)
    hyp_trees = [parse_prop(h, vtypes) for h in hyps]
    goal = parse_prop(concl, vtypes)
    names = list(vtypes)
    if R is None:
        if "Int" in vtypes.values():
            R = {0: 0, 1: 300, 2: 40, 3: 14, 4: 8, 5: 5, 6: 4}.get(len(names), 3)
        else:
            R = {0: 0, 1: 300, 2: 60, 3: 22, 4: 11, 5: 7}.get(len(names), 4)
    EX_BOUND[0] = ex_bound
    rng = random.Random(name + "." + thm)
    total = 1
    for r in box_values(vtypes, R):
        total *= len(r)
    good = 0

    def run(env):
        if all(truth(h, env, vtypes) for h in hyp_trees):
            assert truth(goal, env, vtypes), "%s.%s fails at %s" % (name, thm, env)
            return 1
        return 0

    if total <= 40000:
        for vals in itertools.product(*box_values(vtypes, R)):
            good += run(dict(zip(names, vals)))
    else:
        for _ in range(samples):
            env = {v: (rng.randint(-R, R) if vtypes[v] == "Int" else rng.randint(0, R)) for v in names}
            pinned = set()
            for h in hyp_trees:
                if h[0] == "rel" and h[1] == "=" and not truth(h, env, vtypes):
                    used = [v for v in names if v not in pinned and ("'var', '%s'" % v) in repr(h)]
                    if not used:
                        continue
                    v = used[-1]
                    rr = range(-2 * R, 2 * R + 1) if vtypes[v] == "Int" else range(0, 4 * R + 1)
                    for x in rr:
                        env[v] = x
                        if truth(h, env, vtypes):
                            pinned.add(v)
                            break
            good += run(env)
    assert good >= need, "%s.%s: only %d satisfying cases" % (name, thm, good)
    return good


def check_params(name, thms, **kw):
    out = {}
    for t in thms:
        out[t] = check_param(name, t, **(kw.get(t, {})))
    return out


def evaluator_selftest():
    """the evaluator must reject false statements and follow Lean's Nat / Rat semantics"""
    assert truth(parse_prop("7 - 9 = 0"), {}, {})
    assert not truth(parse_prop("(7 : Int) - 9 = 0"), {}, {})
    assert truth(parse_prop("7 / 2 = 3"), {}, {})
    assert truth(parse_prop("(7 : Rat) / 2 = 7 / 2"), {}, {})
    assert not truth(parse_prop("(7 : Rat) / 2 = 3"), {}, {})
    assert not truth(parse_prop("(1 : Rat) / 2 - 4717 / 13824 = 1 / 16 + 1 / 16 + 0 + 468 / 13824"), {}, {})
    assert truth(parse_prop("(1 : Rat) / 2 - 4717 / 13824 = 1 / 16 + 1 / 16 + 0 + 467 / 13824"), {}, {})
    assert not truth(parse_prop("3 * 4 = 12 ∧ 2 + 2 = 5"), {}, {})
    assert truth(parse_prop("(-(4 * b)) % 8 = 4", {"b"}), {"b": 3}, {"b": "Int"})
    assert truth(parse_prop("∃ k, k < 5 ∧ (m0 + k * 12) % 5 = r", {"m0", "r"}), {"m0": 7, "r": 3}, {})
    assert not truth(parse_prop("∃ k, k < 5 ∧ (m0 + k * 10) % 5 = r", {"m0", "r"}), {"m0": 7, "r": 3}, {})


# =====================================================================================================================
# Section 1. BandsLoss.lean
# =====================================================================================================================

RECOUNT = {}


def section_bandsloss():
    print("=== Section 1: BandsLoss.lean (FAM-158, DESIGN) ===")
    nt, nr = check_closed("BandsLoss", 4)
    print("  the 4 theorems (%d relations over Rat) evaluated again exactly: all true" % nr)
    # the parts the arithmetic adds up, recounted from the builds (count c, forced odd, forced even, unforced even,
    # unforced odd, all as n^2 coefficients on one size class with the fourth size agreeing)
    designs = [
        ("4717", d4717, [592, 1168, 1744, 2320], ["4717/13824", "1/16", "1/16", "0", "467/13824"]),
        ("523", d523, [104, 200, 296, 392], ["523/1536", "1/16", "1/16", "0", "53/1536"]),
        ("best1", best1, [240, 1200, 2160, 3120], ["503/1440", "1/16", "3/64", "1/144", "11/320"]),
        ("the plain two-step", plain_two_step, [160, 280, 400, 520], ["1001/2880", "1/16", "3/64", "5/576", "11/320"]),
        ("the odd block in the middle", odd_block_middle, [240, 480, 720, 960],
         ["2141/7200", "3/32", "1/32", "5/96", "23/900"]),
        ("the snake", snake, [96, 104, 112, 120], ["1/4", "5/64", "3/64", "5/64", "3/64"]),
        ("two snakes", two_snakes, [96, 144, 192, 240], ["173/576", "1/16", "1/16", "5/128", "41/1152"]),
    ]
    for nm, build, ns, want in designs:
        for n in ns:
            assert is_perm(build(n)), (nm, n)
        got = fit_rows(build, ns, bands)
        assert got == [F(w) for w in want], (nm, [str(g) for g in got])
        assert F(1, 2) - got[0] == sum(got[1:]), nm
        RECOUNT[nm] = got
        print("  %-28s n = %s: c = %s, parts %s (recounted)" % (nm, ",".join(map(str, ns)), got[0],
                                                               ", ".join(str(x) for x in got[1:])))
    # the comparisons of caps, holes_share, holes_against_staircase, now on the recounted values
    b1, pl, mid = RECOUNT["best1"], RECOUNT["the plain two-step"], RECOUNT["the odd block in the middle"]
    assert F(1, 2) - (b1[1] + b1[2]) == F(25, 64) == F(1, 2) - (pl[1] + pl[2])
    assert F(1, 2) - (mid[1] + mid[2]) == F(3, 8) < F(25, 64)
    assert 100 * b1[3] < 21 * (b1[3] + b1[4]) and 100 * pl[3] < 21 * (pl[3] + pl[4])
    assert 3 * (mid[3] + mid[4]) < 5 * mid[3] and mid[3] == 6 * pl[3]
    print("  caps 25/64 and 3/8, the holes' shares (<21% for the staircases, >60% for the middle) and 5/96 = 6 * 5/576"
          " hold on the recounted parts")
    print("  not rebuilt: the tent with four steps a side (its four parts are evaluated as arithmetic only)")


# =====================================================================================================================
# Section 2. BoundedDrift.lean
# =====================================================================================================================


def max_drift(P, L, stride, m):
    """maxDrift pi L stride m = max over k <= m of (rangeSum pi L (2k) - k * stride), truncated at 0"""
    return max(max(P[L + 2 * k] - P[L] - k * stride, 0) for k in range(m + 1))


def low_drift(P, stride, m):
    return max(max(k * stride - P[2 * k], 0) for k in range(m + 1))


def moment(p, L, off=0):
    return sum((i + 1) * p[off + i] for i in range(L))


QSTATS = {"forward": 0, "reversed": 0, "escape": 0, "margin": None}


def note_margin(key, val, table):
    table[key] = val if table[key] is None else max(table[key], val)


def check_qcolour(p, q, L):
    n = q * L
    K2 = (q - 1) * L
    assert K2 % 2 == 0
    K = K2 // 2
    assert is_perm(p) and len(p) == n
    assert all(p[i] % q == 0 for i in range(L))
    assert all(p[L + 2 * j] % q != 0 and (p[L + 2 * j] + p[L + 2 * j + 1]) % q == 0 for j in range(K))
    P = prefix(p)
    Sv, MA = S(p), moment(p, L)
    B = max_drift(P, L, n, K)
    assert 2 * P[n] == n * (n + 1)                                                    # perm_rangeSum_total
    assert P[L + 2 * K] - P[L] == K * n                                               # q_colour_TB_eq
    assert all(P[u] % q == 0 for u in range(L + 1))                                   # q_colour_pre_mod
    assert all(P[L + 2 * k] % q == 0 for k in range(K + 1))
    assert all(P[L + 2 * j + 1] % q != 0 for j in range(K))
    assert sum(1 for j in range(L + 2 * K + 1) if P[j] % q == 0) == L + K + 1          # q_colour_cls0_mod
    base = (3 * q * q + q - 4) * (q * L ** 3) + 4 * (q + 1) * (q * L * L) + 8 * MA
    assert 8 * n * Sv <= base + 8 * L * B                                             # first moment bound
    assert 24 * q * Sv <= q * (9 * q * q + 3 * q - 4) * L * L + q * (12 * q + 24) * L + 4 * q + 24 * B
    QSTATS["forward"] += 1
    excess = 8 * n * Sv - base
    note_margin("margin", F(excess, 8 * n ** 3), QSTATS)
    if excess > 0:                                                                    # escape forces curvature
        for a, b in ((excess, 8 * n ** 3), (1, -(-8 * n ** 3 // excess))):
            assert b * (8 * n * Sv) >= b * base + 8 * a * n ** 3
            assert any(b * (P[L + 2 * k] - P[L]) >= b * (k * n) + a * q * n * n for k in range(K + 1)), (p, q, L)
        QSTATS["escape"] += 1


def check_qcolour_rev(p, q, L):
    n = q * L
    K = (q - 1) * L // 2
    assert is_perm(p)
    assert all(p[2 * j] % q != 0 and (p[2 * j] + p[2 * j + 1]) % q == 0 for j in range(K))
    assert all(p[2 * K + i] % q == 0 for i in range(L))
    P = prefix(p)
    Bl = low_drift(P, n, K)
    lhs = 8 * n * S(p) + 8 * moment(p, L, 2 * K)
    rhs = (3 * q * q + q) * (q * L ** 3) + 4 * (q + 3) * (q * L * L) + 4 * n + 8 * L * Bl
    assert lhs <= rhs, (p, q, L)
    QSTATS["reversed"] += 1


def qcolour_classes(q, L):
    n = q * L
    A = [x for x in range(1, n + 1) if x % q == 0]
    res = {r: [x for x in range(1, n + 1) if x % q == r] for r in range(1, q)}
    return A, res


def random_qcolour_B(q, L, mode, rng):
    n = q * L
    _, res = qcolour_classes(q, L)
    pairs = []
    if mode == "flat":
        pairs = [[x, n - x] for x in range(1, n) if x % q and x < n - x]
    else:
        for r in range(1, q):
            if r < q - r:
                a, b = res[r][:], res[q - r][:]
                rng.shuffle(a)
                rng.shuffle(b)
                pairs += [[x, y] for x, y in zip(a, b)]
            elif r == q - r:
                a = res[r][:]
                rng.shuffle(a)
                pairs += [[a[2 * i], a[2 * i + 1]] for i in range(len(a) // 2)]
    for pr in pairs:
        if rng.random() < 0.5:
            pr.reverse()
    if mode == "heavy":
        pairs.sort(key=lambda pr: -(pr[0] + pr[1]))
    elif mode == "light":
        pairs.sort(key=lambda pr: pr[0] + pr[1])
    else:
        rng.shuffle(pairs)
    return [x for pr in pairs for x in pr]


def all_qcolour(q, L):
    """every arrangement A || B with the hypotheses, for small q * L"""
    A, res = qcolour_classes(q, L)
    n = q * L
    matchings = [[]]
    for r in range(1, q):
        if r < q - r:
            new = []
            for mt in matchings:
                for perm in itertools.permutations(res[q - r]):
                    new.append(mt + [(x, y) for x, y in zip(res[r], perm)])
            matchings = new
        elif r == q - r:
            vals = res[r]

            def pm(vs):
                if not vs:
                    yield []
                    return
                for k in range(1, len(vs)):
                    for rest in pm(vs[1:k] + vs[k + 1:]):
                        yield [(vs[0], vs[k])] + rest
            matchings = [mt + extra for mt in matchings for extra in pm(vals)]
    for mt in matchings:
        for order in itertools.permutations(mt):
            for flips in itertools.product((0, 1), repeat=len(order)):
                Bv = [x for pr, f in zip(order, flips) for x in (pr[::-1] if f else pr)]
                for Ao in itertools.permutations(A):
                    yield list(Ao), Bv


EOSTATS = {"cases": 0, "flatE": 0, "twostep": 0, "esc": 0, "esc19": 0, "esc38": 0, "esc2564": 0,
           "m": None, "m19": None, "m38": None, "m2564": None}



def check_eo(p):
    """E || O, n = 4h: every theorem of part 2 and part 4 of BoundedDrift.lean that applies to p"""
    n = len(p)
    h = n // 4
    assert n == 4 * h and is_perm(p)
    assert all(p[i] % 2 == 0 for i in range(2 * h)) and all(p[i] % 2 == 1 for i in range(2 * h, n))
    P = prefix(p)
    Sv, ME = S(p), moment(p, 2 * h)
    B = max_drift(P, 2 * h, n, h)
    drifts = [P[2 * h + 2 * k] - P[2 * h] - k * n for k in range(h + 1)]
    base1 = 20 * h ** 3 + 12 * h * h + ME
    assert 4 * h * Sv <= base1 + 2 * h * B                                            # eo_drift_first_moment / maxDrift
    assert 48 * Sv <= 19 * n * n + 48 * n + 8 + 24 * B                               # eo_drift_19_48
    EOSTATS["cases"] += 1
    ex = 4 * h * Sv - base1                                                           # eo_escape_forces_macro_O_curvature
    note_margin("m", F(ex, n ** 3), EOSTATS)
    if ex > 0:
        b = 64 * h ** 3
        assert b * (4 * h * Sv) >= b * base1 + 64 * ex * h ** 3
        assert any(b * (P[2 * h + 2 * k] - P[2 * h]) >= b * (k * n) + 32 * ex * h * h for k in range(h + 1))
        EOSTATS["esc"] += 1
    ex = 48 * Sv - (19 * n * n + 48 * n + 8)                                         # eo_escape_19_48_...
    note_margin("m19", F(ex, 48 * n * n), EOSTATS)
    if ex > 0:
        assert any(48 * n * n * d >= 2 * ex * n * n for d in drifts)
        EOSTATS["esc19"] += 1
    if all(p[2 * j] + p[2 * j + 1] == n + 2 for j in range(h)):                      # flat E
        assert 8 * Sv <= 3 * n * n + 9 * n + 4 + 4 * B                               # eo_drift_one_step_3_8
        EOSTATS["flatE"] += 1
        ex = 8 * Sv - (3 * n * n + 9 * n + 4)
        note_margin("m38", F(ex, 8 * n * n), EOSTATS)
        if ex > 0:
            assert any(8 * n * n * d >= 2 * ex * n * n for d in drifts)
            EOSTATS["esc38"] += 1
    if n % 8 == 0:
        qq = n // 8
        if all(p[2 * j] + p[2 * j + 1] == 4 * qq + 2 for j in range(qq)) and \
                all(p[2 * qq + 2 * j] + p[2 * qq + 2 * j + 1] == 12 * qq + 2 for j in range(qq)):
            B2 = max_drift(P, 4 * qq, n, 2 * qq)
            assert 64 * Sv <= 25 * n * n + 72 * n + 32 + 32 * B2                     # eo_drift_two_step_25_64
            EOSTATS["twostep"] += 1
            ex = 64 * Sv - (25 * n * n + 72 * n + 32)
            note_margin("m2564", F(ex, 64 * n * n), EOSTATS)
            if ex > 0:
                assert any(64 * n * n * (P[4 * qq + 2 * k] - P[4 * qq] - k * n) >= 2 * ex * n * n
                           for k in range(2 * qq + 1))
                EOSTATS["esc2564"] += 1


OESTATS = {"cases": 0, "esc": 0, "alt": 0, "m": None}


def check_oe_escape(p):
    """O || E: oe_escape_19_48_forces_macro_O_curvature"""
    n = len(p)
    h = n // 4
    assert all(p[i] % 2 == 1 for i in range(2 * h)) and all(p[i] % 2 == 0 for i in range(2 * h, n))
    P = prefix(p)
    ex = 48 * S(p) - (19 * n * n + 48 * n + 8)
    note_margin("m", F(ex, 48 * n * n), OESTATS)
    OESTATS["cases"] += 1
    if ex > 0:
        b = 48 * n * n
        assert any(b * (j * n) >= b * P[2 * j] + 2 * ex * n * n for j in range(h + 1))
        OESTATS["esc"] += 1


def evens_flat(n, rng):
    h = n // 4
    pairs = [[2 * (j + 1), n + 2 - 2 * (j + 1)] for j in range(h)]
    for pr in pairs:
        if rng.random() < 0.5:
            pr.reverse()
    rng.shuffle(pairs)
    return [x for pr in pairs for x in pr]


def evens_two_step(n, rng):
    qq = n // 8
    lo = [[2 * (j + 1), 4 * qq + 2 - 2 * (j + 1)] for j in range(qq)]
    hi = [[4 * qq + 2 * (j + 1), 12 * qq + 2 - 4 * qq - 2 * (j + 1)] for j in range(qq)]
    for part in (lo, hi):
        for pr in part:
            if rng.random() < 0.5:
                pr.reverse()
        rng.shuffle(part)
    return [x for pr in lo + hi for x in pr]


def odds_flat(n, rng):
    pairs = [[2 * j + 1, n - 2 * j - 1] for j in range(n // 4)]
    for pr in pairs:
        if rng.random() < 0.5:
            pr.reverse()
    rng.shuffle(pairs)
    return [x for pr in pairs for x in pr]


def alt_matching(n, delta, rng, tries=200):
    """the odd values 1..n-1 as n/8 pairs of sum n - delta and n/8 of sum n + delta, or None"""
    odds = list(range(1, n, 2))
    qq = n // 8
    s1, s2 = n - delta, n + delta
    for _ in range(tries):
        free = set(odds)
        cnt = {s1: 0, s2: 0}
        out = []
        ok = True
        while free:
            x = min(free)
            opts = [s for s in (s1, s2) if (s - x) in free and s - x != x and cnt[s] < qq]
            if s1 == s2:
                opts = opts[:1]
            if not opts:
                ok = False
                break
            s = rng.choice(opts)
            free.discard(x)
            free.discard(s - x)
            cnt[s] += 1
            out.append((x, s - x, s))
        if ok and cnt[s1] == qq and (s1 == s2 or cnt[s2] == qq):
            return out
    return None


def build_oe_alt(n, delta, rng):
    m = alt_matching(n, delta, rng)
    if m is None:
        return None
    qq = n // 8
    lows = [list(pr[:2]) for pr in m if pr[2] == n - delta]
    highs = [list(pr[:2]) for pr in m if pr[2] == n + delta]
    if delta == 0:
        lows, highs = lows[:qq], lows[qq:]
    rng.shuffle(lows)
    rng.shuffle(highs)
    O = []
    for j in range(qq):
        a, b = lows[j], highs[j]
        for pr in (a, b):
            if rng.random() < 0.5:
                pr.reverse()
        O += (a + b) if rng.random() < 0.5 else (b + a)
    return O + evens_flat_oe(n, rng)


def evens_flat_oe(n, rng):
    pairs = [[2 * (j + 1), n + 2 - 2 * (j + 1)] for j in range(n // 4)]
    for pr in pairs:
        if rng.random() < 0.5:
            pr.reverse()
    rng.shuffle(pairs)
    return [x for pr in pairs for x in pr]


def check_oe_alt(p, delta):
    n = len(p)
    qq = n // 8
    assert is_perm(p) and n == 8 * qq and delta <= n
    assert all(p[i] % 2 == 1 for i in range(4 * qq)) and all(p[i] % 2 == 0 for i in range(4 * qq, n))
    for j in range(qq):
        a, b = p[4 * j] + p[4 * j + 1], p[4 * j + 2] + p[4 * j + 3]
        assert (a, b) in ((n - delta, n + delta), (n + delta, n - delta))
    assert all(p[4 * qq + 2 * j] + p[4 * qq + 2 * j + 1] == n + 2 for j in range(2 * qq))
    assert 8 * S(p) <= 3 * n * n + 9 * n + 4 + 4 * delta, (n, delta)
    OESTATS["alt"] += 1


def tuples_odd_block(r, m, rng, swaps=60):
    """m tuples of 2r odd values of 1..n-1 (n = 4rm), each summing to r*n: flat pairs grouped r at a time, then
    random exchanges of two elements between tuples that keep both sums"""
    n = 4 * r * m
    pairs = [[2 * j + 1, n - 2 * j - 1] for j in range(r * m)]
    rng.shuffle(pairs)
    tup = [sum(pairs[t * r:(t + 1) * r], []) for t in range(m)]
    for _ in range(swaps):
        if m < 2:
            break
        a, b = rng.sample(range(m), 2)
        i1, i2 = rng.sample(range(2 * r), 2)
        target = tup[a][i1] + tup[a][i2]
        opts = [(j1, j2) for j1 in range(2 * r) for j2 in range(j1 + 1, 2 * r) if tup[b][j1] + tup[b][j2] == target]
        if opts:
            j1, j2 = rng.choice(opts)
            tup[a][i1], tup[b][j1] = tup[b][j1], tup[a][i1]
            tup[a][i2], tup[b][j2] = tup[b][j2], tup[a][i2]
    for t in tup:
        rng.shuffle(t)
        assert sum(t) == r * n
    rng.shuffle(tup)
    return [x for t in tup for x in t]


TUPSTATS = {"cases": 0, "flatE": 0}


def check_tuples(p, r, m):
    n = 4 * r * m
    assert is_perm(p)
    P = prefix(p)
    h = r * m
    for j in range(m):
        assert P[2 * h + 2 * r * j + 2 * r] - P[2 * h + 2 * r * j] == r * n
    for k in range(h + 1):                                                            # flat_2r_tuples_drift
        assert P[2 * h + 2 * k] - P[2 * h] <= k * n + (r - 1) * n
    Sv = S(p)
    assert 48 * Sv <= 19 * n * n + (24 * r + 24) * n + 8                              # eo_flat_2r_tuples_19_48
    TUPSTATS["cases"] += 1
    if all(p[2 * j] + p[2 * j + 1] == n + 2 for j in range(h)):
        assert 8 * Sv <= 3 * n * n + (4 * r + 5) * n + 4                              # ..._flat_e_3_8
        TUPSTATS["flatE"] += 1


def section_boundeddrift():
    print("=== Section 2: BoundedDrift.lean (CNT-16, METH-97; E||O and A||B mod q) ===")
    rng = random.Random(1)
    # (1) the q-colour theorems: every arrangement for small q * L, random ones (four kinds of B) for larger
    n_all = 0
    for q, L in ((2, 2), (2, 4), (3, 2), (4, 2), (5, 2), (6, 2)):
        for A, Bv in all_qcolour(q, L):
            check_qcolour(A + Bv, q, L)
            check_qcolour_rev(Bv + A, q, L)
            n_all += 1
    n_rand = 0
    for q, Ls in ((2, (6, 8, 12, 16)), (3, (4, 6, 8, 12)), (4, (4, 6, 8)), (5, (2, 4, 6)), (6, (4, 6)), (7, (2, 4))):
        for L in Ls:
            for mode in ("random", "flat", "heavy", "light"):
                for _ in range(6):
                    A, _ = qcolour_classes(q, L)
                    A = A[:]
                    rng.shuffle(A)
                    Bv = random_qcolour_B(q, L, mode, rng)
                    check_qcolour(A + Bv, q, L)
                    Br = random_qcolour_B(q, L, {"heavy": "light", "light": "heavy"}.get(mode, mode), rng)
                    check_qcolour_rev(Br + A, q, L)
                    n_rand += 1
    print("  q-colour bounds (TB_eq, pre_mod, cls0_mod, first moment, universal cap, reversed chirality) on all %d "
          "arrangements for (q, L) = (2,2), (2,4), (3,2), (4,2), (5,2), (6,2) and %d random ones (q <= 7, n <= 36): hold"
          % (n_all, n_rand))
    print("  q_colour_escape_forces_macro_B_curvature: its hypothesis (S above the drift-free bound) holds in %d of these"
          " cases (largest S/n^2 minus the drift-free bound: %.4f), so it is exercised only through the first-moment"
          " bound it rests on" % (QSTATS["escape"], float(QSTATS["margin"])))
    # (2) E || O: every arrangement at n = 4, 8; n = 12 every odd order with flat and random even orders; random
    cnt12 = 0
    for n in (4, 8):
        h = n // 4
        for E in itertools.permutations(range(2, n + 1, 2)):
            for O in itertools.permutations(range(1, n, 2)):
                check_eo(list(E) + list(O))
                check_oe_escape(list(O) + list(E))
    Es = [evens_flat(12, rng) for _ in range(12)] + [rng.sample(range(2, 13, 2), 6) for _ in range(12)]
    for O in itertools.permutations(range(1, 12, 2)):
        for E in Es:
            check_eo(E + list(O))
            cnt12 += 1
        check_oe_escape(list(O) + Es[-1])
    for n in (16, 24, 32, 40, 48, 64):
        for _ in range(10):
            odds = list(range(1, n, 2))
            evs = list(range(2, n + 1, 2))
            Ovars = [rng.sample(odds, len(odds)), odds_flat(n, rng), sorted(odds, reverse=True), sorted(odds)]
            jit = odds_flat(n, rng)
            for _ in range(3):
                i, j = rng.sample(range(len(jit)), 2)
                jit[i], jit[j] = jit[j], jit[i]
            Ovars.append(jit)
            Evars = [rng.sample(evs, len(evs)), evens_flat(n, rng)] + ([evens_two_step(n, rng)] if n % 8 == 0 else [])
            for O in Ovars:
                for E in Evars:
                    check_eo(E + O)
                check_oe_escape(O + Evars[0])
    print("  E||O (n = 4, 8 all; n = 12: %d; n = 16..64 random, flat, sorted and jittered odd blocks): %d arrangements,"
          " %d with flat E, %d with two-step E" % (cnt12, EOSTATS["cases"], EOSTATS["flatE"], EOSTATS["twostep"]))
    print("  eo_drift_first_moment / maxDrift, 19/48, 3/8 (flat E), 25/64 (two-step E): hold in every case")
    print("  the five escape theorems: their hypothesis held in %d, %d, %d, %d and %d (O||E) cases; no tested arrangement"
          " beats a drift-free ceiling (largest S/n^2 minus ceiling: %.4f, %.4f, %.4f, %.4f, %.4f), so they are exercised"
          " only through the drift bounds they rest on" % (
              EOSTATS["esc"], EOSTATS["esc19"], EOSTATS["esc38"], EOSTATS["esc2564"], OESTATS["esc"],
              float(EOSTATS["m"]), float(EOSTATS["m19"]), float(EOSTATS["m38"]), float(EOSTATS["m2564"]),
              float(OESTATS["m"])))
    # (3) O || E with alternating odd pairs (n - delta, n + delta) and flat even pairs; 4717 itself
    for p in itertools.permutations(range(1, 9)):
        if all(x % 2 == 1 for x in p[:4]) and p[4] + p[5] == 10 and p[6] + p[7] == 10:
            for delta in (0, 2, 4, 6, 8):
                if (p[0] + p[1], p[2] + p[3]) in ((8 - delta, 8 + delta), (8 + delta, 8 - delta)):
                    check_oe_alt(list(p), delta)
    n_exh = OESTATS["alt"]
    for n in (16, 24, 32, 48, 64, 80):
        for delta in range(0, n + 1, 2):
            for _ in range(2):
                p = build_oe_alt(n, delta, rng)
                if p is not None:
                    check_oe_alt(p, delta)
    n_rand_alt = OESTATS["alt"] - n_exh
    for m in range(1, 13):
        p = d4717(16 * m)
        assert is_perm(p)
        check_oe_alt(p, 4)
        n = 16 * m
        assert 8 * S(p) <= 3 * n * n + 9 * n + 20
    print("  oe_alt_odd_pairs_flat_e_3_8: all %d arrangements at n = 8, %d random at n = 16..80 (every even delta with a"
          " matching), and 4717 at n = 16..192 (delta = 4, 8S <= 3n^2 + 9n + 20): hold"
          % (n_exh, n_rand_alt))
    # (4) flat 2r-tuple odd blocks
    for r in (1, 2, 3, 4):
        for m in (1, 2, 3, 4, 6):
            n = 4 * r * m
            if n > 96:
                continue
            for _ in range(8):
                O = tuples_odd_block(r, m, rng)
                for E in (rng.sample(range(2, n + 1, 2), n // 2), evens_flat(n, rng)):
                    check_tuples(E + O, r, m)
    print("  flat 2r-tuples (r <= 4, n <= 96, %d arrangements, %d with flat E): the drift bound (r - 1)n and both "
          "ceilings hold" % (TUPSTATS["cases"], TUPSTATS["flatE"]))


# =====================================================================================================================
# Section 3. Checkerboard.lean
# =====================================================================================================================


def section_checkerboard():
    print("=== Section 3: Checkerboard.lean (FAM-157, DESIGN: best1's even block) ===")
    g = check_params("Checkerboard", ["whole_pairs", "whole_pairs_residue"],
                     whole_pairs={"R": 6}, whole_pairs_residue={"R": 300})
    print("  whole_pairs at every Int point with |a|, |b|, |d|, |h| <= 6 and a + 3b = 2d (%d cases), whole_pairs_residue "
          "for |b| <= 300: hold" % g["whole_pairs"])
    runs = 0
    for m in range(1, 31):
        n = 8 * m
        p = best1(n)
        C = n
        pairs = [p[2 * k] + p[2 * k + 1] for k in range(n // 4)]
        assert pairs == [C // 2 + 2] * m + [3 * C // 2 + 2] * m
        for i in range(len(pairs)):
            for j in range(i + 1, len(pairs) + 1):
                a = sum(1 for x in pairs[i:j] if x == C // 2 + 2)
                b = (j - i) - a
                if (a + 3 * b) % 2 == 0:
                    d = (a + 3 * b) // 2
                    s = sum(p[2 * i:2 * j])
                    assert s == d * C + 4 * d - 4 * b and (s - d * C - 4 * d) % 8 in (0, 4)
                    runs += 1
    print("  best1's even block, n = 8..240: its left pairs are n/8 of C/2 + 2 then n/8 of 3C/2 + 2, and all %d runs of "
          "whole pairs with a + 3b even land at dC + 4d - 4b, offset 0 or 4 mod 8" % runs)


# =====================================================================================================================
# Section 4. ClassSplit.lean
# =====================================================================================================================


def section_classsplit():
    print("=== Section 4: ClassSplit.lean (METH-71, FAM-94; DESIGN for the tables) ===")
    rng = random.Random(4)
    nt, nr = check_closed("ClassSplit", 20)
    print("  the 20 closed tables (split_*, drop_*, classes_*, more_pairs_*, three_runs; %d relations): true" % nr)
    g = check_params("ClassSplit", ["lost_one", "same_le_pairs", "no_piling_iff", "one_direction_EO",
                                    "one_direction_OE", "both_directions", "cell_unique"])
    print("  counting and direction lemmas on small boxes: %s" % ", ".join("%s %d" % kv for kv in g.items()))
    # loss_split, two_same_le_pairs2, loss_pairs_piled_both: any multiplicities on any list of sums
    for _ in range(3000):
        Ls = [rng.randint(0, 30) for _ in range(rng.randint(0, 12))]
        a = {s: rng.choice([0, 0, 1, 1, 2, 3, 5, 9]) for s in range(31)}
        b = {s: rng.choice([0, 0, 1, 1, 2, 3, 4]) for s in range(31)}
        lost = sum(max(a[s] + b[s] - 1, 0) for s in Ls)
        same = sum(max(a[s] - 1, 0) + max(b[s] - 1, 0) for s in Ls)
        both = sum(1 for s in Ls if a[s] > 0 and b[s] > 0)
        pairs2 = sum(a[s] * max(a[s] - 1, 0) + b[s] * max(b[s] - 1, 0) for s in Ls)
        assert lost == same + both and 2 * same <= pairs2
        assert 2 * lost + (pairs2 - 2 * same) == pairs2 + 2 * both
    # the classes of an odd block in pairs of one sigma: injectivity, disjointness, the cells of leaving runs
    nA = nC = 0
    for _ in range(400):
        sig = rng.randint(3, 40)
        h = rng.randint(1, 7)
        cand = [x for x in range(1, sig)]
        rng.shuffle(cand)
        xs = []
        for x in cand:
            if len(xs) < h and all(x + y != sig for y in xs + [x]):
                xs.append(x)
        h = len(xs)
        if h == 0:
            continue
        Avals = {}
        for j in range(h):
            for i in range(j + 1):
                v = (j * sig + xs[j]) - i * sig
                assert v not in Avals
                Avals[v] = (i, j)
        Bvals = {}
        for j in range(h):
            for i in range(j + 1, h + 1):
                v = i * sig - (j * sig + xs[j])
                assert v not in Bvals and v not in Avals
                Bvals[v] = (i, j)
        nA += 1
        for _ in range(20):
            hh = h
            e = rng.randint(0, 3 * sig)
            i, j = sorted(rng.sample(range(h), 2)) if h > 1 else (0, 0)
            l = rng.randrange(h)
            lhs = (j * sig + xs[j]) - i * sig
            rhs = (hh * sig + e) - (l * sig + xs[l])
            assert (lhs == rhs) == (e + (hh + i) * sig == (j + l) * sig + (xs[j] + xs[l]))
            if lhs == rhs:
                assert e % sig == (xs[j] + xs[l]) % sig
            jj, ii = rng.randrange(h), rng.randint(0, h)
            if jj < ii:
                lb = ii * sig - (jj * sig + xs[jj])
                assert (lb == rhs) == (ii * sig + (l * sig + xs[l]) == (hh * sig + e) + (jj * sig + xs[jj]))
            e2, l2 = rng.randint(0, 3 * sig), rng.randrange(h)
            r2 = (hh * sig + e2) - (l2 * sig + xs[l2])
            assert (rhs == r2) == (e + (l2 * sig + xs[l2]) == e2 + (l * sig + xs[l]))
            nC += 1
    # inside_runs_distinct on whole arrangements, with a random tail after the block
    nI = 0
    for _ in range(300):
        sig = rng.randint(3, 60)
        cand = list(range(1, sig))
        rng.shuffle(cand)
        xs = []
        for x in cand:
            if len(xs) < 8 and all(x + y != sig for y in xs + [x]):
                xs.append(x)
        v = [z for x in xs for z in (x, sig - x)] + [rng.randint(0, 50) for _ in range(rng.randint(0, 6))]
        P = prefix(v)
        seen = {}
        for pp in range(2 * len(xs)):
            for qq in range(pp + 1, 2 * len(xs) + 1, 2):
                s = P[qq] - P[pp]
                assert s not in seen
                seen[s] = (pp, qq)
        nI += 1
    print("  class_A_inj, class_B_inj, class_A_B_disjoint (%d blocks), A_C_cell, A_C_residue, B_C_cell, C_C_cell "
          "(%d cases), inside_runs_distinct (%d arrangements): hold" % (nA, nC, nI))
    # the tables, recounted from the designs: [count, pairs, piled, both, odd loss] and the class pairs
    want_split = [
        ("4717", d4717, [592, 1168, 1744, 2320], 27648, [9434, 864, 69, 139, 934]),
        ("4717 bad", d4717, [576, 1152, 1728, 2304], 27648, [9161, 1248, 169, 128, 1207]),
        ("523", d523, [104, 200, 296, 392], 27648, [9414, 864, 54, 144, 954]),
        ("523 bad", d523, [112, 208, 304, 400], 27648, [9150, 1248, 150, 120, 1218]),
        ("6277", d6277, [128, 320, 512, 704], 55296, [18831, 1728, 63, 240, 1905]),
        ("6277 bad", d6277, [112, 304, 496, 688], 55296, [18615, 2496, 591, 216, 2121]),
        ("523 rev O1", lambda n: rev_o1(d523(n)), [104, 200, 296, 392], 27648, [9408, 864, 0, 96, 960]),
        ("523 rev O1, 3 | n/8", lambda n: rev_o1(d523(n)), [96, 192, 288, 384], 27648, [9408, 1056, 192, 96, 960]),
        ("best1", best1, [240, 1200, 2160, 3120], 1600, [F(5030, 9), 69, 14, 0, 55]),
    ]
    for nm, build, ns, unit, want in want_split:
        got = fit_rows(build, ns, odd_split)
        got = [got[0] * unit, got[1] * unit / 2, got[2] * unit / 2, got[3] * unit, got[4] * unit]
        assert got == [F(w) for w in want], (nm, [str(x) for x in got])
        assert got[1] - got[2] + got[3] == got[4]
        if unit == 27648 or unit == 55296:
            assert got[0] + got[4] == F(3 * unit, 8)
    print("  FAM-94 rows recounted (count, pairs, piled, both, odd loss) for 4717, 523, 6277 in both size classes, 523 "
          "with one odd half reversed (two classes) and best1: equal to the numbers of split_*; count = 3/8 - odd loss")
    want_cls = [
        ("4717", d4717, [592, 1168, 1744, 2320], 2304, (29, 3, 20, 5, 15, 8, 4)),
        ("4717 bad", d4717, [576, 1152, 1728, 2304], 2304, (29, 3, 28, 21, 23, 8, 4)),
        ("523", d523, [104, 200, 296, 392], 4608, (47, 9, 40, 8, 40, 17, 7)),
        ("523 bad", d523, [112, 208, 304, 400], 4608, (47, 9, 56, 40, 56, 17, 7)),
        ("6277", d6277, [128, 320, 512, 704], 4608, (30, 8, 48, 26, 32, 13, 7)),
        ("6277 bad", d6277, [112, 304, 496, 688], 4608, (30, 8, 60, 66, 44, 13, 7)),
        ("523 rev O1", lambda n: rev_o1(d523(n)), [104, 200, 296, 392], 4608, (9, 7, 40, 48, 40, 9, 7)),
        ("523 rev O1, 3 | n/8", lambda n: rev_o1(d523(n)), [96, 192, 288, 384], 4608, (9, 7, 40, 80, 40, 9, 7)),
        ("best1 reversed", lambda n: best1(n)[::-1], [240, 1200, 2160, 3120], 3200, (0, 0, 24, 89, 25, 0, 0)),
    ]
    for nm, build, ns, unit, want in want_cls:
        got = fit_rows(build, ns, class_pairs)
        g = {k: v * unit / 2 for k, v in got.items()}
        assert g["A-A"] == g["A-B"] == g["B-B"] == 0, nm
        vals = tuple(g[k] for k in ("B-C1", "B-C2", "C1-C1", "C1-C2", "C2-C2", "A-C1", "A-C2"))
        assert vals == want, (nm, [str(x) for x in vals])
    print("  FAM-94 class pairs recounted (B-C1, B-C2, C1-C1, C1-C2, C2-C2 and A-C1, A-C2) for the same designs: equal "
          "to classes_* and more_pairs_*; A-A = A-B = B-B = 0 in every design (inside_runs_distinct)")


# =====================================================================================================================
# Section 5. ColourCap.lean
# =====================================================================================================================


def runs_by_sum(P):
    d = {}
    n = len(P) - 1
    for a in range(n):
        for b in range(a + 1, n + 1):
            d.setdefault(P[b] - P[a], []).append((a, b))
    return d


def section_colourcap():
    print("=== Section 5: ColourCap.lean (METH-76 with METH-72, METH-75, METH-77, METH-80, FAM-95 to FAM-99, CAND-29 "
          "to CAND-31) ===")
    rng = random.Random(5)
    nt, nr = check_closed("ColourCap", 61)
    print("  the 61 closed theorems (tables, values, as-if counts; %d relations): true" % nr)
    names = ["alternation", "three_run_is_value", "three_run_large", "as_if_fixed", "as_if_no_pair", "piled_cost",
             "six_sizes_12", "six_sizes_36", "three_at_bad_sizes", "three_only_there", "three_4717", "tri_add",
             "five_three_split", "as_if_contracts", "as_if_contracts_twice", "as_if_nested_fixed", "two_forms_equal",
             "pair_alone_bound", "closed_form_c", "cancellation", "hole_count", "right_side_kept", "count_from_series",
             "solved_cases"]
    g = check_params("ColourCap", names, three_run_is_value={"R": 15}, three_run_large={"R": 15},
                     three_4717={"R": 300})
    few = ", ".join("%s %d" % kv for kv in sorted(g.items()) if kv[1] < 20)
    print("  %d parametric lemmas on small boxes: hold (satisfying cases >= 20 each, except the equations with few "
          "small solutions: %s)" % (len(g), few))
    # sq_sum, ramp_partial, ramp_sum
    for t in range(0, 301):
        sq = sum(d * d for d in range(1, t + 1))
        assert 6 * sq == t * (t + 1) * (2 * t + 1)
        for k in range(0, t + 1, max(1, t // 7)):
            rk = sum(d * (t - d) for d in range(1, k + 1))
            assert 6 * rk + k * (k + 1) * (2 * k + 1) == 3 * t * (k * (k + 1))
    # the kinds of a repeat, on random positive sequences with many repeats
    nq = 0
    for _ in range(500):
        v = [rng.randint(1, 4) for _ in range(rng.randint(2, 13))]
        P = prefix(v)
        n = len(v)
        groups = runs_by_sum(P)
        for s, rs in groups.items():
            for (a, b) in rs:
                for (c, d) in rs:
                    assert (P[a] % 2 == P[b] % 2) == (P[c] % 2 == P[d] % 2)             # same_sum_same_grid
                    k, i, l, j = a, b, c, d
                    if P[k] % 2 == 0 and P[l] % 2 == 1:                                  # link_gives_cross
                        assert (k < l and i < j and P[l] - P[k] == P[j] - P[i]) or \
                               (l < k and j < i and P[k] - P[l] == P[i] - P[j])
                    nq += 1
        for k in range(n + 1):
            for l in range(k + 1, n + 1):
                for i in range(k + 1, n + 1):
                    for j in range(i + 1, n + 1):
                        if P[l] - P[k] == P[j] - P[i]:                                   # cross_gives_link_EO
                            assert l < j and P[i] - P[k] == P[j] - P[l]
        for l in range(n + 1):
            for k in range(l + 1, n + 1):
                for j in range(l + 1, n + 1):
                    for i in range(j + 1, n + 1):
                        if P[k] - P[l] == P[i] - P[j]:                                   # cross_gives_link_OE
                            assert k < i and P[j] - P[l] == P[i] - P[k]
    print("  same_sum_same_grid, link_gives_cross (%d ordered pairs of runs with one sum), cross_gives_link_EO/OE on "
          "500 random sequences: hold" % nq)
    for _ in range(300):                                                                   # lift_left, lift_right
        K, a0 = rng.randint(-50, 50), rng.randint(-50, 50)
        bb = [rng.randint(-50, 50) for _ in range(20)]
        a = [a0]
        for m in range(40):
            a.append(K - a[m] if m % 2 == 0 else bb[m // 2] - a[m])
        for i in range(19):
            assert a[2 * i] + a[2 * i + 1] == K and a[2 * i + 1] + a[2 * i + 2] == bb[i]
    print("  sq_sum, ramp_partial, ramp_sum (t <= 300), lift_left and lift_right (300 random Int sequences): hold")
    # the constants behind the tables FAM-95 to FAM-97, recounted in #34 and as 2v + 1
    rc = {}
    for nm, build, ns in [("523", d523, [104, 200, 296, 392]), ("523 bad", d523, [112, 208, 304, 400]),
                          ("6277", d6277, [128, 320, 512, 704]), ("6277 bad", d6277, [112, 304, 496, 688]),
                          ("4717", d4717, [592, 1168, 1744, 2320]), ("4717 bad", d4717, [576, 1152, 1728, 2304]),
                          ("two snakes", two_snakes, [96, 144, 192, 240])]:
        c34 = fit_rows(build, ns, lambda p: [S(p)])[0]
        codd = fit_rows(build, ns, lambda p: [S(odd_reading(p))])[0]
        rc[nm] = (c34, codd)
    assert rc["523"] == (F(523, 1536), F(47, 128)) and rc["523 bad"] == (F(1525, 4608), F(407, 1152))
    assert rc["6277"] == (F(6277, 18432), F(95, 256)) and rc["6277 bad"] == (F(6205, 18432), F(827, 2304))
    assert rc["4717"] == (F(4717, 13824), F(1711, 4608)) and rc["4717 bad"] == (F(9161, 27648), F(3299, 9216))
    assert rc["two snakes"][1] == F(11, 32)
    mv = [fit_rows(lambda n: odd_reading(rev_o1(d523(n))), [st + 96 * k for k in range(4)], lambda p: [S(p)])[0]
          for st in (104, 112, 96)]
    assert mv == [F(3, 8), F(3, 8), F(53, 144)]                                             # odd_total_523_moved
    assert (rc["523"][1] - rc["523 bad"][1]) * 1152 == 9 * 47 - 407 == 16                  # odd_drop_523
    assert (rc["6277"][1] - rc["6277 bad"][1]) * 2304 == 9 * 95 - 827 == 28                # odd_drop_6277
    assert (rc["4717"][1] - rc["4717 bad"][1]) * 9216 == 2 * 1711 - 3299 == 123            # odd_drop_4717
    assert (rc["4717"][0] - rc["523"][0]) * 13824 == 10                                     # margin_4717
    assert (rc["4717"][0] - rc["6277"][0]) * 55296 == 37
    print("  recounted: 523 47/128 and 407/1152 as 2v+1 (523/1536, 1525/4608 in #34), 6277 95/256 and 827/2304, 4717 "
          "1711/4608 and 3299/9216, two snakes 11/32, 523 with one odd half reversed 3/8 (53/144 when 3 | n/8): "
          "odd_drop_*, odd_total_two_snakes, odd_total_523_moved and margin_4717 agree")


# =====================================================================================================================
# Section 6. CrossingRuns.lean
# =====================================================================================================================


def section_crossingruns():
    print("=== Section 6: CrossingRuns.lean (METH-57, BND-27) ===")
    rng = random.Random(6)
    nc = 0
    for _ in range(4000):                                                                   # crossing
        A = [rng.randint(0, 6) for _ in range(rng.randint(0, 5))]
        Bl = [rng.randint(0, 6) for _ in range(rng.randint(0, 5))]
        AB = A + Bl
        for u in range(len(AB) + 1):
            for w in range(u, len(AB) + 1):
                r = AB[u:w]
                if sum(r) > sum(A) and sum(r) > sum(Bl):
                    assert u <= len(A) <= w
                    nc += 1
    for _ in range(4000):                                                                   # topk, piece_bound
        N = rng.randint(0, 30)
        l = rng.sample(range(N), rng.randint(0, N)) if N else []
        k = len(l)
        assert 2 * sum(l) + k * (k + 1) <= 2 * k * N
        top = list(range(N - k, N))
        assert 2 * sum(top) + k * (k + 1) == 2 * k * N
        c, d = rng.randint(0, 5), rng.randint(0, 5)
        assert 2 * sum(c * x + d for x in l) + c * (k * (k + 1)) <= c * (2 * k * N) + 2 * (d * k)
    no = nt = 0
    for _ in range(1500):                                                                   # odds_first, three_first
        m = rng.randint(1, 9)
        X = rng.sample(range(m), rng.randint(0, m))
        Y = rng.sample(range(m), rng.randint(0, m))
        for kind in ("odds", "three"):
            if kind == "odds":
                A, Bl = [2 * x + 1 for x in X], [2 * y + 2 for y in Y]
            else:
                A, Bl = [4 * x + 3 for x in X], [4 * y + 1 for y in Y]
            AB = A + Bl
            for u in range(len(AB) + 1):
                for w in range(u + 1, len(AB) + 1):
                    s = sum(AB[u:w])
                    if s > sum(A) and s > sum(Bl):
                        assert u <= len(A) <= w
                        k, j = len(A) - u, w - len(A)
                        if kind == "odds":
                            assert s % 2 == k % 2 and s + k * k + j * j <= 2 * k * m + 2 * j * m + j
                            no += 1
                        else:
                            assert s % 4 == (3 * k + j) % 4
                            assert s + 2 * k * k + 2 * j * j + j <= 4 * k * m + k + 4 * j * m
                            nt += 1
    # the whole class at small n: every arrangement of 1..n (n = 2m <= 10) with the odd values first
    full = 0
    for m in range(1, 6):
        for X in itertools.permutations(range(m)):
            for Y in itertools.permutations(range(m)):
                A, Bl = [2 * x + 1 for x in X], [2 * y + 2 for y in Y]
                P = prefix(A + Bl)
                sa, sb = sum(A), sum(Bl)
                for u in range(len(P)):
                    for w in range(u + 1, len(P)):
                        s = P[w] - P[u]
                        if s > sa and s > sb:
                            k, j = len(A) - u, w - len(A)
                            assert u <= m <= w and s % 2 == k % 2
                            assert s + k * k + j * j <= 2 * k * m + 2 * j * m + j
                            full += 1
    print("  crossing (%d runs above both totals in 4000 random splits), topk and piece_bound (4000 lists, equality at "
          "the top k), odds_first (%d runs) and three_first (%d runs) on random parts, and every #34 arrangement with "
          "the odds first for n <= 10 (%d runs): hold" % (nc, no, nt, full))


# =====================================================================================================================
# Section 7. EOEOddUpper.lean
# =====================================================================================================================


def section_eoe():
    print("=== Section 7: EOEOddUpper.lean (CNT-4; E1||O||E2 permutations) ===")
    rng = random.Random(7)
    tested = {"odd": 0, "even": 0}
    worst = {}

    def check(p, n, k):
        Sv = S(p)
        assert 16 * Sv <= 7 * n * n + 26 * n + 81                                          # eoe_upper_all
        if k % 2 == 1:
            assert 16 * Sv <= 7 * n * n + 18 * n + 11, (p,)                                 # eoe_odd_upper
            tested["odd"] += 1
            worst[n] = max(worst.get(n, -10 ** 9), 16 * Sv - (7 * n * n + 18 * n + 11))
        else:
            tested["even"] += 1
        return Sv

    for n in range(1, 11):
        k = (n + 1) // 2
        evens = list(range(2, n + 1, 2))
        odds = list(range(1, n + 1, 2))
        for E in itertools.permutations(evens):
            for O in itertools.permutations(odds):
                for e1 in range(len(evens) + 1):
                    p = list(E[:e1]) + list(O) + list(E[e1:])
                    check(p, n, k)
    n_exh = sum(tested.values())
    for n in range(11, 61):
        k = (n + 1) // 2
        evens = list(range(2, n + 1, 2))
        odds = list(range(1, n + 1, 2))
        for t in range(14 if n <= 30 else 5):
            E = rng.sample(evens, len(evens))
            O = rng.sample(odds, len(odds)) if t % 3 else snake_list(sorted(odds))
            e1 = rng.randint(0, len(evens)) if t % 2 else len(evens) // 2
            check(E[:e1] + O + E[e1:], n, k)
    print("  every E1||O||E2 permutation for n <= 10 (%d, all splits e1) and random ones for n = 11..60: 16S <= 7n^2 + "
          "26n + 81 always, and 16S <= 7n^2 + 18n + 11 in the %d cases with |O| odd" % (n_exh, tested["odd"]))
    print("  closest approach 16S - (7n^2 + 18n + 11) at n = 2, 5, 6, 9, 10: %s" %
          ", ".join(str(worst[n]) for n in (2, 5, 6, 9, 10)))


def snake_list(vals):
    out, a, b = [], 0, len(vals) - 1
    while a < b:
        out += [vals[a], vals[b]]
        a += 1
        b -= 1
    if a == b:
        out.append(vals[a])
    return out


# =====================================================================================================================
# Section 8. FlatForm.lean
# =====================================================================================================================


def left_pairing_count(p):
    P = prefix(p)
    E = P[::2]
    return len({E[j] - E[i] for i in range(len(E)) for j in range(i + 1, len(E))})


def section_flatform():
    print("=== Section 8: FlatForm.lean (METH-73, METH-74, METH-63, METH-84, METH-85, L88, FAM-103 to FAM-119) ===")
    rng = random.Random(8)
    nt, nr = check_closed("FlatForm", 11)
    print("  the 11 closed theorems (chain_*, shift_*, band_*, perfect_two_forms; %d relations): true" % nr)
    names = ["lv_pair", "lv_gap", "level_condition", "two_block_count", "two_block_cap", "left_live_is_targets",
             "left_surplus", "balanced_left_short", "ends_are_left", "mirror_keeps_sides", "mirror_swaps_sides_odd",
             "left_surplus_linear", "chain_step", "chain_flat", "surplus_is_not_quadratic", "left_right_apart",
             "lengths_one_apart", "gap_forms", "mapped_gap", "mapped_pair", "even_pairs_4717", "band_is_a_sixth",
             "slice_pair", "adjacent_slices_halve", "mirror_slices_flatten", "stacked_slices_keep",
             "three_steps_no_two_step", "colour_fixes_class", "forms_equal_length", "form1_lengths", "form2_lengths",
             "halving_mod3", "halving_parity"]
    g = check_params("FlatForm", names, lv_pair={"R": 12}, lv_gap={"R": 12}, level_condition={"R": 9},
                     band_is_a_sixth={"R": 400}, chain_step={"R": 3, "samples": 4000})
    print("  %d parametric lemmas on small boxes: hold (at least %d satisfying cases each)" % (len(g), min(g.values())))
    # live_distinct: i*a + j*(a + c) determines (i, j) when c*t < a and i <= t
    for _ in range(400):
        t = rng.randint(0, 12)
        c = rng.randint(1, 9)
        a = c * t + rng.randint(1, 30)
        seen = {}
        for i in range(t + 1):
            for j in range(0, 40):
                v = i * a + j * (a + c)
                assert v not in seen, (a, c, t, i, j)
                seen[v] = (i, j)
    # recomposition, stretches, bands, live runs, the lane's right side, on random sequences
    for _ in range(600):
        n = rng.randint(1, 30)
        v = [rng.randint(0, 20) for _ in range(2 * n + 3)]
        P = prefix(v)
        pl = [v[2 * k] + v[2 * k + 1] for k in range(n + 1)]
        pr = [v[2 * k + 1] + v[2 * k + 2] for k in range(n + 1)]
        PL, PR = prefix(pl), prefix(pr)
        for j in range(n + 1):
            assert P[2 * j] == PL[j] and P[2 * j + 1] == v[0] + PR[j]                    # left/right_is_pairsum
            for qd in range(1, 6):
                assert PL[j] % qd == P[2 * j] % qd and (v[0] + PR[j]) % qd == P[2 * j + 1] % qd   # level_colour_*
        lo, hi = min(pl), max(pl)
        for b0 in range(n):
            for k in range(n - b0 + 1):
                assert PL[b0] + k * lo <= PL[b0 + k] <= PL[b0] + k * hi                   # band
        C = rng.randint(1, 20)
        a0 = rng.randint(0, 5)
        h = rng.randint(0, 6)
        s = [rng.randint(0, 9) for _ in range(a0)] + [C] * h + [rng.randint(0, 9) for _ in range(4)]
        Ps = prefix(s)
        for i in range(h + 1):
            assert Ps[a0 + i] == Ps[a0] + i * C                                            # stretch
            for j in range(i, h + 1):
                assert Ps[a0 + j] - Ps[a0 + i] == (j - i) * C                              # dead_run, left_dead
        t, t2 = rng.randint(0, 6), rng.randint(0, 6)
        aa, bb = rng.randint(0, 20), rng.randint(0, 20)
        s = [aa] * t + [bb] * t2 + [rng.randint(0, 9)]
        Ps = prefix(s)
        for i in range(t + 1):
            for j in range(t2 + 1):
                assert Ps[t + j] - Ps[t - i] == i * aa + j * bb                              # live_run
        # the lane: left pairs of one sum C for k < hh, x(k) = v(2k); stated with pre (pairR v)
        hh = rng.randint(1, 10)
        C = rng.randint(2, 30)
        xs = [rng.randint(0, C) for _ in range(hh + 1)]
        w = [z for k in range(hh) for z in (xs[k], C - xs[k])] + [xs[hh], rng.randint(0, 9)]
        PR = prefix([w[2 * k + 1] + w[2 * k + 2] for k in range(hh)])
        for k in range(hh):
            assert (w[2 * k + 1] + w[2 * k + 2]) + w[2 * k] == C + w[2 * k + 2]            # right_gap
        for j in range(hh + 1):
            assert PR[j] + w[0] == j * C + w[2 * j]                                         # right_point
        for i in range(hh + 1):
            for d in range(hh + 1 - i):
                assert PR[i + d] + w[2 * i] == PR[i] + d * C + w[2 * (i + d)]               # right_run
                if 0 < w[2 * i] < C and 0 < w[2 * (i + d)] < C:                             # right_run_window
                    assert PR[i] + d * C < PR[i + d] + C and PR[i + d] < PR[i] + d * C + C
                for i2 in range(hh + 1 - d):                                                # equal_length_collision
                    assert (PR[i + d] + PR[i2] == PR[i2 + d] + PR[i]) == \
                        (w[2 * (i + d)] + w[2 * i2] == w[2 * (i2 + d)] + w[2 * i])
        # gaps that q divides; a constant gap
        qd = rng.randint(1, 7)
        gs = [qd * rng.randint(0, 9) for _ in range(12)]
        Pg = prefix(gs)
        assert all(x % qd == 0 for x in Pg) and all((Pg[j] - Pg[i]) % qd == 0 for i in range(13) for j in range(i, 13))
        G = qd * rng.randint(0, 9)
        Pc = prefix([G] * 12)
        assert all(x % qd == 0 for x in Pc) and all(Pc[i + r] == Pc[i] + r * G for i in range(6) for r in range(7))
    # minority_inv, minority_at_least: every parity pattern up to length 14
    for n in (14,):
        for bits in itertools.product((1, 2), repeat=n):
            P = prefix(bits)
            ov = op = 0
            for m in range(n + 1):
                if m:
                    ov += bits[m - 1] % 2
                    op += P[m] % 2
                assert ov + P[m] % 2 <= 2 * op
                if ov % 2 == 0:
                    assert ov // 2 <= op
    print("  live_distinct (400 boxes), left/right_is_pairsum, level_colour_*, band, stretch, dead_run, live_run, "
          "right_point, right_gap, right_run, right_run_window, equal_length_collision, gaps_dvd_*, "
          "constant_gap_one_colour, constant_stretch (600 random sequences); minority_inv and minority_at_least for "
          "every parity pattern of length <= 14: hold")
    # no_link_of_cross_distinct: when the cross runs have distinct sums, no EE run meets an OO run
    hold = viol = 0
    for _ in range(3000):
        v = [rng.randint(1, 3 if rng.random() < 0.5 else 40) for _ in range(rng.randint(1, 10))]
        P = prefix(v)
        n = len(v)
        cross = [P[b] - P[a] for a in range(n + 1) for b in range(a + 1, n + 1) if (P[a] - P[b]) % 2]
        ee = {P[b] - P[a] for a in range(n + 1) for b in range(a + 1, n + 1) if P[a] % 2 == 0 and P[b] % 2 == 0}
        oo = {P[b] - P[a] for a in range(n + 1) for b in range(a + 1, n + 1) if P[a] % 2 == 1 and P[b] % 2 == 1}
        if len(cross) == len(set(cross)):
            hold += 1
            assert not (ee & oo)
        elif ee & oo:
            viol += 1
    print("  no_link_of_cross_distinct: %d random sequences with all cross sums distinct have no EE/OO coincidence "
          "(%d others have one, each with repeated cross sums)" % (hold, viol))
    # the flat lane form, counted: 523, 6277, 523 with one odd half reversed, two snakes, in #34 and as 2v + 1
    nd = 0
    for nm, build, ns in [("523", d523, (64, 104, 200, 296)), ("6277", d6277, (64, 128, 320)),
                          ("523 rev O1", lambda n: rev_o1(d523(n)), (64, 96, 200)),
                          ("two snakes", two_snakes, (48, 96, 144, 200))]:
        for n in ns:
            p = build(n)
            t = n // 4
            assert [p[2 * k] + p[2 * k + 1] for k in range(n // 2)] == [n] * t + [n + 2] * t
            for q_ in (p, odd_reading(p)):
                assert left_pairing_count(q_) == t * t + 2 * t                               # two_block_count
            assert S(odd_reading(p)) <= 7 * t * t + 3 * t                                    # two_block_cap
            nd += 1
    print("  the flat lane form at %d sizes of 523, 6277, 523 with one odd half reversed and two snakes: pair sums n then"
          " n + 2, left pairing exactly t^2 + 2t sums in #34 and as 2v + 1, odd count <= 7t^2 + 3t" % nd)


# =====================================================================================================================
# Section 9. ForcedPair.lean
# =====================================================================================================================


def section_forcedpair():
    print("=== Section 9: ForcedPair.lean (CAND-31; the flat 5:3 class) ===")
    rng = random.Random(9)
    nt, nr = check_closed("ForcedPair", 1)
    g = check_params("ForcedPair", ["left_right_apart", "total_is_bound"])
    print("  c_odd_above_cap (%d relations) true; left_right_apart (%d cases), total_is_bound: hold" % (
        nr, g["left_right_apart"]))
    # live_count and the live runs' list
    for t in range(0, 12):
        for Bn in range(0, 25):
            live = [(2 * a, 2 * t + b + 1) for b in range(Bn) for a in range(t + 1)] + \
                   [(2 * t + 1 + c, 2 * t + b + 1) for b in range(Bn) for c in range(b)]
            assert len(set(live)) == len(live) and 2 * len(live) == Bn * (2 * t + 1 + Bn)
    # dead_pairs, dead_same_colour, lane_left_pair, lane_collision, right_run_misses_block, link_forces
    for _ in range(500):
        C = rng.randint(1, 30)
        p0 = rng.randint(0, 5)
        h = rng.randint(0, 7)
        v = [rng.randint(1, 30) for _ in range(p0)]
        for _ in range(h):
            x = rng.randint(0, C)
            v += [x, C - x]
        v += [rng.randint(1, 30) for _ in range(3)]
        P = prefix(v)
        for i in range(h + 1):
            assert P[p0 + 2 * i] == P[p0] + i * C
            if C % 2 == 0:
                assert P[p0 + 2 * i] % 2 == P[p0] % 2
        for i in range(1, h + 1):
            for j in range(i + 1, h + 1):
                a, b, c, d = p0 + 2 * i, p0 + 2 * j, p0, p0 + 2 * (j - i)
                assert a < b and c < d and (a, b) != (c, d) and P[b] + P[c] == P[d] + P[a]
        t = rng.randint(1, 8)
        C = rng.randint(2, 40)
        xs = [rng.randint(1, C - 1) for _ in range(t)]
        w = [z for x in xs for z in (x, C - x)] + [rng.randint(1, 30) for _ in range(4)]
        Pw = prefix(w)
        for i in range(t):
            for j in range(i + 1, t):
                if xs[i] != xs[j]:
                    rr = Pw[2 * j + 1] - Pw[2 * i + 1]
                    assert rr % C != 0                                                     # right_run_misses_block
        for d in range(1, t + 1):
            for i in range(t + 1 - d):
                for i2 in range(t + 1 - d):
                    if i != i2 and i + d < t and i2 + d < t and w[2 * (i + d)] + w[2 * i2] == w[2 * (i2 + d)] + w[2 * i]:
                        a, b, c, e = 2 * i + 1, 2 * (i + d) + 1, 2 * i2 + 1, 2 * (i2 + d) + 1
                        assert Pw[b] + Pw[c] == Pw[e] + Pw[a]                              # lane_collision
    # hole_gives_pair: a duplicate-free list of runs with even positive sums <= T, at least T/2, missing s
    for _ in range(2000):
        T = rng.randint(2, 40)
        s = 2 * rng.randint(1, T // 2)
        evens = [e for e in range(2, T + 1, 2) if e != s]
        L = rng.randint((T + 1) // 2, T)
        objs = [(k, rng.choice(evens)) for k in range(L)] if evens else []
        if T <= 2 * len(objs):
            fs = [f for _, f in objs]
            assert len(fs) != len(set(fs))
    # flat_five_three: 2t odd values first in t pairs of one sum C, then u even values, total <= u(2t + 1 + u)
    stats = {"seq": 0, "ij": 0, "cross": 0, "live": 0}

    def flat53(v, t, u):
        P = prefix(v)
        N = 2 * t + u
        assert P[N] <= u * (2 * t + 1 + u)
        live = [(a, b) for b in range(2 * t + 1, N + 1) for a in range(b) if P[a] % 2 == 0 and P[b] % 2 == 0]
        ls = {}
        livepair = False
        for (a, b) in live:
            s_ = P[b] - P[a]
            if s_ in ls and ls[s_] != (a, b):
                livepair = True
            ls.setdefault(s_, (a, b))
        stats["seq"] += 1
        for i in range(t):
            for j in range(i + 1, t):
                a, b, c, d = 2 * (i + 1), 2 * (j + 1), 0, 2 * (j - i)
                assert a < b and c < d and (a, b) != (c, d) and P[b] + P[c] == P[d] + P[a]
                l, jj = 2 * i + 1, 2 * j + 1
                target = P[jj] - P[l]
                cross = any((k < l and i2 < jj and P[l] - P[k] == P[jj] - P[i2] and (P[l] - P[k]) % 2 == 1) or
                            (l < k and jj < i2 and P[k] - P[l] == P[i2] - P[jj] and (P[k] - P[l]) % 2 == 1)
                            for k in range(N + 1) for i2 in range(N + 1))
                assert cross or livepair, (v, t, u, i, j)
                stats["ij"] += 1
                stats["cross" if cross else "live"] += 1

    for t in range(2, 6):                                                                  # permutations of 1..4t
        n = 4 * t
        for _ in range(25 if t < 5 else 10):
            O = odds_flat(n, rng)
            E = rng.sample(range(2, n + 1, 2), n // 2)
            flat53(O + E, t, 2 * t)
    for _ in range(400):                                                                   # general sequences
        t = rng.randint(2, 5)
        u = rng.randint(1, 8)
        C = 2 * rng.randint(1, 6)
        O = []
        for _ in range(t):
            x = 2 * rng.randint(0, C // 2 - 1) + 1
            O += [x, C - x]
        E = [2 * rng.randint(1, 6) for _ in range(u)]
        if sum(O) + sum(E) <= u * (2 * t + 1 + u):
            flat53(O + E, t, u)
    print("  dead_pairs, dead_same_colour, lane_collision, right_run_misses_block (500 sequences), hole_gives_pair (2000"
          " lists), live_count (t < 12, B < 25): hold")
    print("  flat_five_three on %d arrangements (permutations of 1..4t, t <= 5, and positive sequences in the class): "
          "for all %d pairs i < j < t the dead pair holds, a cross pair in %d, a live pair in the other %d" % (
              stats["seq"], stats["ij"], stats["cross"], stats["live"]))
    n3 = 0
    for _ in range(600):                                                                   # three_run_pair
        n = rng.randint(3, 25)
        v = rng.sample([2 * k + 1 for k in range(1, n + 1)], n)
        P = prefix(v)
        for a in range(n - 2):
            s = v[a] + v[a + 1] + v[a + 2]
            if s <= 2 * n + 1:
                assert any(P[a + 3] + P[p] == P[p + 1] + P[a] for p in range(n))
                n3 += 1
    print("  three_run_pair: %d short three-runs in 600 random odd arrangements each repeat a single value" % n3)


# =====================================================================================================================
# Section 10. HiddenColours.lean
# =====================================================================================================================


def max_one_colour(q, n):
    """the largest number of the n + 1 prefix sums of an ordering of 1..n in one residue class modulo q"""
    cnt = [0] * q
    for v in range(1, n + 1):
        cnt[v % q] += 1
    best = 0
    for c in range(q):
        @lru_cache(maxsize=None)
        def f(state, cur):
            res = 0
            for r in range(q):
                if state[r]:
                    st = list(state)
                    st[r] -= 1
                    nxt = (cur + r) % q
                    res = max(res, (1 if nxt == c else 0) + f(tuple(st), nxt))
            return res
        best = max(best, (1 if c == 0 else 0) + f(tuple(cnt), 0))
    return best


def section_hiddencolours():
    print("=== Section 10: HiddenColours.lean (FAM-112 and FAM-113 to FAM-136, CAND-37, CAND-40, CAND-44, METH-87) ===")
    nt, nr = check_closed("HiddenColours", 46, hand={"band_roots"})
    print("  46 closed theorems (rat_layers_*, layers_*, the tables of FAM-113 to FAM-136; %d relations): true" % nr)
    for qd in (5, 7, 11, 13, 17, 19, 23):
        assert sum(1 for t in range(qd) if ((48 * t + 3) * (48 * t + 12)) % qd == 0) == 2   # band_roots
    g = check_params("HiddenColours", ["junction_reflection"])
    for (qd, n, want) in ((2, 16, 13), (3, 12, 9), (3, 18, 13), (5, 15, 10), (5, 20, 13), (7, 14, 9)):
        formula = n // qd + ((qd - 1) * (n // qd) + 1) // 2 + 1
        assert formula == want == max_one_colour(qd, n)
    for qd in range(2, 101):                                                               # extreme_forced, every q
        forced = F(1, 2) * (F(qd + 1, 2 * qd) ** 2 + (qd - 1) * F(1, 2 * qd) ** 2) - F(1, 2 * qd)
        assert forced == F(qd - 1, 8 * qd)
    prod, vals = F(1, 32), []
    for pr in (3, 5, 7, 11, 13):
        prod *= 1 - F(1, pr * pr)
        vals.append(prod)
    assert vals == [F(1, 36), F(2, 75), F(32, 1225), F(768, 29645), F(18432, 715715)]
    print("  band_roots by enumeration; junction_reflection (%d cases); largest_colour: the exact maximum over all "
          "orderings is 13, 9, 13, 10, 13, 9 for (q, n) = (2,16), (3,12), (3,18), (5,15), (5,20), (7,14), as stated; "
          "extreme_forced's (q-1)/(8q) for every q <= 100; series_partial_products from the primes" %
          g["junction_reflection"])
    # the exact constants that loss_by_kind, odd_loss_by_kind, small_beside_big and forced_by_class add up
    f4717, fb1, fpl = RECOUNT["4717"], RECOUNT["best1"], RECOUNT["the plain two-step"]
    assert F(1, 2) - f4717[0] == F(1, 16) + F(1, 16) + F(467, 13824) == sum(f4717[1:])
    assert (fb1[1], fb1[2], fb1[3], fb1[4]) == (F(1, 16), F(27, 576), F(4, 576), F(11, 320))
    ev_pl = F(1, 4) - fpl[2] - fpl[3]
    od_pl = F(1, 4) - fpl[1] - fpl[4]
    assert ev_pl == F(7, 36) and od_pl == F(49, 320) and fpl[0] + F(1, 576) == fb1[0]
    o523 = fit_rows(d523, [104, 200, 296, 392], lambda p: parity_counts(odd_reading(p)))
    o4717 = fit_rows(d4717, [592, 1168, 1744, 2320], lambda p: parity_counts(odd_reading(p)))
    assert o523 == [F(1, 8), F(31, 128)] and o4717 == [F(67, 512), F(277, 1152)]
    print("  recounted: 4717's loss 1/16 + 1/16 + 467/13824, best1's 1/16 + 27/576 + 11/320 + 4/576, the plain two-step's"
          " 7/36 + 49/320 = 1001/2880 and + 1/576 = 503/1440; 523 as 2v+1 = 1/8 + 31/128, 4717 as 2v+1 = 67/512 + "
          "277/1152 (even- and odd-length runs)")


# =====================================================================================================================
# Section 11. PairSumCeiling.lean
# =====================================================================================================================


def pair_seq(blocks, rng, big):
    """left pairs (v(2i), v(2i+1)) in contiguous blocks of constant sum: blocks = [(len, C)]"""
    v = []
    for ln, C in blocks:
        for _ in range(ln):
            x = rng.randint(0, C)
            v += [x, C - x]
    return v


def section_pairsumceiling():
    print("=== Section 11: PairSumCeiling.lean (CNT-11, FAM-132, FAM-133, METH-90; PAIRED and ODD-PAIRED) ===")
    rng = random.Random(11)
    nt, nr = check_closed("PairSumCeiling", 3, hand={"sumTo_nonEE", "four_minSum_le", "cauchy_schwarz_blocks"})
    print("  mod6_741_slack_vs_211, stacked_cap_values, split_odd_cap_drop (%d relations, s2_741 / c3_741 / cap288_741 "
          "recomputed from their definitions): true" % nr)
    g = check_params("PairSumCeiling", ["mod6_minor_always_1_32", "mod6_741_cap_le_7_16", "mod6_741_cap_eq_7_16_iff",
                                        "k_step_arith", "mul_pred_add", "k_stepR_arith", "flat_half_arith"],
                     mod6_741_cap_le_7_16={"R": 30}, mod6_741_cap_eq_7_16_iff={"R": 30})
    valid = [(a, b, c) for a in range(4) for b in range(4) for c in range(2) if a + b + c == 3]
    assert len(valid) == 7 and [x for x in valid if cap288_741(*x) == 126] == [(3, 0, 0)]
    for K, fr in zip(range(1, 7), (F(3, 8), F(25, 64), F(85, 216), F(101, 256), F(79, 200), F(683, 1728))):
        assert F(19 * K * K - 1, 48 * K * K) == fr
    for m in range(0, 301):
        assert 2 * sum((m - i) + max(2 * (m - i) - 1, 0) for i in range(m)) == 3 * m * m + m   # sumTo_nonEE
        ms = sum(min(l + 2, m - l) for l in range(m))
        assert 4 * ms <= m * m + 4 * m                                                      # four_minSum_le
        ms2 = sum(min(l + 2, m + 2 - l) for l in range(m + 2))
        assert ms2 == ms + m + 3                                                            # minSum_step2
    for _ in range(2000):                                                                   # cauchy_schwarz_blocks
        ls = [rng.randint(0, 20) for _ in range(rng.randint(0, 8))]
        assert sum(ls) ** 2 <= len(ls) * sum(x * x for x in ls)
    print("  the mod-6 lemmas on boxes (%d, %d, %d cases): the cap <= 126 for every a, b, c <= 30, = 126 only at "
          "(3,0,0) among the 7 splits; (19K^2 - 1)/(48K^2) = the stacked caps; sumTo_nonEE, four_minSum_le, minSum_step2 "
          "(m <= 300), cauchy_schwarz_blocks, the arithmetic steps: hold" % (
              g["mod6_minor_always_1_32"], g["mod6_741_cap_le_7_16"], g["mod6_741_cap_eq_7_16_iff"]))
    st = {k: 0 for k in ("const", "eq_const", "two", "blocks", "stretch", "R", "flat_half", "shift")}
    for trial in range(1500):
        big = trial % 3 == 0
        top = 10 ** 6 if big else rng.choice((2, 4, 9, 30))
        m = rng.randint(1, 18 if not big else 14)
        n = 2 * m
        C = rng.randint(0, top)
        v = pair_seq([(m, C)], rng, big)                                                  # const_pair_bound
        Sv = S(v)
        assert 8 * Sv <= 3 * n * n + 6 * n
        st["const"] += 1
        if 8 * Sv == 3 * n * n + 6 * n:
            st["eq_const"] += 1
        C1, C2 = rng.randint(0, top), rng.randint(0, top)                                  # two_pair_sums_bound
        v = []
        for _ in range(m):
            Cx = rng.choice((C1, C2))
            x = rng.randint(0, Cx)
            v += [x, Cx - x]
        assert 16 * S(v) <= 7 * n * n + 12 * n
        st["two"] += 1
        K = rng.randint(1, 5)                                                              # blocks, k-step, 3, 4
        lens = [rng.randint(0, 5) for _ in range(K)]
        bs = [(ln, rng.randint(0, top)) for ln in lens]
        v = pair_seq(bs, rng, big)
        Lb = sum(lens)
        Sv = S(v)
        assert 2 * Sv + sum(x * x for x in lens) <= 4 * Lb * Lb + 3 * Lb
        assert 8 * K * Sv + (2 * Lb) ** 2 <= 4 * K * (2 * Lb) ** 2 + 6 * K * (2 * Lb)
        assert 8 * K * Sv <= (4 * K - 1) * (2 * Lb) ** 2 + 6 * K * (2 * Lb)
        if K == 3:
            assert 24 * Sv <= 11 * (2 * Lb) ** 2 + 18 * (2 * Lb)
        if K == 4:
            assert 32 * Sv <= 15 * (2 * Lb) ** 2 + 24 * (2 * Lb)
        st["blocks"] += 1
        p0 = rng.randint(0, m)                                                             # single_stretch_bound
        hh = rng.randint(0, m - p0)
        v = [rng.randint(0, top) for _ in range(2 * p0)] + pair_seq([(hh, rng.randint(0, top))], rng, big)
        v += [rng.randint(0, top) for _ in range(n - len(v))]
        assert 2 * S(v) + hh * hh <= 4 * m * m + 2 * m + hh
        st["stretch"] += 1
        CR = rng.randint(0, top)                                                           # right pairings
        v = [rng.randint(0, top)] + pair_seq([(m - 1, CR)], rng, big) + [rng.randint(0, top)]
        assert 8 * S(v) <= 3 * n * n + 16 * n
        v = [rng.randint(0, top)]
        for _ in range(m - 1):
            Cx = rng.choice((C1, C2))
            x = rng.randint(0, Cx)
            v += [x, Cx - x]
        v += [rng.randint(0, top)]
        assert 16 * S(v) <= 7 * n * n + 32 * n
        bsR = [(rng.randint(0, 4), rng.randint(0, top)) for _ in range(rng.randint(1, 4))]
        LR = sum(x for x, _ in bsR)
        v = [rng.randint(0, top)] + pair_seq(bsR, rng, big) + [rng.randint(0, top)]
        nR = 2 * (LR + 1)
        KR = len(bsR)
        assert 8 * KR * S(v) + nR * nR <= 4 * KR * nR * nR + 8 * KR * nR + 8 * (LR + 1)
        st["R"] += 1
        w = [rng.randint(0, top) for _ in range(n)]                                         # shift_pairR
        assert S(w) <= 4 * m + S(w[1:n - 1])
        st["shift"] += 1
        h4 = rng.randint(1, 6)                                                             # flat half + K blocks
        Kb = rng.randint(1, 4)
        cuts = sorted(rng.randint(0, h4) for _ in range(Kb - 1))
        lens = [b - a for a, b in zip([0] + cuts, cuts + [h4])]
        pos = rng.randint(0, Kb)
        blocks = [(ln, rng.randint(0, top)) for ln in lens]
        blocks = blocks[:pos] + [(h4, rng.randint(0, top))] + blocks[pos:]
        v = pair_seq(blocks, rng, big)
        n4 = 4 * h4
        Sv = S(v)
        assert 32 * Kb * Sv + n4 * n4 <= 15 * Kb * n4 * n4 + 24 * Kb * n4
        assert 32 * Kb * Sv <= (15 * Kb - 1) * n4 * n4 + 24 * Kb * n4
        pp = rng.randint(0, h4)
        v = [rng.randint(0, top) for _ in range(2 * pp)] + pair_seq([(h4, rng.randint(0, top))], rng, big)
        v += [rng.randint(0, top) for _ in range(n4 - len(v))]
        assert 32 * S(v) <= 15 * n4 * n4 + 20 * n4
        st["flat_half"] += 1
    print("  random sequences (a third with generic values near 10^6): const_pair_bound %d (equality 8S = 3n^2 + 6n "
          "reached %d times), two_pair_sums %d, blocks_collapse / k_step / three_step / four_step %d, single_stretch "
          "%d, const_pairR / two_pairR / k_step_blocksR %d, shift_pairR %d, flat_half_k_steps / _sub / any_other %d: "
          "hold" % (st["const"], st["eq_const"], st["two"], st["blocks"], st["stretch"], st["R"], st["shift"],
                    st["flat_half"]))
    # every permutation of 1..2m (m <= 6) with one pair sum 2m + 1 and two pair sums, in #34 and as 2v + 1
    nperm = 0
    gap_odd, gap_34 = [], []
    for m in range(1, 7):
        n = 2 * m
        pairs = [(k, n + 1 - k) for k in range(1, m + 1)]
        go = g3 = -10 ** 9
        for order in itertools.permutations(pairs):
            for flips in itertools.product((0, 1), repeat=m):
                v = [x for pr, f in zip(order, flips) for x in (pr[::-1] if f else pr)]
                s34, sod = S(v), S(odd_reading(v))
                assert 8 * s34 <= 3 * n * n + 6 * n and 8 * sod <= 3 * n * n + 6 * n
                g3, go = max(g3, 8 * s34 - 3 * n * n - 6 * n), max(go, 8 * sod - 3 * n * n - 6 * n)
                nperm += 1
        gap_odd.append(go)
        gap_34.append(g3)
    assert gap_odd == [0] * 6
    for m in range(2, 5):                                                                   # at most two pair sums
        n = 2 * m
        for perm in itertools.permutations(range(1, n + 1)):
            sums = {perm[2 * i] + perm[2 * i + 1] for i in range(m)}
            if len(sums) <= 2:
                for w in (list(perm), odd_reading(perm)):
                    assert 16 * S(w) <= 7 * n * n + 12 * n
                nperm += 1
    print("  every permutation of 1..2m with one pair sum (m <= 6) and with at most two pair sums (m <= 4), in #34 and "
          "as 2v + 1 (%d permutations): within 3/8 and 7/16 as stated" % nperm)
    print("  const_pair_bound is attained (8S = 3n^2 + 6n) by a one-pair-sum permutation read as 2v + 1 at every m <= 6;"
          " in #34 the best falls short by %s" % ", ".join(str(-x) for x in gap_34))
    for n in (104, 112, 200):                     # the ledger's example of tightness, 523 with one odd half reversed
        w = odd_reading(rev_o1(d523(n)))
        assert len({w[2 * i] + w[2 * i + 1] for i in range(n // 2)}) == 2
        assert len({w[2 * i + 1] + w[2 * i + 2] for i in range(n // 2 - 1)}) == 4
    print("  523 with one odd half reversed (the ledger's example of tightness in c_odd) has two left and four right pair"
          " sums as 2v + 1: it is under two_pair_sums_bound, not an instance of the one-pair-sum hypothesis")


# =====================================================================================================================

if __name__ == "__main__":
    evaluator_selftest()
    for fn in (section_bandsloss, section_boundeddrift, section_checkerboard, section_classsplit, section_colourcap,
               section_crossingruns, section_eoe, section_flatform, section_forcedpair, section_hiddencolours,
               section_pairsumceiling):
        fn()
    print()
    print("ALL MAX SIDE LEMMAS 1 CHECKS PASSED.")

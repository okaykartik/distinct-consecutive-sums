"""Companion check for lean/RelaxTransfer170.lean, lean/RelaxBarrier170.lean and lean/RelaxBarrier170M1920.lean
(Erdős #170: cell witnesses for the continuous relaxation and the discrete relaxation at every K = r·M).

Standard library only; run with `python3 -I checks/relax_barrier170_check.py` from the repository root.
Parses the data and the chunk theorems from the Lean files themselves and recomputes every condition:
  0. the transfer (`transfer` in RelaxTransfer170): on random small witnesses, `blowup A W r` has length r·M + 1, sum
     r·(ΣA + ΣW) and corr >= r·T at every lag 1..r·M, T the least cell or boundary sum (a test of the statement);
  1. each witness file: lengths, mass, every cell sum min(C s, C (s+1)) + E s (s < M) and boundary sum D s
     (1 <= s <= M) at least T, T their exact minimum, `value_bound` 10^7 Q^2 <= V M T, the `coverRange` /
     `boundRange` chunks cover exactly those ranges and the `_upto_` chain ends at M;
  2. the bridge, recomputed from the definition of the measure (cell overlaps and atom terms, no cell formula) at
     rational points, including the tightest cells, x -> 0 and x -> 1: equal to the cell formula and >= M T / Q^2;
  3. the discrete relaxation for r = 1, 2: U = blowup A W r rebuilt, corr U j >= r T at every lag, the bound;
  4. M = 960 only: `barrier_ratio` (4877/2000) and `ceiling_ratio` (2438049/10^6); sanity: every value >= Leech.
"""
import os
import random
import re
import sys
from fractions import Fraction

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FILES = [("RelaxBarrier170.lean", 960, 24380484), ("RelaxBarrier170M1920.lean", 1920, 24374127)]
LEECH = 2.4344672564
failures = []


def check(cond, msg):
    if not cond:
        failures.append(msg)
        print("FAIL:", msg)


def nat(src, name):
    m = re.search(r"^def %s : Nat := (\d+)$" % re.escape(name), src, re.M)
    return int(m.group(1))


def natlist(src, name):
    m = re.search(r"^def %s : List Nat := \[([0-9, ]*)\]$" % re.escape(name), src, re.M)
    return [int(v) for v in m.group(1).split(",")]


def dot_drop(X, Y, d):
    return sum(x * y for x, y in zip(X, Y[d:]))


def sums(A, W, M):
    C = [dot_drop(W, W, s) for s in range(M + 1)]
    E = [dot_drop(A, W, s) + dot_drop(W, A, s + 1) for s in range(M)]
    cover = [min(C[s], C[s + 1]) + E[s] for s in range(M)]
    bound = [C[s] + dot_drop(A, W, s) + dot_drop(W, A, s) for s in range(1, M + 1)]
    return C, E, cover, bound


def blowup(A, W, r):
    M = len(W)
    return [(W[i // r] if i // r < M else 0) + (r * A[i // r] if i % r == 0 else 0) for i in range(r * M + 1)]


def section0():
    print("Section 0: the transfer (RelaxTransfer170.transfer) on random small witnesses")
    src = open(os.path.join(ROOT, "lean", "RelaxTransfer170.lean"), encoding="utf8").read()
    check("(List.range (r * W.length + 1)).map\n    (fun i => W.getD (i / r) 0 + if i % r = 0 then r * A.getD (i / r) 0 else 0)"
          in src.replace("\r\n", "\n"), "blowup is defined as in this check")
    check(re.search(r"^theorem transfer \(A W : List Nat\) \(M T r : Nat\)", src, re.M) is not None, "theorem transfer present")
    rng = random.Random(1700)
    n = 0
    for _ in range(300):
        M = rng.randrange(1, 13)
        A = [rng.choice([0, 0, rng.randrange(1, 9)]) for _ in range(M + 1)]
        W = [rng.choice([0, rng.randrange(1, 9), rng.randrange(1, 9)]) for _ in range(M)]
        _, _, cover, bound = sums(A, W, M)
        T = min(cover + bound)
        for r in range(1, 6):
            U = blowup(A, W, r)
            ok = (len(U) == r * M + 1 and sum(U) == r * (sum(A) + sum(W))
                  and all(dot_drop(U, U, j) >= r * T for j in range(1, r * M + 1)))
            check(ok, f"transfer fails at M = {M}, r = {r}, A = {A}, W = {W}")
            n += ok
    print(f"   {n} of 1500 (witness, r) pairs: length r M + 1, sum r Q, corr >= r T at every lag 1..r M")


def witness(fname, M_expected, V):
    src = open(os.path.join(ROOT, "lean", fname), encoding="utf8").read().replace("\r\n", "\n")
    M, Q, T = nat(src, "M"), nat(src, "Q"), nat(src, "T")
    A, W = natlist(src, "A"), natlist(src, "W")
    print(f"Section 1 ({fname}): the cell certificate, M = {M}, Q = {Q}, T = {T}")
    check(M == M_expected, "M")
    check(len(A) == M + 1 and len(W) == M, "lengths")
    check(sum(A) + sum(W) == Q, "mass")
    C, E, cover, bound = sums(A, W, M)
    check(C[M] == 0, "C M = 0")
    check(min(cover + bound) == T, "T is the exact minimum of the cell and boundary sums")
    check(f"theorem value_bound : 10000000 * (Q * Q) ≤ {V} * ({M} * T) := by decide +kernel" in src, "value_bound statement")
    check(10 ** 7 * Q * Q <= V * M * T, "value_bound holds")
    check(V == -(-(10 ** 7 * Q * Q) // (M * T)), "V is the ceiling")
    cov = [(int(a), int(b)) for a, b in re.findall(r"^theorem cover_\d+ : coverRange A W T (\d+) (\d+) = true := by decide \+kernel$", src, re.M)]
    bnd = [(int(a), int(b)) for a, b in re.findall(r"^theorem bound_\d+ : boundRange A W T (\d+) (\d+) = true := by decide \+kernel$", src, re.M)]
    check(sorted(s for lo, c in cov for s in range(lo, lo + c)) == list(range(M)), "coverRange chunks cover 0..M-1 exactly")
    check(sorted(s for lo, c in bnd for s in range(lo + 1, lo + c + 1)) == list(range(1, M + 1)), "boundRange chunks cover 1..M exactly")
    check(f"theorem cover_upto_{M} : coverRange A W T 0 {M} = true" in src and f"theorem bound_upto_{M} : boundRange A W T 0 {M} = true" in src,
          "the chains end at M")
    work = max(sum(M - s for s in range(lo, lo + c)) for lo, c in cov)
    val = Fraction(Q * Q, M * T)
    print(f"   lengths {len(A)}, {len(W)}; mass = Q; all {M} cell sums and {M} boundary sums >= T (T the minimum); "
          f"chunks {len(cov)} + {len(bnd)} cover the ranges exactly (largest chunk work {work})")
    print(f"   atoms at k/M: {[k for k in range(M + 1) if A[k]]} (mass {sum(A) / Q:.6f}); cells with W > 0: {sum(1 for v in W if v)}")
    print(f"   value Q^2/(M T) = {float(val):.10f} <= {V}/10^7; tightest cells: {sorted(range(M), key=lambda s: cover[s])[:5]}")

    print(f"Section 2 ({fname}): the bridge, from the definition of the measure")
    rng = random.Random(M)
    pts = [(rng.randrange(M), Fraction(rng.randrange(1, 10 ** 6), 10 ** 6)) for _ in range(8)]
    for s in sorted(range(M), key=lambda s: cover[s])[:3]:
        pts += [(s, Fraction(1, 10 ** 6)), (s, Fraction(10 ** 6 - 1, 10 ** 6))]
    pts += [(0, Fraction(1, 10 ** 6)), (M - 1, Fraction(10 ** 6 - 1, 10 ** 6))]

    def f(y):  # Q * density of the a.c. part of rho at y
        return M * W[int(y * M)] if 0 <= y < 1 else 0

    ok = 0
    for s, tau in pts:
        x = (s + tau) / M
        dd = Fraction(0)
        for j in range(M):
            for jp in range(max(0, j + s - 1), min(M, j + s + 3)):
                lo = max(Fraction(j, M), Fraction(jp, M) - x)
                hi = min(Fraction(j + 1, M), Fraction(jp + 1, M) - x)
                if hi > lo:
                    dd += (M * W[j]) * (M * W[jp]) * (hi - lo)
        at = sum(A[k] * (f(Fraction(k, M) + x) + f(Fraction(k, M) - x)) for k in range(M + 1) if A[k])
        gen = dd + at
        cell = M * ((1 - tau) * C[s] + tau * C[s + 1] + E[s])
        good = gen == cell and gen >= M * T
        check(good, f"bridge at s = {s}, tau = {tau}")
        ok += good
    x = Fraction(1, 2) / M
    check(all(not (min(Fraction(1, M), Fraction(d + 1, M) - x) > max(Fraction(0), Fraction(d, M) - x)) for d in range(2, M)),
          "pruning of far cells")
    print(f"   {ok} of {len(pts)} rational points: density from the definition equals the cell formula and is >= M T/Q^2")

    print(f"Section 3 ({fname}): the discrete relaxation at K = r M, r = 1, 2 (relax_ceiling_{M}_all)")
    check(re.search(r"^theorem relax_ceiling_%d_all : ∀ r, 1 ≤ r →$" % M, src, re.M) is not None, "relax_ceiling_all present")
    for r in (1, 2):
        U = blowup(A, W, r)
        K = r * M
        R = min(dot_drop(U, U, j) for j in range(1, K + 1))
        good = len(U) == K + 1 and sum(U) == r * Q and R >= r * T and 10 ** 7 * sum(U) ** 2 <= V * K * (r * T)
        check(good, f"r = {r}")
        print(f"   r = {r}: U = blowup A W {r}, sum U = {r}Q, min corr = {R} >= {r}T: lambda({K}) <= {V}/10^7")

    if M == 960:
        print("Section 4 (M = 960): barrier_ratio and ceiling_ratio")
        check(2000 * Q * Q <= 4877 * 960 * T, "barrier_ratio")
        check(10 ** 6 * Q * Q <= 2438049 * 960 * T, "ceiling_ratio")
        check("theorem barrier_ratio : 2000 * (Q * Q) ≤ 4877 * (960 * T) := by decide +kernel" in src, "barrier_ratio statement")
        check("theorem ceiling_ratio : 1000000 * (Q * Q) ≤ 2438049 * (960 * T) := by decide +kernel" in src, "ceiling_ratio statement")
        print("   2000 Q^2 <= 4877 * 960 T (value < 2.4385) and 10^6 Q^2 <= 2438049 * 960 T (lambda(960) <= 2.438049)")
    check(float(val) >= LEECH, "value >= Leech")
    print(f"   sanity: value - Leech = {float(val) - LEECH:.7f} > 0")


def main():
    section0()
    for fname, M, V in FILES:
        witness(fname, M, V)
    print("ALL CHECKS PASSED" if not failures else f"{len(failures)} FAILURES")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()

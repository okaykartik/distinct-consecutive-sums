#!/usr/bin/env python3
"""
Stdlib-only companion check for the relaxation floors `lean/Floor.lean` (N = 512, REL-3 and REL-4 as first stated,
0.437241) and `lean/Floor128.lean` (N = 128, 0.437134).  They are the N = 512 / 128 companions of
`lean/FloorAbove7_16.lean` (research archive: `erdos34_research/lean_floor/`).  The archive's N = 2048 version,
`Floor2048.lean`, is not mirrored: its kernel check has never finished (archive `lean_floor/README.md`).
Run from the repository root:  python3 -I checks/relaxation_floors_check.py

Scope: Konieczny's class P, the continuum relaxation sup Phi0 of #34; no statement here is a bound on c.  The Lean
theorems `relaxation_floor` and `no_relaxation_bound_below` are conditional on the structure `FloorBridge`, whose
fields (F1) `step_inP` and (F2) `step_value` are the two continuum facts; this check does not prove them.

For each file the cell masses m_j, N, Q and the claimed value are read from the Lean text, and the four kernel
checks are recomputed in exact integer arithmetic from the Lean definitions (`sumL`, `sortDesc`, `checkTop`,
`autoc`, `capSum`, `headCap`, `trapT`, copied in meaning):
    len_ok      the list has N cells
    mass_ok     sum m_j = Q (= 2^40)
    classP_ok   for r = 1..N: N (sum of the r largest m_j)^2 <= r Q^2
    value_ok    claim * 4 N Q^2 <= trapT * scale, trapT = 2 sum_k u_k - u_0, u_k = min(2N a_k, Q^2), a_k = sum_j m_j m_(j+k)
Beyond them, on each witness:
  - the three files share one text for the checker definitions and for `FloorBridge`;
  - trapT equals sum_(k<N) (u_k + u_(k+1)) with u_N = 0 (the trapezoid rule the docstring names);
  - the exact trapezoid value T/(4NQ^2), against the archive README's value for that N;
  - (F1) on this witness at the cell midpoints u = (r + 1/2)h, where (F1)'s convexity says nothing can fail;
  - (F2) on this witness: the exact integral of min(1, rho) for the piecewise-linear rho is at least the trapezoid;
  - negative tests: raising the claim one unit in its last digit above the trapezoid value fails value_ok, and
    moving half of a cell's mass to the heaviest cell fails classP_ok (the archive README's tests on N = 128).
"""

import os
import re
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN_DIR = os.path.join(HERE, "..", "lean")

# The archive README (`lean_floor/README.md`): "Certified values by cell count".
README_VALUES = {128: Fraction(4371348, 10 ** 7), 512: Fraction(4372416, 10 ** 7), 2048: Fraction(4372533, 10 ** 7)}


def read_lean(name):
    with open(os.path.join(LEAN_DIR, name), encoding="utf-8") as fh:
        return fh.read()


def parse(name):
    src = read_lean(name)
    N = int(re.search(r"^def N : Nat := (\d+)$", src, re.M).group(1))
    Q = int(re.search(r"^def Q : Nat := (\d+)$", src, re.M).group(1))
    masses = [int(x) for x in re.search(r"def masses : List Nat := \[([0-9,\s]*)\]", src).group(1).split(",")]
    v = re.search(r"theorem value_ok : (\d+) \* \(4 \* N \* \(Q \* Q\)\) \u2264 trapT masses N Q \* (\d+) :=", src)
    claim = (int(v.group(1)), int(v.group(2)))
    rf = re.search(r"theorem relaxation_floor \(B : FloorBridge\) :\s*\u2203 f, B\.inP f \u2227 "
                   r"B\.le \(B\.ofRat (\d+) (\d+)\) \(B\.cVal f\)", src)
    nb = re.search(r"theorem no_relaxation_bound_below \(B : FloorBridge\) \(U : B\.R\) "
                   r"\(hU : \u2200 f, B\.inP f \u2192 B\.le \(B\.cVal f\) U\) :\s*B\.le \(B\.ofRat (\d+) (\d+)\) U", src)
    assert rf and nb, name
    assert (int(rf.group(1)), int(rf.group(2))) == claim == (int(nb.group(1)), int(nb.group(2))), name
    # the checker definitions and the bridge, as text (from `def sumL` to `theorem len_ok`, and the structure)
    defs = src[src.index("def sumL"):src.index("theorem len_ok")]
    bridge = src[src.index("structure FloorBridge"):src.index("theorem Q_pos")]
    return N, Q, masses, claim, defs, bridge


def check_top(n, q, sorted_desc):
    """checkTop n q 0 0 l, literally."""
    r, pre = 0, 0
    for x in sorted_desc:
        if not n * ((pre + x) * (pre + x)) <= (r + 1) * (q * q):
            return False
        r, pre = r + 1, pre + x
    return True


def autoc(m):
    """a_k = sum_j m_j m_(j+k), k = 0..len - 1 (autoc m m)."""
    return [sum(x * y for x, y in zip(m, m[k:])) for k in range(len(m))]


def trap_t(a, n, q):
    cap = q * q
    u = [min(2 * n * x, cap) for x in a]
    capsum = sum(u)
    head = u[0] if u else 0
    return 2 * capsum - head, u


def exact_integral_scaled(U, C):
    """sum over cells k of int_0^1 min(C, U_k + t (U_(k+1) - U_k)) dt, with U_N = 0 (exact, Fraction)."""
    total = Fraction(0)
    ext = U + [0]
    for k in range(len(U)):
        x0, x1 = ext[k], ext[k + 1]
        if x0 <= C and x1 <= C:
            total += Fraction(x0 + x1, 2)
        elif x0 >= C and x1 >= C:
            total += C
        elif x0 > C > x1:
            t = Fraction(x0 - C, x0 - x1)
            total += t * C + (1 - t) * Fraction(C + x1, 2)
        else:  # x0 < C < x1
            t = Fraction(C - x0, x1 - x0)
            total += t * Fraction(x0 + C, 2) + (1 - t) * C
    return total


def check_file(name, ref):
    N, Q, m, (cnum, cden), defs, bridge = parse(name)
    if ref is not None:
        assert defs == ref[0] and bridge == ref[1], f"{name}: checker definitions differ from Floor.lean"
    # the four kernel checks
    assert len(m) == N                                                             # len_ok
    assert sum(m) == Q == 2 ** 40                                                  # mass_ok
    srt = sorted(m, reverse=True)
    assert check_top(N, Q, srt)                                                    # classP_ok
    a = autoc(m)
    T, u = trap_t(a, N, Q)
    assert cnum * (4 * N * (Q * Q)) <= T * cden                                   # value_ok
    # trapT is the trapezoid sum with u_N = 0
    assert T == sum(u[k] + (u[k + 1] if k + 1 < N else 0) for k in range(N))
    val = Fraction(T, 4 * N * Q * Q)
    assert Fraction(cnum, cden) <= val
    # the archive README's certified value for this N (7 digits)
    assert abs(val - README_VALUES[N]) < Fraction(1, 10 ** 7), (name, float(val))
    # the tightest r in classP, and (F1) at cell midpoints: N (pre_r + m_(r+1)/2)^2 <= (r + 1/2) Q^2
    pre = 0
    worst = None
    for r, x in enumerate(srt):
        slack = Fraction((r + 1) * Q * Q - N * (pre + x) ** 2, (r + 1) * Q * Q)
        if r + 1 < N and (worst is None or slack < worst[0]):   # at r = N it is an equality (mass_ok)
            worst = (slack, r + 1)
        assert 4 * N * (pre + Fraction(x, 2)) ** 2 <= (2 * r + 1) * 2 * Q * Q
        pre += x
    # (F2) on this witness: the exact integral of min(1, rho) is at least the trapezoid value
    exact = exact_integral_scaled([2 * N * x for x in a], Q * Q) / (2 * N * Q * Q)
    assert exact >= val
    # negative tests
    digits = len(str(cden)) - 1
    top = (val * cden).numerator // (val * cden).denominator           # the largest claim value_ok accepts
    assert top >= cnum and not ((top + 1) * (4 * N * (Q * Q)) <= T * cden)
    heavy = max(range(N), key=lambda j: m[j])
    fails = 0
    for j in range(N):
        if j == heavy:
            continue
        mm = list(m)
        half = mm[j] // 2
        mm[j] -= half
        mm[heavy] += half
        if not check_top(N, Q, sorted(mm, reverse=True)):
            fails += 1
    print(f"  {name}: N = {N}, Q = 2^40; len_ok, mass_ok, classP_ok, value_ok hold for claim {cnum}/{cden}")
    print(f"    trapezoid value T/(4NQ^2) = {val.numerator * 10 ** 10 // val.denominator / 10 ** 10:.10f} "
          f"(README {float(README_VALUES[N]):.7f}); largest accepted claim at this scale {top}/10^{digits}")
    print(f"    exact integral of min(1, rho) for this step density = "
          f"{exact.numerator * 10 ** 10 // exact.denominator / 10 ** 10:.10f} >= trapezoid ((F2) on this witness)")
    print(f"    classP: tightest relative slack {float(worst[0]):.3e} at r = {worst[1]} (r < N; at r = N it is 0 "
          f"by mass_ok); midpoints also hold ((F1) "
          f"on this witness); moving half a cell's mass to the heaviest cell fails classP_ok for {fails} of "
          f"{N - 1} cells")
    return defs, bridge, fails, N


def main():
    print("=== Section 1: Floor.lean (N = 512, REL-3 / REL-4 as first stated: 0.437241) ===")
    ref = check_file("Floor.lean", None)
    print("  Section 1 PASSED")
    print("=== Section 2: Floor128.lean (N = 128, 0.437134) ===")
    _, _, fails128, n128 = check_file("Floor128.lean", ref[:2])
    assert fails128 >= 1          # the README's negative test on N = 128 is reproduced
    print("  Section 2 PASSED")
    print()
    print("ALL RELAXATION FLOORS CHECKS PASSED.")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""verify_relax170_witnesses.py -- independent stdlib-only verification of the
Erdos #170 continuous/discrete relaxation witnesses in:
  - RelaxBarrier170.lean       (M = 960,  Q^2/(M*T) <= 24380484/10^7)
  - RelaxBarrier170M1920.lean  (M = 1920, Q^2/(M*T) <= 24374127/10^7)

Reads the exact integer arrays A, W and constants M, Q, T from the Lean source
files, verifies their SHA-256 checksums and summary constants, recomputes every
cell sum min(C[s], C[s+1]) + E[s] (0 <= s < M) and boundary sum D[s]
(1 <= s <= M) in exact integer arithmetic, checks sum(A) + sum(W) == Q and
10^7 * Q^2 <= num * M * T, and spot-checks the blowup weights U = blowup(A, W, r).

Usage:
  python3 -I data_and_checks/verify_relax170_witnesses.py > data_and_checks/verify_relax170_witnesses.log
  python3 -I data_and_checks/verify_relax170_witnesses.py --lean-dir /path/to/lean
"""
import argparse
import hashlib
import re
import sys
import time
from fractions import Fraction
from pathlib import Path

EXPECTED = [
    {
        "filename": "RelaxBarrier170.lean",
        "sha256": "7441fca6ab58b9a7e1eae8dd90772c1492cf3cbf5df33eb959df18be987ad8f1",
        "M": 960,
        "Q": 1561425131,
        "T": 1041666696777844,
        "num": 24380484,
        "extra_ratios": [
            (2000, 4877, "4877/2000"),
            (1000000, 2438049, "2438049/10^6"),
        ],
    },
    {
        "filename": "RelaxBarrier170M1920.lean",
        "sha256": "8696d38caf33038ad9079e2e1eb1a9338af464a608a1f26a0d881e399d8524d4",
        "M": 1920,
        "Q": 15612215425,
        "T": 52083333606313512,
        "num": 24374127,
        "extra_ratios": [],
    },
]


def resolve_lean_dir(cli_dir: str | None) -> Path:
    if cli_dir is not None:
        p = Path(cli_dir)
        if not p.is_dir():
            raise FileNotFoundError(f"--lean-dir not found: {p}")
        return p
    here = Path(__file__).resolve().parent
    candidates = [
        here.parent / "lean",
        Path("lean"),
        Path("../lean"),
    ]
    for c in candidates:
        if (c / "RelaxBarrier170.lean").is_file() and (c / "RelaxBarrier170M1920.lean").is_file():
            return c.resolve()
    raise FileNotFoundError(
        "Could not locate RelaxBarrier170.lean and RelaxBarrier170M1920.lean; pass --lean-dir"
    )


def parse_lean_witness(path: Path) -> tuple[str, int, int, int, int, list[int], list[int]]:
    raw = path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    text = raw.decode("utf-8")

    def grab_int(name: str) -> int:
        m = re.search(rf"^def\s+{name}\s*:\s*Nat\s*:=\s*(\d+)\b", text, re.M)
        if not m:
            raise ValueError(f"Missing def {name} in {path}")
        return int(m.group(1))

    def grab_list(name: str) -> list[int]:
        m = re.search(rf"^def\s+{name}\s*:\s*List\s+Nat\s*:=\s*\[([^\]]*)\]", text, re.M)
        if not m:
            raise ValueError(f"Missing def {name} in {path}")
        body = m.group(1).strip()
        if not body:
            return []
        return [int(tok.strip()) for tok in body.split(",")]

    m_val = grab_int("M")
    q_val = grab_int("Q")
    t_val = grab_int("T")
    a_list = grab_list("A")
    w_list = grab_list("W")

    mv = re.search(
        r"^theorem\s+value_bound\s*:\s*10000000\s*\*\s*\(Q\s*\*\s*Q\)\s*(?:≤|<=)\s*(\d+)\s*\*\s*\((\d+)\s*\*\s*T\)",
        text,
        re.M,
    )
    if not mv:
        raise ValueError(f"Missing theorem value_bound in {path}")
    num_val = int(mv.group(1))
    m_in_vb = int(mv.group(2))
    if m_in_vb != m_val:
        raise ValueError(f"M mismatch in value_bound: {m_in_vb} != {m_val}")

    return digest, m_val, q_val, t_val, num_val, a_list, w_list


def dot_drop(x: list[int], y: list[int], d: int) -> int:
    if d >= len(y):
        return 0
    lim = min(len(x), len(y) - d)
    return sum(x[i] * y[i + d] for i in range(lim))


def blowup(a: list[int], w: list[int], r: int) -> list[int]:
    m = len(w)
    out = []
    for i in range(r * m + 1):
        q, rem = divmod(i, r)
        base = w[q] if q < len(w) else 0
        atom = r * a[q] if (rem == 0 and q < len(a)) else 0
        out.append(base + atom)
    return out


def verify_one(lean_dir: Path, spec: dict) -> None:
    t0 = time.perf_counter()
    path = lean_dir / spec["filename"]
    digest, M, Q, T, num, A, W = parse_lean_witness(path)

    assert digest == spec["sha256"], f"SHA-256 mismatch for {path}: {digest} != {spec['sha256']}"
    assert M == spec["M"], f"M mismatch: {M} != {spec['M']}"
    assert Q == spec["Q"], f"Q mismatch: {Q} != {spec['Q']}"
    assert T == spec["T"], f"T mismatch: {T} != {spec['T']}"
    assert num == spec["num"], f"num mismatch: {num} != {spec['num']}"
    assert len(A) == M + 1, f"len(A)={len(A)} != {M + 1}"
    assert len(W) == M, f"len(W)={len(W)} != {M}"

    mass_sum = sum(A) + sum(W)
    assert mass_sum == Q, f"sum(A)+sum(W)={mass_sum} != Q={Q}"

    # Precompute C[s] for 0 <= s <= M
    C = [dot_drop(W, W, s) for s in range(M + 1)]
    assert C[M] == 0

    min_cell = None
    min_cell_s = -1
    for s in range(M):
        E_s = dot_drop(A, W, s) + dot_drop(W, A, s + 1)
        val = min(C[s], C[s + 1]) + E_s
        assert T <= val, f"Cell failure at s={s}: {val} < T={T}"
        if min_cell is None or val < min_cell:
            min_cell = val
            min_cell_s = s

    min_bound = None
    min_bound_s = -1
    for s in range(1, M + 1):
        D_s = C[s] + dot_drop(A, W, s) + dot_drop(W, A, s)
        assert T <= D_s, f"Boundary failure at s={s}: {D_s} < T={T}"
        if min_bound is None or D_s < min_bound:
            min_bound = D_s
            min_bound_s = s

    assert min(min_cell, min_bound) == T, (
        f"min(min_cell={min_cell}, min_bound={min_bound}) != T={T}"
    )

    lhs = 10_000_000 * (Q * Q)
    rhs = num * (M * T)
    assert lhs <= rhs, f"Ratio failure: {lhs} > {rhs}"

    for denom, numer, label in spec["extra_ratios"]:
        assert denom * (Q * Q) <= numer * (M * T), f"Extra ratio {label} failed"

    # Spot-check discrete blowup transfer for r = 1, 2
    for r in (1, 2):
        U = blowup(A, W, r)
        assert len(U) == r * M + 1
        assert sum(U) == r * Q
        for j in range(1, r * M + 1):
            c_j = dot_drop(U, U, j)
            assert r * T <= c_j, f"Blowup r={r} lag j={j}: {c_j} < {r * T}"
        assert 10_000_000 * (sum(U) ** 2) <= num * ((M * r) * (r * T))

    ratio = Fraction(Q * Q, M * T)
    approx = float(ratio)
    dt = time.perf_counter() - t0
    print(f"=== {spec['filename']} (M = {M}) ===")
    print(f"  sha256       : {digest}  [MATCH]")
    print(f"  len(A),len(W): {len(A)}, {len(W)}  [OK]")
    print(f"  Q = sum(A+W) : {Q}  [EXACT]")
    print(f"  T            : {T}")
    print(f"  min cell     : {min_cell} at s={min_cell_s}  (>= T: OK)")
    print(f"  min boundary : {min_bound} at s={min_bound_s}  (>= T: OK)")
    print(f"  10^7 * Q^2   : {lhs}")
    print(f"  {num}*{M}*T : {rhs}  (margin = {rhs - lhs})")
    print(f"  Q^2 / (M*T)  : {ratio.numerator} / {ratio.denominator} = {approx:.10f} <= {num / 1e7:.7f}")
    print(f"  blowup r=1,2 : all {M + 2 * M} lags >= r*T  [OK]")
    print(f"  elapsed      : {dt:.3f} s")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean-dir", default=None, help="Directory containing RelaxBarrier170*.lean")
    args = ap.parse_args()

    t_start = time.perf_counter()
    lean_dir = resolve_lean_dir(args.lean_dir)
    print(f"Lean source dir: {lean_dir}")
    for spec in EXPECTED:
        verify_one(lean_dir, spec)
    total = time.perf_counter() - t_start
    print(f"Total elapsed: {total:.3f} s")
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())

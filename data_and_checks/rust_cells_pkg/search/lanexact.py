"""Exact leading constant of a lane design, straight from the block (no sampling, no counting).
f(tau) (covered measure per window) is piecewise linear with corners at p/q, q = difference of two endpoint
slopes; lanexact.exe evaluates f exactly at every candidate corner, here we integrate the linear pieces exactly.
Prints, per m class: S/m^2 and S/n^2 as reduced fractions, plus the true corner grid B and W = N*B.
Usage: python -I lanexact.py design.txt [design2.txt ...]"""
import sys, os, subprocess, time
from fractions import Fraction as F
from math import lcm
HERE = os.path.dirname(os.path.abspath(__file__))

def exact(path):
    t0 = time.time()
    out = subprocess.run([os.path.join(HERE, "lanexact.exe")], stdin=open(path), capture_output=True, text=True).stdout.split("\n")
    hdr = dict(kv.split("=") for kv in out[0].split()[1:])
    N, L, Q, M = int(hdr["N"]), int(hdr["L"]), int(hdr["Q"]), int(hdr["M"])
    pts = []
    for line in out[1:]:
        if not line.strip(): continue
        v = list(map(int, line.split()))
        p, q = v[0], v[1]
        pts.append((F(p, q), [F(x, q * L * Q) for x in v[2:]]))
    res = []
    for m0 in range(M):
        area = F(0); corners = []
        for k in range(len(pts) - 1):
            (t1, f1), (t2, f2) = pts[k], pts[k + 1]
            area += (t2 - t1) * (f1[m0] + f2[m0]) / 2
            if 0 < k:
                (t0_, f0) = pts[k - 1]
                if (f1[m0] - f0[m0]) * (t2 - t1) != (f2[m0] - f1[m0]) * (t1 - t0_):
                    corners.append(t1)
        B = lcm(*[c.denominator for c in corners]) if corners else 1
        res.append((m0, area, area / (N * N), B))
    return N, M, hdr, res, time.time() - t0

if __name__ == "__main__":
    for path in sys.argv[1:]:
        N, M, hdr, res, dt = exact(path)
        best = max(res, key=lambda r: r[2])
        print(f"== {path}: N={N} M={M} candidates={hdr['candidates']} ({dt:.2f}s)")
        for m0, a, c, B in res:
            print(f"   m == {m0} (mod {M}):  S/m^2 = {a}   S/n^2 = {c} = {float(c):.10f}   corner grid 1/{B}, W = N*B = {N*B}")
        print(f"   BEST: S/n^2 = {best[2]} = {float(best[2]):.10f}")

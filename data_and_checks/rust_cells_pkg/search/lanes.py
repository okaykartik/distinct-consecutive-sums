"""Block-design toolkit for the lane scorer (lanefast.exe).

A design is a tuple of blocks; a block is a tuple of lanes (a, b, c): the lane's value in period i
(0 <= i < m) is a*m + b + c*i.  The permutation is block 0 period 0 lanes, block 0 period 1 lanes, ...
n = N*m with N = total number of lanes.  Every block needs the same sum of a and sum of c = 0.
"""
import os, subprocess, itertools, random

HERE = os.path.dirname(os.path.abspath(__file__))
EXE = os.path.join(HERE, "lanefast.exe")

AGENT16 = (((2, -1, -2), (6, 1, 2), (4, -1, -2), (4, 1, 2)),
           ((6, 0, -2), (2, 2, 2), (0, 2, 2), (8, 0, -2)))


def N_of(d):
    return sum(len(b) for b in d)


def fmt(d):
    s = f"{N_of(d)} {len(d)}\n"
    for bl in d:
        s += f"{len(bl)}\n" + "".join(f"{a} {b} {c}\n" for a, b, c in bl)
    return s


def valid_sums(d):
    sa = [sum(l[0] for l in bl) for bl in d]
    sc = [sum(l[2] for l in bl) for bl in d]
    return len(set(sa)) == 1 and all(x == 0 for x in sc)


def perm(d, m):
    out = []
    for bl in d:
        for i in range(m):
            for a, b, c in bl:
                out.append(a * m + b + c * i)
    return out


def is_perm(d, m):
    p = perm(d, m)
    return sorted(p) == list(range(1, len(p) + 1))


def score(designs, samples=400, coarse=None, tol=None, extra=()):
    """Returns list of (S/n^2, best_m0, M, L, raw line) per design (value -1 if invalid / skipped).
    coarse/tol default to env LANE_COARSE (0 = off) / LANE_TOL (0.0003)."""
    if not designs:
        return []
    if coarse is None:
        coarse = int(os.environ.get("LANE_COARSE", "0"))
    if tol is None:
        tol = float(os.environ.get("LANE_TOL", "0.0003"))
    inp = "".join(fmt(d) for d in designs)
    args = [EXE, str(samples), str(coarse), str(tol)] + list(extra)
    out = subprocess.run(args, input=inp, capture_output=True, text=True).stdout
    lines = [l for l in out.split("\n") if l and not l.startswith("  ")]
    res = []
    for line in lines:
        try:
            v = float(line.split("S/n^2=")[1].split()[0])
            m0 = int(line.split("best_m0=")[1].split()[0])
            M = int(line.split("M=")[1].split()[0])
            L = int(line.split("L=")[1].split()[0])
        except Exception:
            v, m0, M, L = -1.0, -1, 0, 0
        res.append((v, m0, M, L, line))
    assert len(res) == len(designs), (len(res), len(designs), out[:500])
    return res


# ---- transformations -------------------------------------------------------------------------
def rev(l):
    """Same value set, opposite direction: a m + b + c i  ->  (a + c) m + (b - c) - c i."""
    a, b, c = l
    return (a + c, b - c, -c)


def rewrite(bl):
    """Exact rewrite of a period-p block at parameter 2m as a period-2p block at parameter m
    (old periods 2i, 2i+1 -> new period i).  Same permutation."""
    return tuple((2 * a, b, 2 * c) for a, b, c in bl) + tuple((2 * a, b + c, 2 * c) for a, b, c in bl)


def shuffle(bl):
    """Perfect shuffle at parameter 2m: new period i = [old period i, old period m+i]."""
    return tuple((2 * a, b, c) for a, b, c in bl) + tuple((2 * a + c, b, c) for a, b, c in bl)


def shuffle_rev2(bl):
    """new period i = [old period i, old period 2m-1-i]  (second half read backwards)."""
    return tuple((2 * a, b, c) for a, b, c in bl) + tuple((2 * a + 2 * c, b - c, -c) for a, b, c in bl)


def shuffle_rev1(bl):
    """new period i = [old period m-1-i, old period m+i]  (first half read backwards)."""
    return tuple((2 * a + c, b - c, -c) for a, b, c in bl) + tuple((2 * a + c, b, c) for a, b, c in bl)


def shuffle_swap(bl):
    """new period i = [old period m+i, old period i]."""
    return tuple((2 * a + c, b, c) for a, b, c in bl) + tuple((2 * a, b, c) for a, b, c in bl)


def interleave_lanes(x, y):
    """new block whose lanes alternate x0 y0 x1 y1 ... (same length tuples)."""
    return tuple(v for pair in zip(x, y) for v in pair)


# ---- neighbourhoods --------------------------------------------------------------------------
def neighbours(d, cross=True):
    out = []
    K = len(d)
    for k in range(K):
        bl = d[k]
        n = len(bl)
        for i, j in itertools.combinations(range(n), 2):          # swap two lane positions
            nb = list(bl); nb[i], nb[j] = nb[j], nb[i]
            out.append(d[:k] + (tuple(nb),) + d[k + 1:])
        for i, j in itertools.combinations(range(n), 2):          # balanced pair of reversals
            if bl[i][2] * bl[j][2] < 0 and abs(bl[i][2]) == abs(bl[j][2]):
                nb = list(bl); nb[i] = rev(nb[i]); nb[j] = rev(nb[j])
                out.append(d[:k] + (tuple(nb),) + d[k + 1:])
    if cross:   # exchange lanes between blocks when (a, c) agree, or exchange a lane with its reverse partner
        for k1, k2 in itertools.combinations(range(K), 2):
            for i in range(len(d[k1])):
                for j in range(len(d[k2])):
                    x, y = d[k1][i], d[k2][j]
                    cand = []
                    if x[0] == y[0] and x[2] == y[2] and x != y:
                        cand.append((y, x))
                    rx, ry = rev(x), rev(y)
                    if rx[0] == y[0] and rx[2] == y[2] and ry[0] == x[0] and ry[2] == x[2]:
                        pass
                    for nx, ny in cand:
                        b1 = list(d[k1]); b2 = list(d[k2]); b1[i] = nx; b2[j] = ny
                        nd = list(d); nd[k1] = tuple(b1); nd[k2] = tuple(b2)
                        out.append(tuple(nd))
    return out


def canon(d):
    return d


def climb(d, samples=200, coarse=0, maxrounds=100, log=print, cross=True, first_best=None):
    """Best-improvement hill climb; returns (value, design, m0)."""
    r = score([d], samples, coarse)[0]
    best, bm0 = r[0], r[1]
    log(f"  start {best:.7f} (m0={bm0}, M={r[2]}, L={r[3]})")
    seen = {d}
    for rnd in range(maxrounds):
        nbs = [x for x in neighbours(d, cross) if x not in seen]
        if not nbs:
            break
        seen.update(nbs)
        res = score(nbs, samples, coarse)
        k = max(range(len(nbs)), key=lambda i: res[i][0])
        if res[k][0] <= best + 1e-7:
            log(f"  round {rnd}: {len(nbs)} nbrs, best nbr {res[k][0]:.7f} -> local optimum")
            break
        best, d, bm0 = res[k][0], nbs[k], res[k][1]
        log(f"  round {rnd}: {len(nbs)} nbrs -> {best:.7f} (m0={bm0}, M={res[k][2]}, L={res[k][3]})")
    return best, d, bm0

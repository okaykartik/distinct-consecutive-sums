"""paperdef.py -- the objects of lower_new.tex, built from the TEXT of lower_new.tex.

tau_rows()         the 35 rows of Table tau, parsed from the lines between %%TAU-BEGIN and %%TAU-END
img_rows()         the intervals printed in the proof of Lemma lower:lem:perm (between %%IMG-BEGIN and %%IMG-END)
pi_paper(n)        the arrangement pi_n as Definition def:family words it (numpy, entry by entry formulas)
pi_lean(n, cells)  the Lean definition piT8G360 transcribed line by line, with the Lean cell table
progressions()     the 40 progressions of Lemma lower:lem:prog / Table lower:tab:prog, as integer data
                   (A, B, C, beta, e, L, p, s, o, block) with a_U = A t H + B t + C, H = 5760 t
"""
import os, re
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
TEX = os.path.join(HERE, "..", "..", "paper", "sections", "03_lower.tex")
# the proof of Lemma lower:lem:perm (with the list of intervals) is in the supplement
TEX_SUPP = os.path.join(HERE, "..", "..", "paper", "supp", "S_sec3.tex")


def _between(a, b):
    """the lines strictly between the line that is exactly `a` and the line that is exactly `b`"""
    lines = open(TEX, encoding="utf-8").read().splitlines() + open(TEX_SUPP, encoding="utf-8").read().splitlines()
    ia, ib = lines.index(a), lines.index(b)
    assert ia < ib
    return "\n".join(lines[ia + 1:ib])


def tau_rows():
    """rows (j, vlo, vhi, c, kind, const, delta, omega); b = v + const if kind == '+', b = const - v if kind == '-'."""
    rows = []
    for line in _between("%%TAU-BEGIN", "%%TAU-END").splitlines():
        line = line.strip()
        if not line or line.startswith("\\addlinespace"):
            continue
        assert line.endswith("\\\\"), line
        f = [x.strip().strip("$").replace("$", "") for x in line[:-2].split("&")]
        assert len(f) == 12, line
        for g in (f[:6], f[6:]):
            if not any(g):
                continue
            j = int(g[0])
            m = re.fullmatch(r"(\d+)--(\d+)", g[1])
            vlo, vhi = (int(m.group(1)), int(m.group(2))) if m else (int(g[1]), int(g[1]))
            c = int(g[2])
            m1 = re.fullmatch(r"v([+-])(\d+)", g[3])
            m2 = re.fullmatch(r"(\d+)-v", g[3])
            if m1:
                kind, const = "+", int(m1.group(2)) * (1 if m1.group(1) == "+" else -1)
            else:
                assert m2, g
                kind, const = "-", int(m2.group(1))
            rows.append((j, vlo, vhi, c, kind, const, int(g[4]), int(g[5])))
    rows.sort(key=lambda r: (r[0], r[1]))
    return rows


def img_rows():
    out = []
    for line in _between("%%IMG-BEGIN", "%%IMG-END").splitlines():
        m = re.search(r"c=(\d):", line)
        if not m:
            continue
        for lo, hi, j in re.findall(r"\[(\d+),(\d+)\]_\{(\d)\}", line):
            out.append((int(m.group(1)), int(lo), int(hi), int(j)))
    return out


RHO = [4 * c + 3 if c <= 3 else 4 * c - 15 for c in range(8)]


def tau_cells(rows=None):
    """tau as arrays over (j, v): c, b, delta, omega; and the number of rows that contain each (j, v)."""
    rows = rows or tau_rows()
    C = -np.ones((8, 360), dtype=np.int64)
    B = -np.ones((8, 360), dtype=np.int64)
    D = -np.ones((8, 360), dtype=np.int64)
    O = -np.ones((8, 360), dtype=np.int64)
    cnt = np.zeros((8, 360), dtype=np.int64)
    for (j, vlo, vhi, c, kind, const, dl, om) in rows:
        v = np.arange(vlo, vhi + 1)
        C[j, v] = c
        B[j, v] = v + const if kind == "+" else const - v
        D[j, v] = dl
        O[j, v] = om
        cnt[j, v] += 1
    return C, B, D, O, cnt


def params(n):
    t = 480 * ((n - 57600) // 5529600) + 5
    return t, 1440 * t, 11520 * t


def pi_paper(n):
    """Definition def:family, as printed."""
    if n < 57600:
        return np.arange(1, n + 1, dtype=np.int64)
    t, m, N = params(n)
    C, B, D, O, cnt = tau_cells()
    assert (cnt == 1).all()
    out = np.zeros(n, dtype=np.int64)
    i = np.arange(m)
    out[0:2 * m:2] = 4 * (m - i) - 2                      # lower even block: pairs (4(m-i)-2, 4i+4)
    out[1:2 * m:2] = 4 * i + 4
    out[2 * m:4 * m:2] = 4 * m + 4 * (m - i) - 2          # upper even block
    out[2 * m + 1:4 * m:2] = 4 * m + 4 * i + 4
    k = np.arange(2 * m)                                   # odd block: k = 8 t v + 8 u + j
    v = k // (8 * t)
    u = (k - 8 * t * v) // 8
    j = k - 8 * t * v - 8 * u
    c, b, dl, om = C[j, v], B[j, v], D[j, v], O[j, v]
    up = np.where(dl == 0, u, t - 1 - u)
    lam = 16 * (b * t + up) + np.array(RHO)[c]
    out[4 * m:8 * m:2] = np.where(om == 0, lam, N - lam)
    out[4 * m + 1:8 * m:2] = np.where(om == 0, N - lam, lam)
    out[N:] = np.arange(N + 1, n + 1)                      # tail
    return out


def pi_lean(n, cells):
    """def piT8G360 (n p : Nat) of the Lean source, for all p < n at once; cells = the 2880 rows of getCell."""
    t = 0 if n < 57600 else 480 * ((n - 57600) // 5529600) + 5        # tParam
    m = 1440 * t
    p = np.arange(n, dtype=np.int64)
    out = p + 1                                                         # else p + 1
    if t == 0:
        return out
    cell = np.array(cells, dtype=np.int64)
    # if p < 2 * m
    s = p < 2 * m
    i = p // 2
    out = np.where(s, np.where(p % 2 == 0, 4 * (m - 1 - i) + 2, 4 * i + 4), out)
    # else if p < 4 * m
    s2 = (~s) & (p < 4 * m)
    q = p - 2 * m
    i = q // 2
    out = np.where(s2, np.where(q % 2 == 0, 4 * m + 4 * (m - 1 - i) + 2, 4 * m + 4 * i + 4), out)
    # else if p < 8 * m
    s3 = (~s) & (~s2) & (p < 8 * m)
    q = np.where(s3, p - 4 * m, 0)
    pairIdx = q // 2
    oriBit = q % 2
    g = pairIdx // (8 * t)
    rem = pairIdx % (8 * t)
    u = rem // 8
    tr = rem % 8
    c = cell[tr * 360 + g]
    fam, h, dr, ori = c[:, 0], c[:, 1], c[:, 2], c[:, 3]
    ab = fam // 4
    rho = fam % 4
    up = np.where(dr == 1, t - 1 - u, u)
    idx = 4 * (h * t + up) + rho
    lo = 4 * idx + np.where(ab == 1, 1, 3)
    out = np.where(s3, np.where(oriBit == ori, lo, 8 * m - lo), out)
    return out


def progressions():
    """The 40 progressions in the order: the five of the first display of Lemma lower:lem:prog, then the rows of
    Table tau in the order (j, v).  Each is a dict with integers
       A, B, C   (a_U = A*t*H + B*t + C, H = 5760 t),  beta, e  (difference beta*H + e),  L  (L*t terms),
       p, s, o   (U_i = P_{p t + s i + o}),  blk  (0 lower even, 1 upper even, 2 odd).
    All of it is computed from the formulas printed in the lemma (m = 1440 t, H = 5760 t, N = 11520 t)."""
    P = []
    P.append(dict(A=0, B=0, C=0, beta=1, e=2, L=1440, p=0, s=2, o=0, blk=0))                    # (H+2) i
    P.append(dict(A=0, B=5760, C=-2, beta=1, e=-2, L=1440, p=0, s=2, o=1, blk=0))               # H-2 + (H-2) i
    # m(H+2) = 1440 t H + 2880 t
    P.append(dict(A=1440, B=2880, C=0, beta=3, e=2, L=1440, p=2880, s=2, o=0, blk=1))
    # m(H+2) + 2H - 2 = 1440 t H + (2880 + 11520) t - 2
    P.append(dict(A=1440, B=2880 + 11520, C=-2, beta=3, e=-2, L=1440, p=2880, s=2, o=1, blk=1))
    # H(H+1) = 5760 t H + 5760 t
    P.append(dict(A=5760, B=5760, C=0, beta=2, e=0, L=2880, p=5760, s=2, o=0, blk=2))
    for (j, vlo, vhi, c, kind, const, dl, om) in tau_rows():
        v0, ell = vlo, vhi - vlo + 1
        b0 = v0 + const if kind == "+" else const - v0
        # lambda_0 = 16 b0 t + rho_c  (delta = 0)   or   16 (b0+1) t - 16 + rho_c  (delta = 1)
        lt, lc = (16 * b0, RHO[c]) if dl == 0 else (16 * (b0 + 1), RHO[c] - 16)
        # mu_0 = lambda_0 (omega = 0) or N - lambda_0 = 11520 t - lambda_0 (omega = 1)
        mt, mc = (lt, lc) if om == 0 else (11520 - lt, -lc)
        # a = H(H+1) + 2H(8 v0 t + j) + mu_0 = (5760 + 16 v0) t H + (5760 + 11520 j + mt) t + mc
        P.append(dict(A=5760 + 16 * v0, B=5760 + 11520 * j + mt, C=mc, beta=16, e=16 * (-1) ** (dl + om),
                      L=ell, p=5760 + 16 * v0, s=16, o=2 * j + 1, blk=2))
    return P

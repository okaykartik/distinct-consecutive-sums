"""Staircase-profile lane designs (unequal block means), n = 8m.
E_lo: even values in [2, 4m]; E_hi: even values in [4m+2, 8m]; O: odd values in [1, 8m-1].
Lane options (value a*m + b + c*i, i < m):
  even half-range [lo4, lo4+4]: step-4 (residues 2, 0 mod 4) or step-2 (segments of length 2)
  odd [0, 8]: step-2 (4 segments), step-4 (2 segments x residues 1,3), step-8 (residues 1,3,5,7)
Blocks keep sum c = 0 (constant period sum inside each block) but block means differ.
Scored by exact distinct-sum counts (countbatch) at several consecutive m (best-class proxy)."""
import sys, os, itertools, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lanes import fmt, is_perm

def up(a, b, c): return (a, b, c)
def rev(l): a, b, c = l; return (a + c, b - c, -c)

def even_lanes(base, kind):
    # base = 0 (E_lo, values 2..4m) or 4 (E_hi, values 4m+2..8m)
    if kind == 4:
        return [(base, 2, 4), (base, 4, 4)]
    return [(base, 2, 2), (base + 2, 2, 2)]

def odd_lanes(kind):
    if kind == 2:
        return [(2 * s, 1, 2) for s in range(4)]
    if kind == 4:
        return [(0, 1, 4), (0, 3, 4), (4, 1, 4), (4, 3, 4)]
    return [(0, r, 8) for r in (1, 3, 5, 7)]

def two_lane_blocks(l1, l2):
    """all orders x one-up-one-down orientations of a 2-lane block (sum c = 0 needs equal |c|)."""
    out = []
    for x, y in ((l1, l2), (l2, l1)):
        out.append((x, rev(y))); out.append((rev(x), y))
    return out

def counts(designs, ms):
    exe = os.path.join(os.path.dirname(os.path.abspath(__file__)), "countbatch.exe")
    out = subprocess.run([exe] + [str(m) for m in ms], input="".join(fmt(d) for d in designs), capture_output=True, text=True).stdout
    return [[float(x) for x in l.split()] for l in out.strip().split("\n")]

if __name__ == "__main__":
    # sanity: flat 523 design and a simple staircase
    d523 = (((0, 1, 4), (8, -1, -4)), ((0, 3, 4), (8, -3, -4)), ((8, -2, -4), (0, 4, 4)), ((4, -2, -4), (4, 4, 4)))
    stair = (two_lane_blocks(*even_lanes(0, 4))[0], two_lane_blocks(*even_lanes(4, 4))[0],
             ((0, 1, 4), rev((4, 3, 4))), (rev((0, 3, 4)), (4, 1, 4)))
    for name, d in (("523 flat", d523), ("simple staircase", stair)):
        print(name, is_perm(d, 30) and is_perm(d, 31), [round(v, 5) for v in counts([d], [300, 301, 302, 303])[0]])

"""Phase search on staircase designs.  A block's lanes (a, b, c) over m = P*m' periods split into P phase-blocks of
m' periods: phase k uses (P*a + c*k, b, c).  Each phase-block gets its own lane order and balanced flips.
Coordinate ascent over phase-blocks, scored by exact counts (best of 4 consecutive m').  Usage: stairphase.py P [starts]"""
import sys, os, json, itertools, random
sys.path.insert(0, '.')
from stair import counts, rev
from lanes import is_perm, fmt
P = int(sys.argv[1]); NS = int(sys.argv[2]) if len(sys.argv) > 2 else 6
rng = random.Random(P)
top = [tuple(tuple(tuple(l) for l in bl) for bl in d) for v, d in json.load(open("stair/sweep_top.json"))]
def phase_lanes(bl, k): return [(P * a + c * k, b, c) for a, b, c in bl]
def variants(lanes):
    out = set(); p = len(lanes)
    ups = [i for i in range(p)]
    for perm in itertools.permutations(lanes):
        out.add(perm)
        idx_up = [i for i in range(p) if perm[i][2] > 0]; idx_dn = [i for i in range(p) if perm[i][2] < 0]
        for nf in range(1, min(len(idx_up), len(idx_dn)) + 1):
            for su in itertools.combinations(idx_up, nf):
                for sd in itertools.combinations(idx_dn, nf):
                    fl = set(su) | set(sd)
                    out.add(tuple(rev(l) if i in fl else l for i, l in enumerate(perm)))
    return sorted(out)
mp = max(2, 300 // P); MS = [mp, mp + 1, mp + 2, mp + 3]          # n = 8 * P * m'
def score(ds): return [max(c) for c in counts(ds, MS)]
results = []
for si, d0 in enumerate(top[:NS]):
    phases = [[tuple(phase_lanes(bl, k)) for k in range(P)] for bl in d0]   # phases[block][k]
    flat = lambda ph: tuple(pb for blk in ph for pb in blk)
    cur = score([flat(phases)])[0]
    improved = True
    while improved:
        improved = False
        for b in range(len(phases)):
            for k in range(P):
                cands = []
                for v in variants(list(phases[b][k])):
                    ph2 = [list(x) for x in phases]; ph2[b][k] = v; cands.append(ph2)
                vals = score([flat(c) for c in cands])
                j = max(range(len(cands)), key=lambda i: vals[i])
                if vals[j] > cur + 1e-7:
                    cur, phases, improved = vals[j], cands[j], True
    d = flat(phases)
    assert is_perm(d, 12) and is_perm(d, 13)
    results.append((cur, d))
    print(f"start {si}: {cur:.6f} (proxy, n ~ {8*P*mp})", flush=True)
results.sort(reverse=True)
best = results[0][1]
refine = [max(c) for c in counts([r[1] for r in results], [x * 2 for x in MS])]
order = sorted(range(len(results)), key=lambda i: -refine[i])
for i in order[:3]:
    print(f"refined (n ~ {16*P*mp}): {refine[i]:.6f}  {results[i][1]}", flush=True)
open(f"stair/phase{P}_best.txt", "w").write(fmt(results[order[0]][1]))

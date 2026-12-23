"""Joint O/E lane search from 4717/13824 (period-4 template, n = 16m): the even blocks are free too.
Motivation (synthesis/odd_class_bound.md): in 4717, class 0 tiles every head even, so all n^2/32 class-1 even runs
force odd collisions; a design in which class-1 differences fill class-0 holes needs the EVEN blocks to change, and
earlier searches (odd8.py, mixfam.py) kept them fixed.
Moves: parity-preserving lane swaps / balanced reversals inside a block, lane exchanges between the two blocks of the
same parity (equal (a, c)); kicks: a random re-split of the even (or odd) lanes into its two blocks.
Scored by lanefast (samples S); new bests re-checked with lanexact.   usage: python -I holes_search.py iters seed [S]"""
import os, sys, random, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault("OMP_NUM_THREADS", "8")
from lanes import score, rev, fmt, valid_sums, is_perm

iters, rng = int(sys.argv[1]), random.Random(int(sys.argv[2]))
SAMP = int(sys.argv[3]) if len(sys.argv) > 3 else 80


def read(path):
    t = open(path).read().split(); N, K = int(t[0]), int(t[1]); p = 2; d = []
    for _ in range(K):
        L = int(t[p]); p += 1
        d.append(tuple((int(t[p + 3 * j]), int(t[p + 3 * j + 1]), int(t[p + 3 * j + 2])) for j in range(L))); p += 3 * L
    return tuple(d)


D0 = read(os.path.join(os.path.dirname(os.path.abspath(__file__)), "design_4717_13824.txt"))
PAR = (0, 0, 1, 1)                         # blocks 0,1 odd; 2,3 even


def nbrs(d):
    out = []
    for k in range(4):
        bl = d[k]
        for i, j in itertools.combinations(range(4), 2):
            nb = list(bl); nb[i], nb[j] = nb[j], nb[i]; out.append(d[:k] + (tuple(nb),) + d[k + 1:])
            if bl[i][2] * bl[j][2] < 0:
                nb = list(bl); nb[i] = rev(nb[i]); nb[j] = rev(nb[j]); out.append(d[:k] + (tuple(nb),) + d[k + 1:])
    for k1, k2 in ((0, 1), (2, 3)):
        for i in range(4):
            for j in range(4):
                x, y = d[k1][i], d[k2][j]
                if x != y and x[0] == y[0] and x[2] == y[2]:
                    b1, b2 = list(d[k1]), list(d[k2]); b1[i], b2[j] = y, x
                    nd = list(d); nd[k1], nd[k2] = tuple(b1), tuple(b2); out.append(tuple(nd))
    return [x for x in out if valid_sums(x)]


def kick(d, par):
    """random re-split of the 8 lanes of one parity into its two blocks (keeping sum a and sum c per block)."""
    ks = [k for k in range(4) if PAR[k] == par]
    lanes = list(d[ks[0]]) + list(d[ks[1]])
    for _ in range(2000):
        rng.shuffle(lanes)
        lanes = [rev(l) if rng.random() < 0.5 else l for l in lanes]
        b1, b2 = tuple(lanes[:4]), tuple(lanes[4:])
        nd = list(d); nd[ks[0]], nd[ks[1]] = b1, b2; nd = tuple(nd)
        if valid_sums(nd) and is_perm(nd, 7):
            return nd
    return d


def climb(d, v):
    while True:
        nb = [x for x in nbrs(d) if is_perm(x, 7)]
        if not nb:
            return d, v
        sc = score(nb, SAMP)
        j = max(range(len(nb)), key=lambda i: sc[i][0])
        if sc[j][0] > v + 1e-9:
            d, v = nb[j], sc[j][0]
        else:
            return d, v


v0 = score([D0], SAMP)[0][0]
print(f"4717 start: lanefast({SAMP}) = {v0:.6f}", flush=True)
best, bv = climb(D0, v0)
print(f"climb from 4717 (even blocks free): {bv:.6f}", flush=True)
cur, cv = best, bv
for it in range(iters):
    par = 1 if rng.random() < 0.7 else 0
    d = kick(cur, par)
    d, v = climb(d, score([d], SAMP)[0][0])
    tag = ""
    if v > bv + 1e-9:
        best, bv = d, v; tag = "  NEW BEST"
        open(f"holes_best_s{sys.argv[2]}.txt", "w").write(fmt(best))
    if v > cv - 0.002:
        cur, cv = d, v
    print(f"it {it:4d} kick {'E' if par else 'O'}: {v:.6f}  (best {bv:.6f}){tag}", flush=True)
print("BEST", bv); print(fmt(best))

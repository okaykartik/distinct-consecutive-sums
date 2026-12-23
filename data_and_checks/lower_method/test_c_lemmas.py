#!/usr/bin/env python3
"""test_c_lemmas.py -- the lemmas of subsection lower:ss:method of lower_new.tex on random instances and on the
actual arrangement.

Run:  python3 -I test_c_lemmas.py /path/to/lean/dir > test_c_lemmas.log

(1) Lemma lower:lem:two (two progressions): the identity on random rational instances (exact fractions), and on
    the actual prefix sums for random pairs of the 40 progressions.
(2) Lemma lower:lem:classes: for random admissible data and for all 541 witnesses of the table, the set C_w is a
    coset of the lattice Lambda_w of index |Delta|, a union of exactly 480^2/|Delta| classes modulo 480 that does
    not depend on the lift of (q, r) nor on t within its class modulo 480.
(3) Lemma lower:lem:margin on random trapezoids and affine functions.
(4) Proposition lower:prop:witness on the actual arrangement (t = 5 and t = 485): for sampled trapezoids of the
    table, squares inside them at scale t and points (q, r) of the square, for EVERY witness w of the list with
    (q, r) in C_w the indices of (lower:eq:ij) are integers with 1 <= i <= L_U t - 1, 1 <= j <= L_V t - 1, the
    position of U_i is smaller than that of V_j, and P[pos V_j] - P[pos U_i] = H q + r.
(5) Lemma lower:lem:squares: nu_T(t) counted from the definition against area(T) t^2 / 21600^2 - 250 t, for all
    3282 trapezoids at several t and for random trapezoids; the function nu_exact itself against a count point by
    point.
Tests, not proofs.
"""
import sys, os, random
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import leantables as LT
import paperdef as PD
import method as M

LEAN = sys.argv[1]
rng = random.Random(20261222)
ok = True


def report(name, cond, detail=""):
    global ok
    ok &= bool(cond)
    print(("PASS " if cond else "FAIL ") + name + ("  [" + detail + "]" if detail else ""), flush=True)


d = LT.read(os.path.join(LEAN, LT.MAIN))
progs = PD.progressions()
wits = [M.Witness(progs[w[0]], progs[w[1]], w[2]) for w in d["wits"]]
profs, traps = d["profs"], d["traps"]

# ---------------------------------------------------------------- (1) Lemma two
bad = 0
for _ in range(20000):
    H = rng.randint(1, 10 ** 6)
    bU, bV, eU, eV = (rng.randint(-20, 20) for _ in range(4))
    Delta = bU * eV - bV * eU
    if Delta == 0:
        continue
    aU, g, dd, sg, q, r = (rng.randint(-10 ** 6, 10 ** 6) for _ in range(6))
    aV = aU + g * H + dd
    qp, rp = q - g - sg, r - dd + sg * H
    i, j = F(bV * rp - eV * qp, Delta), F(bU * rp - eU * qp, Delta)
    if aV + (bV * H + eV) * j - aU - (bU * H + eU) * i != H * q + r:
        bad += 1
    if bV * j - bU * i != qp or eV * j - eU * i != rp:
        bad += 1
report("Lemma two: identity V_j - U_i = Hq + r for i, j of (lower:eq:ij), 20000 random rational instances", bad == 0)

P = {}
for n in (57600, 5587200):
    t, m, N = PD.params(n)
    P[t] = np.concatenate(([0], np.cumsum(PD.pi_paper(n))))
bad = cnt = 0
for t in (5, 485):
    H = 5760 * t
    for _ in range(20000):
        U, V = rng.choice(progs), rng.choice(progs)
        w = M.Witness(U, V, rng.randint(-16, 16))
        if w.Delta == 0:
            continue
        i, j = rng.randrange(U["L"] * t), rng.randrange(V["L"] * t)
        pu, pv = U["p"] * t + U["s"] * i + U["o"], V["p"] * t + V["s"] * j + V["o"]
        s = int(P[t][pv] - P[t][pu])
        # the point (q, r) that the lemma attaches to (i, j): q' = bV j - bU i, r' = eV j - eU i
        q = V["beta"] * j - U["beta"] * i + w.gamma * t + w.sigma
        r = V["e"] * j - U["e"] * i + w.d1 * t + w.d0 - w.sigma * H
        cnt += 1
        if s != H * q + r or w.ij(q, r, t) != (i, j):
            bad += 1
report("Lemma two on the actual prefix sums (t = 5, 485): random pairs of progressions and indices, with g = gamma t, "
       "d = d1 t + d0", bad == 0, "%d instances" % cnt)

# ---------------------------------------------------------------- (2) Lemma classes
bad = 0
dets = {}
for w in wits:
    D = abs(w.Delta)
    dets[D] = dets.get(D, 0) + 1
    base = w.classes(5)
    if int(base.sum()) * D != 480 * 480:
        bad += 1
    for (a, b) in ((1, 0), (0, 1), (3, 7), (16, 15), (31, 1)):          # other lifts of the residues
        if not (w.classes(5, a, b) == base).all():
            bad += 1
    for t2 in (485, 965, 5 + 480 * 77):                                  # other t = 5 (mod 480)
        if not (w.classes(t2) == base).all():
            bad += 1
    # coset of Lambda_w: differences of two members lie in Z(bV, eV) + Z(bU, eU); checked on a sample
    qs, rs = np.nonzero(base)
    for _ in range(4):
        a, b = rng.randrange(len(qs)), rng.randrange(len(qs))
        dq, dr = int(qs[a] - qs[b]), int(rs[a] - rs[b])
        # solve x (bV, eV) + y (bU, eU) = (dq, dr)
        det = w.V["beta"] * w.U["e"] - w.U["beta"] * w.V["e"]
        x, y = F(dq * w.U["e"] - dr * w.U["beta"], det), F(w.V["beta"] * dr - w.V["e"] * dq, det)
        # modulo 480 Z^2 (contained in Lambda_w): allow shifting (dq, dr) by multiples of 480
        # 480 Z^2 lies in Lambda_w, so the difference of the two residues itself must be in Lambda_w
        if x.denominator != 1 or y.denominator != 1:
            bad += 1
report("Lemma classes for the 541 witnesses: C_w is a union of exactly 480^2/|Delta| classes, the same for other "
       "lifts of (q, r) and for t = 485, 965, 36965; differences of members lie in Lambda_w", bad == 0,
       "|Delta|: number of witnesses = %s" % dict(sorted(dets.items())))
bad = cnt = 0
while cnt < 300:
    bU, bV = rng.choice([1, 2, 3, 16, 32, 48]), rng.choice([1, 2, 3, 16, 32, 48])
    eU, eV = rng.choice([-32, -16, -2, 0, 2, 16, 32, 6, -10]), rng.choice([-32, -16, -2, 0, 2, 16, 32, 6, -10])
    D = abs(bU * eV - bV * eU)
    if D == 0 or not (480 % D == 0 or (D == 512 and all(x % 16 == 0 for x in (bU, bV, eU, eV)))):
        continue
    cnt += 1
    U = dict(A=rng.randint(0, 9000), B=rng.randint(0, 99999), C=rng.randint(-20, 20), beta=bU, e=eU, L=1, p=0, s=2, o=0, blk=0)
    V = dict(A=rng.randint(0, 9000), B=rng.randint(0, 99999), C=rng.randint(-20, 20), beta=bV, e=eV, L=1, p=0, s=2, o=0, blk=0)
    w = M.Witness(U, V, rng.randint(-16, 16))
    t0 = rng.randrange(480)
    base = w.classes(t0)
    if int(base.sum()) * D != 480 * 480:
        bad += 1
    if not (w.classes(t0 + 480 * rng.randint(1, 50), rng.randint(0, 40), rng.randint(0, 40)) == base).all():
        bad += 1
    # agreement of the mask with the integrality of (lower:eq:ij) at random points
    for _ in range(20):
        q, r = rng.randrange(10 ** 6), rng.randrange(10 ** 6)
        i, j = w.ij(q, r, t0)
        if (i.denominator == 1 and j.denominator == 1) != bool(base[q % 480, r % 480]):
            bad += 1
report("Lemma classes on 300 random data satisfying its hypothesis (random t modulo 480): number of classes, "
       "independence of the lift and of t in its class, agreement with integrality of (lower:eq:ij)", bad == 0)

# ---------------------------------------------------------------- (3) Lemma margin
bad = cnt = 0
while cnt < 4000:
    T = rng.choice(traps) if rng.random() < .5 else None
    if T is None:
        x0 = rng.randrange(0, 518000)
        x1 = rng.randrange(x0 + 1, 518401)
        ys = sorted(rng.randrange(0, 259201) for _ in range(2)), sorted(rng.randrange(0, 259201) for _ in range(2))
        T = (x0, x1, ys[0][0], ys[1][0], ys[0][1], ys[1][1], 0)
    x0, x1, lo, hi = M.edges(T)
    t = rng.choice([5, 485, 965, 4805])
    q = rng.randrange((x0 * t) // 45, (x1 * t) // 45 + 1)
    r = rng.randrange(0, 5760 * t)
    if not M.well_inside(T, q, r, t):
        continue
    cnt += 1
    A, B = rng.randint(-50, 50), rng.choice([0, 0, rng.randint(-50, 50)])
    # largest C with phi <= 0 at the four vertices, plus a random nonnegative slack
    C = -max(A * x + B * y for (x, y) in ((x0, lo[0]), (x0, hi[0]), (x1, lo[1]), (x1, hi[1]))) - rng.randint(0, 5)
    val = 45 * A * q + 45 * B * r + C * t                                 # t * phi(45q/t, 45r/t)
    if val > -46080 * abs(B) or (B == 0 and val > -46080 * abs(A)):
        bad += 1
report("Lemma margin: 4000 random (trapezoid, t, point well inside, affine function <= 0 at the vertices)", bad == 0)

# ---------------------------------------------------------------- (4) Proposition witness on the arrangement
for t, ntrap, nsq, npt in ((5, 3282, 2, 30), (485, 500, 6, 40)):
    H = 5760 * t
    tested = hits = wit_checks = sq_total = 0
    badp = 0
    for T in (traps if ntrap == len(traps) else rng.sample(traps, ntrap)):
        x0, x1, lo, hi = M.edges(T)
        xi_a, eta_a, cnt_a = M.square_columns(T, t)
        sq_total += int(cnt_a.sum())
        cols = np.nonzero(cnt_a)[0]
        cands = []
        for _ in range(nsq if len(cols) else 0):
            c = int(cols[rng.randrange(len(cols))])
            xi, eta = int(xi_a[c]), int(eta_a[c]) + rng.randrange(int(cnt_a[c]))
            # the square is inside T at scale t by the definition (its four extreme points)
            assert all(M.well_inside(T, 480 * xi + a, 480 * eta + b, t) for a in (0, 479) for b in (0, 479))
            cands.append((xi, eta))
        ws = [wits[k] for k in profs[T[6]][1]]
        for (xi, eta) in cands:
            for _ in range(npt):
                q, r = 480 * xi + rng.randrange(480), 480 * eta + rng.randrange(480)
                assert M.well_inside(T, q, r, t)
                tested += 1
                got = False
                for w in ws:
                    i, j = w.ij(q, r, t)
                    if i.denominator != 1 or j.denominator != 1:
                        continue
                    wit_checks += 1
                    got = True
                    i, j = int(i), int(j)
                    U, V = w.U, w.V
                    if not (1 <= i <= U["L"] * t - 1 and 1 <= j <= V["L"] * t - 1):
                        badp += 1
                        continue
                    pu, pv = U["p"] * t + U["s"] * i + U["o"], V["p"] * t + V["s"] * j + V["o"]
                    if not (pu < pv and int(P[t][pv] - P[t][pu]) == H * q + r):
                        badp += 1
                hits += got
    report("Proposition witness at t = %d: %d trapezoids, %d squares inside them found, %d sampled points well inside; "
           "%d of the points lie in C_w for a witness of the list; %d (point, witness) pairs with (q, r) in C_w, each "
           "with indices in [1, L t - 1], positions in order and P[pos V_j] - P[pos U_i] = Hq + r"
           % (t, ntrap, sq_total, tested, hits, wit_checks), badp == 0 and wit_checks > 0)

# ---------------------------------------------------------------- (5) Lemma squares
# (5a) nu_exact against a count point by point (all 480^2 points of each candidate square), small cases
bad = cnt = 0
for T in rng.sample(traps, 12):
    t = 5
    x0, x1, lo, hi = M.edges(T)
    n1 = 0
    for xi in range((x0 * t) // 21600 - 1, (x1 * t) // 21600 + 2):
        for eta in range(max(0, (min(lo) * t) // 21600 - 1), (max(hi) * t) // 21600 + 2):
            if xi < 0:
                continue
            inside = all(M.well_inside(T, 480 * xi + a, 480 * eta + b, t) for a in (0, 479) for b in (0, 479))
            if inside or rng.random() < .02:
                # the definition, point by point, on a grid of the square (every 7th point and the border)
                pts = [(a, b) for a in list(range(0, 480, 7)) + [479] for b in list(range(0, 480, 7)) + [479]]
                full = all(M.well_inside(T, 480 * xi + a, 480 * eta + b, t) for a, b in pts)
                if full != inside:
                    bad += 1
            n1 += inside
    cnt += 1
    if n1 != M.nu_exact(T, t):
        bad += 1
report("nu_exact (extreme points of a square) against the definition on a grid of points, 12 trapezoids at t = 5", bad == 0)

# (5b) the inequality for all trapezoids of the table
for t in (1, 5, 485, 965, 4805, 48005):
    worst = None
    viol = nontrivial = 0
    tot_sq = 0
    for T in traps:
        nu = M.nu_exact(T, t)
        tot_sq += nu
        a2 = M.area2(T)                                    # 2 * area
        # nu >= area t^2 / 21600^2 - 250 t   <=>   2*21600^2*nu >= a2 t^2 - 2*21600^2*250 t
        lhs, rhs = 2 * 21600 ** 2 * nu, a2 * t * t - 2 * 21600 ** 2 * 250 * t
        if lhs < rhs:
            viol += 1
        if rhs > 0:
            nontrivial += 1
        loss = F(a2 * t * t - lhs, 2 * 21600 ** 2 * t)     # (area t^2/21600^2 - nu) / t
        worst = loss if worst is None or loss > worst else worst
    report("Lemma squares, all 3282 trapezoids of the table at t = %d: nu_T(t) >= area(T) t^2/21600^2 - 250 t"
           % t, viol == 0, "%d squares in all; the bound is positive for %d trapezoids; largest observed loss "
           "(area t^2/21600^2 - nu)/t = %.3f" % (tot_sq, nontrivial, float(worst)))
# (5c) random trapezoids, among them thin and steep ones
viol = cnt = 0
worst = F(0)
for _ in range(3000):
    x0 = rng.randrange(0, 518000)
    x1 = min(518400, x0 + rng.choice([1, 2, 10, 100, 1000, 10 ** 4, 10 ** 5, 518400]))
    if x1 <= x0:
        continue
    y = [rng.randrange(0, 259201) for _ in range(4)]
    T = (x0, x1, min(y[0], y[1]), min(y[2], y[3]), max(y[0], y[1]), max(y[2], y[3]), 0)
    t = rng.choice([1, 2, 7, 50, 333, 1000, 5000, 20000])
    nu = M.nu_exact(T, t)
    a2 = M.area2(T)
    cnt += 1
    if 2 * 21600 ** 2 * nu < a2 * t * t - 2 * 21600 ** 2 * 250 * t:
        viol += 1
    worst = max(worst, F(a2 * t * t - 2 * 21600 ** 2 * nu, 2 * 21600 ** 2 * t))
report("Lemma squares, %d random trapezoids (also thin and steep) at random t" % cnt, viol == 0,
       "largest observed loss / t = %.3f" % float(worst))
# (5d) thin trapezoids at large t, where the slopes of the edges of tT are large
viol = cnt = 0
worst = F(0)
for _ in range(400):
    x0 = rng.randrange(0, 518000)
    x1 = min(518400, x0 + rng.choice([1, 1, 2, 3, 7, 20, 50]))
    y = [rng.choice([0, 259200, rng.randrange(0, 259201)]) for _ in range(4)]
    T = (x0, x1, min(y[0], y[1]), min(y[2], y[3]), max(y[0], y[1]), max(y[2], y[3]), 0)
    t = rng.choice([10 ** 5, 3 * 10 ** 5, 10 ** 6, 5 * 10 ** 6])
    nu = M.nu_exact(T, t)
    a2 = M.area2(T)
    cnt += 1
    if 2 * 21600 ** 2 * nu < a2 * t * t - 2 * 21600 ** 2 * 250 * t:
        viol += 1
    worst = max(worst, F(a2 * t * t - 2 * 21600 ** 2 * nu, 2 * 21600 ** 2 * t))
report("Lemma squares, %d random thin trapezoids (x1 - x0 <= 50) at t = 10^5 ... 5*10^6" % cnt, viol == 0,
       "largest observed loss / t = %.3f" % float(worst))
# the rectangle R itself and the constants of the proof
T = (0, 518400, 0, 0, 259200, 259200, 0)
vals = []
for t in (1, 2, 3, 10, 100, 1000):
    nu = M.nu_exact(T, t)
    vals.append((t, nu, 288 * t * t - 250 * t))
report("Lemma squares for T = R: nu against 288 t^2 - 250 t", all(v[1] >= v[2] for v in vals), str(vals))
report("constants of the proof: 135360*259200/21600^2 = 75.2, 24*(92160/21600 + 2) = 150.4, 75.2 + 24 + 150.4 = 249.6",
       F(135360 * 259200, 21600 ** 2) == F(752, 10) and 24 * (F(92160, 21600) + 2) == F(1504, 10)
       and F(752, 10) + 24 + F(1504, 10) == F(2496, 10) and 2 * (46080 + 21600) == 135360 and 46080 == 45 * 1024
       and 2 * 259200 == 24 * 21600 and 518400 == 24 * 21600)
print("ALL PASS" if ok else "SOME CHECK FAILED")

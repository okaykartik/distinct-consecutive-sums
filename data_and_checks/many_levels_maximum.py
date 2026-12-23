# Numerical search for the largest value of the functional B over profiles (Supplement, Section "Many levels").
#
# A profile is given by N shares f_0, ..., f_{N-1} in [0,1]: f_i is the share of the levels in (i/N, (i+1)/N]
# that stands behind the odd block; on each side the higher levels stand nearer to the block.
#   B(f) = 7/16 + mL*mR - int_0^{1/4} Lambda(s) ds - int_0^{1/4} (Lambda(s) - 2s)^+ ds .
# The first integral is evaluated exactly (it is 1/8 - D); the second by the trapezoid rule on a fixed grid.
# Projected gradient ascent with the gain function G (the first variation of B), from several starting profiles.
# This is a numerical experiment, not a proof: B is not concave.
# usage: python3 -I many_levels_maximum.py > many_levels_maximum.log
import numpy as np, sys, time

N = 240                       # level bins
GRID = 200001                 # points of the s-grid on [0, 1/4]
S = np.linspace(0.0, 0.25, GRID); DS = S[1] - S[0]
EDGES = np.arange(N + 1) / N  # level edges b_0 = 0 < ... < b_N = 1
MID = (EDGES[:-1] + EDGES[1:]) / 2
THETA, A_STAR, R_STAR = 0.474709516116187, 0.207816156120373, 0.739013532269358
C_INF = 0.407577659216344815818830165960649

def side(g):
    """For shares g (one side): tau[i], w[i] = distance and width at the level edge b_i (cumulated from the top)."""
    dlen = g * (EDGES[1:] ** 2 - EDGES[:-1] ** 2) / 4          # length of bin i on this side
    dwid = g / (2 * N)                                          # width of bin i on this side
    tau = np.concatenate([np.cumsum(dlen[::-1])[::-1], [0.0]])  # tau[i] = length of the bins i, ..., N-1
    w = np.concatenate([np.cumsum(dwid[::-1])[::-1], [0.0]])
    return tau, w

def lam_side(g, tau, w, s):
    """Width of this side's values at distance <= s."""
    # bins from the top: bin i covers distances [tau[i+1], tau[i]]
    order_tau = tau[::-1]                                       # increasing: tau[N], ..., tau[0]
    k = np.searchsorted(order_tau, s, side='right') - 1         # s in [order_tau[k], order_tau[k+1])
    k = np.clip(k, 0, N - 1)
    i = N - 1 - k                                               # bin index
    top = EDGES[i + 1]; gi = g[i]
    with np.errstate(divide='ignore', invalid='ignore'):
        inner = top ** 2 - 4 * (s - tau[i + 1]) / np.where(gi > 0, gi, 1.0)
    b = np.sqrt(np.clip(inner, EDGES[i] ** 2, top ** 2))
    val = w[i + 1] + gi * (top - b) / 2
    return np.where(s >= tau[0], w[0], val)

def evaluate(f, want_gain=False):
    f = np.clip(f, 0.0, 1.0)
    gL, gR = f, 1.0 - f
    tauL, wL = side(gL); tauR, wR = side(gR)
    mL, mR = wL[0], wR[0]
    # D exactly: int over bin i of [tau[i+1] + g (b_{i+1}^2 - b^2)/4] g db / 2
    def D(g, tau):
        top, bot = EDGES[1:], EDGES[:-1]
        inner = tau[1:] * (top - bot) + g * (top ** 2 * (top - bot) - (top ** 3 - bot ** 3) / 3) / 4
        return float(np.sum(inner * g / 2))
    lam = lam_side(gL, tauL, wL, S) + lam_side(gR, tauR, wR, S)
    exc = np.maximum(lam - 2 * S, 0.0)
    pos = float(np.sum((exc[:-1] + exc[1:]) / 2) * DS)
    B = 7 / 16 + mL * mR - (1 / 8 - D(gL, tauL) - D(gR, tauR)) - pos
    if not want_gain: return B
    # psi(t) = t - |S+ cap [t, 1/4]|,  psi' = 1 + 1_{S+}
    ind = (lam - 2 * S > 0).astype(float)
    tail = np.concatenate([np.cumsum(((ind[:-1] + ind[1:]) / 2)[::-1])[::-1] * DS, [0.0]])     # |S+ cap [s, 1/4]|
    psi = lambda t: t - np.interp(t, S, tail)
    dpsi = lambda t: 1.0 + np.interp(t, S, ind)
    tLm = (tauL[:-1] + tauL[1:]) / 2; tRm = (tauR[:-1] + tauR[1:]) / 2                         # distance at bin middles
    jL = np.concatenate([[0.0], np.cumsum(dpsi(tLm) * gL / (2 * N))])                           # J_L at the edges
    jR = np.concatenate([[0.0], np.cumsum(dpsi(tRm) * gR / (2 * N))])
    G = (mR - mL) + psi(tLm) - psi(tRm) + MID * ((jL[:-1] + jL[1:]) / 2 - (jR[:-1] + jR[1:]) / 2)
    return B, G

def ascend(f, steps=6000, label=''):
    f = np.clip(f.astype(float), 0, 1); best = (-1.0, f)
    lr = 6.0
    B_prev = None
    for it in range(steps):
        B, G = evaluate(f, True)
        if B > best[0]: best = (B, f.copy())
        if B_prev is not None and B < B_prev - 1e-9: lr *= 0.7
        B_prev = B
        f = np.clip(f + lr * G, 0.0, 1.0)
        if lr < 1e-3: break
    return best

def f_star():
    f = np.zeros(N)
    f[MID <= THETA] = 1 / 3; f[MID <= A_STAR] = 1 / 2
    return f

t0 = time.time()
print('N = %d level bins, s-grid of %d points; C_inf = %.10f' % (N, GRID, C_INF))
Bs = evaluate(f_star())
print('the stationary profile in these bins: B = %.10f   (C_inf - B = %.2e)' % (Bs, C_INF - Bs))
# check of the gain function against finite differences at a generic smooth profile
rng = np.random.default_rng(20261222)
ftest = 0.5 + 0.3 * np.sin(5 * MID)
B0, G0 = evaluate(ftest, True)
errs = []
for i in (10, 60, 120, 200):
    h = 1e-4; e = np.zeros(N); e[i] = h
    fd = (evaluate(ftest + e) - evaluate(ftest - e)) / (2 * h)
    errs.append((i, fd, G0[i] / (2 * N)))
print('gain function against central differences at a test profile (bin, difference quotient, G/(2N)):')
for i, fd, g in errs: print('   bin %3d   %.6e   %.6e' % (i, fd, g))
starts = [
    ('all in front (f = 0)', np.zeros(N)),
    ('f = 1/2 everywhere', np.full(N, 0.5)),
    ('f = 0.1 everywhere', np.full(N, 0.1)),
    ('f = 1/3 everywhere', np.full(N, 1 / 3)),
    ('levels below 0.3 behind', (MID < 0.3).astype(float)),
    ('levels between 0.2 and 0.4 behind', ((MID > 0.2) & (MID < 0.4)).astype(float)),
    ('every other bin below 0.5', ((np.arange(N) % 2 == 0) & (MID < 0.5)).astype(float)),
    ('random 1', rng.random(N)),
    ('random 2', rng.random(N) * 0.5),
    ('random 3', rng.random(N) ** 3),
    ('the stationary profile, perturbed', np.clip(f_star() + 0.2 * (rng.random(N) - 0.5), 0, 1)),
    ('levels above 0.5 behind', (MID > 0.5).astype(float)),
]
print('projected gradient ascent:')
top = -1.0
for name, f0 in starts:
    B, f = ascend(f0)
    top = max(top, B)
    hi = f[MID > THETA + 0.02].mean(); mid = f[(MID > A_STAR + 0.02) & (MID < THETA - 0.02)].mean(); lo = f[MID < A_STAR - 0.02].mean()
    mirror = ' (mirror image)' if mid > 0.5 else ''
    print('   start: %-36s B(start) = %.7f   end: B = %.10f   C_inf - B = %+.2e   mean share above theta / between a and theta / below a: %.3f / %.3f / %.3f%s'
          % (name, evaluate(f0), B, C_INF - B, hi, mid, lo, mirror))
print('largest value found: %.10f; C_inf minus it: %+.2e' % (top, C_INF - top))
print('time %.0f s' % (time.time() - t0))

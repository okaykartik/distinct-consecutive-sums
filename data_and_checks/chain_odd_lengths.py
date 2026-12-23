# Coordinator's own count: where the loss among runs of odd length of the chain (Definition "chain" of draft v2,
# cut before position 0) comes from.  Exact.  Usage: python3 chain_odd_lengths.py 317 557 1109 2837
import sys, numpy as np
from fractions import Fraction as F
def order_mod(a, p):
    k, x = 1, a % p
    while x != 1: x = x * a % p; k += 1
    return k
def chain(p):
    m = p - 1; w = [pow(-2, u, p) for u in range(m)]; ch = [0] * (2 * m)
    for t in range(m):
        ch[2 * t] = m + w[t]; ch[2 * t + 1] = m + 1 - w[(t - 1) % m]
    c = [(w[u] + 2 * w[(u - 1) % m]) // p for u in range(m)]
    return w, c, ch
def groups(key):
    """sorted unique keys and their multiplicities"""
    u, cnt = np.unique(key, return_counts=True); return u, cnt
print('p n | odd-length runs | equal length: H-L pairs with equal sum, same-type pairs, lost | n^2/72 | lengths differing by two: pairs, | lost in all (odd values of Sodd) | n^2/36 | criterion mismatches')
for p in map(int, sys.argv[1:]):
    assert order_mod(-2 % p, p) == p - 1
    w, c, ch = chain(p); m = p - 1; n = 2 * m
    P = np.concatenate(([0], np.cumsum(np.array(ch, dtype=np.int64))))
    i, j = np.triu_indices(n + 1, k=1)
    L = j - i; odd = (L % 2 == 1)
    i, j, L = i[odd], j[odd], L[odd]
    S = P[j] - P[i]; typ = i % 2                     # 0: starts at an even position (high entry first), 1: odd
    nruns = len(S)
    # equal length
    key = S * (n + 1) + L
    order = np.argsort(key, kind='stable'); ks = key[order]; ts = typ[order]
    start = np.flatnonzero(np.concatenate(([True], ks[1:] != ks[:-1])))
    cnt = np.diff(np.concatenate((start, [len(ks)])))
    nH = np.add.reduceat((ts == 0).astype(np.int64), start); nL = cnt - nH
    HL = int((nH * nL).sum()); same = int((nH * (nH - 1) // 2 + nL * (nL - 1) // 2).sum())
    lost_eq = nruns - len(start)
    # all lengths, values 2 pi + 1: value = 2 S + L
    val = 2 * S + L
    uv, cv = np.unique(val, return_counts=True); lost_all = nruns - len(uv)
    # pairs at lengths differing by two: H of length L with L-type of length L+2 (and the reverse, expected 0)
    def cross(typA, typB):
        a = val[typ == typA] * (n + 3) + (L[typ == typA] + 2)      # key (value, length+2) for the shorter run
        b = val[typ == typB] * (n + 3) + L[typ == typB]            # key (value, length) for the longer run
        ua, ca = np.unique(a, return_counts=True); ub, cb = np.unique(b, return_counts=True)
        common, ia, ib = np.intersect1d(ua, ub, return_indices=True)
        return int((ca[ia] * cb[ib]).sum())
    HLx = cross(0, 1); LHx = cross(1, 0); HHx = cross(0, 0); LLx = cross(1, 1)
    # the criterion, checked on every (t, k, u) inside the cut for a sample of k (all k if p < 600)
    W = lambda u: w[u % m]; C = lambda u: c[u % m]
    mism = 0; ks_ = range(0, m) if p < 600 else range(0, m, max(1, m // 40))
    Hsum = {}; 
    for k in ks_:
        # sums of H arcs (start 2t) and L arcs (start 2u+1) of length 2k+1 inside the cut
        ts_ = np.arange(0, m - k); 
        SH = P[2 * ts_ + 2 * k + 1] - P[2 * ts_]; SL = P[2 * ts_ + 2 * k + 2] - P[2 * ts_ + 1]
        dH = {}
        for t, s in zip(ts_, SH): dH.setdefault(int(s), []).append(int(t))
        for u, s in zip(ts_, SL):
            u = int(u)
            for t in dH.get(int(s), []):
                if p * (C(t + k) + C(u)) != W(t - 1) + W(t + k - 1) + W(u - 1) + W(u + k) + 1: mism += 1
        # and the converse on the unique partner u of each t (mod p):  (2 lam - 1) w(u-1) = (lam + 1) w(t-1) + 1
        lam = pow(-2, k, p)
        if (2 * lam - 1) % p:
            inv = pow((2 * lam - 1) % p, -1, p); pos = {W(u - 1): u for u in range(m)}
            for t in range(0, m - k):
                b = ((lam + 1) * W(t - 1) + 1) * inv % p
                if b == 0: continue
                u = pos[b]
                cond = p * (C(t + k) + C(u)) == W(t - 1) + W(t + k - 1) + W(u - 1) + W(u + k) + 1
                if u <= m - k - 1:
                    same_sum = int(P[2 * t + 2 * k + 1] - P[2 * t]) == int(P[2 * u + 2 * k + 2] - P[2 * u + 1])
                    if cond != same_sum: mism += 1
    print(p, n, '|', nruns, '|', HL, same, lost_eq, '| %.1f |' % (n * n / 72), 'H shorter:', HLx, 'L shorter:', LHx, 'same type:', HHx + LLx,
          '|', lost_all, '| %.1f |' % (n * n / 36), mism,
          '|| lost_eq/n^2 = %.5f, (lost_all - lost_eq)/n^2 = %.5f, lost_all/n^2 = %.5f' % (lost_eq / n ** 2, (lost_all - lost_eq) / n ** 2, lost_all / n ** 2), flush=True)

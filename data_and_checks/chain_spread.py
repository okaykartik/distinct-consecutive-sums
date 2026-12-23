import numpy as np
def chain(p):
    m = p - 1; w = [pow(-2, u, p) for u in range(m)]; ch = [0] * (2 * m)
    for t in range(m):
        ch[2 * t] = m + w[t]; ch[2 * t + 1] = m + 1 - w[(t - 1) % m]
    return ch, w
def order(a, p):
    k = 1; x = a % p
    while x != 1: x = x * a % p; k += 1
    return k
for p in [q for q in (7, 13, 23, 29, 37, 47, 53, 61, 557) if order(-2, q) == q - 1]:
    pass
    ch, w = chain(p); n = len(ch); ok = True
    for q in range(n):
        a = ch[q:] + ch[:q]; P = np.concatenate(([0], np.cumsum(a))); z = 2 * P - np.arange(n + 1) * (n + 1)
        if z.max() - z.min() != 3 * n // 2 - 1: ok = False
        if q == 0:
            m = p - 1
            for t in range(m):
                assert z[2 * t] == 2 * (w[(t - 1) % m] - w[-1]) and z[2 * t + 1] == z[2 * t] + 2 * w[t] - 1
            assert z.min() == 2 - 2 * w[-1] and z.max() == 3 * p - 2 - 2 * w[-1]
    print('p=%d n=%d: W = 3n/2 - 1 = %d at every cut: %s' % (p, n, 3 * n // 2 - 1, ok))
for p in (1109, 2029, 4093):
    print('p=%d: -2 is a primitive root: %s' % (p, order(-2, p) == p - 1))
def second(p):
    m = (p - 1) // 2; x = [pow(-2, t, p) for t in range(m)]; out = []
    for t in range(m): out += [x[t], p - x[(t - 1) % m]]
    return out + [p]
for p in (557, 1109, 2029):
    a = second(p); n = len(a); P = np.concatenate(([0], np.cumsum(a))); z = 2 * P - np.arange(n + 1) * (n + 1)
    print('second arrangement p=%d: W/n = %.3f' % (p, (z.max() - z.min()) / n))

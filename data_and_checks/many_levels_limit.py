# Test of the explicit limit function Phi(theta, a, r) at several points of the ellipse, against the exact bound C(J)
# of the layout "every second level below aK, every third level between aK and theta K" at finite K.
import sys, math
import os
HERE = os.path.dirname(os.path.abspath(__file__))
import importlib.util
src = open(os.path.join(HERE, 'check_level_formula.py')).read()
# take only the function definitions (the file runs checks at import time)
head = src[:src.index('def formula(')]
ns = {}; exec(head, ns); ceiling = ns['ceiling']
def Phi(t, a, r): return (120 - 2*t**4 + 4*t**3 - 8*t**2 - 2*t*t*a*a + 6*t*t*a - 8*t*a + 4*a**4 - a**3 - 2*a*a + 18*r**4 - 24*r**3 + 12*t*r*r + 6*a*r*r) / 288
def on_ellipse(t):
    a = (3 - math.sqrt(9 - 32 * t * t)) / 8
    r = (1 + math.sqrt(1 - 4 * (t / 3 + a / 6))) / 2          # larger root of r^2 - r + t/3 + a/6 = 0
    return a, r
def pattern(K, t, a, p2, p3):
    A = int(a * K); T = int(t * K)
    return {j for j in range(1, A + 1) if j % 2 == p2} | {j for j in range(A + 1, T + 1) if (j - A) % 3 == p3}
for t in (0.30, 0.40, 0.4747095161, 0.50):
    a, r = on_ellipse(t)
    row = []
    for K in (240, 480):
        best = max(float(ceiling(K, pattern(K, t, a, p2, p3))) for p2 in (0, 1) for p3 in (0, 1, 2))
        row.append(best)
    print('theta=%.4f a=%.5f r=%.5f  Phi=%.7f   exact bound at K=240: %.7f, K=480: %.7f   (Phi - bound: %.1e, %.1e)' % (t, a, r, Phi(t, a, r), row[0], row[1], Phi(t, a, r) - row[0], Phi(t, a, r) - row[1]))
# stationarity along the ellipse
import mpmath as mp
mp.mp.dps = 30
def g(t):
    a = (3 - mp.sqrt(9 - 32 * t * t)) / 8; r = (1 + mp.sqrt(1 - 4 * (t / 3 + a / 6))) / 2
    return (120 - 2*t**4 + 4*t**3 - 8*t**2 - 2*t*t*a*a + 6*t*t*a - 8*t*a + 4*a**4 - a**3 - 2*a*a + 18*r**4 - 24*r**3 + 12*t*r*r + 6*a*r*r) / 288
t0 = mp.findroot(lambda t: mp.diff(g, t), 0.47)
print('d Phi / d theta along the ellipse vanishes at theta =', t0, ' Phi =', g(t0))
print('polynomial at this theta:', 288*t0**7 - 1920*t0**6 + 5216*t0**5 - 6888*t0**4 + 3864*t0**3 - 108*t0**2 - 393*t0 + 42)
print('maximum? second derivative:', mp.diff(g, t0, 2))

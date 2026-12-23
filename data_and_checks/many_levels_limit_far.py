# Away from the solution: the exact bound of the layout against the expression Phi at larger K.
import sys, math, os, time
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, 'check_level_formula.py')).read()
ns = {}; exec(src[:src.index('def formula(')], ns); ceiling = ns['ceiling']
def Phi(t, a, r): return (120 - 2*t**4 + 4*t**3 - 8*t**2 - 2*t*t*a*a + 6*t*t*a - 8*t*a + 4*a**4 - a**3 - 2*a*a + 18*r**4 - 24*r**3 + 12*t*r*r + 6*a*r*r) / 288
def on_ellipse(t):
    a = (3 - math.sqrt(9 - 32 * t * t)) / 8
    return a, (1 + math.sqrt(1 - 4 * (t / 3 + a / 6))) / 2
def pattern(K, t, a, p2, p3):
    A = int(a * K); T = int(t * K)
    return {j for j in range(1, A + 1) if j % 2 == p2} | {j for j in range(A + 1, T + 1) if (j - A) % 3 == p3}
for t in (0.3, 0.4):
    a, r = on_ellipse(t); ph = Phi(t, a, r)
    for K in (480, 960, 1920, 3840):
        t0 = time.time()
        best = max(float(ceiling(K, pattern(K, t, a, p2, p3))) for p2 in (0, 1) for p3 in (0, 1, 2))
        print('theta = %.1f, K = %4d: exact bound %.8f, Phi %.8f, Phi - bound %+.2e   (%.0f s)' % (t, K, best, ph, ph - best, time.time() - t0), flush=True)

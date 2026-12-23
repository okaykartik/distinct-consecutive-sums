# Coordinator's own analysis of the owner's chart "ceilings as curves of one formula" and "the ellipse":
# exact ceilings C(K; J) for fixed sets J of levels behind the odd block, the envelope, and the limit K -> infinity.
import os, sys, math
from fractions import Fraction as F
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'check_level_formula.py')).read().split("KMAX=int(sys.argv[1])")[0]
ns = {}; exec(src, ns); ceiling = ns['ceiling']
sets = [(), (2,), (4, 2), (6, 4, 2), (7, 4, 2), (9, 6, 4, 2), (10, 7, 5, 3, 2), (14, 11, 8, 6, 4, 2)]
KMAX = 32
C = {J: {K: ceiling(K, set(J)) for K in range(max(J + (0,)) + 1, KMAX + 1)} for J in sets}
print('1. Each fixed set of levels behind, as K grows: where its ceiling peaks')
for J in sets:
    Kp = max(C[J], key=lambda K: C[J][K])
    print('   behind %-22s peak at K = %2d: %.6f   (K = 32: %.6f)' % (J or 'nothing', Kp, float(C[J][Kp]), float(C[J][32])))
print('2. The envelope: for each K the best of these eight sets (the numbered dots), and its distance below 13/32')
guess = {13: F(42905, 105456), 14: F(100553, 246960), 15: F(164977, 405000), 16: F(146843, 360448), 17: F(1921189, 4716480), 18: F(2716919, 6671808)}
line = []
for K in range(1, KMAX + 1):
    best = max((J for J in sets if K in C[J]), key=lambda J: C[J][K]); v = C[best][K]
    tag = '' if K not in guess else (' =note' if guess[K] == v else ' DIFFERS from the note')
    line.append('K=%d %s %.6f%s' % (K, ','.join(map(str, best)) or '-', float(v), tag))
for i in range(0, len(line), 4): print('   ' + ' | '.join(line[i:i + 4]))
# 3. the limit: three equations
def Feq(t, a, r): return (r * r - r + t / 3 + a / 6, 2 * t * t + 4 * a * a - 3 * a, r - (5 * t / 3 + 5 * a / 6 - t * t))
t, a, r = 0.4747, 0.2078, 0.7390
for _ in range(60):   # Newton with a numerical Jacobian
    f0 = Feq(t, a, r); h = 1e-7
    J = [[(Feq(t + h * (j == 0), a + h * (j == 1), r + h * (j == 2))[i] - f0[i]) / h for j in range(3)] for i in range(3)]
    import numpy as np
    d = np.linalg.solve(np.array(J), -np.array(f0)); t, a, r = t + d[0], a + d[1], r + d[2]
Cinf = (120 - 2*t**4 + 4*t**3 - 8*t**2 - 2*t*t*a*a + 6*t*t*a - 8*t*a + 4*a**4 - a**3 - 2*a*a + 18*r**4 - 24*r**3 + 12*t*r*r + 6*a*r*r) / 288
poly = 288*t**7 - 1920*t**6 + 5216*t**5 - 6888*t**4 + 3864*t**3 - 108*t**2 - 393*t + 42
phi = math.asin(t * 4 * math.sqrt(2) / 3)
print('3. The limit equations: theta = %.14f, a = %.14f, r = %.14f' % (t, a, r))
print('   ellipse 2 theta^2 + 4 (a - 3/8)^2 = %.14f (9/16 = 0.5625); a = (3/4) sin^2(phi/2) = %.14f; phi = %.10f rad = %.6f degrees' % (2*t*t + 4*(a - .375)**2, .75 * math.sin(phi / 2)**2, phi, math.degrees(phi)))
print('   degree-7 polynomial at theta: %.2e;  C_inf from the stated formula = %.14f' % (poly, Cinf))
# 4. the pattern of the limit at finite K: every second level up to aK, every third from aK to theta K, behind
def pattern(K, phase2=0, phase3=0):
    A = int(a * K); T = int(t * K)
    return {j for j in range(1, A + 1) if j % 2 == phase2} | {j for j in range(A + 1, T + 1) if (j - A) % 3 == phase3}
print('4. The pattern at finite K (best of the six phases), exact ceiling, and its distance below C_inf')
for K in (16, 32, 64, 128, 256):
    best = max((ceiling(K, pattern(K, p2, p3)), p2, p3) for p2 in (0, 1) for p3 in (0, 1, 2))
    print('   K = %4d: ceiling %.9f   C_inf - ceiling = %.2e' % (K, float(best[0]), Cinf - float(best[0])))
print('5. All ceilings found are below C_inf:', all(float(v) < Cinf for J in sets for v in C[J].values()),
      '; 13/32 = %.6f, C_inf - 13/32 = %.6f' % (13 / 32, Cinf - 13 / 32))

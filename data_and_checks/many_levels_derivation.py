# The limit of the counting bound for many levels (Supplement, Section "Many levels: the limit of the bound").
#
# A profile is a function f on [0,1]: f(b) is the share of the level b that stands behind the odd block; on each
# side the higher levels stand nearer to the block.  B(f) = 7/16 + mL*mR - int_0^{1/4} Lambda - int_0^{1/4} (Lambda-2s)^+.
# This program checks, for the profile f* (f = 0 above theta, 1/3 between a and theta, 1/2 below a):
#   1. symbolically: the three relations, the polynomial of degree 7, the value of B(f*) as a polynomial in
#      theta, a, r (the 14-term expression), the polynomial of degree 7 satisfied by the value, its irreducibility;
#   2. numerically (40 digits): B(f*) by direct integration of Lambda and (Lambda - 2s)^+ with no assumption on
#      the sign pattern, the sign pattern itself, and the gain function G (first variation);
#   3. exactly: the bound C(J_K) of the layouts with K levels that follow f*, for growing K.
# usage: python3 -I many_levels_derivation.py > many_levels_derivation.log
import os, sys
from fractions import Fraction as Fr
import sympy as sp
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
print('1. Symbolic part (sympy %s)' % sp.__version__)
th, a, r, b, s = sp.symbols('theta a r b s', positive=True)
m = th / 6 + a / 12                       # width behind the block (mL)
# distances: behind (L) and in front (R); levels b
tL_mid = (th**2 - b**2) / 12              # a <= b <= theta, share 1/3
tL_low = (th**2 - a**2) / 12 + (a**2 - b**2) / 8      # 0 <= b <= a, share 1/2
tR_top = (1 - b**2) / 4                   # theta <= b <= 1, share 1
tR_mid = (1 - th**2) / 4 + (th**2 - b**2) / 6         # a <= b <= theta, share 2/3
tR_low = (1 - th**2) / 4 + (th**2 - a**2) / 6 + (a**2 - b**2) / 8
TL = tL_low.subs(b, 0); TR = tR_low.subs(b, 0)
assert sp.simplify(TL + TR - sp.Rational(1, 4)) == 0
s2 = tR_low.subs(b, a)                    # distance of the level a in front
s1 = (1 - r**2) / 4                       # distance of the level r in front (r >= theta)
# D = int t d(width); the width of the levels in db is share * db / 2
DL = sp.integrate(tL_mid * sp.Rational(1, 3) / 2, (b, a, th)) + sp.integrate(tL_low * sp.Rational(1, 2) / 2, (b, 0, a))
DR = (sp.integrate(tR_top / 2, (b, th, 1)) + sp.integrate(tR_mid * sp.Rational(2, 3) / 2, (b, a, th))
      + sp.integrate(tR_low * sp.Rational(1, 2) / 2, (b, 0, a)))
# I1 = int_0^{s1} (Lambda - 2s): all of the part behind lies before s1; in front the levels from r to 1
I1 = m * s1 - DL + sp.integrate((1 - b) / 2 * b / 2, (b, r, 1)) - s1**2
# I2 = int_{s2}^{1/4} (Lambda - 2s): Lambda = m + width in front; levels below a in front, then the empty stretch
wR_low = (1 - th) / 2 + (th - a) / 3 + (a - b) / 4
I2 = (sp.integrate((m + wR_low) * b / 4, (b, 0, a)) + sp.Rational(1, 2) * (sp.Rational(1, 4) - TR)
      - (sp.Rational(1, 16) - s2**2))
Bstar = sp.Rational(7, 16) + m * (sp.Rational(1, 2) - m) - (sp.Rational(1, 8) - DL - DR) - I1 - I2
Phi = (120 - 2*th**4 + 4*th**3 - 8*th**2 - 2*th**2*a**2 + 6*th**2*a - 8*th*a + 4*a**4 - a**3 - 2*a**2
       + 18*r**4 - 24*r**3 + 12*th*r**2 + 6*a*r**2) / 288
E1 = 2*th**2 + 4*a**2 - 3*a               # far crossing at the level a: Lambda(s2) = 2 s2
near = r**2 - r + th/3 + a/6              # near crossing: Lambda(s1) = 2 s1
far_check = sp.expand((m + (1 - th)/2 + (th - a)/3) - 2*s2)       # Lambda(s2) - 2 s2
print('   Lambda(s2) - 2 s2 = (2 theta^2 + 4 a^2 - 3a)/12  :', sp.simplify(far_check - E1/12) == 0)
near_check = sp.expand((m + (1 - r)/2) - 2*s1)
print('   Lambda(s1) - 2 s1 = (r^2 - r + theta/3 + a/6)/2   :', sp.simplify(near_check - near/2) == 0)
# gain at the level 0: G(0) = (mR - mL) + psi(TL) - psi(TR) = 4 TL - s1 + s2 - 2m
G0 = sp.expand(4*TL - s1 + s2 - 2*m)
print('   G(0) = (theta^2 + r^2)/4 - 2m                      :', sp.simplify(G0 - ((th**2 + r**2)/4 - 2*m)) == 0)
E2 = r - (sp.Rational(5, 3)*th + sp.Rational(5, 6)*a - th**2)
print('   4 G(0) - (r^2 - r + theta/3 + a/6) = r - 5theta/3 - 5a/6 + theta^2 :', sp.simplify(4*G0 - near - E2) == 0)
d = sp.expand(Bstar - Phi)
print('   B(f*) - Phi as a polynomial in theta, a, r:', d)
# B(f*) was integrated with the sign pattern of the stationary profile; it equals Phi after the far relation E1
q, rem = sp.div(sp.Poly(sp.expand(288*d), a), sp.Poly(E1, a))
print('   288 (B(f*) - Phi) = (%s) * (2 theta^2 + 4 a^2 - 3 a) + (%s)' % (sp.factor(q.as_expr()), sp.simplify(rem.as_expr())))

# elimination
rr = sp.Rational(5, 3)*th + sp.Rational(5, 6)*a - th**2
p1 = sp.expand(near.subs(r, rr))
res = sp.factor(sp.resultant(sp.Poly(p1, a), sp.Poly(E1, a), a))
print('   resultant in a of the near relation (with r from the third relation) and the far relation:')
print('     ', res)
f7 = 288*th**7 - 1920*th**6 + 5216*th**5 - 6888*th**4 + 3864*th**3 - 108*th**2 - 393*th + 42
print('   the polynomial of degree 7 divides it:', sp.rem(sp.Poly(sp.numer(sp.together(res)), th), sp.Poly(f7, th)).is_zero)
print('   irreducible over Q:', sp.Poly(f7, th).is_irreducible)
# a as an element of Q(theta): eliminate a^2 between p1 and E1
ca2 = sp.Poly(p1, a).coeff_monomial(a**2); lin = sp.expand(4*p1 - ca2*E1)      # linear in a
A_num = -sp.Poly(lin, a).coeff_monomial(1); A_den = sp.Poly(lin, a).coeff_monomial(a)
F = sp.Poly(f7, th)
inv = sp.invert(sp.Poly(sp.expand(A_den), th), F)
A_th = sp.rem(sp.Poly(sp.expand(A_num), th) * inv, F)
R_th = sp.rem(sp.Poly(sp.expand(rr.subs(a, A_th.as_expr())), th), F)
C_th = sp.rem(sp.Poly(sp.expand(Phi.subs({a: A_th.as_expr(), r: R_th.as_expr()})), th), F)
print('   a   = ', A_th.as_expr())
print('   r   = ', R_th.as_expr())
print('   C_inf = ', C_th.as_expr())
c = sp.symbols('c')
char = sp.resultant(sp.Poly(f7, th), sp.Poly(c - C_th.as_expr(), th), th)
char = sp.Poly(sp.numer(sp.together(char)), c)
char = sp.Poly(char.as_expr() / sp.gcd_list(char.all_coeffs()), c)
if char.LC() < 0: char = -char
print('   polynomial satisfied by C_inf:')
print('     ', char.as_expr())
print('   irreducible over Q:', char.is_irreducible, '  degree', char.degree())

print()
print('2. Numerical part (mpmath, 40 digits)')
mp.mp.dps = 40
roots = [x for x in mp.polyroots([288, -1920, 5216, -6888, 3864, -108, -393, 42], maxsteps=200, extraprec=200) if abs(mp.im(x)) < mp.mpf(10)**-30]
print('   real roots of the polynomial:', ', '.join(mp.nstr(mp.re(x), 12) for x in sorted(roots, key=lambda z: mp.re(z))))
T = [mp.re(x) for x in roots if 0.4 < mp.re(x) < 0.5][0]
A = mp.mpf(sp.N(A_th.as_expr().subs(th, sp.Float(str(T), 50)), 45))
R = mp.mpf(sp.N(R_th.as_expr().subs(th, sp.Float(str(T), 50)), 45))
print('   theta =', mp.nstr(T, 30)); print('   a     =', mp.nstr(A, 30)); print('   r     =', mp.nstr(R, 30))
print('   residuals of the three relations: %s, %s, %s' % (mp.nstr(2*T*T + 4*A*A - 3*A, 3), mp.nstr(R*R - R + T/3 + A/6, 3), mp.nstr(R - 5*T/3 - 5*A/6 + T*T, 3)))
M = T/6 + A/12
phi_val = (120 - 2*T**4 + 4*T**3 - 8*T**2 - 2*T**2*A**2 + 6*T**2*A - 8*T*A + 4*A**4 - A**3 - 2*A**2 + 18*R**4 - 24*R**3 + 12*T*R**2 + 6*A*R**2) / 288
print('   Phi(theta, a, r)      =', mp.nstr(phi_val, 36))
print('   polynomial for C_inf at this value:', mp.nstr(sum(mp.mpf(int(co)) * phi_val**k for k, co in enumerate(reversed(char.all_coeffs()))), 3))

# Lambda for f*, straight from the definition (no sign pattern assumed)
sLa = (T*T - A*A)/12; TLn = sLa + A*A/8
sRt = (1 - T*T)/4; s2n = sRt + (T*T - A*A)/6; TRn = s2n + A*A/8
def LamL(x):
    if x <= 0: return mp.mpf(0)
    if x <= sLa: return (T - mp.sqrt(T*T - 12*x))/6
    if x <= TLn: return (T - A)/6 + (A - mp.sqrt(max(A*A - 8*(x - sLa), 0)))/4
    return M
def LamR(x):
    if x <= 0: return mp.mpf(0)
    if x <= sRt: return (1 - mp.sqrt(1 - 4*x))/2
    if x <= s2n: return (1 - T)/2 + (T - mp.sqrt(T*T - 6*(x - sRt)))/3
    if x <= TRn: return (1 - T)/2 + (T - A)/3 + (A - mp.sqrt(max(A*A - 8*(x - s2n), 0)))/4
    return mp.mpf(1)/2 - M
Lam = lambda x: LamL(x) + LamR(x)
s1n = (1 - R*R)/4
brk = sorted([mp.mpf(0), sLa, TLn, s1n, sRt, s2n, TRn, mp.mpf(1)/4])
print('   breakpoints: TL = %s < s1 = %s < (1-theta^2)/4 = %s < s2 = %s < TR = %s' % tuple(mp.nstr(x, 9) for x in (TLn, s1n, sRt, s2n, TRn)))
intL = mp.quad(Lam, brk)
pos = mp.quad(lambda x: max(Lam(x) - 2*x, 0), brk)
Bnum = mp.mpf(7)/16 + M*(mp.mpf(1)/2 - M) - intL - pos
print('   B(f*) by direct integration =', mp.nstr(Bnum, 36))
print('   difference from Phi          =', mp.nstr(Bnum - phi_val, 3))
# sign pattern of Lambda - 2s on a grid
N = 20000; signs = []
for k in range(1, N):
    x = mp.mpf(k)/(4*N); v = Lam(x) - 2*x
    signs.append((x, 1 if v > 0 else -1))
changes = [(float(signs[i][0]), signs[i][1], signs[i+1][1]) for i in range(len(signs)-1) if signs[i][1] != signs[i+1][1]]
print('   sign changes of Lambda - 2s on a grid of %d points: %s' % (N, ', '.join('%+d to %+d near s = %.6f' % (u, v, x) for x, u, v in changes)))
print('   (s1 = %.6f, s2 = %.6f)' % (float(s1n), float(s2n)))

# gain function G(c) = (mR - mL) + psi(tL(c)) - psi(tR(c)) + c (J_L(c) - J_R(c)), psi(t) = t - |S+ cap [t, 1/4]|
def psi(t):
    # S+ = [0, s1] and [s2, 1/4]
    return t - (max(s1n - t, 0) + (mp.mpf(1)/4 - max(s2n, t)))
def dpsi(t): return 2 if (t <= s1n or t >= s2n) else 1
def share(c): return 0 if c > T else (mp.mpf(1)/3 if c > A else mp.mpf(1)/2)
def tLf(c): return 0 if c >= T else ((T*T - c*c)/12 if c >= A else sLa + (A*A - c*c)/8)
def tRf(c): return (1 - c*c)/4 if c >= T else (sRt + (T*T - c*c)/6 if c >= A else s2n + (A*A - c*c)/8)
def JL(c): return mp.quad(lambda x: dpsi(tLf(x)) * share(x) / 2, [0, min(c, A), min(c, T), c]) if c > 0 else 0
def JR(c): return mp.quad(lambda x: dpsi(tRf(x)) * (1 - share(x)) / 2, sorted({mp.mpf(0), min(c, A), min(c, T), min(c, R), c})) if c > 0 else 0
def G(c): return (mp.mpf(1)/2 - 2*M) + psi(tLf(c)) - psi(tRf(c)) + c*(JL(c) - JR(c))
mp.mp.dps = 25
print('   gain function G(c) (the first variation of B is int G(c) delta f(c) dc / 2):')
for cc in ('0', '0.1', '0.2', '0.3', '0.4', '0.47', '0.48', '0.6', '0.74', '0.9', '1'):
    cv = mp.mpf(cc); print('     c = %-5s G = %s' % (cc, mp.nstr(G(cv), 6)))

print()
print('3. Exact bounds of the layouts that follow f* (every second level below aK, every third level up to theta K)')
src = open(os.path.join(HERE, 'check_level_formula.py')).read()
ns = {}; exec(src[:src.index('def formula(')], ns); ceiling = ns['ceiling']
tf, af = float(T), float(A)
def pattern(K, p2, p3):
    AA = int(af * K); TT = int(tf * K)
    return {j for j in range(1, AA + 1) if j % 2 == p2} | {j for j in range(AA + 1, TT + 1) if (j - AA) % 3 == p3}
prev = None
for K in (30, 60, 120, 240, 480, 960, 1920):
    best = max(ceiling(K, pattern(K, p2, p3)) for p2 in (0, 1) for p3 in (0, 1, 2))
    gap = float(phi_val) - float(best)
    print('   K = %5d   C(J_K) = %.10f   C_inf - C(J_K) = %.3e   K * gap = %.4f' % (K, float(best), gap, K * gap))
    assert Fr(best) < Fr(str(mp.nstr(phi_val, 30)))

print()
print('4. Other points of the ellipse: the sign pattern, and C(profile) by direct integration against Phi')
mp.mp.dps = 30
def profile_value(Tq, Aq):
    Mq = Tq/6 + Aq/12
    sLa = (Tq*Tq - Aq*Aq)/12; TLq = sLa + Aq*Aq/8
    sRt = (1 - Tq*Tq)/4; s2q = sRt + (Tq*Tq - Aq*Aq)/6; TRq = s2q + Aq*Aq/8
    def LL(x):
        if x <= 0: return mp.mpf(0)
        if x <= sLa: return (Tq - mp.sqrt(Tq*Tq - 12*x))/6
        if x <= TLq: return (Tq - Aq)/6 + (Aq - mp.sqrt(max(Aq*Aq - 8*(x - sLa), 0)))/4
        return Mq
    def LR(x):
        if x <= 0: return mp.mpf(0)
        if x <= sRt: return (1 - mp.sqrt(1 - 4*x))/2
        if x <= s2q: return (1 - Tq)/2 + (Tq - mp.sqrt(Tq*Tq - 6*(x - sRt)))/3
        if x <= TRq: return (1 - Tq)/2 + (Tq - Aq)/3 + (Aq - mp.sqrt(max(Aq*Aq - 8*(x - s2q), 0)))/4
        return mp.mpf(1)/2 - Mq
    L = lambda x: LL(x) + LR(x)
    Rq = (1 + mp.sqrt(1 - 4*(Tq/3 + Aq/6)))/2; s1q = (1 - Rq*Rq)/4
    brk = sorted([mp.mpf(0), sLa, TLq, s1q, sRt, s2q, TRq, mp.mpf(1)/4])
    val = mp.mpf(7)/16 + Mq*(mp.mpf(1)/2 - Mq) - mp.quad(L, brk) - mp.quad(lambda x: max(L(x) - 2*x, 0), brk)
    Ngrid = 4000; sg = []
    for k in range(1, Ngrid):
        x = mp.mpf(k)/(4*Ngrid); sg.append(1 if L(x) - 2*x > 0 else -1)
    ch = [float(mp.mpf(i + 1)/(4*Ngrid)) for i in range(len(sg) - 1) if sg[i] != sg[i + 1]]
    ph = (120 - 2*Tq**4 + 4*Tq**3 - 8*Tq**2 - 2*Tq**2*Aq**2 + 6*Tq**2*Aq - 8*Tq*Aq + 4*Aq**4 - Aq**3 - 2*Aq**2 + 18*Rq**4 - 24*Rq**3 + 12*Tq*Rq**2 + 6*Aq*Rq**2) / 288
    return val, ph, ch, (float(TLq), float(s1q), float(sRt), float(s2q)), float(Rq)
for tq in ('0.2', '0.3', '0.4', '0.45', '0.5', '0.52'):
    Tq = mp.mpf(tq); Aq = (3 - mp.sqrt(9 - 32*Tq*Tq))/8
    val, ph, ch, pts, Rq = profile_value(Tq, Aq)
    print('   theta = %-5s a = %.6f r = %.6f   C(profile) = %s   Phi = %s   difference %s   sign changes near %s   (TL, s1, (1-theta^2)/4, s2) = (%.4f, %.4f, %.4f, %.4f)'
          % (tq, float(Aq), Rq, mp.nstr(val, 12), mp.nstr(ph, 12), mp.nstr(val - ph, 3), ', '.join('%.4f' % c for c in ch), pts[0], pts[1], pts[2], pts[3]))

# The window (i) of the corner theorem for two simple arrangements, with the angle theta_n of the formal proof
# (theta_n = 4 arctan(tau / floor(T / 2^18))) and with theta = pi/(L T), L = 157/200.
import numpy as np, math, random
tau = 3816632135e-15; L = 157 / 200
def G(a, theta, m):
    P = np.concatenate(([0], np.cumsum(np.array(a, dtype=np.float64)))); T = P[-1]
    z = np.exp(1j * m * theta * (P - T / 2)); return z.sum()
random.seed(1)
for n in (2000, 4000, 20000, 100000):
    T = n * (n + 1) // 2; B = T // 2 ** 18
    th_n = 4 * math.atan(tau / B); th = math.pi / (L * T)
    odd = list(range(1, n + 1, 2)); even = list(range(n if n % 2 == 0 else n - 1, 0, -2))
    small = list(range(1, n // 2 + 1)); large = list(range(n // 2 + 1, n + 1)); random.shuffle(small); random.shuffle(large)
    for name, a in (('odd increasing, then even decreasing', odd + even), ('smaller half at the two ends, random order', small[:n // 4] + large + small[n // 4:])):
        out = []
        for lab, t in (('theta_n', th_n), ('theta', th)):
            g1 = G(a, t, 1) / n; g2 = G(a, t, 2) / n
            inside = 0.145 <= g1.real <= 0.295 and abs(g1.imag) <= 0.117 and -0.597 <= g2.real <= -0.186
            out.append('%s: Re G1/n = %.3f, Im G1/n = %.3f, Re G2/n = %.3f, in the window: %s' % (lab, g1.real, g1.imag, g2.real, inside))
        print('n = %6d, %-42s | %s | %s' % (n, name, out[0], out[1]))
    print('   theta_n T = %.4f, theta T = %.4f' % (th_n * T, th * T))

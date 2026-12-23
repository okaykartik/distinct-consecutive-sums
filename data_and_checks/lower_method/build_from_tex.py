# Build pi_n from the definition as PRINTED in sections/03_lower.tex (table parsed from the tex), independently.
import re, sys
import os
tex = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'paper', 'sections', '03_lower.tex'), encoding='utf-8').read()
blk = tex[tex.index('\n%%TAU-BEGIN'):tex.index('\n%%TAU-END')]
rows = []
for line in blk.split('\n'):
    line = line.strip()
    if not line or line.startswith('%') or line.startswith('\\addlinespace'): continue
    line = line.rstrip('\\').strip()
    cells = [c.strip().strip('$') for c in line.split('&')]
    for half in (cells[:6], cells[6:12]):
        if len(half) < 6 or not half[0]: continue
        j = int(half[0]); vr = half[1].replace('$', '')
        if '--' in vr: v0, v1 = [int(x) for x in vr.split('--')]
        else: v0 = v1 = int(vr)
        c = int(half[2]); bexp = half[3].replace(' ', '')
        mm = re.fullmatch(r'v([+-]\d+)', bexp)
        if mm: bf = (1, int(mm.group(1)))
        else:
            mm = re.fullmatch(r'(\d+)-v', bexp); bf = (-1, int(mm.group(1)))
        rows.append((j, v0, v1, c, bf, int(half[4]), int(half[5])))
assert len(rows) == 35, len(rows)
tau = {}
for (j, v0, v1, c, bf, de, om) in rows:
    for v in range(v0, v1 + 1):
        assert (j, v) not in tau
        tau[(j, v)] = (c, bf[0] * v + bf[1], de, om)
assert len(tau) == 8 * 360
assert sorted((c, b) for (c, b, _, _) in tau.values()) == [(c, b) for c in range(8) for b in range(360)]
def rho(c): return 4 * c + 3 if c <= 3 else 4 * c - 15
assert sorted(rho(c) for c in range(8)) == [1, 3, 5, 7, 9, 11, 13, 15]
def pi(n):
    if n < 57600: return list(range(1, n + 1))
    t = 480 * ((n - 57600) // 5529600) + 5; m = 1440 * t; N = 8 * m
    out = []
    for i in range(m): out += [4 * (m - i) - 2, 4 * i + 4]
    for i in range(m): out += [4 * m + 4 * (m - i) - 2, 4 * m + 4 * i + 4]
    for k in range(2 * m):
        v, rem = divmod(k, 8 * t); u, j = divmod(rem, 8)
        c, b, de, om = tau[(j, v)]
        up = u if de == 0 else t - 1 - u
        lam = 16 * (b * t + up) + rho(c)
        out += [lam, N - lam] if om == 0 else [N - lam, lam]
    out += list(range(N + 1, n + 1))
    return out
if __name__ == '__main__':
    n = int(sys.argv[1]); p = pi(n)
    assert sorted(p) == list(range(1, n + 1)), 'not a permutation'
    import array
    array.array('i', p).tofile(open(sys.argv[2], 'wb'))
    print('n', n, 'written; first entries', p[:6], '... odd block starts', p[4 * 1440 * 5:4 * 1440 * 5 + 6] if n == 57600 else '')

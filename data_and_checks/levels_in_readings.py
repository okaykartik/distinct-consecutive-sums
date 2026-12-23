# Coordinator's recount: three arrangements with n = 1152 and the same odd block (even entries in two blocks, eight
# levels, nine levels), counted in the readings pi, 2 pi + 1, 3 pi + 1, 6 pi + 17, and their pairs (length, sum).
# usage: python3 levels_in_readings.py <folder with graft_cells_t8_g36_res_8twosided_t1.perm and ..._9twosided_t1.perm>
# (the two files are in the working archive: review/luck_planes_2026-12-20/nine_step_search/)
import sys, numpy as np
D = sys.argv[1].rstrip('/') + '/'
def load(f): return [int(x) for x in open(D + f).read().split()]
def counts(a):
    n = len(a); assert sorted(a) == list(range(1, n + 1))
    P = np.concatenate(([0], np.cumsum(np.array(a, dtype=np.int64))))
    i, j = np.triu_indices(n + 1, k=1); L = (j - i).astype(np.int64); S = P[j] - P[i]; T = int(P[-1])
    out = {'E': len(np.unique(L * (T + 1) + S)) / n / n}
    for A, B in ((6, 17), (3, 1), (2, 1), (1, 0)): out['%d pi + %d' % (A, B)] = len(np.unique(A * S + B * L)) / n / n
    return out
k8 = load('graft_cells_t8_g36_res_8twosided_t1.perm'); k9 = load('graft_cells_t8_g36_res_9twosided_t1.perm'); n = len(k8)
odd = [x for x in k8 if x % 2 == 1]; W = n // 2; ev = []
for j in range(2):
    for i in range(W // 4): ev += [j * W + W - 2 - 4 * i, j * W + 4 + 4 * i]
for name, a in (('two blocks', ev + odd), ('eight levels', k8), ('nine levels', k9)):
    print('%-13s' % name, '  '.join('%s %.4f' % kv for kv in counts(a).items()))

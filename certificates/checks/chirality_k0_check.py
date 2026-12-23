"""Checks for the chirality ceiling on mod-6-balanced permutations (K = 0), QColourAtomicDefect.lean section 4e
(2026-12-18).

S = number of distinct consecutive sums, T = sum of the entries, N = n + 1, prefix sums P_0 = 0, ..., P_n,
z^(q)_c = #{i : P_i = c mod q}, F_3 = sum_c z_c (z_c - 1), V_3 = sum_c (3 z_c - N)^2, K = sum_c (z^(6)_c - N/6)^2.
D_r = #{i < j : P_j - P_i = r mod 6}.  chi+ = D_1 + D_2, chi- = D_4 + D_5, chi = chi+ - chi-  (mod-6 chirality);
psi+ = D_1 + D_4, psi- = D_2 + D_5, psi = psi+ - psi-  (mod-3 chirality).

Part 1  every permutation of {1..n}, n <= 9: residue_split_bound (four splits), chirality_collision_ceiling,
        chirality_variance_perm, chirality_lt_seven_sixteenths, clsQ_three_eq_six, the per-value identities and
        the four value counts of [1, T] with 3 * count <= 2T + 3.
Part 2  chirWitness23: K = 0, chi+ = 111, chi- = 81, the chirality ceiling 266 vs the trivial 276 and the
        section-4d ceiling 282, and the true S.
Part 3  larger exactly mod-6-balanced permutations (synthesis/chirality_k0_witnesses.json, n = 77, 149, 293;
        found by annealing a cyclic six-phase residue design): chi/N^2, the chirality ceiling, and the best bound
        that uses only the mod-6 class of each sum, sum_r min(D_r, #{x in [1,T] : x = r mod 6}), which at K = 0
        equals N^2/2 - (|chi_1| + |chi_2|)/2 + O(N) = N^2/2 - max(|chi|, |psi|)/2 + O(N).
Part 4  the barrier (ARGUMENT in section 4e): |chi| <= (4/sqrt3)[(L_6 + 1 + A)^2/(4 pi) + n/8 + A/4] and the same for
        psi with L_3, where L_6 = sum_j |cos(pi pi_j/6)|, L_3 = sum_j |cos(pi pi_j/3)|, A = |sum_i e^{i pi P_i/3}|
        (resp. e^{2 i pi P_i/3}). Checked on every permutation n <= 8 and on the witnesses. At K = 0 (A = 0) this is
        |chi| <= 0.0711 N^2 + O(N) and |psi| <= 0.0817 N^2 + O(N), below the N^2/8 that 7/16 needs.
Part 5  the ideal six-phase design (balanced mod 6, step budget off by O(1)): chi/N^2 for growing n, and random
        permutations.
Standard library only:  python3 -I chirality_k0_check.py  (reads chirality_k0_witnesses.json from its own folder)
"""
import itertools, json, math, os, random

HERE = os.path.dirname(os.path.abspath(__file__))

def prefix(p):
    P = [0]
    for x in p: P.append(P[-1] + x)
    return P
def segs_of(P):
    n = len(P) - 1
    return [P[j] - P[i] for i in range(n) for j in range(i + 1, n + 1)]
def z(q, P): return [sum(1 for v in P if v % q == c) for c in range(q)]
def F(zz): return sum(c * (c - 1) for c in zz)
def V(q, zz, N): return sum((q * c - N) ** 2 for c in zz)
def cnt(T, res, q=6): return sum(1 for x in range(1, T + 1) if x % q in res)
def D_of(P):
    """D_r from prefix residues, O(6N)."""
    c6 = [0] * 6; D = [0] * 6
    for v in P:
        c = v % 6
        for a in range(6): D[(c - a) % 6] += c6[a]
        c6[c] += 1
    return D
def W6(T, r): return T // 6 if r == 0 else (T + 6 - r) // 6           # #{x in [1,T] : x = r mod 6}
def caps(p):
    P = prefix(p); n = len(p); N = n + 1
    w6 = [complex(math.cos(math.pi * c / 3), math.sin(math.pi * c / 3)) for c in range(6)]
    A6 = abs(sum(w6[v % 6] for v in P)); A3 = abs(sum(w6[(2 * v) % 6] for v in P))
    L6 = sum(abs(math.cos(math.pi * (x % 6) / 6)) for x in p); L3 = sum(abs(math.cos(math.pi * (x % 6) / 3)) for x in p)
    k = 4 / math.sqrt(3)
    return (k * ((L6 + 1 + A6) ** 2 / (4 * math.pi) + n / 8 + A6 / 4),
            k * ((L3 + 1 + A3) ** 2 / (4 * math.pi) + n / 8 + A3 / 4))

SPLITS = [  # (p-values, q-sums, r-sums, modulus of the value set): S <= #p-values + #q,  #q + #r = #(3 does not divide s)
    ({0, 1, 2, 3}, {4, 5}, {1, 2}, 6), ({0, 3, 4, 5}, {1, 2}, {4, 5}, 6),
    ({0, 1}, {2}, {1}, 3), ({0, 2}, {1}, {2}, 3)]
LEN = [lambda T: T // 6 + (T + 5) // 6 + (T + 4) // 6 + (T + 3) // 6, lambda T: T // 6 + (T + 3) // 6 + (T + 2) // 6 + (T + 1) // 6,
       lambda T: T // 3 + (T + 2) // 3, lambda T: T // 3 + (T + 1) // 3]

# Part 1
for (pv, _, _, m), L in zip(SPLITS, LEN):
    assert all(L(T) == cnt(T, pv, m) and 3 * L(T) <= 2 * T + 3 for T in range(600))
assert all((x % 6 in (4, 5)) + (x % 6 in (1, 2)) == (x % 3 != 0) and (x % 3 == 2) + (x % 3 == 1) == (x % 3 != 0)
           for x in range(600))
count = bad = hyp = hyp0 = 0
for n in range(1, 10):
    N = n + 1
    for p in itertools.permutations(range(1, n + 1)):
        P = prefix(p); T = P[-1]; sg = segs_of(P); S = len(set(sg)); count += 1
        z3, z6 = z(3, P), z(6, P); F3, V3 = F(z3), V(3, z3, N)
        ok = all(z3[c] == z6[c] + z6[c + 3] for c in range(3))
        O3 = sum(1 for s in sg if s % 3)
        for (pv, qs, rs, m), L in zip(SPLITS, LEN):
            Q = sum(1 for s in sg if s % m in qs); R = sum(1 for s in sg if s % m in rs)
            ok &= Q + R == O3 and S <= L(T) + Q
            ok &= 12 * S + 3 * F3 + 6 * R <= 8 * T + 12 + 3 * n * (n + 1) + 6 * Q
            ok &= 36 * S + V3 + 18 * R + 12 * N <= 18 * N * N + 36 + 18 * Q
            if n >= 2 and 9 * N * N + 72 * Q < 4 * V3 + 72 * R:
                hyp += 1; hyp0 += V3 == 0; ok &= 16 * S < 7 * N * N
        bad += not ok
print(f"Part 1: permutations checked (n <= 9): {count}  violations: {bad}  (7/16 hypothesis met {hyp} times, "
      f"{hyp0} of them with V_3 = 0)")
assert bad == 0

# Part 2
w23 = [6, 2, 5, 1, 12, 8, 3, 14, 11, 9, 4, 10, 15, 17, 20, 16, 7, 18, 21, 22, 13, 23, 19]
P = prefix(w23); n = 23; N = 24; D = D_of(P); S = len(set(segs_of(P)))
assert sorted(w23) == list(range(1, 24)) and z(6, P) == [4] * 6 and D[1] + D[2] == 111 and D[4] + D[5] == 81
ceil = (18 * N * N + 36 + 18 * 81 - 18 * 111 - 12 * N) // 36
print(f"Part 2: chirWitness23 z6 = {z(6, P)}  chi+ = {D[1] + D[2]}  chi- = {D[4] + D[5]}  chi = {D[1] + D[2] - D[4] - D[5]}"
      f"  psi = {D[1] + D[4] - D[2] - D[5]}  S = {S}  chirality ceiling {ceil}  trivial {n * N // 2}"
      f"  section-4d ceiling {(36 * N * N + 36 - 18 * N) // 72}")
assert ceil == 266 and S <= ceil < n * N // 2 < (36 * N * N + 36 - 18 * N) // 72

# Part 3
wit = json.load(open(os.path.join(HERE, 'chirality_k0_witnesses.json')))
print("Part 3:     n   K  chi/N^2  psi/N^2  S/N^2   chirality ceiling/N^2  mod-6 class bound/N^2  "
      "(class bound - N^2/2 + max|chi|,|psi| /2)/N  section-4d/N^2")
for key in sorted(wit, key=int):
    p = wit[key]; n = len(p); N = n + 1; P = prefix(p); T = P[-1]
    assert sorted(p) == list(range(1, n + 1))
    z6 = z(6, P); K = sum((c - N // 6) ** 2 for c in z6); D = D_of(P)
    chi = D[1] + D[2] - D[4] - D[5]; psi = D[1] + D[4] - D[2] - D[5]; c1, c2 = D[1] - D[5], D[2] - D[4]
    assert K == 0 and max(abs(chi), abs(psi)) == abs(c1) + abs(c2)
    S = len(set(segs_of(P))) if n <= 300 else None
    ceil = (18 * N * N + 36 - 12 * N - 18 * max(abs(chi), abs(psi))) / 36
    cls = sum(min(D[r], W6(T, r)) for r in range(6))
    assert S is None or S <= cls
    dev = (cls - N * N / 2 + max(abs(chi), abs(psi)) / 2) / N
    print(f"        {n:5d}  {K}  {chi / N / N:.4f}   {psi / N / N:.4f}   {S / N / N:.4f}  {ceil / N / N:.4f}"
          f"                 {cls / N / N:.4f}                 {dev:+.3f}"
          f"                                        {(36 * N * N + 36 - 18 * N) / 72 / N / N:.4f}")

# Part 4
bad = 0
for n in range(1, 9):
    for p in itertools.permutations(range(1, n + 1)):
        D = D_of(prefix(p)); b6, b3 = caps(p)
        bad += abs(D[1] + D[2] - D[4] - D[5]) > b6 + 1e-9 or abs(D[1] + D[4] - D[2] - D[5]) > b3 + 1e-9
for key in wit:
    p = wit[key]; D = D_of(prefix(p)); b6, b3 = caps(p)
    bad += abs(D[1] + D[2] - D[4] - D[5]) > b6 + 1e-9 or abs(D[1] + D[4] - D[2] - D[5]) > b3 + 1e-9
c6 = (2 + math.sqrt(3)) ** 2 / (36 * math.sqrt(3) * math.pi); c3 = 4 / (9 * math.sqrt(3) * math.pi)
print(f"Part 4: isoperimetric caps hold on every permutation n <= 8 and on the witnesses: violations {bad}")
print(f"        at K = 0: |chi| <= {c6:.4f} N^2 + O(N), |psi| <= {c3:.4f} N^2 + O(N); 7/16 needs > 0.1250 N^2;"
      f" so the mod-6 class bound stays >= {0.5 - c3 / 2:.4f} N^2 - O(N) > 7/16 = 0.4375")
assert bad == 0 and max(c6, c3) < 1 / 8

# Part 5
PSTAR = [3, 0, 1, 5, 1, 4, 2, 4, 2, 5, 0, 3]
for m in (4, 16, 64):
    res = []
    for t in range(6): res += PSTAR * m + ([1] if t < 5 else [])
    P = prefix(res); N = len(P); D = D_of(P)
    print(f"Part 5: ideal six-phase design, m = {m:3d}, N = {N:6d}: z6 = {z(6, P)[0]} x 6, chi/N^2 = "
          f"{(D[1] + D[2] - D[4] - D[5]) / N / N:.4f}, psi/N^2 = {(D[1] + D[4] - D[2] - D[5]) / N / N:.4f}")
random.seed(34)
for n in (599, 2399):
    N = n + 1; mx = 0
    for _ in range(10):
        p = list(range(1, n + 1)); random.shuffle(p); D = D_of(prefix(p))
        mx = max(mx, abs(D[1] + D[2] - D[4] - D[5]) / N / N, abs(D[1] + D[4] - D[2] - D[5]) / N / N)
    print(f"Part 5: random pi in S_{n}: max(|chi|, |psi|)/N^2 over 10 samples = {mx:.5f}")

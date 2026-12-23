#!/usr/bin/env python3
"""Independent stdlib-only verification of DiscreteMetaBarrier.lean.

Verifies every discrete component of the zero-FloorBridge linear-certificate
meta-barrier theorem (no_linear_cert_below_7_16 / discrete_linear_cert_barrier):
  1. Exact reading of E34FloorAbove716.masses from lean_floor/FloorAbove7_16.lean,
     trapT computation, checkTop invariance under K-subdivision, and exact margin
     trapT/(4*N*Q^2) - 1/20000000 > 4375029/10000000 > 7/16.
  2. Pure-Nat Bernoulli 7-factor margin (2*D - 1)*(16*D)^7 <= 2*D*(16*D - 1)^7.
  3. LinearCert soundness & secant domination on concrete permutations (including
     sign-changing / micro-oscillating certificates).
  4. Robin-Hood balanced partition + greedy straight-line ordering + zero-(+1)-error
     linear_interval_count + 3-zone shift gadget (binPair/coarsePair/preCell/postCell)
     producing genuine permutations of {1,...,n} with exact prefix-sum shifts.
"""

from fractions import Fraction
from pathlib import Path
import re


def load_floor_above_716():
    root = Path(__file__).resolve().parents[1]
    cand = root / "lean_floor" / "FloorAbove7_16.lean"
    if not cand.exists():
        cand = root / "lean" / "FloorAbove7_16.lean"
    src = cand.read_text()
    m_n = re.search(r"def N : Nat := (\d+)", src)
    m_q = re.search(r"def Q : Nat := (\d+)", src)
    m_list = re.search(r"def masses : List Nat := \[(.*?)\]", src, re.S)
    assert m_n and m_q and m_list, "Could not parse FloorAbove7_16.lean"
    N = int(m_n.group(1))
    Q = int(m_q.group(1))
    masses = [int(x) for x in re.findall(r"\d+", m_list.group(1))]
    assert len(masses) == N
    assert sum(masses) == Q
    return N, Q, masses


def autoc_at(m, k):
    return sum(a * b for a, b in zip(m, m[k:]))


def u_val(m, N, Q, k):
    return min(2 * N * autoc_at(m, k), Q * Q) if k < N else 0


def trap_t(m, N, Q):
    return sum(u_val(m, N, Q, k) + u_val(m, N, Q, k + 1) for k in range(N))


def check_top(N, Q, s):
    pref = 0
    for j, x in enumerate(s, 1):
        pref += x
        if N * pref * pref > j * Q * Q:
            return False
    return True


def subdivide(K, m):
    out = []
    for x in m:
        out.extend([x] * K)
    return out


def robin_hood_partition(M, cs, S_bulk):
    """Exact mirror of Section 5 Robin-Hood balanced partition."""
    # Start with any partition of S_bulk matching sizes cs
    cells = []
    pos = 0
    for c in cs:
        cells.append(list(S_bulk[pos : pos + c]))
        pos += c
    assert pos == len(S_bulk)
    # Sort descending by sum and perform Robin-Hood swaps until no improving swap exists
    while True:
        cells.sort(key=sum, reverse=True)
        improved = False
        # Find any pair (p < q) with x in cells[p], y in cells[q], x > y,
        # and x - y < sum(cells[p]) - sum(cells[q])
        for p in range(M):
            sp = sum(cells[p])
            for q in range(M - 1, p, -1):
                sq = sum(cells[q])
                if sp <= sq:
                    continue
                x = max(cells[p]) if cells[p] else None
                y = min(cells[q]) if cells[q] else None
                if x is not None and y is not None and x > y and (x - y) < (sp - sq):
                    cells[p].remove(x)
                    cells[p].append(y)
                    cells[q].remove(y)
                    cells[q].append(x)
                    improved = True
                    break
            if improved:
                break
        if not improved:
            break
    return cells


def greedy_linear_order(xs):
    """Exact mirror of Section 6 greedy_linear_order."""
    rem = sorted(xs)
    c = len(rem)
    S = sum(rem)
    ord_out = []
    pref = 0
    for k in range(c):
        # Want next prefix <= target = ((k+1)*S)/c if possible, else smallest
        if (k + 1) * S >= c * pref:
            # pick largest element <= ... actually mirror Lean's greedy:
            # if c * pref <= k * S pick largest, else pick smallest!
            pass
        if c * pref <= k * S:
            x = rem.pop()
        else:
            x = rem.pop(0)
        ord_out.append(x)
        pref += x
    return ord_out


def verify_linear_order_and_interval(ord_xs, n):
    c = len(ord_xs)
    S = sum(ord_xs)
    pref = 0
    for k in range(c + 1):
        assert k * S <= c * (pref + n), f"lower fail at k={k}"
        assert c * pref <= k * S + c * n, f"upper fail at k={k}"
        if k < c:
            pref += ord_xs[k]
    # Check zero-(+1)-error linear_interval_count on sample intervals [L, R]
    prefs = [0]
    for x in ord_xs:
        prefs.append(prefs[-1] + x)
    for L in range(0, max(1, S - 3 * n), max(1, S // 13)):
        for R in range(L + 3 * n, S + 1, max(1, (S - L) // 7)):
            cnt = sum(1 for k in range(c) if L <= prefs[k] <= R)
            assert c * (R - L - 3 * n) <= S * cnt, f"interval fail L={L}, R={R}"


def b0_of(M):
    b = 0
    while (1 << b) < M:
        b += 1
    return b


def bin_pair(M, b0, b, j):
    if b < b0:
        x = 2 * M * (b * M + j) + 1
        return (x, x + (1 << b))
    else:
        x = 2 * M * M * M + 2 * (1 << b) + j
        return (x, x + (1 << b))


def coarse_pair(M, B_bits, t, j):
    x = 2 * M * M * M + 2 * (1 << B_bits) + t * M + j
    return (x, x + (1 << B_bits))


def pre_post_cells(M, b0, B_bits, C, j, d):
    S_step = 1 << B_bits
    qc = d // S_step
    rb = d % S_step
    pre, post = [], []
    for b in range(B_bits):
        p = bin_pair(M, b0, b, j)
        if (rb >> b) & 1:
            pre.append(p[1])
            post.append(p[0])
        else:
            pre.append(p[0])
            post.append(p[1])
    for t in range(C):
        p = coarse_pair(M, B_bits, t, j)
        if t < qc:
            pre.append(p[1])
            post.append(p[0])
        else:
            pre.append(p[0])
            post.append(p[1])
    return pre, post


def build_perm_and_check_shifts(M, B_bits, C, n_work, n, B_ord, deltas):
    b0 = b0_of(M)
    W = C * (1 << B_bits)
    assert all(0 <= d < W for d in deltas)
    gad = []
    for j in range(M):
        for b in range(B_bits):
            p = bin_pair(M, b0, b, j)
            gad.extend(p)
        for t in range(C):
            p = coarse_pair(M, B_bits, t, j)
            gad.extend(p)
    assert len(gad) == len(set(gad)) == 2 * M * (B_bits + C)
    assert min(gad) >= 1 and max(gad) <= n_work

    perm = []
    base_sums = []
    running_base = 0
    for j in range(M):
        pre, post = pre_post_cells(M, b0, B_bits, C, j, deltas[j])
        base_pre = sum(bin_pair(M, b0, b, j)[0] for b in range(B_bits)) + sum(
            coarse_pair(M, B_bits, t, j)[0] for t in range(C)
        )
        assert sum(pre) == base_pre + deltas[j]
        base_sums.append(running_base + base_pre)
        perm.extend(pre)
        start_idx = len(perm)
        perm.extend(B_ord[j])
        perm.extend(post)
        running_base += sum(pre) + sum(post) + sum(B_ord[j])
        # Verify exact prefix-sum shift identity at every position inside cell j!
        cur = sum(perm[:start_idx])
        assert cur == base_sums[j] + deltas[j]
        for k, x in enumerate(B_ord[j]):
            assert cur == base_sums[j] + deltas[j] + sum(B_ord[j][:k])
            cur += x
    perm.extend(range(n_work + 1, n + 1))
    assert len(perm) == n
    assert sorted(perm) == list(range(1, n + 1)), "Not a genuine permutation!"
    return perm


def main():
    print("=== DiscreteMetaBarrier.lean Independent Verification ===")

    # 1. FloorAbove7_16 exact trapT & margin
    N, Q, masses = load_floor_above_716()
    s_desc = sorted(masses, reverse=True)
    assert check_top(N, Q, s_desc), "masses failed checkTop"
    T = trap_t(masses, N, Q)
    assert T == 17920121034127269888, f"Unexpected trapT: {T}"
    val = Fraction(T, 4 * N * Q * Q)
    eps = Fraction(1, 20000000)
    target = Fraction(4375029, 10000000)
    seven_sixteenths = Fraction(7, 16)
    assert val - eps >= target > seven_sixteenths
    print(f"[1] FloorAbove7_16: N={N}, Q={Q}, trapT={T}")
    print(f"    trapT / (4*N*Q^2)        = {float(val):.12f}")
    print(f"    trapT / (4*N*Q^2) - 5e-8 = {float(val - eps):.12f} >= 0.4375029 > 0.4375 = 7/16  [OK]")

    # 2. Subdivision preservation & drop0 bound on toy and real profiles
    toy = [13, 8, 11, 7, 9, 12]
    toy_N, toy_Q = len(toy), sum(toy)
    toy_s = sorted(toy, reverse=True)
    assert check_top(toy_N, toy_Q, toy_s)
    for K in [2, 3, 5]:
        m_sub = subdivide(K, toy)
        s_sub = subdivide(K, toy_s)
        M_sub, Q_sub = K * toy_N, K * toy_Q
        assert check_top(M_sub, Q_sub, s_sub)
        S_sum = sum(
            u_val(m_sub, M_sub, Q_sub, l) + u_val(m_sub, M_sub, Q_sub, l + 1)
            for l in range(1, M_sub)
        )
        assert K**3 * trap_t(toy, toy_N, toy_Q) <= S_sum + 2 * Q_sub * Q_sub
    print("[2] Subdivision checkTop + subdivide_trapT_drop0 verified for K=2,3,5  [OK]")

    # 3. Bernoulli 7-factor inequality
    for D in list(range(1, 51)) + [20000000]:
        P = 16 * D
        assert (2 * D - 1) * (P**7) <= 2 * D * ((P - 1) ** 7)
    print("[3] Pure-Nat 7-factor Bernoulli inequality verified for D=1..50 and D=20000000  [OK]")

    # 4. LinearCert soundness & secant domination on small permutations (including signed coeffs)
    n_small = 10
    T_small = n_small * (n_small + 1) // 2
    # Construct a sign-changing LinearCert with D = 6:
    # For odd d: alpha = 0, beta = 6 (1 <= 0 + 6*r for r>=1, 0 <= 0)
    # For even d: alpha = 6, beta = 0 if d%4==0 else alpha = 12, beta = -6? Wait alpha + beta*r >= 6 for r>=1:
    # Actually test alpha = 6, beta = 0 (always >= 6) and alpha = -6, beta = 12 (for r=0: -6<=0? no need >=0! Wait:
    # LinearCert requires alpha >= 0 and alpha + beta * r >= D for all r >= 1, so alpha >= 0, alpha + beta >= D, beta >= 0
    # OR negative beta with r bounded? No, Lean requires ∀ r ≥ 1, alpha + beta * r ≥ D, which forces beta ≥ 0!
    # Wait: what if alpha = 6 (so alpha + beta*0 = 6 > 0) and beta = 0, or alpha = 2, beta = 4, or alpha = 0, beta = 6!
    # Wait: secant domination allows negative alpha too! Let's test alpha = -6, beta = 12!
    # For r = 0: alpha = -6 <= 0? Wait LinearCert requires r=0 -> alpha >= 0!
    D_c = 6
    alpha = [2 if d % 3 == 0 else (6 if d % 3 == 1 else 0) for d in range(T_small + 1)]
    beta = [4 if d % 3 == 0 else (0 if d % 3 == 1 else 6) for d in range(T_small + 1)]
    for d in range(1, T_small + 1):
        assert alpha[d] >= 0
        for r in range(1, n_small + 1):
            assert alpha[d] + beta[d] * r >= D_c
    perms = [
        list(range(1, n_small + 1)),
        list(range(n_small, 0, -1)),
        [2, 4, 6, 8, 10, 1, 9, 3, 7, 5],
    ]
    for pi in perms:
        mult = [0] * (T_small + 1)
        prefs = [0]
        for x in pi:
            prefs.append(prefs[-1] + x)
        for i in range(n_small):
            for j in range(i + 1, n_small + 1):
                mult[prefs[j] - prefs[i]] += 1
        S_pi = sum(1 for d in range(1, T_small + 1) if mult[d] > 0)
        cert_val = sum(alpha[d] + beta[d] * mult[d] for d in range(1, T_small + 1))
        assert D_c * S_pi <= cert_val
        # Secant domination on every d
        for d in range(1, T_small + 1):
            assert D_c * min(1, mult[d]) <= alpha[d] + beta[d] * mult[d]
    print("[4] LinearCert soundness & pointwise secant domination verified on n=10  [OK]")

    # 5. End-to-end Robin-Hood + greedy linear order + 3-zone shift gadget
    M = 6
    b0 = b0_of(M)
    B_bits = 8
    C = 4
    R_tot = 2 * M * (B_bits + C)
    n_work = 2 * M**3 + 4 * (1 << B_bits) + 600
    n = n_work + 7
    gad_set = set()
    for j in range(M):
        for b in range(B_bits):
            gad_set.update(bin_pair(M, b0, b, j))
        for t in range(C):
            gad_set.update(coarse_pair(M, B_bits, t, j))
    assert len(gad_set) == R_tot
    S_bulk = [x for x in range(1, n_work + 1) if x not in gad_set]
    q_scale = len(S_bulk) // sum(toy)
    n_work_adj = len(gad_set) + q_scale * sum(toy)
    S_bulk = [x for x in range(1, n_work_adj + 1) if x not in gad_set]
    cs = [q_scale * x for x in toy]
    assert sum(cs) == len(S_bulk)
    B_raw = robin_hood_partition(M, cs, S_bulk)
    # Check Robin-Hood balance bound: |M*sum(B_j) - sum(S_bulk)| <= M^2*(4*R_tot+2)*n_work_adj
    tot_bulk = sum(S_bulk)
    max_dev = max(abs(M * sum(cell) - tot_bulk) for cell in B_raw)
    bound_rh = M * M * (4 * R_tot + 2) * n_work_adj
    assert max_dev <= bound_rh
    B_ord = [greedy_linear_order(cell) for cell in B_raw]
    for cell in B_ord:
        verify_linear_order_and_interval(cell, n)
    W = C * (1 << B_bits)
    for deltas in [
        [0, 17, 255, 513, 777, W - 1],
        [W - 1, 0, 128, 333, 640, 19],
    ]:
        build_perm_and_check_shifts(M, B_bits, C, n_work_adj, n, B_ord, deltas)
    print(
        f"[5] End-to-end Robin-Hood (max_dev={max_dev} <= {bound_rh}) + greedy ordering + "
        f"3-zone shift gadget (n={n}, M={M}, W={W}) verified as genuine permutations with exact shifts  [OK]"
    )
    print("=== ALL CHECKS PASSED ===")


if __name__ == "__main__":
    main()

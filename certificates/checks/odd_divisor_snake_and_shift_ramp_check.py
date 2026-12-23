#!/usr/bin/env python3
"""Independent stdlib-only verification audit for Package B (Track 3):
  1. Exhaustive odd-n (n=3,5,7,9,11) & even-n (n=2,4,6,8) I(pi)=0 census and
     complete bijection with divisorSnake / oddDivisorSnake (+ reversals).
  2. Exhaustive all-S_n (n=1..7) check of I(pi)=0 <=> S_v(pi)=E(pi) and
     universal S_v + I <= E inequality.
  3. Exact closed-form counts (|R_o|, |R_e|, S=E) and sharp upper-quarter bounds
     for oddDivisorSnake(m, g) across m=1..25, g|m (including pi7Witness & pi9).
  4. Exact v+s unfreezing ramp on divisorSnake(m, g) for m=1..15, g|m, s=0..g+5.
  5. Universal A>=1 affine freeze classification across m=1..15, g|m, A=1..12, B=0..12,
     plus exhaustive S_{2m} check for m=1,2,3.
"""
import itertools
import math
import sys


def divisor_snake_a(g: int, k: int) -> int:
    return 2 * g * (k // g) + (k % g) + 1


def divisor_snake(m: int, g: int) -> tuple[int, ...]:
    assert m >= 1 and g >= 1 and m % g == 0
    return tuple(
        divisor_snake_a(g, i // 2) if i % 2 == 0 else 2 * m + 1 - divisor_snake_a(g, i // 2)
        for i in range(2 * m)
    )


def odd_divisor_snake(m: int, g: int) -> tuple[int, ...]:
    assert m >= 1 and g >= 1 and m % g == 0
    q = m // g
    c = ((q + 1) // 2) * g
    ds = divisor_snake(m, g)

    def lift(x: int) -> int:
        return x if x <= m else x + 1

    res = []
    for i in range(2 * m + 1):
        if i < 2 * c:
            res.append(lift(ds[i]))
        elif i == 2 * c:
            res.append(m + 1)
        else:
            res.append(lift(ds[i - 1]))
    return tuple(res)


def run_stats(pi: tuple[int, ...], A: int = 1, B: int = 0) -> tuple[int, int, int, int, int]:
    """Return (S_{A,B}, E, |R_o|, |R_e|, I_{A,B})."""
    n = len(pi)
    pref = [0] * (n + 1)
    for i, v in enumerate(pi):
        pref[i + 1] = pref[i] + (A * v + B)
    ro: set[int] = set()
    re: set[int] = set()
    sall: set[int] = set()
    slen: set[tuple[int, int]] = set()
    for u in range(n):
        pu = pref[u]
        for L in range(1, n - u + 1):
            s = pref[u + L] - pu
            sall.add(s)
            slen.add((L, s))
            if L & 1:
                ro.add(s)
            else:
                re.add(s)
    return len(sall), len(slen), len(ro), len(re), len(ro & re)


def enumerate_i0_pi0_eq_1(n: int) -> list[tuple[int, ...]]:
    """Backtracking enumeration of ALL pi in S_n with pi[0]=1 and I(pi)=0.
    For n >= 2, I(pi)=0 forces pi[i]+pi[i+1] >= n+1, hence 1 is at an endpoint
    and pi[0]=1 forces pi[1]=n. Reversal gives the exact other half.
    """
    assert n >= 2
    T = n * (n + 1) // 2
    odd_cnt = [0] * (T + 1)
    even_cnt = [0] * (T + 1)
    for v in range(1, n + 1):
        odd_cnt[v] = 1  # all length-1 sums are {1..n}

    perm = [0] * n
    pref = [0] * (n + 1)
    used = [False] * (n + 1)

    perm[0] = 1
    used[1] = True
    pref[1] = 1
    odd_cnt[1] += 1

    perm[1] = n
    used[n] = True
    pref[2] = 1 + n
    odd_cnt[n] += 1
    even_cnt[1 + n] += 1

    sols: list[tuple[int, ...]] = []

    def dfs(pos: int) -> None:
        if pos == n:
            sols.append(tuple(perm))
            return
        lo = max(1, n + 1 - perm[pos - 1])
        for v in range(lo, n + 1):
            if used[v]:
                continue
            pref[pos + 1] = pref[pos] + v
            ao = []
            ae = []
            ok = True
            for u in range(pos, -1, -1):
                L = pos + 1 - u
                s = pref[pos + 1] - pref[u]
                if L & 1:
                    if even_cnt[s]:
                        ok = False
                        break
                    odd_cnt[s] += 1
                    ao.append(s)
                else:
                    if odd_cnt[s]:
                        ok = False
                        break
                    even_cnt[s] += 1
                    ae.append(s)
            if ok:
                perm[pos] = v
                used[v] = True
                dfs(pos + 1)
                used[v] = False
            for s in ao:
                odd_cnt[s] -= 1
            for s in ae:
                even_cnt[s] -= 1

    dfs(2)
    return sols


def test_1_exhaustive_census() -> None:
    # Even n = 2, 4, 6, 8
    for m in range(1, 5):
        n = 2 * m
        sols = set(enumerate_i0_pi0_eq_1(n))
        divs = [g for g in range(1, m + 1) if m % g == 0]
        expected = {divisor_snake(m, g) for g in divs}
        assert sols == expected, f"Even n={n} mismatch: {sols ^ expected}"
        for pi in sols:
            S, E, Ro, Re, I = run_stats(pi)
            assert I == 0 and S == E
            assert 4 * S <= n * n + 8 * n - 8

    # Odd n = 3, 5, 7, 9, 11
    for m in range(1, 6):
        n = 2 * m + 1
        sols = set(enumerate_i0_pi0_eq_1(n))
        divs = [g for g in range(1, m + 1) if m % g == 0]
        expected = {odd_divisor_snake(m, g) for g in divs}
        assert sols == expected, f"Odd n={n} mismatch: {sols ^ expected}"
        for pi in sols:
            S, E, Ro, Re, I = run_stats(pi)
            assert I == 0 and S == E
            assert 2 * S <= 2 * m * m + 9 * m + 1
            assert 4 * S <= n * n + 7 * n - 6
            assert 4 * S <= n * n + 8 * n - 8

    # Verify pi7Witness and pi9
    assert odd_divisor_snake(3, 1) == (1, 7, 3, 5, 4, 6, 2)
    assert odd_divisor_snake(4, 1) == (1, 9, 3, 7, 5, 6, 4, 8, 2)
    print("[PASS 1/5] Exhaustive I(pi)=0 census (even n=2..8, odd n=3..11) matches 2*d(m) divisorSnake / oddDivisorSnake exactly.")


def test_2_all_sn_equivalence() -> None:
    total_checked = 0
    for n in range(1, 8):
        i0_count = 0
        for pi in itertools.permutations(range(1, n + 1)):
            S, E, Ro, Re, I = run_stats(pi)
            assert S + I == Ro + Re <= E, f"Bound failed at {pi}"
            assert (I == 0) == (S == E), f"Equivalence failed at {pi}: I={I}, S={S}, E={E}"
            if I == 0:
                i0_count += 1
                assert 4 * S <= n * n + 8 * n
                if n >= 2:
                    assert 4 * S <= n * n + 8 * n - 8
            total_checked += 1
        if n == 1:
            assert i0_count == 1
        else:
            m = n // 2
            d_m = sum(1 for g in range(1, m + 1) if m % g == 0)
            assert i0_count == 2 * d_m, f"n={n}: got {i0_count}, expected {2 * d_m}"
    print(f"[PASS 2/5] Exhaustive all-S_n (n=1..7, {total_checked} perms): S+I<=E, I=0 <=> S=E, count = 2*d(floor(n/2)).")


def test_3_odd_divisor_snake_closed_forms() -> None:
    tested = 0
    for m in range(1, 26):
        n = 2 * m + 1
        for g in range(1, m + 1):
            if m % g != 0:
                continue
            q = m // g
            c = ((q + 1) // 2) * g
            c2 = m - c
            pi = odd_divisor_snake(m, g)
            assert sorted(pi) == list(range(1, n + 1))
            S, E, Ro, Re, I = run_stats(pi)
            pred_Ro = c * c + c2 * c2 + 2 * m + c2 + 1 + (g - 1) * ((q - 1) // 2)
            pred_Re = 2 * c * c2 + m + c
            pred_S = m * m + 4 * m + 1 + (g - 1) * ((q - 1) // 2)
            assert I == 0, f"m={m}, g={g}: I={I}"
            assert S == E == pred_S, f"m={m}, g={g}: S={S}, E={E}, pred={pred_S}"
            assert Ro == pred_Ro, f"m={m}, g={g}: Ro={Ro}, pred={pred_Ro}"
            assert Re == pred_Re, f"m={m}, g={g}: Re={Re}, pred={pred_Re}"
            assert 2 * S <= 2 * m * m + 9 * m + 1
            assert 4 * S <= n * n + 7 * n - 6
            assert 4 * S <= n * n + 8 * n - 8
            tested += 1
    print(f"[PASS 3/5] Closed-form (Ro, Re, S=E) and sharp upper bounds verified across all {tested} oddDivisorSnake(m,g) for m=1..25.")


def test_4_divisor_snake_shift_ramp() -> None:
    tested = 0
    for m in range(1, 16):
        for g in range(1, m + 1):
            if m % g != 0:
                continue
            q = m // g
            pi = divisor_snake(m, g)
            S0, E0, Ro0, Re0, I0 = run_stats(pi, 1, 0)
            assert I0 == 0 and S0 == E0 == m * m + 4 * m - g - q
            for s in range(0, g + 6):
                S, E, Ro, Re, I = run_stats(pi, 1, s)
                assert E == E0 and Ro == Ro0 and Re == Re0
                pred_I = s * (q - 1) if 1 <= s <= g - 1 else 0
                assert I == pred_I, f"m={m} g={g} s={s}: I={I}, pred={pred_I}"
                assert S + pred_I == E0, f"m={m} g={g} s={s}: S={S}, pred_I={pred_I}, E0={E0}"
                tested += 1
    print(f"[PASS 4/5] Exact v+s unfreezing ramp verified across all {tested} (m,g,s) cases (m=1..15, g|m, s=0..g+5).")


def test_5_universal_affine_freeze() -> None:
    # Divisor-snakes m=1..15, A=1..12, B=0..12
    tested = 0
    for m in range(1, 16):
        for g in range(1, m + 1):
            if m % g != 0:
                continue
            pi = divisor_snake(m, g)
            _, E0, _, _, _ = run_stats(pi, 1, 0)
            all_freeze = True
            for A in range(1, 13):
                for B in range(0, 13):
                    S, E, _, _, _ = run_stats(pi, A, B)
                    assert E == E0
                    if S != E0:
                        all_freeze = False
                    # Also verify 2v + odd B freezes for EVERY divisorSnake m g!
                    if A == 2 and B % 2 == 1:
                        assert S == E0, f"2v+odd failed at m={m} g={g} B={B}"
                    tested += 1
            assert all_freeze == (g == 1 or g == m), f"Freeze mismatch at m={m}, g={g}"

    # Exhaustive S_{2m} universal freeze check for m=1, 2, 3
    for m in range(1, 4):
        n = 2 * m
        expected = {
            divisor_snake(m, m),
            divisor_snake(m, m)[::-1],
            divisor_snake(m, 1),
            divisor_snake(m, 1)[::-1],
        }
        frozen = set()
        for pi in itertools.permutations(range(1, n + 1)):
            S0, E0, _, _, _ = run_stats(pi, 1, 0)
            if S0 != E0:
                continue
            ok = True
            for A in range(1, 9):
                for B in range(0, 9):
                    S, _, _, _, _ = run_stats(pi, A, B)
                    if S != E0:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                frozen.add(pi)
        assert frozen == expected, f"Exhaustive freeze mismatch at m={m}: {frozen ^ expected}"
    print(f"[PASS 5/5] Universal A>=1 affine freeze classification verified ({tested} divisor-snake checks + exhaustive S_2, S_4, S_6).")


def main() -> int:
    test_1_exhaustive_census()
    test_2_all_sn_equivalence()
    test_3_odd_divisor_snake_closed_forms()
    test_4_divisor_snake_shift_ramp()
    test_5_universal_affine_freeze()
    print("ALL 5/5 PACKAGE B AUDITS PASSED!")
    return 0


if __name__ == "__main__":
    sys.exit(main())

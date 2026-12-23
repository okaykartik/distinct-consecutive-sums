#!/usr/bin/env python3
"""
Stdlib-only independent check for lean/CancellingRootAlgebra.lean (claim CNT-69, scope AFFINE-DESIGN).

g is a cancelling root modulo p for the delay d when g^d + 2 (1 + g + ... + g^(d-1)) = 0 (mod p).  For the chain
built from the residues w(k) = g^k mod p, with X_t = w(t) + ... + w(t+d), Y_t = w(t+1) + ... + w(t+d),
PH(t) = t(2m+1) + (d+1)m + X_t and PL(t) = (t+1)(2m+1) + dm + Y_t (m = p - 1), the Lean file proves:
  (1) w(k+d) = -2 (w(k) + ... + w(k+d-1)),  w(k+d+1) = 2 w(k) - w(k+d),  X_t = -(w(t) + ... + w(t+d-1))   (mod p);
  (2) PL(t+h) - PH(t) = PH(u+h+1) - PL(u)  exactly when  Y_(t+h) + Y_u + 1 = X_t + X_(u+h+1),
      and then G (w(t+h+1) + w(u+1) + w(t) + w(u+h+1)) = -1 (mod p), G = 1 + ... + g^(d-1);
  (3) PH(t+h) - PH(t) = PL(u+h) - PL(u)  exactly when  X_(t+h) - X_t = Y_(u+h) - Y_u  (no constant);
  (5) d = 1: the four first powers add up to -1; d = 2: cancelling iff (g+1)^2 = -1, and they add up to g + 1;
  (6) d = 2: k0 + k1 g = 0 (mod p) forces p | (k0 - k1)^2 + k1^2; (g+1)^2 + 1 >= p.
This script checks each of these on every cancelling root (primitive or not, as in the Lean file, where p is any
integer) of every modulus 5 <= p < 90 for d = 1 .. 4, by brute force over all t, u, h in range, and checks that the
strands PH, PL are the prefix sums of the arrangement itself when g is a primitive root of a prime p.
The statements are about one named family of arrangements; nothing here bounds a constant of any problem.

Run with:  python3 -I cancelling_root_algebra_check.py
"""


def is_prime(n):
    return n > 1 and all(n % q for q in range(2, int(n ** 0.5) + 1))


def order(g, p):
    x, k = g % p, 1
    while x != 1:
        x = x * g % p
        k += 1
        if k > p:
            return 0
    return k


def main():
    roots = pairs_odd = pairs_even = eq_odd = eq_even = strands = 0
    for p in range(5, 90):
        for d in range(1, 5):
            for g in range(1, p):
                G = sum(pow(g, j, p) for j in range(d)) % p
                if (pow(g, d, p) + 2 * G) % p:
                    continue
                roots += 1
                m = p - 1
                L = 2 * m + 2 * d + 4
                w = [pow(g, k, p) for k in range(L)]
                for k in range(L - d - 1):
                    win = sum(w[k:k + d])
                    assert (w[k + d] + 2 * win) % p == 0                          # cancel_next
                    assert (w[k + d + 1] - 2 * w[k] + w[k + d]) % p == 0          # cancel_recurrence
                    assert (sum(w[k:k + d + 1]) + win) % p == 0                   # X_add_window
                X = [sum(w[t:t + d + 1]) for t in range(L - d - 1)]
                Y = [sum(w[t + 1:t + d + 1]) for t in range(L - d - 1)]
                PH = [t * (2 * m + 1) + (d + 1) * m + X[t] for t in range(len(X))]
                PL = [(t + 1) * (2 * m + 1) + d * m + Y[t] for t in range(len(Y))]
                T = min(m, 26)
                for t in range(T):
                    for u in range(T):
                        for h in range(1, T):
                            lhs = PL[t + h] - PH[t] == PH[u + h + 1] - PL[u]
                            cond = Y[t + h] + Y[u] + 1 == X[t] + X[u + h + 1]
                            assert lhs == cond                                    # odd_condition
                            pairs_odd += 1
                            if lhs:
                                eq_odd += 1
                                assert (G * (w[t + h + 1] + w[u + 1] + w[t] + w[u + h + 1]) + 1) % p == 0   # odd_pinned_sum
                                if d == 1:
                                    assert (w[t + h + 1] + w[u + 1] + w[t] + w[u + h + 1] + 1) % p == 0     # pinned_sum_d1
                                if d == 2:
                                    assert (w[t + h + 1] + w[u + 1] + w[t] + w[u + h + 1] - (g + 1)) % p == 0   # pinned_sum_d2
                            lhs2 = PH[t + h] - PH[t] == PL[u + h] - PL[u]
                            cond2 = X[t + h] - X[t] == Y[u + h] - Y[u]
                            assert lhs2 == cond2                                  # even_condition
                            pairs_even += 1
                            if lhs2:
                                eq_even += 1
                                assert (G * ((w[t + h] - w[t]) + (w[u + h + 1] - w[u + 1]))) % p == 0       # even_no_shift
                if d == 2:
                    assert ((g + 1) ** 2 + 1) % p == 0                            # cancelling_two_iff, one direction
                    i = (g + 1) % p
                    assert i * i + 1 >= p                                         # pinned_residue_not_small
                    H = int((p / 5) ** 0.5) + 2
                    for k0 in range(-2 * H, 2 * H + 1):
                        for k1 in range(-2 * H, 2 * H + 1):
                            if (k0 + k1 * g) % p == 0:
                                assert ((k0 - k1) ** 2 + k1 ** 2) % p == 0        # norm_d2
                                if (k0, k1) != (0, 0):
                                    assert (k0 - k1) ** 2 + k1 ** 2 >= p          # no_short_vector_d2
                                    assert not (abs(k0) <= H - 2 and abs(k1) <= H - 2 and 5 * (H - 2) ** 2 < p)   # no_small_frequency_d2
                if is_prime(p) and order(g, p) == p - 1 and d <= p - 3:
                    wr = [pow(g, k, p) for k in range(m)]
                    pi = [m + wr[k] for k in range(d + 1)]
                    for t in range(m - d - 1):
                        pi += [m + 1 - wr[t], m + wr[t + d + 1]]
                    pi += [m + 1 - wr[k] for k in range(m - d - 1, m)]
                    assert sorted(pi) == list(range(1, 2 * m + 1))
                    P = [0]
                    for v in pi:
                        P.append(P[-1] + v)
                    for t in range(m - d):
                        assert P[d + 1 + 2 * t] == PH[t]                          # strands
                    for t in range(m - d - 1):
                        assert P[d + 2 + 2 * t] == PL[t]
                    strands += 1
    # cancelling_two_iff, the other direction
    for p in range(5, 90):
        for g in range(1, p):
            assert (((g + 1) ** 2 + 1) % p == 0) == ((g * g + 2 * (1 + g)) % p == 0)
    print("cancelling roots tested (5 <= p < 90, d = 1..4): %d" % roots)
    print("recurrences (cancel_next, cancel_recurrence, X_add_window): hold at every index")
    print("odd condition: %d triples (t, u, h), equal in %d, the condition and the pinned sum agree in all" % (pairs_odd, eq_odd))
    print("even condition: %d triples, equal in %d, no constant, the congruence holds in all" % (pairs_even, eq_even))
    print("d = 2: cancelling iff (g+1)^2 = -1; norm lemma, no short vector, i^2 + 1 >= p: hold")
    print("strands: PH, PL are the prefix sums of the arrangement at %d (prime, primitive root) chains" % strands)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()

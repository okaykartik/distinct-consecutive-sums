/-
  FixedParity.lean (2026-12-13): the 7/16 cap for the whole 5 : 3 family (claim CNT-6).

  A permutation is in the 5 : 3 family when every even entry sits at one fixed parity of the
  odd-count so far: there is c < 2 such that, whenever π i is even, the number of odd entries
  before position i has parity 1 - c. Block layouts O‖E, E‖O, O‖E‖O, E‖O‖E (|O| even) are
  special cases, and so are non-block orders such as (OOEE)* and (OEEO)*.

  Theorem `fixed_parity_upper`: every such permutation has 16·S(π) ≤ 7n² + 26n + 81.

  Proof. Write o(j) for the number of odd entries among the first j. The prefix sum P(j) has the
  parity of o(j) (`pre_parity_gen`). An index j with o(j) ≡ c cannot be followed by an even
  entry, so o steps up right after it: each value v ≡ c of o is taken at exactly one index.
  Hence the class {j ≤ n : P(j) ≡ c} has exactly ⌊(o(n) + 2 - c)/2⌋ members (`fixed_count`),
  and o(n) ≤ (n+1)/2 for a permutation (`oddPos_le`). So the class has at most (n+5)/4 members
  and `small_class` gives the bound.

  Core Lean 4.36, no Mathlib, no sorry, no native_decide. Imports Layouts (which imports OEUpper).
  Check:  lean -o OEUpper.olean OEUpper.lean ; lean -o Layouts.olean Layouts.lean ; lean FixedParity.lean
  (with LEAN_PATH set to this folder).
-/
import Layouts
set_option autoImplicit false

namespace E34OE

/-- If every even entry sits where the odd-count has parity `1 - c`, then the number of
    indices `j ≤ N` whose odd-count has parity `c` is `⌊(oddPos π N + 2 - c)/2⌋`. -/
theorem fixed_count (n : Nat) (π : Nat → Nat) (c : Nat) (hc : c < 2)
    (hfix : ∀ i, i < n → π i % 2 = 0 → oddPos π i % 2 = 1 - c) :
    ∀ N, N ≤ n →
      sumTo (fun j => if oddPos π j % 2 = c then 1 else 0) (N + 1) = (oddPos π N + 2 - c) / 2 := by
  intro N
  induction N with
  | zero =>
    intro _
    have h0 : oddPos π 0 = 0 := by simp [oddPos]
    simp only [sumTo, h0]
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp
  | succ N ih =>
    intro hN
    have ih' := ih (by omega)
    have hstep : sumTo (fun j => if oddPos π j % 2 = c then 1 else 0) (N + 1 + 1) =
        sumTo (fun j => if oddPos π j % 2 = c then 1 else 0) (N + 1) +
          (if oddPos π (N + 1) % 2 = c then 1 else 0) := rfl
    rw [hstep, ih', oddPos_succ]
    rcases Nat.mod_two_eq_zero_or_one (π N) with h | h
    · have hf := hfix N (by omega) h
      rw [h]
      split <;> omega
    · rw [h]
      split <;> omega

/-- The 5 : 3 family obeys 7/16: if every even entry of the permutation `π` sits at one fixed
    parity of the odd-count so far, then `16·S(π) ≤ 7n² + 26n + 81`. -/
theorem fixed_parity_upper (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (c : Nat) (hc : c < 2)
    (hfix : ∀ i, i < n → π i % 2 = 0 → oddPos π i % 2 = 1 - c) :
    16 * distinctSumCount n π ≤ 7 * (n * n) + 26 * n + 81 := by
  apply small_class n π hp c ((oddPos π n + 2 - c) / 2) hc
  · rw [cls_via π n (oddPos π) (fun _ _ => rfl)]
    exact fixed_count n π c hc hfix n (Nat.le_refl n)
  · have := oddPos_le n π hp
    omega

/-- O‖E as a corollary: odd entries first, then even ones (the odd-count is frozen afterwards). -/
theorem oe_from_fixed (n k : Nat) (π : Nat → Nat) (hp : IsPerm n π) (_hk : k ≤ n)
    (hodd : ∀ i, i < k → π i % 2 = 1) (heven : ∀ i, k ≤ i → i < n → π i % 2 = 0) :
    16 * distinctSumCount n π ≤ 7 * (n * n) + 26 * n + 81 := by
  have hf : ∀ j, j ≤ n → oddPos π j = min j k := oddPos_eq π n (fun j => min j k) (by simp) (by
    intro j hj
    show min (j + 1) k = min j k + π j % 2
    by_cases a : j < k
    · have := hodd j a; omega
    · have := heven j (by omega) hj; omega)
  apply fixed_parity_upper n π hp (1 - k % 2) (by omega)
  intro i hi he
  have hik : k ≤ i := by
    apply Nat.le_of_not_lt
    intro a
    have := hodd i a
    omega
  rw [hf i (by omega)]
  have : min i k = k := Nat.min_eq_right hik
  omega

end E34OE

#print axioms E34OE.fixed_parity_upper
#print axioms E34OE.oe_from_fixed

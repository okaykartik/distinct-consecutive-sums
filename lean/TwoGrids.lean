/-
  TwoGrids.lean — core Lean 4, no Mathlib, no `sorry`.

  The two-colouring behind both problems.  `pre v i` is the sum of the first i terms of v, so a run from i to j
  (i ≤ j) has sum `pre v j - pre v i`.

  1. Any sequence: a run has an even sum exactly when its two end prefix sums have the same parity
     (`run_even_iff_same_colour`).  This is the split #34 uses.
  2. All terms odd (the odd problem): the prefix sum at position i has the parity of i (`pre_parity_of_odd`), so a
     run has an even sum exactly when its two end positions have the same parity (`odd_run_even_iff`), and the
     parity of the sum is the parity of the length (`odd_run_parity`).  The colour is forced by the position.
  3. Chirality: the runs between even positions are the runs of the left pairing (v0+v1), (v2+v3), ...
     (`even_even_run`), and the runs between odd positions are the runs of the right pairing (v1+v2), (v3+v4), ...
     (`odd_odd_run`).

  Check:  lean lean_oe/TwoGrids.lean
-/

set_option autoImplicit false

namespace TwoGrids

/-- sum of the first `i` terms -/
def pre (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => pre v n + v n

theorem pre_succ (v : Nat → Nat) (n : Nat) : pre v (n + 1) = pre v n + v n := rfl

theorem pre_mono (v : Nat → Nat) {i j : Nat} (h : i ≤ j) : pre v i ≤ pre v j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [pre_succ]; exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- 1. any sequence: even sum iff the two end prefix sums have the same parity -/
theorem run_even_iff_same_colour (v : Nat → Nat) (i j : Nat) (hij : i ≤ j) :
    (pre v j - pre v i) % 2 = 0 ↔ pre v i % 2 = pre v j % 2 := by
  have := pre_mono v hij
  omega

/-- 2. all terms odd: the prefix sum at position i has the parity of i -/
theorem pre_parity_of_odd (v : Nat → Nat) (h : ∀ t, v t % 2 = 1) : ∀ i, pre v i % 2 = i % 2 := by
  intro i
  induction i with
  | zero => rfl
  | succ n ih => rw [pre_succ]; have := h n; omega

/-- the parity of a run sum is the parity of its length -/
theorem odd_run_parity (v : Nat → Nat) (h : ∀ t, v t % 2 = 1) (i j : Nat) (hij : i ≤ j) :
    (pre v j - pre v i) % 2 = (j - i) % 2 := by
  have hi := pre_parity_of_odd v h i
  have hj := pre_parity_of_odd v h j
  have := pre_mono v hij
  omega

/-- even sum iff the two end positions have the same parity: the colour is the position -/
theorem odd_run_even_iff (v : Nat → Nat) (h : ∀ t, v t % 2 = 1) (i j : Nat) (hij : i ≤ j) :
    (pre v j - pre v i) % 2 = 0 ↔ i % 2 = j % 2 := by
  have := odd_run_parity v h i j hij
  omega

/-- the left pairing (v0+v1), (v2+v3), ... and the right pairing (v1+v2), (v3+v4), ... -/
def pairL (v : Nat → Nat) (t : Nat) : Nat := v (2 * t) + v (2 * t + 1)
def pairR (v : Nat → Nat) (t : Nat) : Nat := v (2 * t + 1) + v (2 * t + 2)

theorem pre_even (v : Nat → Nat) : ∀ i, pre v (2 * i) = pre (pairL v) i := by
  intro i
  induction i with
  | zero => rfl
  | succ n ih =>
    have e : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [e, pre_succ, pre_succ, ih, pre_succ]
    simp only [pairL]
    omega

theorem pre_odd (v : Nat → Nat) : ∀ i, pre v (2 * i + 1) = v 0 + pre (pairR v) i := by
  intro i
  induction i with
  | zero => simp [pre]
  | succ n ih =>
    have e : 2 * (n + 1) + 1 = ((2 * n + 1) + 1) + 1 := by omega
    rw [e, pre_succ, pre_succ, ih, pre_succ]
    simp only [pairR]
    omega

/-- 3. runs between even positions are runs of the left pairing -/
theorem even_even_run (v : Nat → Nat) (i j : Nat) :
    pre v (2 * j) - pre v (2 * i) = pre (pairL v) j - pre (pairL v) i := by
  rw [pre_even, pre_even]

/-- runs between odd positions are runs of the right pairing -/
theorem odd_odd_run (v : Nat → Nat) (i j : Nat) :
    pre v (2 * j + 1) - pre v (2 * i + 1) = pre (pairR v) j - pre (pairR v) i := by
  rw [pre_odd, pre_odd]
  omega

/-! ### 4. A pairing with constant sums is a dead family -/

theorem pre_const (w : Nat → Nat) (C : Nat) (h : ∀ t, w t = C) : ∀ i, pre w i = C * i := by
  intro i
  induction i with
  | zero => simp [pre]
  | succ n ih => rw [pre_succ, ih, h n, Nat.mul_succ]

/-- if every left pair has sum C, every run between even positions has sum C * (number of pairs) -/
theorem dead_family (v : Nat → Nat) (C : Nat) (h : ∀ t, pairL v t = C) (i d : Nat) :
    pre v (2 * (i + d)) - pre v (2 * i) = C * d := by
  rw [pre_even, pre_even, pre_const _ C h, pre_const _ C h, Nat.mul_add]
  omega

/-! ### 5. Reversing a sequence of odd length swaps the two pairings -/

def rev (v : Nat → Nat) (n : Nat) (t : Nat) : Nat := v (n - 1 - t)

theorem reversal_swaps (v : Nat → Nat) (m t : Nat) (ht : t < m) :
    pairL (rev v (2 * m + 1)) t = pairR v (m - 1 - t) := by
  simp only [pairL, pairR, rev]
  have h1 : 2 * m + 1 - 1 - 2 * t = 2 * (m - 1 - t) + 2 := by omega
  have h2 : 2 * m + 1 - 1 - (2 * t + 1) = 2 * (m - 1 - t) + 1 := by omega
  rw [h1, h2, Nat.add_comm]

/-! ### 6. The sizes of the families.  With a points of one colour and b of the other there are a(a-1)/2 + b(b-1)/2
    runs between equal colours and a*b between different ones.  Stated without division. -/

/-- the two kinds of run are all the runs -/
theorem pairs_split (a b : Nat) : a * (a - 1) + b * (b - 1) + 2 * (a * b) = (a + b) * (a + b - 1) := by
  cases a with
  | zero => simp
  | succ x =>
    cases b with
    | zero => simp
    | succ y =>
      have hc := Nat.mul_comm y x
      simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      have e : x + 1 + (y + 1) - 1 = x + y + 1 := by omega
      rw [e]
      simp only [Nat.mul_add, Nat.mul_one]
      omega

/-- balanced colours (the odd problem, and balanced #34): equal-colour and cross runs are equal in number, up to t -/
theorem balanced_sizes (t : Nat) : t * (t - 1) + t * (t - 1) + 2 * t = 2 * (t * t) := by
  cases t with
  | zero => rfl
  | succ s => simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega

/-- colours 3 : 1 (a 5:3 build of #34): equal-colour runs are 5 t^2 - 2t and cross runs 3 t^2, the ratio 5 : 3 -/
theorem five_three_same (t : Nat) : (3 * t) * (3 * t - 1) + t * (t - 1) + 4 * t = 10 * (t * t) := by
  cases t with
  | zero => rfl
  | succ s =>
    have e : 3 * (s + 1) - 1 = 3 * s + 2 := by omega
    rw [e]
    simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    have h1 : 3 * s * (3 * s) = 9 * (s * s) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm s 3 s, ← Nat.mul_assoc]
    have h2 : 3 * s * 2 = 6 * s := by omega
    omega

theorem five_three_cross (t : Nat) : (3 * t) * t = 3 * (t * t) := Nat.mul_assoc 3 t t

/-- the two equal-colour families of a 5:3 build have sizes 9 : 1 -/
theorem nine_to_one (t : Nat) : (3 * t) * (3 * t) = 9 * (t * t) := by
  rw [Nat.mul_assoc, Nat.mul_left_comm t 3 t, ← Nat.mul_assoc]

end TwoGrids

#print axioms TwoGrids.run_even_iff_same_colour
#print axioms TwoGrids.odd_run_parity
#print axioms TwoGrids.odd_run_even_iff
#print axioms TwoGrids.even_even_run
#print axioms TwoGrids.odd_odd_run
#print axioms TwoGrids.dead_family
#print axioms TwoGrids.reversal_swaps
#print axioms TwoGrids.pairs_split
#print axioms TwoGrids.five_three_same

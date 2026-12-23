import OddEvenOverlapAndJointCeiling

/-!
# The bounded-multiplicity hypothesis of `bounded_L2_energy_implies_below_7_16` is false

Scope: `ALL` (Problem #34, every permutation `IsPerm n π`).  Claim `CNT-37` (update of 2026-12-20), found in the
idea round `review/idea_round_2026-12-20/`.

`CurvedShapeReduction.lean` proves `bounded_L2_energy_implies_below_7_16`: if
`CurvedShapeBoundedL2Energy M 4 10000` holds for some `M ≥ 1`, then every permutation has at most
`0.43747·n² + C·n` distinct run sums.  The hypothesis `CurvedShapeBoundedL2Energy M ε` asks, for every
permutation in `InCurvedNon53Corner` of size at least `N_b`, that
1. no value `s ≥ T/2` is the sum of more than `M` runs, and
2. the upper-half `L²` excess is at least `M·ε·n² − O(n)`.

This file proves that part 1 fails for every `M`, whatever `ε` is:

* `threeBlock_mult_ge`: an arrangement whose even prefix sums are those of three blocks of adjacent pairs with pair
  sums `12k+1`, `36k+3`, `12k+1` (`3k`, `6k+1`, `3k` pairs) has at least `3k + 1` runs of sum `(21k+3)(12k+1)`:
  the runs of length `18k + 2` that start at the even positions `0, 2, …, 6k`.
* `piKiller_runMult_ge`: so `runMult (24k+2) (piKiller k) ((21k+3)(12k+1)) ≥ 3k + 1` for every `k`
  (`piKiller_prefix_even` gives the prefix sums).
* `piKiller_total`, `piKiller_repeated_sum_upper_half`: that value is in the upper half, `T ≤ 2s`.
* `not_curvedShapeBoundedL2Energy`: `¬ CurvedShapeBoundedL2Energy M eps_num eps_den` for all `M`, `eps_num`,
  `eps_den`.  The witness is `piKiller k` with `k = 10000 + M + N_b`, which is a permutation
  (`piKiller_isPerm`) in the corner (`piKiller_curvedMacroShape`, `piKiller_parityDefect_ge`).
* `bounded_L2_energy_hypothesis_never_holds`: the same, in the form the reduction takes it.

What this means: `bounded_L2_energy_implies_below_7_16` is a correct theorem with a hypothesis that no `M`
satisfies, so it cannot give `c < 7/16`.  What this does not touch: `CurvedShapeAntiTiling` (the `L¹` form, which
has no multiplicity cap; `piKiller` satisfies its inequality with room, since its even-length runs land on at most
`17(n+4)` values) and `curved_anti_tiling_implies_below_7_16`.  A repaired `L²` hypothesis would have to drop the
uniform cap, for instance by bounding the excess `∑ (r − 1)₊` directly, which is the anti-tiling statement.

Core Lean 4 (Init only), no Mathlib, no `sorry`, no `native_decide`, no new axioms.
-/

namespace E34BoundedL2Refuted
open E34OE E34CurvedReduction E34OddEvenOverlap

/-! ## Section 1: the multiplicity of a run sum as a double sum -/

private theorem countP_flatMap' {α β : Type} (p : β → Bool) (f : α → List β) :
    ∀ (l : List α), (l.flatMap f).countP p = ((l.map fun a => (f a).countP p).sum)
  | [] => rfl
  | a :: as => by
    simp only [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons, countP_flatMap' p f as]

private theorem countP_map_eq' {α β : Type} (p : β → Bool) (f : α → β) :
    ∀ (l : List α), (l.map f).countP p = ((l.map fun a => if p (f a) then 1 else 0).sum)
  | [] => rfl
  | a :: as => by
    simp only [List.map_cons, List.countP_cons, List.sum_cons, countP_map_eq' p f as]
    split <;> omega

/-- The number of runs of `σ` on positions `0..n-1` that start at `i` and have sum `s`. -/
def startCount (n : Nat) (σ : Nat → Nat) (s i : Nat) : Nat :=
  sumTo (fun d => if rangeSum σ i (d + 1) == s then 1 else 0) (n - i)

/-- The multiplicity of `s` among all run sums is the sum of `startCount` over the starts. -/
theorem countP_allConsecSums (n : Nat) (σ : Nat → Nat) (s : Nat) :
    (allConsecSums n σ).countP (· == s) = sumTo (startCount n σ s) n := by
  show (allConsecSums n σ).countP (· == s) =
    sumTo (fun i => sumTo (fun d => if rangeSum σ i (d + 1) == s then 1 else 0) (n - i)) n
  unfold allConsecSums
  rw [countP_flatMap']
  have hm : ((List.range n).map fun i => ((List.range (n - i)).map fun d => segSum σ i (i + d)).countP (· == s)) =
      (List.range n).map fun i => sumTo (fun d => if rangeSum σ i (d + 1) == s then 1 else 0) (n - i) := by
    apply List.map_congr_left; intro i _
    rw [countP_map_eq', ← sum_map_range]
    congr 1; apply List.map_congr_left; intro d _
    have e : i + d + 1 - i = d + 1 := by omega
    simp only [segSum, e]
  rw [hm, sum_map_range]

/-! ## Section 2: three small facts about `sumTo` -/

theorem sumTo_term_le (g : Nat → Nat) : ∀ (N d : Nat), d < N → g d ≤ sumTo g N
  | 0, d, h => absurd h (Nat.not_lt_zero d)
  | N + 1, d, h => by
    show g d ≤ sumTo g N + g N
    by_cases hd : d = N
    · subst hd; omega
    · have := sumTo_term_le g N d (by omega); omega

theorem sumTo_le_add (f : Nat → Nat) : ∀ (a t : Nat), sumTo f a ≤ sumTo f (a + t)
  | _, 0 => Nat.le_refl _
  | a, t + 1 => by
    show sumTo f a ≤ sumTo f (a + t) + f (a + t)
    have := sumTo_le_add f a t; omega

theorem sumTo_even_ge (f : Nat → Nat) : ∀ m : Nat, (∀ r, r < m → 1 ≤ f (2 * r)) → m ≤ sumTo f (2 * m)
  | 0, _ => Nat.zero_le _
  | m + 1, h => by
    have ih := sumTo_even_ge f m (fun r hr => h r (by omega))
    have h1 := h m (by omega)
    show m + 1 ≤ sumTo f (2 * m) + f (2 * m) + f (2 * m + 1)
    omega

/-! ## Section 3: a three-block arrangement repeats one sum `3k + 1` times -/

/-- If the even prefix sums of `σ` are those of three blocks of adjacent pairs with pair sums
    `12k+1`, `36k+3`, `12k+1` (`3k`, `6k+1` and `3k` pairs), then the value `(21k+3)(12k+1)` is the sum of
    at least `3k + 1` runs: the runs of length `18k + 2` that start at the even positions `0, 2, …, 6k`. -/
theorem threeBlock_mult_ge (k : Nat) (σ : Nat → Nat)
    (hpre : ∀ r, r ≤ 12 * k + 1 → rangeSum σ 0 (2 * r) =
      (if r ≤ 3 * k then r else if r ≤ 9 * k + 1 then 3 * r - 6 * k else r + 12 * k + 2) * (12 * k + 1)) :
    3 * k + 1 ≤ (allConsecSums (24 * k + 2) σ).countP (· == (21 * k + 3) * (12 * k + 1)) := by
  rw [countP_allConsecSums]
  have hrun : ∀ r, r < 3 * k + 1 → rangeSum σ (2 * r) (18 * k + 2) = (21 * k + 3) * (12 * k + 1) := by
    intro r hr
    have h1 := hpre r (by omega)
    have h2 := hpre (r + (9 * k + 1)) (by omega)
    have hadd := rangeSum_add σ 0 (2 * r) (18 * k + 2)
    have e2 : 2 * (r + (9 * k + 1)) = 2 * r + (18 * k + 2) := by omega
    rw [e2] at h2
    have e0 : 0 + 2 * r = 2 * r := by omega
    rw [e0] at hadd
    have hr1 : (if r ≤ 3 * k then r else if r ≤ 9 * k + 1 then 3 * r - 6 * k else r + 12 * k + 2) = r := by
      split
      · rfl
      · omega
    have hr2 : (if r + (9 * k + 1) ≤ 3 * k then r + (9 * k + 1)
        else if r + (9 * k + 1) ≤ 9 * k + 1 then 3 * (r + (9 * k + 1)) - 6 * k
        else r + (9 * k + 1) + 12 * k + 2) = r + (21 * k + 3) := by
      split
      · omega
      · split <;> omega
    rw [hr1] at h1
    rw [hr2] at h2
    have hmul : (r + (21 * k + 3)) * (12 * k + 1) = r * (12 * k + 1) + (21 * k + 3) * (12 * k + 1) :=
      Nat.add_mul _ _ _
    omega
  have hstart : ∀ r, r < 3 * k + 1 →
      1 ≤ startCount (24 * k + 2) σ ((21 * k + 3) * (12 * k + 1)) (2 * r) := by
    intro r hr
    have hterm := sumTo_term_le
      (fun d => if rangeSum σ (2 * r) (d + 1) == (21 * k + 3) * (12 * k + 1) then 1 else 0)
      (24 * k + 2 - 2 * r) (18 * k + 1) (by omega)
    have hone : (if rangeSum σ (2 * r) (18 * k + 1 + 1) == (21 * k + 3) * (12 * k + 1) then 1 else 0) = 1 := by
      have e : 18 * k + 1 + 1 = 18 * k + 2 := by omega
      rw [e, hrun r hr]
      simp
    have hterm' : (if rangeSum σ (2 * r) (18 * k + 1 + 1) == (21 * k + 3) * (12 * k + 1) then 1 else 0) ≤
        startCount (24 * k + 2) σ ((21 * k + 3) * (12 * k + 1)) (2 * r) := hterm
    rw [hone] at hterm'
    exact hterm'
  have hsum := sumTo_even_ge (startCount (24 * k + 2) σ ((21 * k + 3) * (12 * k + 1))) (3 * k + 1) hstart
  have hmono := sumTo_le_add (startCount (24 * k + 2) σ ((21 * k + 3) * (12 * k + 1))) (2 * (3 * k + 1)) (18 * k)
  have e : 2 * (3 * k + 1) + 18 * k = 24 * k + 2 := by omega
  rw [e] at hmono
  exact Nat.le_trans hsum hmono

/-! ## Section 4: `piKiller` and the hypothesis -/

/-- `piKiller k` has at least `3k + 1` runs of sum `(21k+3)(12k+1)`. -/
theorem piKiller_runMult_ge (k : Nat) :
    3 * k + 1 ≤ runMult (24 * k + 2) (piKiller k) ((21 * k + 3) * (12 * k + 1)) := by
  unfold runMult
  exact threeBlock_mult_ge k (piKiller k) (fun r hr => piKiller_prefix_even k r hr)

/-- The total of `piKiller k` is `(24k+3)(12k+1)`. -/
theorem piKiller_total (k : Nat) :
    rangeSum (piKiller k) 0 (24 * k + 2) = (24 * k + 3) * (12 * k + 1) := by
  have h := piKiller_prefix_even k (12 * k + 1) (Nat.le_refl _)
  have e : 2 * (12 * k + 1) = 24 * k + 2 := by omega
  rw [e] at h
  have hw : (if 12 * k + 1 ≤ 3 * k then 12 * k + 1
      else if 12 * k + 1 ≤ 9 * k + 1 then 3 * (12 * k + 1) - 6 * k
      else 12 * k + 1 + 12 * k + 2) = 24 * k + 3 := by
    split
    · omega
    · split <;> omega
  rw [hw] at h
  exact h

/-- The repeated value lies in the upper half of the sums: `T ≤ 2s`. -/
theorem piKiller_repeated_sum_upper_half (k : Nat) :
    rangeSum (piKiller k) 0 (24 * k + 2) ≤ 2 * ((21 * k + 3) * (12 * k + 1)) := by
  rw [piKiller_total]
  have h1 : (24 * k + 3) * (12 * k + 1) ≤ (2 * (21 * k + 3)) * (12 * k + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : (2 * (21 * k + 3)) * (12 * k + 1) = 2 * ((21 * k + 3) * (12 * k + 1)) := Nat.mul_assoc _ _ _
  omega

/-- **The bounded-multiplicity `L²` hypothesis is false for every cap `M` and every `ε`.** -/
theorem not_curvedShapeBoundedL2Energy (M eps_num eps_den : Nat) :
    ¬ CurvedShapeBoundedL2Energy M eps_num eps_den := by
  intro hL2
  obtain ⟨N_b, C_b, hall⟩ := hL2
  have hk : ∃ k : Nat, 10000 ≤ k ∧ M ≤ k ∧ N_b ≤ 24 * k + 2 :=
    ⟨10000 + M + N_b, by omega, by omega, by omega⟩
  obtain ⟨k, hk1, hk2, hk3⟩ := hk
  have hperm : IsPerm (24 * k + 2) (piKiller k) := piKiller_isPerm k (by omega)
  have hcor : InCurvedNon53Corner (24 * k + 2) (piKiller k) :=
    ⟨piKiller_curvedMacroShape k hk1, piKiller_parityDefect_ge k (by omega)⟩
  have hcap := (hall (24 * k + 2) (piKiller k) hperm hk3 hcor).1
    ((21 * k + 3) * (12 * k + 1)) (piKiller_repeated_sum_upper_half k)
  have hge := piKiller_runMult_ge k
  omega

/-- The hypothesis of `bounded_L2_energy_implies_below_7_16` holds for no `M`. -/
theorem bounded_L2_energy_hypothesis_never_holds (M : Nat) :
    ¬ CurvedShapeBoundedL2Energy M 4 10000 :=
  not_curvedShapeBoundedL2Energy M 4 10000

end E34BoundedL2Refuted

#print axioms E34BoundedL2Refuted.threeBlock_mult_ge
#print axioms E34BoundedL2Refuted.piKiller_runMult_ge
#print axioms E34BoundedL2Refuted.not_curvedShapeBoundedL2Energy
#print axioms E34BoundedL2Refuted.bounded_L2_energy_hypothesis_never_holds

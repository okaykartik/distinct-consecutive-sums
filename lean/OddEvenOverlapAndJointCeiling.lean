import OEUpper
import MomentChirality
import FourierKantorovich
import FourierCertEngine
import FourierPhiEngine
import FourierEndToEnd
import AllUpperHeader
import AllUpperEndToEnd
import TwoAxisAndAffineViews
import OddFlatShapeReduction
import OddDesignAndJointCeilings
import CurvedShapeReduction

/-!
# Odd-Length vs. Even-Length Upper-Half Overlap, Formal Refutation & Repair of the `< 7/16` Bolt,
# Exact Divisor-Snake Rigidity, Unconditional Joint `#34 + ODD < 15/16` Ceiling, & `6v + k` Action-Warp Algebra

Pure Init-only Core Lean 4 (`v4.37.0`) formalization directly on `E34OE.distinctSumCount`,
`E34TwoAxis.affineDistinctCount`, `E34CurvedReduction.upperHalfExcessCollisions`,
`E34CurvedReduction.InCurvedNon53Corner`, and `E34OddFlat.fejer_multiscale_L2_variance`
(ZERO Mathlib, ZERO `Real`, ZERO `AnalyticBridge`, ZERO `sorry`, ZERO `native_decide`,
ZERO custom `axiom`).

## Main Theorems

1. **Section 1 — Exact Odd/Even Overlap Algebra, Universal AM–GM Coverage, Mod-2 Coexistence,
   & Exact `2×2` Cross-Wing Transpose Identity:**
   - `runMult_eq_odd_add_even`, `upperHalfExcess_eq_three_way`,
     `distinctSumCount_eq_odd_plus_even_sub_overlap`, `upperHalfOddEvenOverlap_le_evenLenRuns`.
   - `upperHalf_odd_even_run_balance` & `upperHalf_quadrant_balance`: every threshold `W` splits
     upper-half runs equally (`± O(n)`) across all four `(i mod 2, j mod 2)` quadrants.
   - `high_S_upper_half_run_mass`, `high_S_forces_even_extension_coverage` (`≥ 7/256 n² - O(n)`),
     and `high_S_forces_mod2_coexistence` (`min(U_aligned, U_anti) ≥ 1/32 n² - O(n)` via
     `binary_flip_balance` `|c₀ - c₁| + flips ≤ len` + AM–GM).
   - `crossWing_oddEven_transpose_eq`: exact `2×2` cross-wing odd-even transpose identity.

2. **Section 2 — Repaired Non-Vacuous `< 7/16` Reduction & Five Formal Obstruction Counterexamples:**
   - `repaired_oddEvenOverlap_implies_below_7_16` and `repaired_oddEvenOverlap_implies_below_7_16_general`:
     restricting the upper-half odd/even overlap bolt `I_hi ≥ ε n² - O(n)` (`ε > 7/19000`) to
     `InNearInjCurvedCorner` (`InCurvedNon53Corner n π ∧ coll_odd_hi + coll_even_hi < 4/9500 n²`)
     strictly breaks `7/16` (ZERO custom axioms).
   - Five formal counterexamples showing every structural requirement is necessary:
     1. `all_odd_affine_I_zero` (`2v + 1`, or any even `A`, odd `B`: `I = 0` identically),
     2. `odd_A_even_B_large_shift_I_zero` (`(2n+1)v + 2` preserves all mod-2 invariants with `I = 0`),
     3. `abstract_shift_graph_counterexample` (density-`1/2` set 100% disjoint from bijective even shifts),
     4. `piKiller` on `S_{24k+2}` (`piKiller_isPerm`, `piKiller_prefix_even`, `piKiller_parityDefect_ge`,
        `piKiller_evenLen_linear`, `piKiller_curvedMacroShape`, `naive_oddEvenOverlap_bolt_false`):
        lives inside `InCurvedNon53Corner` for all `k ≥ 10000` yet has `|R_evenlen| ≤ 17(n+2) = O(n)`,
        formally refuting the naive `I_hi` bolt on unrestricted `InCurvedNon53Corner`!
     5. `gap_blind_mod15_I_zero`: mod-15 Cantor prefix walk with `I(P) = 0` identically.

3. **Section 3 — Complete Exact Divisor-Snake Classification of Global `I(π) = 0` on `S_{2m}` & Odd-`n` Witness:**
   - `divisorSnake_isPerm`, `divisorSnake_constPairSum`, `divisorSnake_oddEvenOverlap_zero`,
   - `zero_oddEvenOverlap_forces_constPairSum_and_mono`, `zero_oddEvenOverlap_is_divisorSnake`,
   - `divisorSnake_exact_counts` (`|R_o| = m(m+1)`, `|R_e| = 3m - g - m/g`, `S = m² + 4m - g - m/g`),
   - `zero_oddEvenOverlap_upper_quarter` (`S(π) ≤ m² + 4m - 2 = n²/4 + 2n - 2`),
   - `odd_n_non_constPairSum_I_zero_witness` (`pi7Witness = [1, 7, 3, 5, 4, 6, 2]`, `I = 0`, `S = E = 22`).

4. **Section 4 — Unconditional Joint `#34 + ODD` Ceiling Strictly Below `15/16`:**
   - `cauchy_schwarz_Q`, `centered_cs_Q`: exact rational Cauchy–Schwarz & centered variance floor.
   - `curvedMacroShape_forces_odd_below_half`: inside `CurvedMacroShape`, centered Fejér cosine
     Cauchy–Schwarz at `W = 16384 B + 1` (`K = 32`) on `fejer_multiscale_L2_variance` (`m = 1`)
     forces `10000 * S_odd(π) ≤ 4994 * n² + C * n` (`~20×` sharper than `CNT-49(a)`).
   - `erdos34_plus_odd_joint_lt_15_16`: for EVERY `n : Nat` and EVERY `IsPerm n π` (ZERO bridges/axioms):
       `10000000 * (distinctSumCount n π + affineDistinctCount 2 1 n π) ≤ 9374500 * n² + C * n`
     (`0.93745 < 15/16 = 0.9375`, closing the explicit open gap of `CNT-49(a)`).

5. **Section 5 — Shifted-View Embeddings & `6v + k` Action-Warp Formalization:**
   - `shift_embedding_le`: `S_{v+B}(π) ≤ distinctSumCount (n + B) (padShiftPerm B π)`,
   - `alt_parity_mod4_collapse_all_views`: alternating `O,E,O,E` has zero `≡ 2 (mod 4)` sums in
     every `A·v + B` with `A ≡ 2 (mod 4)`, `B` odd (`2v+1, 2v+3, 6v+1, 6v+5, …`),
   - `oAscEAsc_isPerm`, `oAscEAsc_zero_sameLen_of_prime`: `O_asc ‖ E_asc` on `S_{2m}` has
     `sameLenCount = m(2m+1)` whenever `2m - 1` is prime (explaining its `6v+1/13/17` action win),
   - `staircase_jacobian_zero_B_eq_2A`: exact `B = 2A` Jacobian resonance explaining the
     `v + 2` (`6v + 12`) and `3v + 8` (`6v + 16`) collapse on `E_2 ‖ O_flat` staircases.
-/

set_option maxHeartbeats 800000
set_option maxRecDepth 200000
set_option autoImplicit false

namespace E34OddEvenOverlap

open E34OE E34MomentChirality
open E34TwoAxis E34CompressedDrift E34OddFlat E34LocalFejer E34JointDesign E34CurvedReduction
open E34FK E34FK.QC E34Cert E34Phi
open E34EndToEnd hiding SA SB SA_pos SB_pos Q.le_total

local instance instDecidableQLe (a b : Q) : Decidable (a ≤q b) :=
  inferInstanceAs (Decidable (a.p * (b.q : Int) ≤ b.p * (a.q : Int)))

local instance instDecidableQEq (a b : Q) : Decidable (a ≈ b) :=
  inferInstanceAs (Decidable (a.p * (b.q : Int) = b.p * (a.q : Int)))


/-! ## Section 0: Small List & Sum Helpers -/

private theorem sumTo_congr (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    E34OE.sumTo f n = E34OE.sumTo g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [E34OE.sumTo]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem sumTo_add (f g : Nat → Nat) (n : Nat) :
    E34OE.sumTo (fun i => f i + g i) n =
      E34OE.sumTo f n + E34OE.sumTo g n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [E34OE.sumTo, ih]; omega

private theorem sumTo_const (c n : Nat) :
    E34OE.sumTo (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [E34OE.sumTo]
  | succ k ih =>
    simp only [E34OE.sumTo, ih, Nat.succ_mul]

private theorem sumTo_le (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    E34OE.sumTo f n ≤ E34OE.sumTo g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [E34OE.sumTo]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

private theorem sumTo_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    E34OE.sumTo (fun i => c * f i) n = c * E34OE.sumTo f n := by
  induction n with
  | zero => simp [E34OE.sumTo]
  | succ k ih =>
    simp only [E34OE.sumTo, ih, Nat.mul_add]

private theorem sumTo_swap (f : Nat → Nat → Nat) (a b : Nat) :
    E34OE.sumTo (fun i => E34OE.sumTo (fun j => f i j) b) a =
    E34OE.sumTo (fun j => E34OE.sumTo (fun i => f i j) a) b := by
  induction a with
  | zero =>
    simp only [E34OE.sumTo]
    rw [sumTo_const]; simp
  | succ a ih =>
    simp only [E34OE.sumTo, ih]
    rw [← sumTo_add]

private theorem countP_flatMap_eq {α β : Type} (p : β → Bool) (f : α → List β) :
    ∀ (l : List α), (l.flatMap f).countP p = ((l.map fun a => (f a).countP p).sum)
  | [] => rfl
  | a :: as => by
    simp only [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons,
      countP_flatMap_eq p f as]

private theorem countP_map_eq {α β : Type} (p : β → Bool) (f : α → β) :
    ∀ (l : List α), (l.map f).countP p = ((l.map fun a => if p (f a) then 1 else 0).sum)
  | [] => rfl
  | a :: as => by
    simp only [List.map_cons, List.countP_cons, List.sum_cons, countP_map_eq p f as]
    split <;> omega

private theorem list_sum_map_range (f : Nat → Nat) (n : Nat) :
    ((List.range n).map f).sum = E34OE.sumTo f n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp [E34OE.sumTo]

private theorem sumTo_count_indicator (n : Nat) (p : Nat → Bool) :
    E34OE.sumTo (fun i => if p i then 1 else 0) n ≤ n := by
  have h := sumTo_le (fun i => if p i then 1 else 0) (fun _ => 1) n (fun i _ => by cases p i <;> decide)
  rw [sumTo_const, Nat.mul_one] at h; exact h

/-! ## Section 1: Exact Odd-Length vs. Even-Length Overlap Algebra, AM–GM Coverage,
    Mod-2 Coexistence, & Exact `2×2` Cross-Wing Transpose Identity -/

/-- All odd-length consecutive run sums of `π` (length `d + 1` odd, i.e. `d % 2 = 0`). -/
def oddLenRuns (n : Nat) (π : Nat → Nat) : List Nat :=
  (List.range n).flatMap fun u =>
    ((List.range (n - u)).filter (fun d => d % 2 == 0)).map fun d => segSum π u (u + d)

/-- All even-length consecutive run sums of `π` (length `d + 1` even, i.e. `d % 2 = 1`). -/
def evenLenRuns (n : Nat) (π : Nat → Nat) : List Nat :=
  (List.range n).flatMap fun u =>
    ((List.range (n - u)).filter (fun d => d % 2 == 1)).map fun d => segSum π u (u + d)

/-- Odd-length multiplicity `r_o(s) = #{0 ≤ i < j ≤ n : j - i odd ∧ P(j) - P(i) = s}`. -/
def runMultOdd (n : Nat) (π : Nat → Nat) (s : Nat) : Nat :=
  (oddLenRuns n π).countP (· == s)

/-- Even-length multiplicity `r_e(s) = #{0 ≤ i < j ≤ n : j - i even ∧ P(j) - P(i) = s}`. -/
def runMultEven (n : Nat) (π : Nat → Nat) (s : Nat) : Nat :=
  (evenLenRuns n π).countP (· == s)

/-- Global odd-length / even-length overlap `I(π) = |R_oddlen(π) ∩ R_evenlen(π)|`. -/
def oddEvenOverlap (n : Nat) (π : Nat → Nat) : Nat :=
  let T := rangeSum π 0 n
  E34OE.sumTo (fun s =>
    if 1 ≤ runMultOdd n π (s + 1) ∧ 1 ≤ runMultEven n π (s + 1) then 1 else 0) T

/-- Upper-half odd-length / even-length overlap `I_hi(π) = |R_oddlen ∩ R_evenlen ∩ [T/2, T]|`. -/
def upperHalfOddEvenOverlap (n : Nat) (π : Nat → Nat) : Nat :=
  let T := rangeSum π 0 n
  E34OE.sumTo (fun s =>
    if T ≤ 2 * (s + 1) ∧ 1 ≤ runMultOdd n π (s + 1) ∧ 1 ≤ runMultEven n π (s + 1) then 1 else 0) T

/-- Upper-half same-parity-length excess collisions among odd-length runs: `∑_{s ≥ T/2} (r_o(s) - 1)_+`. -/
def upperHalfOddColl (n : Nat) (π : Nat → Nat) : Nat :=
  let T := rangeSum π 0 n
  E34OE.sumTo (fun s =>
    if T ≤ 2 * (s + 1) then runMultOdd n π (s + 1) - 1 else 0) T

/-- Upper-half same-parity-length excess collisions among even-length runs: `∑_{s ≥ T/2} (r_e(s) - 1)_+`. -/
def upperHalfEvenColl (n : Nat) (π : Nat → Nat) : Nat :=
  let T := rangeSum π 0 n
  E34OE.sumTo (fun s =>
    if T ≤ 2 * (s + 1) then runMultEven n π (s + 1) - 1 else 0) T

private theorem countP_map_split_mod2 {α : Type} (L : List Nat) (f : Nat → α) (p : α → Bool) :
    (L.map f).countP p =
      ((L.filter (fun d => d % 2 == 0)).map f).countP p +
      ((L.filter (fun d => d % 2 == 1)).map f).countP p := by
  induction L with
  | nil => simp
  | cons d ds ih =>
    rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
    · have hb0 : (d % 2 == 0) = true := by simp [h0]
      have hb1 : (d % 2 == 1) = false := by simp [h0]
      simp only [List.map_cons, List.filter_cons, hb0, hb1, ↓reduceIte, List.countP_cons, ih]
      cases p (f d) <;> simp <;> omega
    · have hb0 : (d % 2 == 0) = false := by simp [h1]
      have hb1 : (d % 2 == 1) = true := by simp [h1]
      simp only [List.map_cons, List.filter_cons, hb0, hb1, ↓reduceIte, List.countP_cons, ih]
      cases p (f d) <;> simp <;> omega

/-- Exact multiplicity decomposition `r_π(s) = r_o(s) + r_e(s)` for every `n, π, s`. -/
theorem runMult_eq_odd_add_even (n : Nat) (π : Nat → Nat) (s : Nat) :
    runMult n π s = runMultOdd n π s + runMultEven n π s := by
  unfold runMult runMultOdd runMultEven allConsecSums oddLenRuns evenLenRuns
  rw [countP_flatMap_eq, countP_flatMap_eq, countP_flatMap_eq]
  rw [list_sum_map_range, list_sum_map_range, list_sum_map_range, ← sumTo_add]
  apply sumTo_congr; intro u _
  exact countP_map_split_mod2 (List.range (n - u)) (fun d => segSum π u (u + d)) (· == s)

/-- Exact 3-way decomposition of upper-half excess collisions:
    `upperHalfExcessCollisions = upperHalfOddColl + upperHalfEvenColl + upperHalfOddEvenOverlap`. -/
theorem upperHalfExcess_eq_three_way (n : Nat) (π : Nat → Nat) :
    upperHalfExcessCollisions n π =
      upperHalfOddColl n π + upperHalfEvenColl n π + upperHalfOddEvenOverlap n π := by
  unfold upperHalfExcessCollisions upperHalfOddColl upperHalfEvenColl upperHalfOddEvenOverlap
  rw [← sumTo_add, ← sumTo_add]
  apply sumTo_congr; intro s _
  have hm := runMult_eq_odd_add_even n π (s + 1)
  rw [hm]
  by_cases hT : rangeSum π 0 n ≤ 2 * (s + 1)
  · simp only [hT, true_and, ↓reduceIte]
    by_cases ho : 1 ≤ runMultOdd n π (s + 1) <;> by_cases he : 1 ≤ runMultEven n π (s + 1) <;>
      simp [ho, he] <;> omega
  · simp [hT]

private theorem mem_iff_countP_pos (L : List Nat) (x : Nat) :
    x ∈ L ↔ 1 ≤ L.countP (· == x) := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.mem_cons, List.countP_cons]
    by_cases hax : a = x
    · subst hax; simp
    · have hb : (a == x) = false := beq_false_of_ne hax
      rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ⟨fun h => ih.mp (h.resolve_left (fun he => hax he.symm)), fun h => Or.inr (ih.mpr h)⟩

private theorem mem_oddLenRuns_iff (n : Nat) (π : Nat → Nat) (s : Nat) :
    s ∈ oddLenRuns n π ↔ ∃ u d, u < n ∧ d < n - u ∧ d % 2 = 0 ∧ s = segSum π u (u + d) := by
  unfold oddLenRuns
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨u, hu, d, ⟨hd, hmod⟩, rfl⟩; exact ⟨u, d, hu, hd, hmod, rfl⟩
  · rintro ⟨u, d, hu, hd, hmod, rfl⟩; exact ⟨u, hu, d, ⟨hd, hmod⟩, rfl⟩

private theorem mem_evenLenRuns_iff (n : Nat) (π : Nat → Nat) (s : Nat) :
    s ∈ evenLenRuns n π ↔ ∃ u d, u < n ∧ d < n - u ∧ d % 2 = 1 ∧ s = segSum π u (u + d) := by
  unfold evenLenRuns
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨u, hu, d, ⟨hd, hmod⟩, rfl⟩; exact ⟨u, d, hu, hd, hmod, rfl⟩
  · rintro ⟨u, d, hu, hd, hmod, rfl⟩; exact ⟨u, hu, d, ⟨hd, hmod⟩, rfl⟩

private theorem eraseDups_length_eq_sum_indicator (L : List Nat) (T : Nat)
    (hbd : ∀ x ∈ L, 1 ≤ x ∧ x ≤ T) :
    L.eraseDups.length = E34OE.sumTo (fun s => if 1 ≤ L.countP (· == s + 1) then 1 else 0) T := by
  let U := (List.range T).map (· + 1)
  have hndU : U.Nodup := E34TwoAxis.nodup_range_map (· + 1) T (fun _ _ _ _ h => by omega)
  have hF_len : (U.filter (fun x => decide (1 ≤ L.countP (· == x)))).length =
      E34OE.sumTo (fun s => if 1 ≤ L.countP (· == s + 1) then 1 else 0) T := by

    have h2 : ∀ (k : Nat) (q : Nat → Bool),
        (((List.range k).map (· + 1)).filter q).length =
        E34OE.sumTo (fun s => if q (s + 1) then 1 else 0) k := by
      intro k q
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.filter_append, List.length_append, ih]
        simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, E34OE.sumTo]
        cases q (k + 1) <;> simp
    have h3 := h2 T (fun x => decide (1 ≤ L.countP (· == x)))
    simpa [U] using h3
  rw [← hF_len]
  have hnd1 : L.eraseDups.Nodup := E34OE.nodup_eraseDups L
  have hnd2 : (U.filter (fun x => decide (1 ≤ L.countP (· == x)))).Nodup :=
    E34OddFlat.nodup_filter_local _ U hndU
  have hsub1 : ∀ x ∈ L.eraseDups, x ∈ U.filter (fun y => decide (1 ≤ L.countP (· == y))) := by
    intro x hx
    have hmem : x ∈ L := List.mem_eraseDups.mp hx
    have ⟨h1, h2⟩ := hbd x hmem
    rw [List.mem_filter]
    refine ⟨?_, decide_eq_true ((mem_iff_countP_pos L x).mp hmem)⟩
    simp only [U, List.mem_map, List.mem_range]
    exact ⟨x - 1, by omega, by omega⟩
  have hsub2 : ∀ x ∈ U.filter (fun y => decide (1 ≤ L.countP (· == y))), x ∈ L.eraseDups := by
    intro x hx
    rw [List.mem_filter] at hx
    exact List.mem_eraseDups.mpr ((mem_iff_countP_pos L x).mpr (of_decide_eq_true hx.2))
  have hle1 := E34OE.length_le_of_nodup_subset hnd1 hsub1
  have hle2 := E34OE.length_le_of_nodup_subset hnd2 hsub2
  omega

/-- Exact inclusion–exclusion:
    `distinctSumCount n π + oddEvenOverlap n π = |R_oddlen(π)| + |R_evenlen(π)|`. -/
theorem distinctSumCount_eq_odd_plus_even_sub_overlap (n : Nat) (π : Nat → Nat)
    (hpos : ∀ i, i < n → 1 ≤ π i) :
    distinctSumCount n π + oddEvenOverlap n π =
      (oddLenRuns n π).eraseDups.length + (evenLenRuns n π).eraseDups.length := by
  have hbd_all : ∀ x ∈ allConsecSums n π, 1 ≤ x ∧ x ≤ rangeSum π 0 n :=
    fun x hx => E34OE.sum_bounds n π hpos x hx
  have hbd_odd : ∀ x ∈ oddLenRuns n π, 1 ≤ x ∧ x ≤ rangeSum π 0 n := by
    intro x hx
    obtain ⟨u, d, hu, hd, _, rfl⟩ := (mem_oddLenRuns_iff n π x).mp hx
    exact hbd_all _ (by simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]; exact ⟨u, hu, d, hd, rfl⟩)
  have hbd_even : ∀ x ∈ evenLenRuns n π, 1 ≤ x ∧ x ≤ rangeSum π 0 n := by
    intro x hx
    obtain ⟨u, d, hu, hd, _, rfl⟩ := (mem_evenLenRuns_iff n π x).mp hx
    exact hbd_all _ (by simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]; exact ⟨u, hu, d, hd, rfl⟩)
  unfold distinctSumCount oddEvenOverlap
  rw [eraseDups_length_eq_sum_indicator (allConsecSums n π) (rangeSum π 0 n) hbd_all]
  rw [eraseDups_length_eq_sum_indicator (oddLenRuns n π) (rangeSum π 0 n) hbd_odd]
  rw [eraseDups_length_eq_sum_indicator (evenLenRuns n π) (rangeSum π 0 n) hbd_even]
  rw [← sumTo_add, ← sumTo_add]
  apply sumTo_congr; intro s _
  have hm := runMult_eq_odd_add_even n π (s + 1)
  unfold runMult runMultOdd runMultEven at hm; unfold runMultOdd runMultEven
  rw [hm]
  by_cases ho : 1 ≤ (oddLenRuns n π).countP (· == s + 1) <;>
    by_cases he : 1 ≤ (evenLenRuns n π).countP (· == s + 1) <;>
    simp only [ho, he, ↓reduceIte, and_true, and_false] <;>
    (split <;> omega)

/-! ### 1.2 Exact Upper-Half Run Counts, 4-Quadrant Balance, and Universal AM–GM Even-Step Coverage -/

/-- Upper-half run count at threshold `W`: `#{0 ≤ i < j ≤ n : P(j) - P(i) ≥ W}`. -/
def runsGe (n W : Nat) (π : Nat → Nat) : Nat :=
  E34OE.sumTo (fun i =>
    E34OE.sumTo (fun d =>
      if W ≤ segSum π i (i + d) then 1 else 0) (n - i)) n

/-- Upper-half run count restricted to quadrant `(i % 2 = a, j % 2 = b)` (`j = i + d + 1`). -/
def runsGeQuad (n W a b : Nat) (π : Nat → Nat) : Nat :=
  E34OE.sumTo (fun i =>
    if i % 2 = a then
      E34OE.sumTo (fun d =>
        if (i + d + 1) % 2 = b ∧ W ≤ segSum π i (i + d) then 1 else 0) (n - i)
    else 0) n

/-- Upper-half odd-length runs (`(i, j)` with `j - i` odd, i.e., `(i + d + 1) % 2 ≠ i % 2`). -/
def runsGeOddLen (n W : Nat) (π : Nat → Nat) : Nat :=
  runsGeQuad n W 0 1 π + runsGeQuad n W 1 0 π

/-- Upper-half even-length runs (`(i, j)` with `j - i` even, i.e., `(i + d + 1) % 2 = i % 2`). -/
def runsGeEvenLen (n W : Nat) (π : Nat → Nat) : Nat :=
  runsGeQuad n W 0 0 π + runsGeQuad n W 1 1 π

theorem runsGe_eq_quad_sum (n W : Nat) (π : Nat → Nat) :
    runsGe n W π = runsGeOddLen n W π + runsGeEvenLen n W π := by
  unfold runsGe runsGeOddLen runsGeEvenLen runsGeQuad
  rw [← sumTo_add, ← sumTo_add, ← sumTo_add]
  apply sumTo_congr; intro i _
  rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
  · simp only [hi0, ↓reduceIte, show (0 : Nat) = 1 ↔ False by decide, Nat.add_zero]
    rw [← sumTo_add]
    apply sumTo_congr; intro d _
    rcases Nat.mod_two_eq_zero_or_one (i + d + 1) with hj0 | hj1
    · simp [hj0]
    · simp [hj1]
  · simp only [hi1, ↓reduceIte, show (1 : Nat) = 0 ↔ False by decide, Nat.zero_add]
    rw [← sumTo_add]
    apply sumTo_congr; intro d _
    rcases Nat.mod_two_eq_zero_or_one (i + d + 1) with hj0 | hj1
    · simp [hj0]
    · simp [hj1]

/-- Exact alternating sum bound for any non-increasing sequence `a : Nat → Nat`:
    `sum_even(a) - sum_odd(a) ∈ [0, a 0]`. -/
private theorem alternating_noninc_bounds (n : Nat) (a : Nat → Nat)
    (hdec : ∀ i, i + 1 < n → a (i + 1) ≤ a i) :
    let se := E34OE.sumTo (fun i => if i % 2 = 0 then a i else 0) n
    let so := E34OE.sumTo (fun i => if i % 2 = 1 then a i else 0) n
    so ≤ se ∧ se ≤ so + a 0 := by
  have hgen : ∀ k, k ≤ n →
      let se := E34OE.sumTo (fun i => if i % 2 = 0 then a i else 0) k
      let so := E34OE.sumTo (fun i => if i % 2 = 1 then a i else 0) k
      (k % 2 = 0 → so ≤ se ∧ se + a (k - 1) ≤ so + a 0) ∧
      (k % 2 = 1 → so + a (k - 1) ≤ se ∧ se ≤ so + a 0) := by
    intro k
    induction k with
    | zero => intro _; simp [E34OE.sumTo]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      dsimp only at ih' ⊢
      simp only [E34OE.sumTo]
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · have hk1' : (k + 1) % 2 = 1 := by omega
        simp only [hk0, hk1', ↓reduceIte, show (0 : Nat) = 1 ↔ False by decide,
          show (1 : Nat) = 0 ↔ False by decide, Nat.add_zero, Nat.add_sub_cancel]
        refine ⟨fun h => False.elim h, fun _ => ?_⟩
        by_cases hk_zero : k = 0
        · subst hk_zero; simp [E34OE.sumTo]
        · have ⟨h1, h2⟩ := ih'.1 hk0
          have hstep := hdec (k - 1) (by omega)
          have he : k - 1 + 1 = k := by omega
          rw [he] at hstep
          omega
      · have hk0' : (k + 1) % 2 = 0 := by omega
        simp only [hk1, hk0', ↓reduceIte, show (1 : Nat) = 0 ↔ False by decide,
          show (0 : Nat) = 1 ↔ False by decide, Nat.add_zero, Nat.add_sub_cancel]
        refine ⟨fun _ => ?_, fun h => False.elim h⟩
        have ⟨h1, h2⟩ := ih'.2 hk1
        have hstep := hdec (k - 1) (by omega)
        have he : k - 1 + 1 = k := by omega
        rw [he] at hstep
        omega
  have h := hgen n (Nat.le_refl n)
  dsimp only at h ⊢
  rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
  · have ⟨h1, h2⟩ := h.1 hn0; omega
  · have ⟨h1, h2⟩ := h.2 hn1; omega

/-- Helper: exact parity split for a monotone indicator `p : Nat → Bool` on `0 .. m - 1`
    via counting the suffix from its first `true` index. -/
private theorem mono_parity_counts (m : Nat) (p : Nat → Bool)
    (hmono : ∀ d, d + 1 < m → p d = true → p (d + 1) = true) :
    let tot := E34OE.sumTo (fun d => if p d = true then 1 else 0) m
    let c0 := E34OE.sumTo (fun d => if d % 2 = 0 ∧ p d = true then 1 else 0) m
    let c1 := E34OE.sumTo (fun d => if d % 2 = 1 ∧ p d = true then 1 else 0) m
    c0 + c1 = tot ∧ c0 ≤ c1 + 1 ∧ c1 ≤ c0 + 1 := by
  have hsum : E34OE.sumTo (fun d => if d % 2 = 0 ∧ p d = true then 1 else 0) m +
      E34OE.sumTo (fun d => if d % 2 = 1 ∧ p d = true then 1 else 0) m =
      E34OE.sumTo (fun d => if p d = true then 1 else 0) m := by
    rw [← sumTo_add]
    apply sumTo_congr; intro d _
    rcases Nat.mod_two_eq_zero_or_one d with hd | hd <;> cases hpd : p d <;> simp [hd]
  -- Find first k ≤ m where p is true (or k = m if all false), then `p d = true ↔ k ≤ d`:
  have hex : ∃ k, k ≤ m ∧ ∀ d, d < m → (p d = true ↔ k ≤ d) := by
    clear hsum
    induction m with
    | zero => exact ⟨0, Nat.le_refl 0, fun d hd => by omega⟩
    | succ m ih =>
      obtain ⟨k, hkm, hk⟩ := ih (fun d hd hp => hmono d (by omega) hp)
      by_cases hkm_eq : k = m
      · by_cases hpm : p m = true
        · refine ⟨m, Nat.le_succ m, fun d hd => ?_⟩
          by_cases hdm : d < m
          · rw [hk d hdm]; omega
          · have : d = m := by omega
            subst this; simp [hpm]
        · refine ⟨m + 1, Nat.le_refl _, fun d hd => ?_⟩
          by_cases hdm : d < m
          · rw [hk d hdm]; omega
          · have : d = m := by omega
            subst this; exact ⟨fun h => absurd h hpm, fun h => by omega⟩
      · refine ⟨k, by omega, fun d hd => ?_⟩
        by_cases hdm : d < m
        · exact hk d hdm
        · have : d = m := by omega
          rw [this]
          have hpm1 : p (m - 1) = true := (hk (m - 1) (by omega)).mpr (by omega)
          have hpm : p m = true := by
            have h := hmono (m - 1) (by omega) hpm1
            have e : m - 1 + 1 = m := by omega
            rwa [e] at h
          exact ⟨fun _ => by omega, fun _ => hpm⟩
  obtain ⟨k, hkm, hk⟩ := hex
  have hc0 : E34OE.sumTo (fun d => if d % 2 = 0 ∧ p d = true then 1 else 0) m =
      E34OE.sumTo (fun d => if d % 2 = 0 ∧ k ≤ d then 1 else 0) m := by
    apply sumTo_congr; intro d hd
    have := hk d hd
    by_cases hd0 : d % 2 = 0 <;> by_cases hkd : k ≤ d <;> simp_all
  have hc1 : E34OE.sumTo (fun d => if d % 2 = 1 ∧ p d = true then 1 else 0) m =
      E34OE.sumTo (fun d => if d % 2 = 1 ∧ k ≤ d then 1 else 0) m := by
    apply sumTo_congr; intro d hd
    have := hk d hd
    by_cases hd1 : d % 2 = 1 <;> by_cases hkd : k ≤ d <;> simp_all
  refine ⟨hsum, ?_⟩
  rw [hc0, hc1]
  clear hsum hc0 hc1 hk hmono p
  -- Direct induction on m ≥ k for the interval [k, m):
  have hgen : ∀ t,
      let a := E34OE.sumTo (fun d => if d % 2 = 0 ∧ k ≤ d then 1 else 0) (k + t)
      let b := E34OE.sumTo (fun d => if d % 2 = 1 ∧ k ≤ d then 1 else 0) (k + t)
      (t % 2 = 0 → a = b) ∧
      (t % 2 = 1 → (k % 2 = 0 → a = b + 1) ∧ (k % 2 = 1 → b = a + 1)) := by
    intro t
    induction t with
    | zero =>
      dsimp only
      have ha : E34OE.sumTo (fun d => if d % 2 = 0 ∧ k ≤ d then 1 else 0) k = 0 := by
        have h := sumTo_congr (fun d => if d % 2 = 0 ∧ k ≤ d then 1 else 0) (fun _ => 0) k
          (fun d hd => by simp [show ¬ k ≤ d by omega])
        rw [h, sumTo_const]; simp
      have hb : E34OE.sumTo (fun d => if d % 2 = 1 ∧ k ≤ d then 1 else 0) k = 0 := by
        have h := sumTo_congr (fun d => if d % 2 = 1 ∧ k ≤ d then 1 else 0) (fun _ => 0) k
          (fun d hd => by simp [show ¬ k ≤ d by omega])
        rw [h, sumTo_const]; simp
      simp [ha, hb]
    | succ t iht =>
      dsimp only at iht ⊢
      have he : k + (t + 1) = (k + t) + 1 := by omega
      rw [he]
      simp only [E34OE.sumTo, show k ≤ k + t by omega, and_true]
      rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht1 <;>
        rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · have hkt0 : (k + t) % 2 = 0 := by omega
        have ht1' : (t + 1) % 2 = 1 := by omega
        have heq := iht.1 ht0
        simp [hkt0, ht1', hk0, heq]
      · have hkt1 : (k + t) % 2 = 1 := by omega
        have ht1' : (t + 1) % 2 = 1 := by omega
        have heq := iht.1 ht0
        simp [hkt1, ht1', hk1, heq]
      · have hkt1 : (k + t) % 2 = 1 := by omega
        have ht0' : (t + 1) % 2 = 0 := by omega
        have heq := (iht.2 ht1).1 hk0
        simp [hkt1, ht0', heq]
      · have hkt0 : (k + t) % 2 = 0 := by omega
        have ht0' : (t + 1) % 2 = 0 := by omega
        have heq := (iht.2 ht1).2 hk1
        simp [hkt0, ht0', heq]
  have hm_eq : m = k + (m - k) := by omega
  rw [hm_eq]
  have hg := hgen (m - k)
  dsimp only at hg
  rcases Nat.mod_two_eq_zero_or_one (m - k) with ht0 | ht1
  · have := hg.1 ht0; omega
  · rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · have := (hg.2 ht1).1 hk0; omega
    · have := (hg.2 ht1).2 hk1; omega

/-- **Exact 50/50 Odd-Length vs. Even-Length Upper-Half Run Balance (`∀ n, W, π`):**
    For EVERY `n`, EVERY threshold `W`, and EVERY `π`, the number of odd-length runs `≥ W`
    and even-length runs `≥ W` differ by AT MOST `n`! -/
theorem upperHalf_odd_even_run_balance (n W : Nat) (π : Nat → Nat) :
    runsGeOddLen n W π ≤ runsGeEvenLen n W π + n ∧
    runsGeEvenLen n W π ≤ runsGeOddLen n W π + n := by
  have hseg_mono : ∀ i d, segSum π i (i + d) ≤ segSum π i (i + (d + 1)) := by
    intro i d
    have h1 := E34OE.seg_eq π i d
    have h2 := E34OE.seg_eq π i (d + 1)
    have h3 : rangeSum π 0 (i + (d + 1)) ≤ rangeSum π 0 (i + (d + 1 + 1)) := by
      have e : i + (d + 1 + 1) = (i + (d + 1)) + 1 := by omega
      rw [e]; simp [rangeSum]
    omega
  have hrow : ∀ i, i < n →
      let ro := E34OE.sumTo (fun d => if d % 2 = 0 ∧ W ≤ segSum π i (i + d) then 1 else 0) (n - i)
      let re := E34OE.sumTo (fun d => if d % 2 = 1 ∧ W ≤ segSum π i (i + d) then 1 else 0) (n - i)
      ro ≤ re + 1 ∧ re ≤ ro + 1 := by
    intro i _
    have h := mono_parity_counts (n - i) (fun d => decide (W ≤ segSum π i (i + d))) (fun d _ hp => by
      have h1 : W ≤ segSum π i (i + d) := of_decide_eq_true hp
      exact decide_eq_true (Nat.le_trans h1 (hseg_mono i d)))
    dsimp only at h
    have e0 : E34OE.sumTo (fun d => if d % 2 = 0 ∧ decide (W ≤ segSum π i (i + d)) = true then 1 else 0) (n - i) =
        E34OE.sumTo (fun d => if d % 2 = 0 ∧ W ≤ segSum π i (i + d) then 1 else 0) (n - i) :=
      sumTo_congr _ _ _ (fun d _ => by by_cases h1 : d % 2 = 0 <;> by_cases h2 : W ≤ segSum π i (i + d) <;> simp [h1, h2])
    have e1 : E34OE.sumTo (fun d => if d % 2 = 1 ∧ decide (W ≤ segSum π i (i + d)) = true then 1 else 0) (n - i) =
        E34OE.sumTo (fun d => if d % 2 = 1 ∧ W ≤ segSum π i (i + d) then 1 else 0) (n - i) :=
      sumTo_congr _ _ _ (fun d _ => by by_cases h1 : d % 2 = 1 <;> by_cases h2 : W ≤ segSum π i (i + d) <;> simp [h1, h2])
    rw [e0, e1] at h
    exact ⟨h.2.1, h.2.2⟩
  have hodd_eq : runsGeOddLen n W π = E34OE.sumTo (fun i =>
      E34OE.sumTo (fun d => if d % 2 = 0 ∧ W ≤ segSum π i (i + d) then 1 else 0) (n - i)) n := by
    unfold runsGeOddLen runsGeQuad
    rw [← sumTo_add]
    apply sumTo_congr; intro i _
    rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
    · simp only [hi0, ↓reduceIte, show (0 : Nat) = 1 ↔ False by decide, Nat.add_zero]
      apply sumTo_congr; intro d _
      have he : ((i + d + 1) % 2 = 1) ↔ (d % 2 = 0) := by omega
      by_cases h1 : d % 2 = 0 <;> by_cases h2 : W ≤ segSum π i (i + d) <;> simp_all
    · simp only [hi1, ↓reduceIte, show (1 : Nat) = 0 ↔ False by decide, Nat.zero_add]
      apply sumTo_congr; intro d _
      have he : ((i + d + 1) % 2 = 0) ↔ (d % 2 = 0) := by omega
      by_cases h1 : d % 2 = 0 <;> by_cases h2 : W ≤ segSum π i (i + d) <;> simp_all
  have heven_eq : runsGeEvenLen n W π = E34OE.sumTo (fun i =>
      E34OE.sumTo (fun d => if d % 2 = 1 ∧ W ≤ segSum π i (i + d) then 1 else 0) (n - i)) n := by
    unfold runsGeEvenLen runsGeQuad
    rw [← sumTo_add]
    apply sumTo_congr; intro i _
    rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
    · simp only [hi0, ↓reduceIte, show (0 : Nat) = 1 ↔ False by decide, Nat.add_zero]
      apply sumTo_congr; intro d _
      have he : ((i + d + 1) % 2 = 0) ↔ (d % 2 = 1) := by omega
      by_cases h1 : d % 2 = 1 <;> by_cases h2 : W ≤ segSum π i (i + d) <;> simp_all
    · simp only [hi1, ↓reduceIte, show (1 : Nat) = 0 ↔ False by decide, Nat.zero_add]
      apply sumTo_congr; intro d _
      have he : ((i + d + 1) % 2 = 1) ↔ (d % 2 = 1) := by omega
      by_cases h1 : d % 2 = 1 <;> by_cases h2 : W ≤ segSum π i (i + d) <;> simp_all
  rw [hodd_eq, heven_eq]
  constructor
  · have h1 := sumTo_le _ _ n (fun i hi => (hrow i hi).1)
    rwa [sumTo_add, sumTo_const, Nat.mul_one] at h1
  · have h1 := sumTo_le _ _ n (fun i hi => (hrow i hi).2)
    rwa [sumTo_add, sumTo_const, Nat.mul_one] at h1

/-- **Exact 4-Quadrant Upper-Half Run Balance (`∀ n, W, π`):**
    Each of the four quadrants `(i % 2 = a, j % 2 = b)` (`a, b ∈ {0, 1}`) captures
    `1/4` of `runsGe n W π` up to `O(n)` (`4 * runsGeQuad ≥ runsGe - 6 n`). -/
theorem upperHalf_quadrant_balance (n W a b : Nat) (ha : a < 2) (hb : b < 2) (π : Nat → Nat) :
    runsGe n W π ≤ 4 * runsGeQuad n W a b π + 6 * n := by
  -- Row total r(i) = #{d < n - i : W ≤ segSum π i (i + d)} is non-increasing in i!
  let r : Nat → Nat := fun i =>
    E34OE.sumTo (fun d => if W ≤ segSum π i (i + d) then 1 else 0) (n - i)
  have hr_le_n : r 0 ≤ n := by
    dsimp [r]; exact Nat.le_trans (sumTo_le _ (fun _ => 1) n (fun d _ => by split <;> decide)) (by rw [sumTo_const, Nat.mul_one]; exact Nat.le_refl _)
  have hr_dec : ∀ i, i + 1 < n → r (i + 1) ≤ r i := by
    intro i hi
    dsimp [r]
    -- Every d < n - (i + 1) satisfies segSum π (i + 1) (i + 1 + d) ≤ segSum π i (i + (d + 1))!
    have hshift : E34OE.sumTo (fun d => if W ≤ segSum π i (i + d) then 1 else 0) (n - i) =
        (if W ≤ segSum π i (i + 0) then 1 else 0) +
        E34OE.sumTo (fun d => if W ≤ segSum π i (i + (d + 1)) then 1 else 0) (n - (i + 1)) := by
      have he : n - i = (n - (i + 1)) + 1 := by omega
      rw [he]
      have hsh : ∀ (f : Nat → Nat) (k : Nat),
          E34OE.sumTo f (k + 1) = f 0 + E34OE.sumTo (fun d => f (d + 1)) k := by
        intro f k; induction k with
        | zero => simp [E34OE.sumTo]
        | succ k ihk => conv => lhs; unfold E34OE.sumTo
                        rw [ihk]; conv => rhs; arg 2; unfold E34OE.sumTo
                        omega
      exact hsh _ _
    rw [hshift]
    have hle : E34OE.sumTo (fun d => if W ≤ segSum π (i + 1) (i + 1 + d) then 1 else 0) (n - (i + 1)) ≤
        E34OE.sumTo (fun d => if W ≤ segSum π i (i + (d + 1)) then 1 else 0) (n - (i + 1)) := by
      apply sumTo_le; intro d _
      have hsub : segSum π (i + 1) (i + 1 + d) ≤ segSum π i (i + (d + 1)) := by
        have h1 := E34OE.seg_eq π (i + 1) d
        have h2 := E34OE.seg_eq π i (d + 1)
        have h3 : rangeSum π 0 i ≤ rangeSum π 0 (i + 1) := by simp [rangeSum]
        have e : i + 1 + (d + 1) = i + (d + 1 + 1) := by omega
        rw [e] at h1; omega
      by_cases hw : W ≤ segSum π (i + 1) (i + 1 + d)
      · have hw' : W ≤ segSum π i (i + (d + 1)) := Nat.le_trans hw hsub
        simp [hw, hw']
      · simp [hw]
    omega
  -- Alternating non-increasing bound splits `runsGe = se + so` with `|se - so| ≤ r 0 ≤ n`:
  have halt := alternating_noninc_bounds n r hr_dec
  have htot : runsGe n W π = E34OE.sumTo (fun i => if i % 2 = 0 then r i else 0) n +
      E34OE.sumTo (fun i => if i % 2 = 1 then r i else 0) n := by
    unfold runsGe
    rw [← sumTo_add]
    apply sumTo_congr; intro i _
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> simp [hi, r]
  have ha_ge : runsGe n W π ≤ 2 * E34OE.sumTo (fun i => if i % 2 = a then r i else 0) n + n := by
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl <;> omega
  -- Inside each row `i`, quadrant `(i % 2 = a, j % 2 = b)` captures `≥ (r i - 1) / 2`!
  have hrow_q : ∀ i, i < n →
      r i ≤ 2 * E34OE.sumTo (fun d => if (i + d + 1) % 2 = b ∧ W ≤ segSum π i (i + d) then 1 else 0) (n - i) + 1 := by
    intro i _
    have hseg_mono : ∀ d, segSum π i (i + d) ≤ segSum π i (i + (d + 1)) := by
      intro d
      have h1 := E34OE.seg_eq π i d
      have h2 := E34OE.seg_eq π i (d + 1)
      have h3 : rangeSum π 0 (i + (d + 1)) ≤ rangeSum π 0 (i + (d + 1 + 1)) := by
        have e : i + (d + 1 + 1) = (i + (d + 1)) + 1 := by omega
        rw [e]; simp [rangeSum]
      omega
    have hm := mono_parity_counts (n - i) (fun d => decide (W ≤ segSum π i (i + d))) (fun d _ hp =>
      decide_eq_true (Nat.le_trans (of_decide_eq_true hp) (hseg_mono d)))
    dsimp only at hm
    have htot_eq : E34OE.sumTo (fun d => if decide (W ≤ segSum π i (i + d)) = true then 1 else 0) (n - i) = r i :=
      sumTo_congr _ _ _ (fun d _ => by by_cases h : W ≤ segSum π i (i + d) <;> simp [h])
    by_cases hpar : (i + 1) % 2 = b
    · have heq : E34OE.sumTo (fun d => if (i + d + 1) % 2 = b ∧ W ≤ segSum π i (i + d) then 1 else 0) (n - i) =
          E34OE.sumTo (fun d => if d % 2 = 0 ∧ decide (W ≤ segSum π i (i + d)) = true then 1 else 0) (n - i) :=
        sumTo_congr _ _ _ (fun d _ => by
          have : ((i + d + 1) % 2 = b) ↔ (d % 2 = 0) := by omega
          by_cases h1 : d % 2 = 0 <;> by_cases h2 : W ≤ segSum π i (i + d) <;> simp_all)
      rw [heq]; omega
    · have heq : E34OE.sumTo (fun d => if (i + d + 1) % 2 = b ∧ W ≤ segSum π i (i + d) then 1 else 0) (n - i) =
          E34OE.sumTo (fun d => if d % 2 = 1 ∧ decide (W ≤ segSum π i (i + d)) = true then 1 else 0) (n - i) :=
        sumTo_congr _ _ _ (fun d _ => by
          have : ((i + d + 1) % 2 = b) ↔ (d % 2 = 1) := by omega
          by_cases h1 : d % 2 = 1 <;> by_cases h2 : W ≤ segSum π i (i + d) <;> simp_all)
      rw [heq]; omega
  have hsum_q : E34OE.sumTo (fun i => if i % 2 = a then r i else 0) n ≤
      2 * runsGeQuad n W a b π + n := by
    unfold runsGeQuad
    rw [← sumTo_mul_left]
    have h1 := sumTo_le
      (fun i => if i % 2 = a then r i else 0)
      (fun i => 2 * (if i % 2 = a then E34OE.sumTo (fun d =>
          if (i + d + 1) % 2 = b ∧ W ≤ segSum π i (i + d) then 1 else 0) (n - i) else 0) + 1)
      n (fun i hi => by
        by_cases hia : i % 2 = a
        · simp only [hia, ↓reduceIte]; exact hrow_q i hi
        · simp [hia])
    rwa [sumTo_add, sumTo_const, Nat.mul_one] at h1
  omega

/-- **Universal Upper-Half Run Mass Lower Bound:**
    Every permutation `IsPerm n π` satisfies
      `2 * distinctSumCount n π ≤ rangeSum π 0 n + 2 * runsGe n ((rangeSum π 0 n + 1) / 2) π`.
    In particular, whenever `16 * distinctSumCount n π ≥ 7 * n^2`, upper-half runs satisfy
      `16 * runsGe n ((T + 1) / 2) π + 4 * n ≥ 3 * n^2`. -/
theorem high_S_upper_half_run_mass (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    let T := rangeSum π 0 n
    let W := (T + 1) / 2
    2 * distinctSumCount n π ≤ T + 2 * runsGe n W π := by
  intro T W
  have hpos : ∀ i, i < n → 1 ≤ π i := fun i hi => (hp.1 i hi).1
  have hbd : ∀ x ∈ allConsecSums n π, 1 ≤ x ∧ x ≤ T := fun x hx => E34OE.sum_bounds n π hpos x hx
  unfold distinctSumCount
  rw [eraseDups_length_eq_sum_indicator (allConsecSums n π) T hbd]
  -- Split s ∈ [0, T) into s + 1 < W (at most W - 1 values) and W ≤ s + 1 (at most runsGe n W π)!
  have hsplit : E34OE.sumTo (fun s => if 1 ≤ (allConsecSums n π).countP (· == s + 1) then 1 else 0) T =
      E34OE.sumTo (fun s => if s + 1 < W ∧ 1 ≤ (allConsecSums n π).countP (· == s + 1) then 1 else 0) T +
      E34OE.sumTo (fun s => if W ≤ s + 1 ∧ 1 ≤ (allConsecSums n π).countP (· == s + 1) then 1 else 0) T := by
    rw [← sumTo_add]
    apply sumTo_congr; intro s _
    by_cases hW : s + 1 < W <;> by_cases hc : 1 ≤ (allConsecSums n π).countP (· == s + 1) <;>
      simp [hW, hc, show (W ≤ s + 1) ↔ ¬ (s + 1 < W) by omega]
  rw [hsplit]
  have hlo : E34OE.sumTo (fun s => if s + 1 < W ∧ 1 ≤ (allConsecSums n π).countP (· == s + 1) then 1 else 0) T ≤ W - 1 := by
    have h1 := sumTo_le (fun s => if s + 1 < W ∧ 1 ≤ (allConsecSums n π).countP (· == s + 1) then 1 else 0) (fun s => if s + 1 < W then 1 else 0) T (fun s _ => by
      by_cases h1 : s + 1 < W <;> by_cases h2 : 1 ≤ (allConsecSums n π).countP (· == s + 1) <;> simp [h1, h2])
    have h2 : ∀ k, E34OE.sumTo (fun s => if s + 1 < W then 1 else 0) k ≤ W - 1 := by
      intro k
      induction k with
      | zero => simp [E34OE.sumTo]
      | succ k ih =>
        simp only [E34OE.sumTo]
        by_cases hk : k + 1 < W
        · have hle : E34OE.sumTo (fun s => if s + 1 < W then 1 else 0) k ≤ k :=
            Nat.le_trans (sumTo_le _ (fun _ => 1) k (fun _ _ => by split <;> decide)) (by rw [sumTo_const, Nat.mul_one]; exact Nat.le_refl _)
          simp [hk]; omega
        · simp [hk]; exact ih
    exact Nat.le_trans h1 (h2 T)
  have hhi : E34OE.sumTo (fun s => if W ≤ s + 1 ∧ 1 ≤ (allConsecSums n π).countP (· == s + 1) then 1 else 0) T ≤
      runsGe n W π := by
    have h1 := sumTo_le (fun s => if W ≤ s + 1 ∧ 1 ≤ (allConsecSums n π).countP (· == s + 1) then 1 else 0) (fun s => if W ≤ s + 1 then (allConsecSums n π).countP (· == s + 1) else 0) T (fun s _ => by
      by_cases h1 : W ≤ s + 1 <;> by_cases h2 : 1 ≤ (allConsecSums n π).countP (· == s + 1) <;> simp [h1, h2] <;> omega)
    have h2 : E34OE.sumTo (fun s => if W ≤ s + 1 then (allConsecSums n π).countP (· == s + 1) else 0) T =
        runsGe n W π := by
      -- Expand countP and swap sums!
      have hexp : ∀ s, (allConsecSums n π).countP (· == s + 1) =
          E34OE.sumTo (fun i =>
            E34OE.sumTo (fun d => if segSum π i (i + d) = s + 1 then 1 else 0) (n - i)) n := by
        intro s
        unfold allConsecSums
        rw [countP_flatMap_eq, list_sum_map_range]
        apply sumTo_congr; intro i _
        rw [countP_map_eq, list_sum_map_range]
        apply sumTo_congr; intro d _
        by_cases h : segSum π i (i + d) = s + 1 <;> simp [h]
      have hsw : E34OE.sumTo (fun s => if W ≤ s + 1 then (allConsecSums n π).countP (· == s + 1) else 0) T =
          E34OE.sumTo (fun s =>
            E34OE.sumTo (fun i =>
              E34OE.sumTo (fun d => if W ≤ s + 1 ∧ segSum π i (i + d) = s + 1 then 1 else 0) (n - i)) n) T := by
        apply sumTo_congr; intro s _
        by_cases hW : W ≤ s + 1
        · simp only [hW, true_and, ↓reduceIte]; exact hexp s
        · simp only [hW, false_and, ↓reduceIte]
          symm
          have h0 : ∀ i, E34OE.sumTo (fun _ => 0) (n - i) = 0 := fun i => by rw [sumTo_const]; simp
          rw [sumTo_congr _ (fun _ => 0) n (fun i _ => h0 i), sumTo_const]; simp
      rw [hsw, sumTo_swap]
      unfold runsGe
      apply sumTo_congr; intro i hi
      rw [sumTo_swap]
      apply sumTo_congr; intro d hd
      have hseg_bd : 1 ≤ segSum π i (i + d) ∧ segSum π i (i + d) ≤ T :=
        hbd _ (by simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]; exact ⟨i, hi, d, hd, rfl⟩)
      -- Sum over s < T of `if W ≤ s + 1 ∧ segSum = s + 1 then 1 else 0` equals `if W ≤ segSum then 1 else 0`!
      have hdelta : ∀ (k v : Nat),
          E34OE.sumTo (fun s => if W ≤ s + 1 ∧ v = s + 1 then 1 else 0) k =
          if 1 ≤ v ∧ v ≤ k ∧ W ≤ v then 1 else 0 := by
        intro k v
        induction k with
        | zero => simp only [E34OE.sumTo]; split <;> omega
        | succ k ihk =>
          simp only [E34OE.sumTo, ihk]
          by_cases hvk : v = k + 1
          · subst hvk
            by_cases hW : W ≤ k + 1 <;> simp [hW]
          · by_cases h1 : 1 ≤ v ∧ v ≤ k ∧ W ≤ v
            · have h2 : 1 ≤ v ∧ v ≤ k + 1 ∧ W ≤ v := ⟨h1.1, by omega, h1.2.2⟩
              simp [h1, h2, hvk]
            · have h2 : ¬ (1 ≤ v ∧ v ≤ k + 1 ∧ W ≤ v) := by omega
              simp [h1, h2, hvk]
      rw [hdelta T (segSum π i (i + d))]
      by_cases hW : W ≤ segSum π i (i + d) <;> simp [hW, hseg_bd.1, hseg_bd.2]
    omega
  omega

/-- Number of upper-half odd-length runs `(i, j)` (`P(j) - P(i) ≥ W`) that have an adjacent
    even-step extension (`(j < n ∧ π j % 2 = 0) ∨ (0 < i ∧ π (i - 1) % 2 = 0)`). -/
def runsGeOddLenEvenExt (n W : Nat) (π : Nat → Nat) : Nat :=
  E34OE.sumTo (fun i =>
    E34OE.sumTo (fun d =>
      let j := i + d + 1
      if d % 2 = 0 ∧ W ≤ segSum π i (i + d) ∧
         ((j < n ∧ π j % 2 = 0) ∨ (0 < i ∧ π (i - 1) % 2 = 0))
      then 1 else 0) (n - i)) n

private theorem perm_odd_count_le (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    E34OE.sumTo (fun k => if π k % 2 = 1 then 1 else 0) n ≤ (n + 1) / 2 := by
  let L := ((List.range n).filter (fun k => π k % 2 == 1)).map π
  have hlen : L.length = E34OE.sumTo (fun k => if π k % 2 = 1 then 1 else 0) n := by
    dsimp [L]; rw [List.length_map]
    have h : ∀ k, ((List.range k).filter (fun i => π i % 2 == 1)).length =
        E34OE.sumTo (fun i => if π i % 2 = 1 then 1 else 0) k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.range_succ, List.filter_append, List.length_append, ih]
        simp only [List.filter_cons, List.filter_nil, E34OE.sumTo]
        by_cases h1 : π k % 2 = 1 <;> simp [h1]
    exact h n
  have hnd : L.Nodup := by
    dsimp [L]
    apply E34OE.nodup_map_on π
    · exact E34OddFlat.nodup_filter_local _ _ List.nodup_range
    · intro a ha b hb heq
      rw [List.mem_filter, List.mem_range] at ha hb
      exact hp.2.1 a b ha.1 hb.1 heq
  let odds := (List.range ((n + 1) / 2)).map (fun t => 2 * t + 1)
  have hsub : ∀ x ∈ L, x ∈ odds := by
    intro x hx
    dsimp [L] at hx; rw [List.mem_map] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [List.mem_filter, List.mem_range] at hk
    have hbd := hp.1 k hk.1
    have hmod : π k % 2 = 1 := beq_iff_eq.mp hk.2
    simp only [odds, List.mem_map, List.mem_range]
    exact ⟨π k / 2, by omega, by omega⟩
  have hle := E34OE.length_le_of_nodup_subset hnd hsub
  simp only [odds, List.length_map, List.length_range] at hle
  omega

/-- **Universal AM–GM Even-Step Extension Coverage (`#34`):**
    For EVERY `IsPerm n π` with `16 * distinctSumCount n π ≥ 7 * n^2` (NO `f*` or `5:3` needed!),
    at least `(7 / 256) n^2 - O(n)` (`> 29%`) of all upper-half odd-length runs possess an adjacent
    even-step extension (`π(j)` even or `π(i - 1)` even), yielding an immediate even-length partner
    `s + π(j)` or `s + π(i - 1)`. -/
theorem high_S_forces_even_extension_coverage (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (hS : 7 * (n * n) ≤ 16 * distinctSumCount n π) :
    let W := (rangeSum π 0 n + 1) / 2
    7 * (n * n) ≤ 256 * runsGeOddLenEvenExt n W π + 1900 * n + 256 := by
  intro W
  have h2T := E34FK.perm_total_eq n π hp
  have hmass := high_S_upper_half_run_mass n π hp
  dsimp only at hmass
  have hU : 3 * (n * n) ≤ 16 * runsGe n W π + 4 * n := by
    have e : n * (n + 1) = n * n + n := by grind
    change 2 * distinctSumCount n π ≤ rangeSum π 0 n + 2 * runsGe n W π at hmass
    omega
  have hq01 := upperHalf_quadrant_balance n W 0 1 (by decide) (by decide) π
  have hq10 := upperHalf_quadrant_balance n W 1 0 (by decide) (by decide) π
  -- Count bad runs in quadrant (0 → 1) and (1 → 0):
  let c0 := E34OE.sumTo (fun k => if k % 2 = 0 ∧ π k % 2 = 1 then 1 else 0) n
  let c1 := E34OE.sumTo (fun k => if k % 2 = 1 ∧ π k % 2 = 1 then 1 else 0) n
  have hc_sum : c0 + c1 ≤ (n + 1) / 2 := by
    have heq : c0 + c1 = E34OE.sumTo (fun k => if π k % 2 = 1 then 1 else 0) n := by
      dsimp [c0, c1]; rw [← sumTo_add]
      apply sumTo_congr; intro k _
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> by_cases hp1 : π k % 2 = 1 <;> simp [hk, hp1]
    rw [heq]; exact perm_odd_count_le n π hp
  -- Upper bound bad pairs in quadrant (a → 1 - a):
  -- If 0 < i < j < n and NOT good, then π(i-1) is odd AND π(j) is odd, with (i-1) % 2 = 1 - a and j % 2 = 1 - a, and i-1 < j!
  -- Plus boundary i = 0 or j = n contributes ≤ 2 n!
  have hbad_quad : ∀ (a : Nat), a < 2 →
      let c := E34OE.sumTo (fun k => if k % 2 = 1 - a ∧ π k % 2 = 1 then 1 else 0) n
      let good := E34OE.sumTo (fun i =>
        if i % 2 = a then
          E34OE.sumTo (fun d =>
            let j := i + d + 1
            if (i + d + 1) % 2 = 1 - a ∧ W ≤ segSum π i (i + d) ∧
               ((j < n ∧ π j % 2 = 0) ∨ (0 < i ∧ π (i - 1) % 2 = 0))
            then 1 else 0) (n - i)
        else 0) n
      2 * runsGeQuad n W a (1 - a) π ≤ 2 * good + c * c + 4 * n := by
    intro a ha c good
    let bad := E34OE.sumTo (fun i =>
      if i % 2 = a then
        E34OE.sumTo (fun d =>
          let j := i + d + 1
          if (i + d + 1) % 2 = 1 - a ∧ W ≤ segSum π i (i + d) ∧
             ¬ ((j < n ∧ π j % 2 = 0) ∨ (0 < i ∧ π (i - 1) % 2 = 0))
          then 1 else 0) (n - i)
      else 0) n
    have hsp : runsGeQuad n W a (1 - a) π = good + bad := by
      unfold runsGeQuad; dsimp [good, bad]; rw [← sumTo_add]
      apply sumTo_congr; intro i _
      by_cases hia : i % 2 = a
      · simp only [hia, ↓reduceIte]; rw [← sumTo_add]
        apply sumTo_congr; intro d _
        by_cases h1 : (i + d + 1) % 2 = 1 - a <;> by_cases h2 : W ≤ segSum π i (i + d) <;>
          by_cases h3 : ((i + d + 1 < n ∧ π (i + d + 1) % 2 = 0) ∨ (0 < i ∧ π (i - 1) % 2 = 0)) <;>
          simp [h1, h2, h3]
      · simp [hia]
    -- Bound bad: split i = 0 (≤ n), j = n (≤ n), and interior 0 < i < j < n (≤ c*(c-1)/2 ≤ c²/2)!
    let p : Nat → Nat := fun k => if k % 2 = 1 - a ∧ π k % 2 = 1 then 1 else 0
    have htri : 2 * E34OE.sumTo (fun u =>
        E34OE.sumTo (fun v => if u < v then p u * p v else 0) n) n ≤ c * c := by
      have hsq : E34OE.sumTo (fun u =>
          E34OE.sumTo (fun v => p u * p v) n) n = c * c := by
        have h1 : E34OE.sumTo (fun u =>
            E34OE.sumTo (fun v => p u * p v) n) n =
            E34OE.sumTo (fun u => p u * c) n := by
          apply sumTo_congr; intro u _
          rw [sumTo_mul_left]
        rw [h1]
        have h2 : ∀ k, E34OE.sumTo (fun u => p u * c) k =
            E34OE.sumTo p k * c := by
          intro k; induction k with
          | zero => simp [E34OE.sumTo]
          | succ k ih => simp only [E34OE.sumTo, ih, Nat.add_mul]
        rw [h2 n]
      have hsym : E34OE.sumTo (fun u =>
          E34OE.sumTo (fun v => if u < v then p u * p v else 0) n) n =
          E34OE.sumTo (fun u =>
          E34OE.sumTo (fun v => if v < u then p u * p v else 0) n) n := by
        rw [sumTo_swap]
        apply sumTo_congr; intro u _; apply sumTo_congr; intro v _
        rw [Nat.mul_comm]
      have hle_sq : E34OE.sumTo (fun u =>
          E34OE.sumTo (fun v => if u < v then p u * p v else 0) n) n +
          E34OE.sumTo (fun u =>
          E34OE.sumTo (fun v => if v < u then p u * p v else 0) n) n ≤
          E34OE.sumTo (fun u => E34OE.sumTo (fun v => p u * p v) n) n := by
        rw [← sumTo_add]
        apply sumTo_le; intro u _; rw [← sumTo_add]
        apply sumTo_le; intro v _
        by_cases h1 : u < v <;> by_cases h2 : v < u <;> simp [h1, h2] <;> omega
      omega
    have hbad_le : bad ≤ E34OE.sumTo (fun u =>
        E34OE.sumTo (fun v => if u < v then p u * p v else 0) n) n + 2 * n := by
      -- For each i < n, bound row bad(i):
      -- If i = 0: ≤ n.
      -- If 0 < i: last term d = n - i - 1 (j = n) gives ≤ 1; terms d < n - i - 1 have j = i + d + 1 < n and u = i - 1 < j!
      have hrow_bd : ∀ i, i < n →
          (if i % 2 = a then
            E34OE.sumTo (fun d =>
              let j := i + d + 1
              if (i + d + 1) % 2 = 1 - a ∧ W ≤ segSum π i (i + d) ∧
                 ¬ ((j < n ∧ π j % 2 = 0) ∨ (0 < i ∧ π (i - 1) % 2 = 0))
              then 1 else 0) (n - i)
          else 0) ≤
          (if i = 0 then n else
            1 + E34OE.sumTo (fun v => if i - 1 < v then p (i - 1) * p v else 0) n) := by
        intro i hi
        by_cases hi0 : i = 0
        · subst hi0; simp only [↓reduceIte]
          by_cases h0a : 0 % 2 = a
          · simp only [h0a, ↓reduceIte, Nat.sub_zero]
            exact Nat.le_trans (sumTo_le _ (fun _ => 1) n (fun _ _ => by split <;> decide)) (by rw [sumTo_const, Nat.mul_one]; exact Nat.le_refl _)
          · simp [h0a]
        · simp only [hi0, ↓reduceIte]
          by_cases hia : i % 2 = a
          · simp only [hia, ↓reduceIte]
            have hne : n - i = (n - i - 1) + 1 := by omega
            rw [hne, E34OE.sumTo]
            have hlast : (if (i + (n - i - 1) + 1) % 2 = 1 - a ∧ W ≤ segSum π i (i + (n - i - 1)) ∧
                ¬ ((i + (n - i - 1) + 1 < n ∧ π (i + (n - i - 1) + 1) % 2 = 0) ∨ (0 < i ∧ π (i - 1) % 2 = 0))
                then 1 else 0) ≤ 1 := by split <;> decide
            -- Reindex d ∈ [0, n - i - 1) via v = i + d + 1 ∈ [i + 1, n):
            have hpre : E34OE.sumTo (fun d =>
                if (i + d + 1) % 2 = 1 - a ∧ W ≤ segSum π i (i + d) ∧
                   ¬ ((i + d + 1 < n ∧ π (i + d + 1) % 2 = 0) ∨ (0 < i ∧ π (i - 1) % 2 = 0))
                then 1 else 0) (n - i - 1) ≤
                E34OE.sumTo (fun v => if i - 1 < v then p (i - 1) * p v else 0) n := by
              have hshift_le : ∀ (f : Nat → Nat) (k : Nat), i + 1 + k ≤ n →
                  E34OE.sumTo (fun d => f (i + d + 1)) k ≤
                  E34OE.sumTo f (i + 1 + k) := by
                intro f k _
                induction k with
                | zero => simp [E34OE.sumTo]
                | succ k ihk =>
                  have e : i + 1 + (k + 1) = (i + 1 + k) + 1 := by omega
                  rw [e]; simp only [E34OE.sumTo]
                  have e2 : i + k + 1 = i + 1 + k := by omega
                  rw [e2]; omega
              have h1 := sumTo_le
                (fun d => if (i + d + 1) % 2 = 1 - a ∧ W ≤ segSum π i (i + d) ∧
                   ¬ ((i + d + 1 < n ∧ π (i + d + 1) % 2 = 0) ∨ (0 < i ∧ π (i - 1) % 2 = 0))
                   then 1 else 0)
                (fun d => if i - 1 < i + d + 1 then p (i - 1) * p (i + d + 1) else 0)
                (n - i - 1) (fun d hd => by
                  by_cases hcond : (i + d + 1) % 2 = 1 - a ∧ W ≤ segSum π i (i + d) ∧
                    ¬ ((i + d + 1 < n ∧ π (i + d + 1) % 2 = 0) ∨ (0 < i ∧ π (i - 1) % 2 = 0))
                  · have hodd_i : π (i - 1) % 2 = 1 := by omega
                    have hodd_j : π (i + d + 1) % 2 = 1 := by omega
                    have hpar_i : (i - 1) % 2 = 1 - a := by omega
                    have hlt : i - 1 < i + d + 1 := by omega
                    simp [hcond, hlt, p, hpar_i, hodd_i, hodd_j]
                  · simp only [hcond, ↓reduceIte]; exact Nat.zero_le _)
              have h2 := hshift_le (fun v => if i - 1 < v then p (i - 1) * p v else 0) (n - i - 1) (by omega)
              have e3 : i + 1 + (n - i - 1) = n := by omega
              rw [e3] at h2
              exact Nat.le_trans h1 h2
            omega
          · simp [hia]
      have hsum_bd := sumTo_le _ _ n hrow_bd
      -- Sum of RHS over i < n is n + (n - 1) + ∑_{u < n - 1} ∑_{v < n} ... ≤ 2 n + ∑_{u < n} ∑_{v < n} ...!
      have hrhs_le : E34OE.sumTo (fun i =>
          if i = 0 then n else 1 + E34OE.sumTo (fun v => if i - 1 < v then p (i - 1) * p v else 0) n) n ≤
          E34OE.sumTo (fun u => E34OE.sumTo (fun v => if u < v then p u * p v else 0) n) n + 2 * n := by
        cases n with
        | zero => simp [E34OE.sumTo]
        | succ m =>
          have hsh : ∀ (f : Nat → Nat) (k : Nat),
              E34OE.sumTo f (k + 1) = f 0 + E34OE.sumTo (fun j => f (j + 1)) k := by
            intro f k; induction k with
            | zero => simp [E34OE.sumTo]
            | succ k ihk =>
              conv => lhs; unfold E34OE.sumTo
              rw [ihk]; conv => rhs; arg 2; unfold E34OE.sumTo
              omega
          rw [hsh]
          simp only [↓reduceIte, show ∀ j, j + 1 ≠ 0 from fun _ => by omega, Nat.add_sub_cancel]
          rw [sumTo_add, sumTo_const, Nat.mul_one]
          simp only [E34OE.sumTo]
          omega
      exact Nat.le_trans hsum_bd hrhs_le
    omega
  let good01 := E34OE.sumTo (fun i =>
    if i % 2 = 0 then E34OE.sumTo (fun d =>
      let j := i + d + 1
      if (i + d + 1) % 2 = 1 ∧ W ≤ segSum π i (i + d) ∧
         ((j < n ∧ π j % 2 = 0) ∨ (0 < i ∧ π (i - 1) % 2 = 0))
      then 1 else 0) (n - i) else 0) n
  let good10 := E34OE.sumTo (fun i =>
    if i % 2 = 1 then E34OE.sumTo (fun d =>
      let j := i + d + 1
      if (i + d + 1) % 2 = 0 ∧ W ≤ segSum π i (i + d) ∧
         ((j < n ∧ π j % 2 = 0) ∨ (0 < i ∧ π (i - 1) % 2 = 0))
      then 1 else 0) (n - i) else 0) n
  have hg01 : 2 * runsGeQuad n W 0 1 π ≤ 2 * good01 + c1 * c1 + 4 * n := by
    simpa [good01, c1] using hbad_quad 0 (by decide)
  have hg10 : 2 * runsGeQuad n W 1 0 π ≤ 2 * good10 + c0 * c0 + 4 * n := by
    simpa [good10, c0] using hbad_quad 1 (by decide)
  have hsum_good : runsGeOddLenEvenExt n W π = good01 + good10 := by
    unfold runsGeOddLenEvenExt; dsimp only [good01, good10]
    rw [← sumTo_add]
    apply sumTo_congr; intro i _
    rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
    · simp only [hi0, ↓reduceIte, show (0 : Nat) = 1 ↔ False by decide, Nat.add_zero]
      apply sumTo_congr; intro d _
      have he : ((i + d + 1) % 2 = 1) ↔ (d % 2 = 0) := by omega
      by_cases h1 : d % 2 = 0 <;> by_cases h2 : W ≤ segSum π i (i + d) <;>
        by_cases h3 : ((i + d + 1 < n ∧ π (i + d + 1) % 2 = 0) ∨ (0 < i ∧ π (i - 1) % 2 = 0)) <;>
        simp_all
    · simp only [hi1, ↓reduceIte, show (1 : Nat) = 0 ↔ False by decide, Nat.zero_add]
      apply sumTo_congr; intro d _
      have he : ((i + d + 1) % 2 = 0) ↔ (d % 2 = 0) := by omega
      by_cases h1 : d % 2 = 0 <;> by_cases h2 : W ≤ segSum π i (i + d) <;>
        by_cases h3 : ((i + d + 1 < n ∧ π (i + d + 1) % 2 = 0) ∨ (0 < i ∧ π (i - 1) % 2 = 0)) <;>
        simp_all
  -- 3-case split on `c0` vs `(3/16) (n+1)` and `c1` vs `(3/16) (n+1)` gives EXACT `7/256 n^2`!
  -- Notice: `64 * good01 + 32 * c1^2 + 228 * n ≥ 3 * n^2` and `64 * good10 + 32 * c0^2 + 228 * n ≥ 3 * n^2`,
  -- with `c0 + c1 ≤ (n + 1)/2`!
  have hG01 : 3 * (n * n) ≤ 64 * good01 + 32 * (c1 * c1) + 228 * n := by omega
  have hG10 : 3 * (n * n) ≤ 64 * good10 + 32 * (c0 * c0) + 228 * n := by omega
  -- Case split on `16 * c0 ≤ 3 * (n + 1)` vs `16 * c1 ≤ 3 * (n + 1)` vs both `> 3/16 (n + 1)`:
  by_cases h1 : 16 * c0 ≤ 3 * (n + 1)
  · have hsq : 256 * (c0 * c0) ≤ 9 * ((n + 1) * (n + 1)) := by
      have hm := Nat.mul_le_mul h1 h1
      have e1 : (16 * c0) * (16 * c0) = 256 * (c0 * c0) := by grind
      have e2 : (3 * (n + 1)) * (3 * (n + 1)) = 9 * ((n + 1) * (n + 1)) := by grind
      omega
    have e : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by grind
    omega
  · by_cases h2 : 16 * c1 ≤ 3 * (n + 1)
    · have hsq : 256 * (c1 * c1) ≤ 9 * ((n + 1) * (n + 1)) := by
        have hm := Nat.mul_le_mul h2 h2
        have e1 : (16 * c1) * (16 * c1) = 256 * (c1 * c1) := by grind
        have e2 : (3 * (n + 1)) * (3 * (n + 1)) = 9 * ((n + 1) * (n + 1)) := by grind
        omega
      have e : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by grind
      omega
    · -- Both `16 * c0 > 3(n+1)` and `16 * c1 > 3(n+1)` with `c0 + c1 ≤ (n+1)/2`:
      -- Writing `16 c0 = 3 m + x`, `16 c1 = 3 m + y` (`m = n + 1`, `x + y ≤ 2 m`):
      -- `256(c0^2 + c1^2) = 18 m^2 + 6 m (x + y) + x^2 + y^2 ≤ (18 + 12 + 4) m^2 = 34 m^2`!
      have hpara_aux : ∀ (a b m : Nat),
          3 * m ≤ 16 * a → 3 * m ≤ 16 * b → 16 * a + 16 * b ≤ 8 * m →
          256 * (a * a + b * b) ≤ 34 * (m * m) := by
        intro a b m ha hb hab
        let x := 16 * a - 3 * m
        let y := 16 * b - 3 * m
        have hx : 16 * a = 3 * m + x := by omega
        have hy : 16 * b = 3 * m + y := by omega
        have hxy : x + y ≤ 2 * m := by omega
        have hxy_sq : (x + y) * (x + y) ≤ (2 * m) * (2 * m) := Nat.mul_le_mul hxy hxy
        have hxy_m : 6 * m * (x + y) ≤ 6 * m * (2 * m) := Nat.mul_le_mul_left (6 * m) hxy
        have h1 : 256 * (a * a + b * b) = (16 * a) * (16 * a) + (16 * b) * (16 * b) := by grind
        rw [h1, hx, hy]
        have h2 : (3 * m + x) * (3 * m + x) + (3 * m + y) * (3 * m + y) + 2 * (x * y) =
            18 * (m * m) + 6 * m * (x + y) + (x + y) * (x + y) := by grind
        have h3 : 6 * m * (2 * m) = 12 * (m * m) := by grind
        have h4 : (2 * m) * (2 * m) = 4 * (m * m) := by grind
        omega
      have hpara : 256 * (c0 * c0 + c1 * c1) ≤ 34 * ((n + 1) * (n + 1)) :=
        hpara_aux c0 c1 (n + 1) (by omega) (by omega) (by omega)
      have e : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by grind
      omega

/-! ### 1.3 Universal Mod-2 Coexistence (`min(U_aligned, U_anti) ≥ 1/32 n² - O(n)`) -/

/-- Exact binary flip-balance invariant (4-line induction):
    for ANY binary sequence `x : Nat → Nat` (`x k < 2`) on `[a, a + L]` (`L + 1` points),
    `|#{x = 0} - #{x = 1}| + #{flips x_{t+1} ≠ x_t} ≤ L + 1`! -/
theorem binary_flip_balance (x : Nat → Nat) (hx : ∀ k, x k < 2) (a L : Nat) :
    let c0 := E34OE.sumTo (fun t => if x (a + t) = 0 then 1 else 0) (L + 1)
    let c1 := E34OE.sumTo (fun t => if x (a + t) = 1 then 1 else 0) (L + 1)
    let fl := E34OE.sumTo (fun t => if x (a + t) ≠ x (a + t + 1) then 1 else 0) L
    c0 + fl ≤ c1 + (L + 1) ∧ c1 + fl ≤ c0 + (L + 1) := by
  have hstrong : ∀ m,
      let c0 := E34OE.sumTo (fun t => if x (a + t) = 0 then 1 else 0) (m + 1)
      let c1 := E34OE.sumTo (fun t => if x (a + t) = 1 then 1 else 0) (m + 1)
      let fl := E34OE.sumTo (fun t => if x (a + t) ≠ x (a + t + 1) then 1 else 0) m
      c0 + fl + (if x (a + m) = 1 then 1 else 0) ≤ c1 + (m + 1) ∧
      c1 + fl + (if x (a + m) = 0 then 1 else 0) ≤ c0 + (m + 1) := by
    intro m
    induction m with
    | zero =>
      dsimp only; simp only [E34OE.sumTo, Nat.add_zero]
      have := hx a; rcases (show x a = 0 ∨ x a = 1 by omega) with ha | ha <;> simp [ha]
    | succ m ih =>
      dsimp only at ih ⊢
      have h0 : E34OE.sumTo (fun t => if x (a + t) = 0 then 1 else 0) (m + 1 + 1) =
          E34OE.sumTo (fun t => if x (a + t) = 0 then 1 else 0) (m + 1) +
          (if x (a + (m + 1)) = 0 then 1 else 0) := rfl
      have h1' : E34OE.sumTo (fun t => if x (a + t) = 1 then 1 else 0) (m + 1 + 1) =
          E34OE.sumTo (fun t => if x (a + t) = 1 then 1 else 0) (m + 1) +
          (if x (a + (m + 1)) = 1 then 1 else 0) := rfl
      have hfl : E34OE.sumTo (fun t => if x (a + t) ≠ x (a + t + 1) then 1 else 0) (m + 1) =
          E34OE.sumTo (fun t => if x (a + t) ≠ x (a + t + 1) then 1 else 0) m +
          (if x (a + m) ≠ x (a + m + 1) then 1 else 0) := rfl
      rw [h0, h1', hfl]
      have h1 := hx (a + m)
      have h2 := hx (a + (m + 1))
      have he : a + m + 1 = a + (m + 1) := by omega
      rw [he]
      rcases (show x (a + m) = 0 ∨ x (a + m) = 1 by omega) with hm | hm <;>
        rcases (show x (a + (m + 1)) = 0 ∨ x (a + (m + 1)) = 1 by omega) with hs | hs <;>
        (simp [hm, hs] at ih ⊢; omega)
  have h := hstrong L
  dsimp only at h ⊢
  omega

/-- Upper-half runs that are mod-2 aligned (`(P(j) - P(i)) % 2 = (j - i) % 2`, i.e. `x_j = x_i`). -/
def runsGeMod2Aligned (n W : Nat) (π : Nat → Nat) : Nat :=
  E34OE.sumTo (fun i =>
    E34OE.sumTo (fun d =>
      if W ≤ segSum π i (i + d) ∧
         (rangeSum π 0 i + i) % 2 = (rangeSum π 0 (i + d + 1) + (i + d + 1)) % 2
      then 1 else 0) (n - i)) n

/-- Upper-half runs that are mod-2 anti-aligned (`(P(j) - P(i)) % 2 ≠ (j - i) % 2`, i.e. `x_j ≠ x_i`). -/
def runsGeMod2Anti (n W : Nat) (π : Nat → Nat) : Nat :=
  E34OE.sumTo (fun i =>
    E34OE.sumTo (fun d =>
      if W ≤ segSum π i (i + d) ∧
         (rangeSum π 0 i + i) % 2 ≠ (rangeSum π 0 (i + d + 1) + (i + d + 1)) % 2
      then 1 else 0) (n - i)) n

private theorem perm_even_count_eq (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    E34OE.sumTo (fun k => if π k % 2 = 0 then 1 else 0) n = n / 2 := by
  have htot : E34OE.sumTo (fun k => if π k % 2 = 0 then 1 else 0) n +
      E34OE.sumTo (fun k => if π k % 2 = 1 then 1 else 0) n = n := by
    rw [← sumTo_add]
    have h := sumTo_congr (fun k => (if π k % 2 = 0 then 1 else 0) + (if π k % 2 = 1 then 1 else 0)) (fun _ => 1) n (fun k _ => by
      rcases Nat.mod_two_eq_zero_or_one (π k) with hk | hk <;> simp [hk])
    rw [h, sumTo_const, Nat.mul_one]
  have hodd_le := perm_odd_count_le n π hp
  -- Symmetrically evens ≤ n / 2:
  let L := ((List.range n).filter (fun k => π k % 2 == 0)).map π
  have hlen : L.length = E34OE.sumTo (fun k => if π k % 2 = 0 then 1 else 0) n := by
    dsimp [L]; rw [List.length_map]
    have h : ∀ k, ((List.range k).filter (fun i => π i % 2 == 0)).length =
        E34OE.sumTo (fun i => if π i % 2 = 0 then 1 else 0) k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.range_succ, List.filter_append, List.length_append, ih]
        simp only [List.filter_cons, List.filter_nil, E34OE.sumTo]
        by_cases h0 : π k % 2 = 0 <;> simp [h0]
    exact h n
  have hnd : L.Nodup := by
    dsimp [L]
    apply E34OE.nodup_map_on π
    · exact E34OddFlat.nodup_filter_local _ _ List.nodup_range
    · intro a ha b hb heq
      rw [List.mem_filter, List.mem_range] at ha hb
      exact hp.2.1 a b ha.1 hb.1 heq
  let evs := (List.range (n / 2)).map (fun t => 2 * t + 2)
  have hsub : ∀ x ∈ L, x ∈ evs := by
    intro x hx
    dsimp [L] at hx; rw [List.mem_map] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [List.mem_filter, List.mem_range] at hk
    have hbd := hp.1 k hk.1
    have hmod : π k % 2 = 0 := beq_iff_eq.mp hk.2
    simp only [evs, List.mem_map, List.mem_range]
    exact ⟨π k / 2 - 1, by omega, by omega⟩
  have hle := E34OE.length_le_of_nodup_subset hnd hsub
  simp only [evs, List.length_map, List.length_range] at hle
  omega

/-- **Universal Mod-2 Coexistence Theorem (`#34`, ZERO `f*` or `5:3` assumptions):**
    For EVERY `n ≥ 1` and EVERY `IsPerm n π` with `16 * distinctSumCount n π ≥ 7 * n^2`,
    BOTH mod-2 aligned upper-half runs (`s ≡ len (mod 2)`) AND mod-2 anti-aligned upper-half
    runs (`s ≢ len (mod 2)`) are at least `(1/32) n^2 - O(n)`!
    In particular, mod-2 parity ALONE can never separate `R_oddlen ∩ [T/2, T]` from
    `R_evenlen ∩ [T/2, T]`. -/
theorem high_S_forces_mod2_coexistence (n : Nat) (hn : 1 ≤ n) (π : Nat → Nat) (hp : IsPerm n π)
    (hS : 7 * (n * n) ≤ 16 * distinctSumCount n π) :
    let W := (rangeSum π 0 n + 1) / 2
    n * n ≤ 32 * runsGeMod2Aligned n W π + 112 * n + 100 ∧
    n * n ≤ 32 * runsGeMod2Anti n W π + 112 * n + 100 := by
  intro W
  let T := rangeSum π 0 n
  have h2T := E34FK.perm_total_eq n π hp
  have hmass := high_S_upper_half_run_mass n π hp
  dsimp only at hmass
  have hU : 3 * (n * n) ≤ 16 * runsGe n W π + 4 * n := by
    have e : n * (n + 1) = n * n + n := by grind
    change 2 * distinctSumCount n π ≤ rangeSum π 0 n + 2 * runsGe n W π at hmass
    omega
  -- Find the unique midpoint index k* < n where P(k*) < W ≤ P(k* + 1) (using W ≥ 1, P(0) = 0, P(n) = T ≥ W):
  have hW_pos : 1 ≤ W := by
    have : 2 ≤ n * (n + 1) := by
      have := Nat.mul_le_mul hn (by omega : 2 ≤ n + 1); omega
    omega
  have hW_le_T : W ≤ T := by omega
  have hP_mono : ∀ i j, i ≤ j → rangeSum π 0 i ≤ rangeSum π 0 j := by
    intro i j hij
    have he : j = i + (j - i) := by omega
    rw [he]; exact E34OE.pre_mono π i (j - i)
  have hex_k : ∃ k, k < n ∧ rangeSum π 0 k < W ∧ W ≤ rangeSum π 0 (k + 1) := by
    have hgen : ∀ m, m ≤ n → W ≤ rangeSum π 0 m → ∃ k, k < m ∧ rangeSum π 0 k < W ∧ W ≤ rangeSum π 0 (k + 1) := by
      intro m
      induction m with
      | zero => intro _ h0; simp [rangeSum] at h0; omega
      | succ m ih =>
        intro hm hWm
        by_cases hlt : rangeSum π 0 m < W
        · exact ⟨m, by omega, hlt, hWm⟩
        · obtain ⟨k, hkm, h1, h2⟩ := ih (by omega) (by omega)
          exact ⟨k, by omega, h1, h2⟩
    exact hgen n (Nat.le_refl n) hW_le_T
  obtain ⟨k, hkn, hk_lt, hk_ge⟩ := hex_k
  -- Every run (i, j) with W ≤ P(j) - P(i) MUST satisfy i ≤ k AND k + 1 ≤ j!
  -- Proof: if j ≤ k then P(j) - P(i) ≤ P(k) < W; if k + 1 ≤ i then P(j) - P(i) ≤ T - P(k+1) ≤ T - W < W!
  -- Wait: T - W < W since 2 * W ≥ T! Check: W = (T + 1) / 2, so 2 * W ≥ T!
  -- Wait: if T is even, T = 2W, so T - W = W! Then P(k+1) = W AND j = n could give P(n) - P(k+1) = W!
  -- That happens ONLY at the single pair (i = k + 1, j = n), so AT MOST 1 pair outside L × R!
  let x : Nat → Nat := fun t => (rangeSum π 0 t + t) % 2
  have hx : ∀ t, x t < 2 := fun t => Nat.mod_lt _ (by decide)
  have hflip : ∀ t, (x t ≠ x (t + 1)) ↔ (π t % 2 = 0) := by
    intro t; dsimp [x]; simp only [rangeSum, Nat.zero_add]; omega
  -- Apply binary_flip_balance on L = [0, k] (size k + 1) and R = [k + 1, n] (size n - k):
  let L0 := E34OE.sumTo (fun t => if x t = 0 then 1 else 0) (k + 1)
  let L1 := E34OE.sumTo (fun t => if x t = 1 then 1 else 0) (k + 1)
  let R0 := E34OE.sumTo (fun t => if x (k + 1 + t) = 0 then 1 else 0) (n - k)
  let R1 := E34OE.sumTo (fun t => if x (k + 1 + t) = 1 then 1 else 0) (n - k)
  let eL := E34OE.sumTo (fun t => if π t % 2 = 0 then 1 else 0) k
  let eR := E34OE.sumTo (fun t => if π (k + 1 + t) % 2 = 0 then 1 else 0) (n - k - 1)
  have hbL := binary_flip_balance x hx 0 k
  have hbR := binary_flip_balance x hx (k + 1) (n - k - 1)
  have heL_eq : E34OE.sumTo (fun t => if x (0 + t) ≠ x (0 + t + 1) then 1 else 0) k = eL := by
    apply sumTo_congr; intro t _; simp only [Nat.zero_add]; by_cases h : π t % 2 = 0 <;> simp [hflip, h]
  have heR_eq : E34OE.sumTo (fun t => if x (k + 1 + t) ≠ x (k + 1 + t + 1) then 1 else 0) (n - k - 1) = eR := by
    apply sumTo_congr; intro t _; by_cases h : π (k + 1 + t) % 2 = 0 <;> simp [hflip, h]
  have hL0_eq : E34OE.sumTo (fun t => if x (0 + t) = 0 then 1 else 0) (k + 1) = L0 :=
    sumTo_congr _ _ _ (fun t _ => by simp)
  have hL1_eq : E34OE.sumTo (fun t => if x (0 + t) = 1 then 1 else 0) (k + 1) = L1 :=
    sumTo_congr _ _ _ (fun t _ => by simp)
  have hnk : n - k - 1 + 1 = n - k := by omega
  rw [heL_eq, hL0_eq, hL1_eq] at hbL
  rw [heR_eq, hnk] at hbR
  have hLsum : L0 + L1 = k + 1 := by
    dsimp [L0, L1]; rw [← sumTo_add]
    have h := sumTo_congr (fun t => (if x t = 0 then 1 else 0) + (if x t = 1 then 1 else 0)) (fun _ => 1) (k + 1) (fun t _ => by
      rcases Nat.mod_two_eq_zero_or_one (rangeSum π 0 t + t) with ht | ht <;> simp [x, ht])
    rw [h, sumTo_const, Nat.mul_one]
  have hRsum : R0 + R1 = n - k := by
    dsimp [R0, R1]; rw [← sumTo_add]
    have h := sumTo_congr (fun t => (if x (k + 1 + t) = 0 then 1 else 0) + (if x (k + 1 + t) = 1 then 1 else 0)) (fun _ => 1) (n - k) (fun t _ => by
      rcases Nat.mod_two_eq_zero_or_one (rangeSum π 0 (k + 1 + t) + (k + 1 + t)) with ht | ht <;> simp [x, ht])
    rw [h, sumTo_const, Nat.mul_one]
  -- eL + eR + (if π k even then 1 else 0) = n / 2:
  have he_tot : eL + eR + 1 ≥ n / 2 := by
    have htot_e := perm_even_count_eq n π hp
    have hsplit_e : ∀ (f : Nat → Nat) (a b : Nat),
        E34OE.sumTo f (a + b) = E34OE.sumTo f a +
        E34OE.sumTo (fun t => f (a + t)) b := by
      intro f a b; induction b with
      | zero => simp [E34OE.sumTo]
      | succ b ih =>
        have e : a + (b + 1) = (a + b) + 1 := by omega
        rw [e]; simp only [E34OE.sumTo, ih]; omega
    have hn_eq : n = (k + 1) + (n - k - 1) := by omega
    rw [hn_eq, hsplit_e] at htot_e
    simp only [E34OE.sumTo] at htot_e
    have hk_le1 : (if π k % 2 = 0 then 1 else 0) ≤ 1 := by split <;> decide
    dsimp [eL, eR]; omega
  -- Polarization + AM-GM: `8 * (L0*R0 + L1*R1) ≤ (n+1)² + (n/2 + 3)²` AND `8 * (L0*R1 + L1*R0) ≤ (n+1)² + (n/2 + 3)²`!
  let dL : Nat := if L0 ≥ L1 then L0 - L1 else L1 - L0
  let dR : Nat := if R0 ≥ R1 then R0 - R1 else R1 - R0
  have hd_sum : dL + dR ≤ n - n / 2 + 2 := by
    dsimp [dL, dR]; split <;> split <;> omega
  have hamgm : ∀ a b : Nat, 4 * (a * b) ≤ (a + b) * (a + b) := by
    intro a b
    by_cases h : a ≤ b
    · have hb : b = a + (b - a) := by omega
      have h0 : ∀ x d : Nat, 4 * (x * (x + d)) ≤ (x + (x + d)) * (x + (x + d)) := by intros; grind
      rw [hb]; exact h0 a (b - a)
    · have ha : a = b + (a - b) := by omega
      have h0 : ∀ x d : Nat, 4 * ((x + d) * x) ≤ (x + d + x) * (x + d + x) := by intros; grind
      rw [ha]; exact h0 b (a - b)
  have hpol : ∀ a b c d : Nat,
      2 * (a * c + b * d) ≤ (a + b) * (c + d) +
        (if a ≥ b then a - b else b - a) * (if c ≥ d then c - d else d - c) := by
    intro a b c d
    have hpp : ∀ x y u v : Nat, 2 * ((x + u) * (y + v) + x * y) ≤ (x + u + x) * (y + v + y) + u * v := by intros; grind
    have hpm : ∀ x y u v : Nat, 2 * ((x + u) * y + x * (y + v)) ≤ (x + u + x) * (y + (y + v)) + u * v := by intros; grind
    have hmp : ∀ x y u v : Nat, 2 * (x * (y + v) + (x + u) * y) ≤ (x + (x + u)) * (y + v + y) + u * v := by intros; grind
    have hmm : ∀ x y u v : Nat, 2 * (x * y + (x + u) * (y + v)) ≤ (x + (x + u)) * (y + (y + v)) + u * v := by intros; grind
    by_cases hab : a ≥ b <;> by_cases hcd : c ≥ d
    · simp only [hab, hcd, ↓reduceIte]
      have ha : a = b + (a - b) := by omega
      have hc : c = d + (c - d) := by omega
      have := hpp b d (a - b) (c - d); rw [← ha, ← hc] at this; exact this
    · simp only [hab, hcd, ↓reduceIte]
      have ha : a = b + (a - b) := by omega
      have hd : d = c + (d - c) := by omega
      have := hpm b c (a - b) (d - c); rw [← ha, ← hd] at this; exact this
    · simp only [hab, hcd, ↓reduceIte]
      have hb : b = a + (b - a) := by omega
      have hc : c = d + (c - d) := by omega
      have := hmp a d (b - a) (c - d); rw [← hb, ← hc] at this; exact this
    · simp only [hab, hcd, ↓reduceIte]
      have hb : b = a + (b - a) := by omega
      have hd : d = c + (d - c) := by omega
      have := hmm a c (b - a) (d - c); rw [← hb, ← hd] at this; exact this
  have hLR_amgm : 4 * ((k + 1) * (n - k)) ≤ (n + 1) * (n + 1) := by
    have h := hamgm (k + 1) (n - k)
    have hsum : (k + 1) + (n - k) = n + 1 := by omega
    rwa [hsum] at h
  have hd_amgm : 4 * (dL * dR) ≤ (n - n / 2 + 2) * (n - n / 2 + 2) :=
    Nat.le_trans (hamgm dL dR) (Nat.mul_le_mul hd_sum hd_sum)
  have hpol_al : 2 * (L0 * R0 + L1 * R1) ≤ (k + 1) * (n - k) + dL * dR := by
    have h := hpol L0 L1 R0 R1
    rw [hLsum, hRsum] at h
    exact h
  have hpol_an : 2 * (L0 * R1 + L1 * R0) ≤ (k + 1) * (n - k) + dL * dR := by
    have h := hpol L0 L1 R1 R0
    have hRs : R1 + R0 = n - k := by omega
    have hdR_eq : (if R1 ≥ R0 then R1 - R0 else R0 - R1) = dR := by
      dsimp only [dR]; split <;> split <;> omega
    rw [hLsum, hRs, hdR_eq] at h
    exact h
  -- Bound `runsGeMod2Aligned ≤ L0*R0 + L1*R1 + 1` and `runsGeMod2Anti ≤ L0*R1 + L1*R0 + 1`:
  -- Wait: EVERY run (i, j) with W ≤ P(j) - P(i) has i ≤ k ∧ k+1 ≤ j EXCEPT possibly (i = k+1, j = n)!
  have hcross_bound : ∀ (same : Bool),
      E34OE.sumTo (fun i =>
        E34OE.sumTo (fun d =>
          if W ≤ segSum π i (i + d) ∧ ((x i == x (i + d + 1)) == same) then 1 else 0) (n - i)) n ≤
      (if same then L0 * R0 + L1 * R1 else L0 * R1 + L1 * R0) + 1 := by
    intro same
    -- Split outer sum at k + 1 (`i ≤ k` vs `i ≥ k + 1`):
    have hsp : ∀ (f : Nat → Nat) (a b : Nat),
        E34OE.sumTo f (a + b) = E34OE.sumTo f a +
        E34OE.sumTo (fun t => f (a + t)) b := by
      intro f a b; induction b with
      | zero => simp [E34OE.sumTo]
      | succ b ih =>
        have e : a + (b + 1) = (a + b) + 1 := by omega
        rw [e]; simp only [E34OE.sumTo, ih]; omega
    have hn_eq : n = (k + 1) + (n - k - 1) := by omega
    conv => lhs; arg 2; rw [hn_eq]
    rw [hsp]
    -- Part 2 (`i ≥ k + 1`): ONLY `i = k + 1, j = n` can have `W ≤ P(j) - P(i)` (at most 1 pair total)!
    have hP_strict : ∀ a b, a < b → b ≤ n → rangeSum π 0 a < rangeSum π 0 b := by
      intro a b hab hbn
      have h1 : rangeSum π 0 (a + 1) ≤ rangeSum π 0 b := hP_mono (a + 1) b (by omega)
      have h2 : 1 ≤ π a := (hp.1 a (by omega)).1
      simp only [rangeSum, Nat.zero_add] at h1; omega
    have hpart2 : E34OE.sumTo (fun t =>
        E34OE.sumTo (fun d =>
          if W ≤ segSum π (k + 1 + t) (k + 1 + t + d) ∧ ((x (k + 1 + t) == x (k + 1 + t + d + 1)) == same)
          then 1 else 0) (n - (k + 1 + t))) (n - k - 1) ≤ 1 := by
      -- For t ≥ 1, P(k+1+t) > P(k+1) ≥ W, so P(j) - P(k+1+t) < T - W ≤ W, so term = 0!
      -- For t = 0, d < n - k - 2 gives j < n so P(j) < T so P(j) - P(k+1) < T - W ≤ W!
      have hrow_t : ∀ t, t < n - k - 1 →
          E34OE.sumTo (fun d =>
            if W ≤ segSum π (k + 1 + t) (k + 1 + t + d) ∧ ((x (k + 1 + t) == x (k + 1 + t + d + 1)) == same)
            then 1 else 0) (n - (k + 1 + t)) ≤ (if t = 0 then 1 else 0) := by
        intro t ht
        by_cases ht0 : t = 0
        · subst ht0; simp only [Nat.add_zero, ↓reduceIte]
          have hm : n - (k + 1) = (n - k - 2) + 1 := by omega
          rw [hm, E34OE.sumTo]
          have hinit : E34OE.sumTo (fun d =>
              if W ≤ segSum π (k + 1) (k + 1 + d) ∧ ((x (k + 1) == x (k + 1 + d + 1)) == same)
              then 1 else 0) (n - k - 2) = 0 := by
            rw [sumTo_congr _ (fun _ => 0) (n - k - 2) (fun d hd => by
              have hseg := E34OE.seg_eq π (k + 1) d
              have hlt := hP_strict (k + 1 + (d + 1)) n (by omega) (Nat.le_refl n)
              have hnot : ¬ W ≤ segSum π (k + 1) (k + 1 + d) := by omega
              simp [hnot]), sumTo_const]; simp
          rw [hinit]; simp only [Nat.zero_add]; split <;> decide
        · simp only [ht0, ↓reduceIte]
          have h0 : E34OE.sumTo (fun d =>
              if W ≤ segSum π (k + 1 + t) (k + 1 + t + d) ∧ ((x (k + 1 + t) == x (k + 1 + t + d + 1)) == same)
              then 1 else 0) (n - (k + 1 + t)) = 0 := by
            rw [sumTo_congr _ (fun _ => 0) (n - (k + 1 + t)) (fun d hd => by
              have hseg := E34OE.seg_eq π (k + 1 + t) d
              have hlt := hP_strict (k + 1) (k + 1 + t) (by omega) (by omega)
              have hleT := hP_mono (k + 1 + t + (d + 1)) n (by omega)
              have hnot : ¬ W ≤ segSum π (k + 1 + t) (k + 1 + t + d) := by omega
              simp [hnot]), sumTo_const]; simp
          omega
      have h1 := sumTo_le _ (fun t => if t = 0 then 1 else 0) (n - k - 1) hrow_t
      have h2 : ∀ m, E34OE.sumTo (fun t => if t = 0 then 1 else 0) m ≤ 1 := by
        intro m; induction m with
        | zero => simp [E34OE.sumTo]
        | succ m ih =>
          simp only [E34OE.sumTo]
          cases m <;> simp [E34OE.sumTo] at ih ⊢ <;> omega
      exact Nat.le_trans h1 (h2 (n - k - 1))
    -- Part 1 (`i ≤ k`): if `j = i + d + 1 ≤ k` then `P(j) - P(i) ≤ P(k) < W`, so only `j ≥ k + 1` survive!
    have hpart1 : E34OE.sumTo (fun i =>
        E34OE.sumTo (fun d =>
          if W ≤ segSum π i (i + d) ∧ ((x i == x (i + d + 1)) == same) then 1 else 0) (n - i)) (k + 1) ≤
        (if same then L0 * R0 + L1 * R1 else L0 * R1 + L1 * R0) := by
      have hrow : ∀ i, i < k + 1 →
          E34OE.sumTo (fun d =>
            if W ≤ segSum π i (i + d) ∧ ((x i == x (i + d + 1)) == same) then 1 else 0) (n - i) ≤
          (if x i = 0 then (if same then R0 else R1) else (if same then R1 else R0)) := by
        intro i hi
        have hn_sp : n - i = (k - i) + (n - k) := by omega
        rw [hn_sp, hsp]
        -- First `k - i` terms have `i + d + 1 ≤ k`, so `P(i+d+1) - P(i) ≤ P(k) < W`, all 0!
        have hzero : E34OE.sumTo (fun d =>
            if W ≤ segSum π i (i + d) ∧ ((x i == x (i + d + 1)) == same) then 1 else 0) (k - i) = 0 := by
          rw [sumTo_congr _ (fun _ => 0) (k - i) (fun d hd => by
            have hseg := E34OE.seg_eq π i d
            have hle := hP_mono (i + (d + 1)) k (by omega)
            have hnot : ¬ W ≤ segSum π i (i + d) := by omega
            simp [hnot]), sumTo_const]; simp
        rw [hzero, Nat.zero_add]
        -- Remaining `n - k` terms have `i + (k - i + t) + 1 = k + 1 + t`:
        apply Nat.le_trans (sumTo_le
          (fun t => if W ≤ segSum π i (i + (k - i + t)) ∧ ((x i == x (i + (k - i + t) + 1)) == same) then 1 else 0)
          (fun t => if (x i == x (k + 1 + t)) == same then 1 else 0) (n - k) (fun t _ => by
            have he : i + (k - i + t) + 1 = k + 1 + t := by omega
            rw [he]
            by_cases h1 : W ≤ segSum π i (i + (k - i + t)) <;>
              by_cases h2 : ((x i == x (k + 1 + t)) == same) = true <;> simp [h1, h2]))
        have hxi := hx i
        rcases (show x i = 0 ∨ x i = 1 by omega) with hxi' | hxi'
        · cases same
          · dsimp only [R1]; simp only [hxi', ↓reduceIte, Bool.false_eq_true]
            apply Nat.le_of_eq; apply sumTo_congr; intro t _
            have hxt := hx (k + 1 + t)
            rcases (show x (k + 1 + t) = 0 ∨ x (k + 1 + t) = 1 by omega) with h | h <;> simp [h]
          · dsimp only [R0]; simp only [hxi', ↓reduceIte]
            apply Nat.le_of_eq; apply sumTo_congr; intro t _
            have hxt := hx (k + 1 + t)
            rcases (show x (k + 1 + t) = 0 ∨ x (k + 1 + t) = 1 by omega) with h | h <;> simp [h]
        · cases same
          · dsimp only [R0]; simp only [hxi', show (1 : Nat) = 0 ↔ False by decide, ↓reduceIte, Bool.false_eq_true]
            apply Nat.le_of_eq; apply sumTo_congr; intro t _
            have hxt := hx (k + 1 + t)
            rcases (show x (k + 1 + t) = 0 ∨ x (k + 1 + t) = 1 by omega) with h | h <;> simp [h]
          · dsimp only [R1]; simp only [hxi', show (1 : Nat) = 0 ↔ False by decide, ↓reduceIte]
            apply Nat.le_of_eq; apply sumTo_congr; intro t _
            have hxt := hx (k + 1 + t)
            rcases (show x (k + 1 + t) = 0 ∨ x (k + 1 + t) = 1 by omega) with h | h <;> simp [h]
      have h1 := sumTo_le _ _ (k + 1) hrow
      have hrhs : E34OE.sumTo (fun i =>
          if x i = 0 then (if same then R0 else R1) else (if same then R1 else R0)) (k + 1) =
          (if same then L0 * R0 + L1 * R1 else L0 * R1 + L1 * R0) := by
        have hlin : ∀ (a b : Nat),
            E34OE.sumTo (fun i => if x i = 0 then a else b) (k + 1) = L0 * a + L1 * b := by
          intro a b
          have h1' : E34OE.sumTo (fun i => if x i = 0 then a else b) (k + 1) =
              E34OE.sumTo (fun i => a * (if x i = 0 then 1 else 0)) (k + 1) +
              E34OE.sumTo (fun i => b * (if x i = 1 then 1 else 0)) (k + 1) := by
            rw [← sumTo_add]; apply sumTo_congr; intro i _
            have hxi := hx i
            rcases (show x i = 0 ∨ x i = 1 by omega) with hi | hi <;> simp [hi]
          rw [h1', sumTo_mul_left, sumTo_mul_left, Nat.mul_comm a L0, Nat.mul_comm b L1]
        cases same <;> simp [hlin]
      omega
    omega
  have hAl_le : runsGeMod2Aligned n W π ≤ L0 * R0 + L1 * R1 + 1 := by
    have h := hcross_bound true; simp only [↓reduceIte] at h
    have heq : runsGeMod2Aligned n W π = E34OE.sumTo (fun i =>
        E34OE.sumTo (fun d =>
          if W ≤ segSum π i (i + d) ∧ ((x i == x (i + d + 1)) == true) then 1 else 0) (n - i)) n := by
      unfold runsGeMod2Aligned
      apply sumTo_congr; intro i _; apply sumTo_congr; intro d _
      by_cases hW : W ≤ segSum π i (i + d) <;> by_cases hxx : x i = x (i + d + 1) <;> simp [x, hW, hxx]
    omega
  have hAn_le : runsGeMod2Anti n W π ≤ L0 * R1 + L1 * R0 + 1 := by
    have h := hcross_bound false; simp only [Bool.false_eq_true, ↓reduceIte] at h
    have heq : runsGeMod2Anti n W π = E34OE.sumTo (fun i =>
        E34OE.sumTo (fun d =>
          if W ≤ segSum π i (i + d) ∧ ((x i == x (i + d + 1)) == false) then 1 else 0) (n - i)) n := by
      unfold runsGeMod2Anti
      apply sumTo_congr; intro i _; apply sumTo_congr; intro d _
      by_cases hW : W ≤ segSum π i (i + d) <;> by_cases hxx : x i = x (i + d + 1) <;> simp [x, hW, hxx]
    omega
  have hAl_add_An : runsGeMod2Aligned n W π + runsGeMod2Anti n W π = runsGe n W π := by
    unfold runsGeMod2Aligned runsGeMod2Anti runsGe
    rw [← sumTo_add]
    apply sumTo_congr; intro i _; rw [← sumTo_add]
    apply sumTo_congr; intro d _
    by_cases hW : W ≤ segSum π i (i + d) <;>
      by_cases he : (rangeSum π 0 i + i) % 2 = (rangeSum π 0 (i + d + 1) + (i + d + 1)) % 2 <;>
      simp [hW, he]
  -- Finish arithmetic:
  -- `8 * (L0*R_a + L1*R_{1-a}) ≤ (n+1)² + (n - n/2 + 2)²`,
  -- multiply by 4: `32 * (L0*R_a + L1*R_{1-a}) ≤ 4 (n+1)² + (2n - 2(n/2) + 4)² ≤ 4(n²+2n+1) + (n+5)² = 5 n² + 18 n + 29`!
  have hbound5 : 32 * (L0 * R0 + L1 * R1) ≤ 5 * (n * n) + 18 * n + 29 ∧
      32 * (L0 * R1 + L1 * R0) ≤ 5 * (n * n) + 18 * n + 29 := by
    have hhalf : 2 * (n - n / 2 + 2) ≤ n + 5 := by omega
    have hsq : 4 * ((n - n / 2 + 2) * (n - n / 2 + 2)) ≤ (n + 5) * (n + 5) := by
      have hm := Nat.mul_le_mul hhalf hhalf; grind
    have e1 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by grind
    have e2 : (n + 5) * (n + 5) = n * n + 10 * n + 25 := by grind
    omega
  omega

/-! ### 1.4 Exact `2×2` Cross-Wing Odd-Even Transpose Identity -/

/-- Left-wing / right-wing cross-wing multiplicity of odd-length runs (`L × R` with `j - i` odd). -/
def crossWingMultOdd (n L R : Nat) (π : Nat → Nat) (u : Nat) : Nat :=
  E34OE.sumTo (fun i =>
    E34OE.sumTo (fun j =>
      if j + R ≤ n ∧ i < j + R ∧ (j + R - i) % 2 = 1 ∧
         rangeSum π 0 (j + R) - rangeSum π 0 i = u
      then 1 else 0) (n + 1 - R)) L

/-- Left-wing / right-wing cross-wing multiplicity of even-length runs (`L × R` with `j - i` even). -/
def crossWingMultEven (n L R : Nat) (π : Nat → Nat) (u : Nat) : Nat :=
  E34OE.sumTo (fun i =>
    E34OE.sumTo (fun j =>
      if j + R ≤ n ∧ i < j + R ∧ (j + R - i) % 2 = 0 ∧
         rangeSum π 0 (j + R) - rangeSum π 0 i = u
      then 1 else 0) (n + 1 - R)) L

/-- Left-wing internal odd-length multiplicity (`0 ≤ i₁ < i₂ < L`, `i₂ - i₁` odd). -/
def wingMultOdd (a len : Nat) (π : Nat → Nat) (s : Nat) : Nat :=
  E34OE.sumTo (fun i1 =>
    E34OE.sumTo (fun i2 =>
      if i1 < i2 ∧ (i2 - i1) % 2 = 1 ∧ rangeSum π 0 (a + i2) - rangeSum π 0 (a + i1) = s
      then 1 else 0) len) len

/-- Wing internal even-length multiplicity (`0 ≤ i₁ < i₂ < len`, `i₂ - i₁` even). -/
def wingMultEven (a len : Nat) (π : Nat → Nat) (s : Nat) : Nat :=
  E34OE.sumTo (fun i1 =>
    E34OE.sumTo (fun i2 =>
      if i1 < i2 ∧ (i2 - i1) % 2 = 0 ∧ rangeSum π 0 (a + i2) - rangeSum π 0 (a + i1) = s
      then 1 else 0) len) len

/-- **Exact `2×2` Cross-Wing Odd-Even Transpose Identity (`∀ n, L ≤ R ≤ n, IsPerm n π`):**
    For any disjoint left wing `[0, L)` and right wing `[R, n]` (`L ≤ R ≤ n`):
      `∑_{u ≤ T} r_odd^{L→R}(u) · r_even^{L→R}(u) = ∑_{s=1}^T (r_odd^L(s) · r_even^R(s) + r_even^L(s) · r_odd^R(s))`
    (a `2×2` quadruple `P(j₁) - P(i₁) = P(j₂) - P(i₂)` with opposite cross-wing length parities
    cannot have `i₁ = i₂` or `j₁ = j₂` by strict monotonicity, and transposes in exact `1:1`
    bijection to ordered pairs `i₁ < i₂, j₁ < j₂` with `P(i₂) - P(i₁) = P(j₂) - P(j₁)` and
    opposite internal wing length parities!). -/
theorem crossWing_oddEven_transpose_eq (n L R : Nat) (hLR : L ≤ R) (hRn : R ≤ n)
    (π : Nat → Nat) (hpos : ∀ i, i < n → 1 ≤ π i) :
    let T := rangeSum π 0 n
    E34OE.sumTo (fun u => crossWingMultOdd n L R π u * crossWingMultEven n L R π u) (T + 1) =
    E34OE.sumTo (fun s =>
      wingMultOdd 0 L π (s + 1) * wingMultEven R (n + 1 - R) π (s + 1) +
      wingMultEven 0 L π (s + 1) * wingMultOdd R (n + 1 - R) π (s + 1)) T := by
  intro T
  have hP_mono : ∀ a b, a ≤ b → rangeSum π 0 a ≤ rangeSum π 0 b := by
    intro a b hab; rw [show b = a + (b - a) by omega]; exact E34OE.pre_mono π a (b - a)
  have hP_strict : ∀ a b, a < b → b ≤ n → rangeSum π 0 a < rangeSum π 0 b := by
    intro a b hab hbn
    have h1 := hP_mono (a + 1) b (by omega)
    have h2 := hpos a (by omega)
    simp only [rangeSum, Nat.zero_add] at h1; omega
  have hdelta : ∀ (k v1 v2 : Nat), v1 ≤ k →
      E34OE.sumTo (fun u => (if v1 = u then 1 else 0) * (if v2 = u then 1 else 0)) (k + 1) =
      if v1 = v2 then 1 else 0 := by
    intro k v1 v2 hv1
    induction k with
    | zero =>
      have : v1 = 0 := by omega
      subst this; simp only [E34OE.sumTo, Nat.zero_add, ↓reduceIte, Nat.one_mul]
      by_cases h : v2 = 0 <;> simp [h, eq_comm]
    | succ k ih =>
      conv => lhs; unfold E34OE.sumTo
      by_cases hv : v1 = k + 1
      · subst hv
        have h0 : E34OE.sumTo (fun u => (if k + 1 = u then 1 else 0) * (if v2 = u then 1 else 0)) (k + 1) = 0 := by
          rw [sumTo_congr _ (fun _ => 0) (k + 1) (fun u hu => by simp [show k + 1 ≠ u by omega]), sumTo_const]; simp
        rw [h0, Nat.zero_add]
        by_cases h2 : v2 = k + 1 <;> simp [h2, eq_comm]
      · rw [ih (by omega)]
        simp [hv]
  let M := n + 1 - R
  let fQ : Nat → Nat → Nat → Nat → Nat := fun i1 j1 i2 j2 =>
    if (j1 + R - i1) % 2 = 1 ∧ (j2 + R - i2) % 2 = 0 ∧
       rangeSum π 0 (j1 + R) - rangeSum π 0 i1 = rangeSum π 0 (j2 + R) - rangeSum π 0 i2
    then 1 else 0
  have hLHS : E34OE.sumTo (fun u => crossWingMultOdd n L R π u * crossWingMultEven n L R π u) (T + 1) =
      E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
        E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 =>
          fQ i1 j1 i2 j2) M) L) M) L := by
    have hmul_sum : ∀ (a b : Nat) (g h : Nat → Nat),
        E34OE.sumTo g a * E34OE.sumTo h b =
        E34OE.sumTo (fun x => E34OE.sumTo (fun y => g x * h y) b) a := by
      intro a b g h
      induction a with
      | zero => simp [E34OE.sumTo]
      | succ a ih =>
        simp only [E34OE.sumTo, Nat.add_mul, ih, sumTo_mul_left]
    have hexp : ∀ u, crossWingMultOdd n L R π u * crossWingMultEven n L R π u =
        E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
          E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 =>
            (if (j1 + R - i1) % 2 = 1 ∧ rangeSum π 0 (j1 + R) - rangeSum π 0 i1 = u then 1 else 0) *
            (if (j2 + R - i2) % 2 = 0 ∧ rangeSum π 0 (j2 + R) - rangeSum π 0 i2 = u then 1 else 0)) M) L) M) L := by
      intro u
      unfold crossWingMultOdd crossWingMultEven
      have hO : E34OE.sumTo (fun i => E34OE.sumTo (fun j =>
          if j + R ≤ n ∧ i < j + R ∧ (j + R - i) % 2 = 1 ∧ rangeSum π 0 (j + R) - rangeSum π 0 i = u then 1 else 0) M) L =
          E34OE.sumTo (fun i => E34OE.sumTo (fun j =>
            if (j + R - i) % 2 = 1 ∧ rangeSum π 0 (j + R) - rangeSum π 0 i = u then 1 else 0) M) L := by
        apply sumTo_congr; intro i hi; apply sumTo_congr; intro j hj
        have h1 : j + R ≤ n := by omega
        have h2 : i < j + R := by omega
        simp [h1, h2]
      have hE : E34OE.sumTo (fun i => E34OE.sumTo (fun j =>
          if j + R ≤ n ∧ i < j + R ∧ (j + R - i) % 2 = 0 ∧ rangeSum π 0 (j + R) - rangeSum π 0 i = u then 1 else 0) M) L =
          E34OE.sumTo (fun i => E34OE.sumTo (fun j =>
            if (j + R - i) % 2 = 0 ∧ rangeSum π 0 (j + R) - rangeSum π 0 i = u then 1 else 0) M) L := by
        apply sumTo_congr; intro i hi; apply sumTo_congr; intro j hj
        have h1 : j + R ≤ n := by omega
        have h2 : i < j + R := by omega
        simp [h1, h2]
      rw [hO, hE, hmul_sum]
      apply sumTo_congr; intro i1 _
      rw [sumTo_congr _
        (fun i2 => E34OE.sumTo (fun j1 => E34OE.sumTo (fun j2 =>
          (if (j1 + R - i1) % 2 = 1 ∧ rangeSum π 0 (j1 + R) - rangeSum π 0 i1 = u then 1 else 0) *
          (if (j2 + R - i2) % 2 = 0 ∧ rangeSum π 0 (j2 + R) - rangeSum π 0 i2 = u then 1 else 0)) M) M)
        L (fun i2 _ => hmul_sum M M _ _)]
      exact sumTo_swap _ L M
    rw [sumTo_congr _ _ _ (fun u _ => hexp u)]
    rw [sumTo_swap]; apply sumTo_congr; intro i1 hi1
    rw [sumTo_swap]; apply sumTo_congr; intro j1 hj1
    rw [sumTo_swap]; apply sumTo_congr; intro i2 hi2
    rw [sumTo_swap]; apply sumTo_congr; intro j2 hj2
    by_cases hp1 : (j1 + R - i1) % 2 = 1 <;> by_cases hp2 : (j2 + R - i2) % 2 = 0
    · simp only [hp1, hp2, true_and, fQ]
      have hbd1 : rangeSum π 0 (j1 + R) - rangeSum π 0 i1 ≤ T := by
        have := hP_mono (j1 + R) n (by omega); omega
      exact hdelta T _ _ hbd1
    all_goals (
      simp only [hp1, hp2, false_and, ↓reduceIte, Nat.zero_mul, Nat.mul_zero, fQ]
      rw [sumTo_const]; simp)
  let gQ : Nat → Nat → Nat → Nat → Nat := fun i1 j1 i2 j2 =>
    if i1 < i2 ∧ j1 < j2 ∧ (i2 - i1) % 2 ≠ (j2 - j1) % 2 ∧
       rangeSum π 0 i2 - rangeSum π 0 i1 = rangeSum π 0 (R + j2) - rangeSum π 0 (R + j1)
    then 1 else 0
  have hRHS : E34OE.sumTo (fun s =>
      wingMultOdd 0 L π (s + 1) * wingMultEven R M π (s + 1) +
      wingMultEven 0 L π (s + 1) * wingMultOdd R M π (s + 1)) T =
      E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
        E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 =>
          gQ i1 j1 i2 j2) M) L) M) L := by
    have hmul_sum : ∀ (a b : Nat) (g h : Nat → Nat),
        E34OE.sumTo g a * E34OE.sumTo h b =
        E34OE.sumTo (fun x => E34OE.sumTo (fun y => g x * h y) b) a := by
      intro a b g h
      induction a with
      | zero => simp [E34OE.sumTo]
      | succ a ih => simp only [E34OE.sumTo, Nat.add_mul, ih, sumTo_mul_left]
    have hdelta1 : ∀ (k v1 v2 : Nat), 1 ≤ v1 → v1 ≤ k →
        E34OE.sumTo (fun s => (if v1 = s + 1 then 1 else 0) * (if v2 = s + 1 then 1 else 0)) k =
        if v1 = v2 then 1 else 0 := by
      intro k v1 v2 h1 h2
      induction k with
      | zero => omega
      | succ k ih =>
        simp only [E34OE.sumTo]
        by_cases hv : v1 = k + 1
        · subst hv
          have h0 : E34OE.sumTo (fun s => (if k + 1 = s + 1 then 1 else 0) * (if v2 = s + 1 then 1 else 0)) k = 0 := by
            rw [sumTo_congr _ (fun _ => 0) k (fun s hs => by simp [show k ≠ s by omega]), sumTo_const]; simp
          rw [h0, Nat.zero_add]
          by_cases h2' : v2 = k + 1 <;> simp [h2', eq_comm]
        · rw [ih (by omega)]; simp [hv]
    have hexp : ∀ s, wingMultOdd 0 L π (s + 1) * wingMultEven R M π (s + 1) +
        wingMultEven 0 L π (s + 1) * wingMultOdd R M π (s + 1) =
        E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
          E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 =>
            if i1 < i2 ∧ j1 < j2 ∧ (i2 - i1) % 2 ≠ (j2 - j1) % 2 then
              (if rangeSum π 0 i2 - rangeSum π 0 i1 = s + 1 then 1 else 0) *
              (if rangeSum π 0 (R + j2) - rangeSum π 0 (R + j1) = s + 1 then 1 else 0)
            else 0) M) L) M) L := by
      intro s
      unfold wingMultOdd wingMultEven
      rw [hmul_sum, hmul_sum, ← sumTo_add]
      apply sumTo_congr; intro i1 _
      rw [← sumTo_add]
      apply sumTo_congr; intro j1 _
      rw [hmul_sum, hmul_sum, ← sumTo_add]
      apply sumTo_congr; intro i2 _
      rw [← sumTo_add]
      apply sumTo_congr; intro j2 _
      simp only [Nat.zero_add]
      by_cases hi : i1 < i2
      · by_cases hj : j1 < j2
        · rcases Nat.mod_two_eq_zero_or_one (i2 - i1) with hpi | hpi <;>
          rcases Nat.mod_two_eq_zero_or_one (j2 - j1) with hpj | hpj
          all_goals (simp [hi, hj, hpi, hpj])
        · simp [hi, hj]
      · simp [hi]
    rw [sumTo_congr _ _ _ (fun s _ => hexp s)]
    rw [sumTo_swap]; apply sumTo_congr; intro i1 hi1
    rw [sumTo_swap]; apply sumTo_congr; intro j1 hj1
    rw [sumTo_swap]; apply sumTo_congr; intro i2 hi2
    rw [sumTo_swap]; apply sumTo_congr; intro j2 hj2
    by_cases hc : i1 < i2 ∧ j1 < j2 ∧ (i2 - i1) % 2 ≠ (j2 - j1) % 2
    · have hne : ((i2 - i1) % 2 ≠ (j2 - j1) % 2) = True := eq_true hc.2.2
      simp only [hc.1, hc.2.1, hne, true_and, ↓reduceIte, gQ]
      have hpos1 : 1 ≤ rangeSum π 0 i2 - rangeSum π 0 i1 := by
        have := hP_strict i1 i2 hc.1 (by omega); omega
      have hle1 : rangeSum π 0 i2 - rangeSum π 0 i1 ≤ T := by
        have := hP_mono i2 n (by omega); omega
      exact hdelta1 T _ _ hpos1 hle1
    · simp only [hc, ↓reduceIte, gQ]
      have hnot : ¬ (i1 < i2 ∧ j1 < j2 ∧ (i2 - i1) % 2 ≠ (j2 - j1) % 2 ∧
          rangeSum π 0 i2 - rangeSum π 0 i1 = rangeSum π 0 (R + j2) - rangeSum π 0 (R + j1)) := by
        intro h; exact hc ⟨h.1, h.2.1, h.2.2.1⟩
      simp only [hnot, ↓reduceIte]
      rw [sumTo_const]; simp
  rw [hLHS, hRHS]
  -- Split `fQ` into `(i1 < i2)` and `(i2 < i1)` (`i1 = i2` impossible since `fQ` forces `j1 ≠ j2` and `P(j1+R) = P(j2+R)`!):
  have hf_split : ∀ i1 j1 i2 j2, i1 < L → j1 < M → i2 < L → j2 < M →
      fQ i1 j1 i2 j2 =
        (if i1 < i2 then fQ i1 j1 i2 j2 else 0) + (if i2 < i1 then fQ i1 j1 i2 j2 else 0) := by
    intro i1 j1 i2 j2 hi1 hj1 hi2 hj2
    by_cases hlt1 : i1 < i2
    · simp [hlt1, show ¬ i2 < i1 by omega]
    · by_cases hlt2 : i2 < i1
      · simp [hlt1, hlt2]
      · have heq : i1 = i2 := by omega
        subst heq
        simp only [hlt1, ↓reduceIte, Nat.add_zero, fQ]
        by_cases h1 : (j1 + R - i1) % 2 = 1 ∧ (j2 + R - i1) % 2 = 0 ∧
            rangeSum π 0 (j1 + R) - rangeSum π 0 i1 = rangeSum π 0 (j2 + R) - rangeSum π 0 i1
        · exfalso
          have hP1 : rangeSum π 0 i1 ≤ rangeSum π 0 (j1 + R) := hP_mono i1 (j1 + R) (by omega)
          have hP2 : rangeSum π 0 i1 ≤ rangeSum π 0 (j2 + R) := hP_mono i1 (j2 + R) (by omega)
          have hPeq : rangeSum π 0 (j1 + R) = rangeSum π 0 (j2 + R) := by omega
          by_cases hjl : j1 < j2
          · have := hP_strict (j1 + R) (j2 + R) (by omega) (by omega); omega
          · by_cases hjg : j2 < j1
            · have := hP_strict (j2 + R) (j1 + R) (by omega) (by omega); omega
            · have : j1 = j2 := by omega
              subst this; omega
        · simp [h1]
  have hsum_split : E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
        E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 =>
          fQ i1 j1 i2 j2) M) L) M) L =
      E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
        E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 =>
          if i1 < i2 then fQ i1 j1 i2 j2 else 0) M) L) M) L +
      E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
        E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 =>
          if i2 < i1 then fQ i1 j1 i2 j2 else 0) M) L) M) L := by
    rw [← sumTo_add]; apply sumTo_congr; intro i1 hi1
    rw [← sumTo_add]; apply sumTo_congr; intro j1 hj1
    rw [← sumTo_add]; apply sumTo_congr; intro i2 hi2
    rw [← sumTo_add]; apply sumTo_congr; intro j2 hj2
    exact hf_split i1 j1 i2 j2 hi1 hj1 hi2 hj2
  -- Swap `(i1, j1) ↔ (i2, j2)` in the second 4-fold sum!
  have hswap4 : E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
        E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 =>
          if i2 < i1 then fQ i1 j1 i2 j2 else 0) M) L) M) L =
      E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
        E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 =>
          if i1 < i2 then fQ i2 j2 i1 j1 else 0) M) L) M) L := by
    -- Swap i1 with i2 (via j1), then j1 with j2:
    have hs1 : ∀ (F : Nat → Nat → Nat → Nat → Nat),
        E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
          E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 =>
            F i1 j1 i2 j2) M) L) M) L =
        E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 =>
          E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
            F i1 j1 i2 j2) M) L) M) L := by
      intro F
      calc E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 =>
              E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 => F i1 j1 i2 j2) M) L) M) L
          = E34OE.sumTo (fun i1 => E34OE.sumTo (fun i2 =>
              E34OE.sumTo (fun j1 => E34OE.sumTo (fun j2 => F i1 j1 i2 j2) M) M) L) L := by
            apply sumTo_congr; intro i1 _; exact sumTo_swap _ M L
        _ = E34OE.sumTo (fun i2 => E34OE.sumTo (fun i1 =>
              E34OE.sumTo (fun j1 => E34OE.sumTo (fun j2 => F i1 j1 i2 j2) M) M) L) L :=
            sumTo_swap _ L L
        _ = E34OE.sumTo (fun i2 => E34OE.sumTo (fun i1 =>
              E34OE.sumTo (fun j2 => E34OE.sumTo (fun j1 => F i1 j1 i2 j2) M) M) L) L := by
            apply sumTo_congr; intro i2 _; apply sumTo_congr; intro i1 _; exact sumTo_swap _ M M
        _ = E34OE.sumTo (fun i2 => E34OE.sumTo (fun j2 =>
              E34OE.sumTo (fun i1 => E34OE.sumTo (fun j1 => F i1 j1 i2 j2) M) L) M) L := by
            apply sumTo_congr; intro i2 _; exact sumTo_swap _ L M
    exact hs1 (fun i1 j1 i2 j2 => if i2 < i1 then fQ i1 j1 i2 j2 else 0)
  rw [hsum_split, hswap4, ← sumTo_add]
  apply sumTo_congr; intro i1 hi1; rw [← sumTo_add]
  apply sumTo_congr; intro j1 hj1; rw [← sumTo_add]
  apply sumTo_congr; intro i2 hi2; rw [← sumTo_add]
  apply sumTo_congr; intro j2 hj2
  -- Pointwise exact 1:1 check for i1, j1, i2, j2!
  dsimp [fQ, gQ]
  by_cases hi : i1 < i2
  · simp only [hi, ↓reduceIte, true_and]
    have hPi : rangeSum π 0 i1 < rangeSum π 0 i2 := hP_strict i1 i2 hi (by omega)
    have hP1 : rangeSum π 0 i1 ≤ rangeSum π 0 (j1 + R) := hP_mono i1 (j1 + R) (by omega)
    have hP2 : rangeSum π 0 i2 ≤ rangeSum π 0 (j2 + R) := hP_mono i2 (j2 + R) (by omega)
    have hP1' : rangeSum π 0 i1 ≤ rangeSum π 0 (j2 + R) := hP_mono i1 (j2 + R) (by omega)
    have hP2' : rangeSum π 0 i2 ≤ rangeSum π 0 (j1 + R) := hP_mono i2 (j1 + R) (by omega)
    have hR1 : R + j1 = j1 + R := Nat.add_comm R j1
    have hR2 : R + j2 = j2 + R := Nat.add_comm R j2
    rw [hR1, hR2]
    by_cases hj : j1 < j2
    · have hPj : rangeSum π 0 (j1 + R) < rangeSum π 0 (j2 + R) := hP_strict (j1 + R) (j2 + R) (by omega) (by omega)
      have heq_iff : (rangeSum π 0 (j1 + R) - rangeSum π 0 i1 = rangeSum π 0 (j2 + R) - rangeSum π 0 i2) ↔
          (rangeSum π 0 i2 - rangeSum π 0 i1 = rangeSum π 0 (j2 + R) - rangeSum π 0 (j1 + R)) := by omega
      have hpar_iff : (¬ (i2 - i1) % 2 = (j2 - j1) % 2) ↔
          (((j1 + R - i1) % 2 = 1 ∧ (j2 + R - i2) % 2 = 0) ∨ ((j2 + R - i2) % 2 = 1 ∧ (j1 + R - i1) % 2 = 0)) := by omega
      by_cases hv : rangeSum π 0 i2 - rangeSum π 0 i1 = rangeSum π 0 (j2 + R) - rangeSum π 0 (j1 + R)
      · have hv' : rangeSum π 0 (j1 + R) - rangeSum π 0 i1 = rangeSum π 0 (j2 + R) - rangeSum π 0 i2 := heq_iff.mpr hv
        rw [hv, hv']
        rcases Nat.mod_two_eq_zero_or_one (j1 + R - i1) with hp1 | hp1 <;>
          rcases Nat.mod_two_eq_zero_or_one (j2 + R - i2) with hp2 | hp2 <;>
          simp [hj, hp1, hp2, hpar_iff]
      · have hv' : ¬ (rangeSum π 0 (j1 + R) - rangeSum π 0 i1 = rangeSum π 0 (j2 + R) - rangeSum π 0 i2) := fun h => hv (heq_iff.mp h)
        have hv'' : ¬ (rangeSum π 0 (j2 + R) - rangeSum π 0 i2 = rangeSum π 0 (j1 + R) - rangeSum π 0 i1) := fun h => hv' h.symm
        simp [hj, hv, hv', hv'']
    · -- `j2 ≤ j1`, so `P(j2 + R) ≤ P(j1 + R)`, hence `P(j2 + R) - P(i2) < P(j1 + R) - P(i1)` strictly!
      have hPj : rangeSum π 0 (j2 + R) ≤ rangeSum π 0 (j1 + R) := hP_mono (j2 + R) (j1 + R) (by omega)
      have hne1 : rangeSum π 0 (j1 + R) - rangeSum π 0 i1 ≠ rangeSum π 0 (j2 + R) - rangeSum π 0 i2 := by omega
      have hne2 : rangeSum π 0 (j2 + R) - rangeSum π 0 i2 ≠ rangeSum π 0 (j1 + R) - rangeSum π 0 i1 := by omega
      simp [hj, hne1, hne2]
  · simp [hi]

/-! ## Section 2: Repaired Non-Vacuous `< 7/16` Reduction & Formal Counterexamples -/

/-- **Near-Injective Curved Non-`5:3` Corner (`InNearInjCurvedCorner`):**
    Refines `InCurvedNon53Corner n π` by excluding permutations whose upper-half same-parity
    collisions already exceed `(4 / 9500) n²` (such as `piKiller`, which absorbs all collisions
    inside `coll_evenlen_hi` and has `I_hi = O(n)`). -/
def InNearInjCurvedCorner (n : Nat) (π : Nat → Nat) : Prop :=
  InCurvedNon53Corner n π ∧
  9500 * (upperHalfOddColl n π + upperHalfEvenColl n π) < 4 * (n * n)

/-- **Repaired Upper-Half Odd/Even Overlap Bolt (`Prop`, ZERO custom `axiom`!):**
    On the non-vacuous near-injective curved non-`5:3` corner, upper-half odd-length / even-length
    overlap satisfies `I_hi(π) ≥ (eps_num / eps_den) n² - O(n)`. -/
def RepairedOddEvenOverlapBolt (eps_num eps_den : Nat) : Prop :=
  ∃ N_b C_b : Nat, ∀ (n : Nat) (π : Nat → Nat),
    IsPerm n π → N_b ≤ n → InNearInjCurvedCorner n π →
    eps_num * (n * n) ≤ eps_den * upperHalfOddEvenOverlap n π + C_b * n

/-- **Master Repaired Conditional `< 7/16` Reduction (Primary Bolt `ε = 4 / 10000`):**
    Assuming ONLY `RepairedOddEvenOverlapBolt 4 10000` as a hypothesis (ZERO custom `axiom`),
    EVERY permutation `π ∈ S_n` satisfies
      `10000000 * distinctSumCount n π ≤ 4374700 * n² + C * n < (7/16) * 10^7 * n²`! -/
theorem repaired_oddEvenOverlap_implies_below_7_16
    (hBolt : RepairedOddEvenOverlapBolt 4 10000) :
    ∃ C : Nat, ∀ (n : Nat) (π : Nat → Nat),
      IsPerm n π →
      10000000 * distinctSumCount n π ≤ 4374700 * (n * n) + C * n := by
  apply curved_anti_tiling_implies_below_7_16
  obtain ⟨N_b, C_b, hok⟩ := hBolt
  refine ⟨N_b, C_b, fun n π hp hn hcor => ?_⟩
  have h3 := upperHalfExcess_eq_three_way n π
  by_cases hni : 9500 * (upperHalfOddColl n π + upperHalfEvenColl n π) < 4 * (n * n)
  · have hI := hok n π hp hn ⟨hcor, hni⟩
    omega
  · -- Already have `upperHalfOddColl + upperHalfEvenColl ≥ (4/9500) n² ≥ (4/10000) n²`!
    omega

/-- **General-`ε` Repaired Conditional `< 7/16` Reduction:**
    ANY `RepairedOddEvenOverlapBolt eps_num eps_den` with `ε = eps_num / eps_den > 7 / 19000`
    (`7 * eps_den < 19000 * eps_num`) strictly breaks `7/16` for every `π ∈ S_n`. -/
theorem repaired_oddEvenOverlap_implies_below_7_16_general
    (eps_num eps_den : Nat) (hden : 0 < eps_den)
    (hgt : 7 * eps_den < 19000 * eps_num)
    (hBolt : RepairedOddEvenOverlapBolt eps_num eps_den) :
    ∃ U D C : Nat, 0 < D ∧ 16 * U < 7 * D ∧ ∀ (n : Nat) (π : Nat → Nat),
      IsPerm n π →
      D * distinctSumCount n π ≤ U * (n * n) + C * n := by
  -- Use `ε' = min(ε, 4/9500)`: both exceed `7/19000` (`4/9500 = 8/19000 > 7/19000`)!
  let u' := min (9500 * eps_num) (4 * eps_den)
  let v' := 9500 * eps_den
  have hv' : 0 < v' := Nat.mul_pos (by decide) hden
  have hgt' : 7 * v' < 19000 * u' := by
    dsimp [u', v']
    by_cases h : 9500 * eps_num ≤ 4 * eps_den
    · rw [Nat.min_eq_left h]; omega
    · rw [Nat.min_eq_right (by omega)]; omega
  apply curved_anti_tiling_implies_below_7_16_general u' v' hv' hgt'
  obtain ⟨N_b, C_b, hok⟩ := hBolt
  refine ⟨N_b, 9500 * C_b, fun n π hp hn hcor => ?_⟩
  have h3 := upperHalfExcess_eq_three_way n π
  by_cases hni : 9500 * (upperHalfOddColl n π + upperHalfEvenColl n π) < 4 * (n * n)
  · have hI := Nat.mul_le_mul_left 9500 (hok n π hp hn ⟨hcor, hni⟩)
    have h1 : u' * (n * n) ≤ (9500 * eps_num) * (n * n) := Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
    have e1 : 9500 * (eps_num * (n * n)) = (9500 * eps_num) * (n * n) := by grind
    have e2 : 9500 * (eps_den * upperHalfOddEvenOverlap n π + C_b * n) =
        v' * upperHalfOddEvenOverlap n π + (9500 * C_b) * n := by dsimp [v']; grind
    have hle_ex : v' * upperHalfOddEvenOverlap n π ≤ v' * upperHalfExcessCollisions n π :=
      Nat.mul_le_mul_left v' (by omega)
    omega
  · have h1 : u' * (n * n) ≤ (4 * eps_den) * (n * n) := Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
    have h2 : (4 * eps_den) * (n * n) ≤ v' * (upperHalfOddColl n π + upperHalfEvenColl n π) := by
      have hm := Nat.mul_le_mul_left eps_den (show 4 * (n * n) ≤ 9500 * (upperHalfOddColl n π + upperHalfEvenColl n π) by omega)
      have e1 : eps_den * (4 * (n * n)) = (4 * eps_den) * (n * n) := by grind
      have e2 : eps_den * (9500 * (upperHalfOddColl n π + upperHalfEvenColl n π)) =
          v' * (upperHalfOddColl n π + upperHalfEvenColl n π) := by dsimp [v']; grind
      omega
    have hle_ex : v' * (upperHalfOddColl n π + upperHalfEvenColl n π) ≤ v' * upperHalfExcessCollisions n π :=
      Nat.mul_le_mul_left v' (by omega)
    omega

/-! ### 2.2 Formal Obstruction Counterexamples -/

/-- **Counterexample 1 (`all_odd_affine_I_zero`):**
    In `2v + 1` (or any affine view `A v + B` with `A` even and `B` odd), EVERY odd-length run has
    an odd sum and EVERY even-length run has an even sum, so `I_{A,B}(π) = 0` IDENTICALLY for EVERY `π`! -/
theorem all_odd_affine_I_zero (A B n : Nat) (hA : A % 2 = 0) (hB : B % 2 = 1) (π : Nat → Nat) :
    ∀ s, s ∈ oddLenRuns n (affineSeq A B π) → s ∉ evenLenRuns n (affineSeq A B π) := by
  intro s ho he
  obtain ⟨u1, d1, _, _, hd1, rfl⟩ := (mem_oddLenRuns_iff n _ s).mp ho
  obtain ⟨u2, d2, _, _, hd2, heq⟩ := (mem_evenLenRuns_iff n _ _).mp he
  have hpar : ∀ u d, segSum (affineSeq A B π) u (u + d) % 2 = (d + 1) % 2 := by
    intro u d
    rw [E34TwoAxis.affine_segSum]
    have : A * segSum π u (u + d) % 2 = 0 := by
      rw [Nat.mul_mod, hA]; simp
    have : B * (d + 1) % 2 = (d + 1) % 2 := by
      rw [Nat.mul_mod, hB]; simp
    omega
  have h1 := hpar u1 d1
  have h2 := hpar u2 d2
  omega

/-- **Counterexample 2 (`odd_A_even_B_large_shift_I_zero`):**
    For ANY `n ≥ 1`, taking `A = 2 * n + 1` (ODD) and `B = 2` (EVEN) preserves EVERY mod-2 parity
    invariant of `#34 (v)` (`affineSeq (2n+1) 2 π i % 2 = π i % 2` identically!), yet
    `I_{2n+1, 2}(π) = 0` for EVERY `IsPerm n π`!
    (More generally, any coprime `(A, B)` with `n < A` separates all distinct lengths:
    `affine_eq_sameLen_of_coprime_gt`!) -/
theorem odd_A_even_B_large_shift_I_zero (n : Nat) (π : Nat → Nat) (_hp : IsPerm n π) :
    (∀ i, affineSeq (2 * n + 1) 2 π i % 2 = π i % 2) ∧
    (∀ s, s ∈ oddLenRuns n (affineSeq (2 * n + 1) 2 π) →
          s ∉ evenLenRuns n (affineSeq (2 * n + 1) 2 π)) := by
  constructor
  · intro i; unfold affineSeq
    have hmul : (2 * n + 1) * π i = 2 * (n * π i) + π i := by grind
    omega
  · intro s ho he
    obtain ⟨u1, d1, hu1, hd1, hpar1, rfl⟩ := (mem_oddLenRuns_iff n _ s).mp ho
    obtain ⟨u2, d2, hu2, hd2, hpar2, heq⟩ := (mem_evenLenRuns_iff n _ _).mp he
    rw [E34TwoAxis.affine_segSum, E34TwoAxis.affine_segSum] at heq
    -- Reduce modulo `2 * n + 1`: `2 * (d1 + 1) ≡ 2 * (d2 + 1) (mod 2n + 1)`!
    -- Since `1 ≤ d1 + 1 ≤ n` and `1 ≤ d2 + 1 ≤ n`, `2 * (d1 + 1), 2 * (d2 + 1) ∈ [2, 2n] < 2n + 1`,
    -- so `2 * (d1 + 1) = 2 * (d2 + 1)`, forcing `d1 = d2`, contradicting `d1 % 2 = 0` and `d2 % 2 = 1`!
    have hmod : (2 * (d1 + 1)) % (2 * n + 1) = (2 * (d2 + 1)) % (2 * n + 1) := by
      have h1 : ((2 * n + 1) * segSum π u1 (u1 + d1) + 2 * (d1 + 1)) % (2 * n + 1) = (2 * (d1 + 1)) % (2 * n + 1) :=
        Nat.mul_add_mod (2 * n + 1) _ _
      have h2 : ((2 * n + 1) * segSum π u2 (u2 + d2) + 2 * (d2 + 1)) % (2 * n + 1) = (2 * (d2 + 1)) % (2 * n + 1) :=
        Nat.mul_add_mod (2 * n + 1) _ _
      rw [← h1, ← h2, heq]
    have hlt1 : 2 * (d1 + 1) < 2 * n + 1 := by omega
    have hlt2 : 2 * (d2 + 1) < 2 * n + 1 := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    omega

/-- **Counterexample 3 (`abstract_shift_graph_counterexample`):**
    Proves that the naive degree-1/2 endpoint-shift argument is FALSE without 2-strand coupling:
    for every even `m = 2 k ≥ 2` and `M = 2 m + 2`, the periodic density-`1/2` set
      `A = {s : s % M < m}`
    paired with the explicit bijective even shifts `e_fwd(r) = 2 m - 2 r ∈ {2, 4, …, 2m}` (for `r < m`)
    and `e_back(r) = 2 r + 2 ∈ {2, 4, …, 2m}` stays **100% DISJOINT** from BOTH its forward and
    backward shifts (`∀ s ∈ A, s + e_fwd(s % M) ∉ A ∧ s - e_back(s % M) ∉ A`)! -/
theorem abstract_shift_graph_counterexample (k : Nat) (hk : 1 ≤ k) :
    let m := 2 * k
    let M := 2 * m + 2
    let inA : Nat → Prop := fun s => s % M < m
    let efwd : Nat → Nat := fun s => 2 * m - 2 * (s % M)
    let eback : Nat → Nat := fun s => 2 * (s % M) + 2
    (∀ s, inA s → efwd s % 2 = 0 ∧ 2 ≤ efwd s ∧ efwd s ≤ 2 * m ∧ ¬ inA (s + efwd s)) ∧
    (∀ s, inA s → eback s % 2 = 0 ∧ 2 ≤ eback s ∧ eback s ≤ 2 * m ∧ (M ≤ s → ¬ inA (s - eback s))) := by
  intro m M inA efwd eback
  have hM : 0 < M := by dsimp [M, m]; omega
  constructor
  · intro s hs
    have hlt : s % M < m := hs
    refine ⟨by dsimp [efwd]; omega, by dsimp [efwd]; omega, by dsimp [efwd]; omega, ?_⟩
    dsimp [inA, efwd]
    have hq : s = M * (s / M) + s % M := (Nat.div_add_mod s M).symm
    have hadd : s + (2 * m - 2 * (s % M)) = M * (s / M) + (2 * m - s % M) := by omega
    rw [hadd, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp [M, m]; omega)]
    omega
  · intro s hs
    have hlt : s % M < m := hs
    refine ⟨by dsimp [eback]; omega, by dsimp [eback]; omega, by dsimp [eback]; omega, ?_⟩
    intro hsM
    dsimp [inA, eback]
    have hq : s = M * (s / M) + s % M := (Nat.div_add_mod s M).symm
    have hdiv_pos : 1 ≤ s / M := by
      have := Nat.div_le_div_right (c := M) hsM
      rwa [Nat.div_self hM] at this
    have hsub : s - (2 * (s % M) + 2) = M * (s / M - 1) + (2 * m - s % M) := by
      have h1 : M * (s / M) = M * (s / M - 1) + M := by
        have e : s / M = (s / M - 1) + 1 := by omega
        conv => lhs; rw [e]
        rw [Nat.mul_add, Nat.mul_one]
      dsimp [M] at hlt hdiv_pos hq h1 ⊢; omega
    rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp [M, m]; omega)]
    omega



/-! ### Unified Single-Pass `E34AllUpper.certTab` Extraction (Shared by Sections 2.3 & 4) -/

private def w64_int : Int × Int := (998045530183220, 62490956817016)
private def w2048_int : Int × Int := (-417069039829495, 908874807714893)
private def pk_w1536_1 : Int × Int := (69978265499690, 997548516323888)
private def pk_w1536_2 : Int × Int := (-990206084777441, 139613429847947)
private def pk_w2048_1 : Int × Int := (-417069039829495, 908874807714893)
private def pk_w2048_2 : Int × Int := (-652106832113994, -758127086757767)

private def checkAllCertTab (t : TrigTable) : Bool :=
  decide ((t.rows.getD 64 []).getD 0 (0, 0) = w64_int) &&
  decide ((t.rows.getD 1536 []).getD 0 (0, 0) = pk_w1536_1) &&
  decide ((t.rows.getD 1536 []).getD 1 (0, 0) = pk_w1536_2) &&
  decide ((t.rows.getD 2048 []).getD 0 (0, 0) = pk_w2048_1) &&
  decide ((t.rows.getD 2048 []).getD 1 (0, 0) = pk_w2048_2) &&
  decide (t.errRow 1 64 ≤ 10000000) &&
  decide (t.errRow 1 1536 ≤ 1000000000) &&
  decide (t.errRow 2 1536 ≤ 1000000000) &&
  decide (t.errRow 1 2048 ≤ 100000000) &&
  decide (t.errRow 2 2048 ≤ 1000000000) &&
  decide (t.tw_p = 3816632135) &&
  decide (t.tw_q = 1000000000000000) &&
  decide (t.K = 12) &&
  decide (t.S = 64) &&
  decide (t.Nhalf = 2048) &&
  decide (t.S * t.N = 262144)

private theorem checkAllCertTab_sound (t : TrigTable) (h : checkAllCertTab t = true) :
    (t.rows.getD 64 []).getD 0 (0, 0) = w64_int ∧
    (t.rows.getD 1536 []).getD 0 (0, 0) = pk_w1536_1 ∧
    (t.rows.getD 1536 []).getD 1 (0, 0) = pk_w1536_2 ∧
    (t.rows.getD 2048 []).getD 0 (0, 0) = pk_w2048_1 ∧
    (t.rows.getD 2048 []).getD 1 (0, 0) = pk_w2048_2 ∧
    t.errRow 1 64 ≤ 10000000 ∧
    t.errRow 1 1536 ≤ 1000000000 ∧
    t.errRow 2 1536 ≤ 1000000000 ∧
    t.errRow 1 2048 ≤ 100000000 ∧
    t.errRow 2 2048 ≤ 1000000000 ∧
    t.tw_p = 3816632135 ∧
    t.tw_q = 1000000000000000 ∧
    t.K = 12 ∧
    t.S = 64 ∧
    t.Nhalf = 2048 ∧
    t.S * t.N = 262144 := by
  unfold checkAllCertTab at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

private theorem checkAllCertTab_ok : checkAllCertTab E34AllUpper.certTab = true := by
  decide +kernel

private theorem all_certTab_facts :
    (E34AllUpper.certTab.rows.getD 64 []).getD 0 (0, 0) = w64_int ∧
    (E34AllUpper.certTab.rows.getD 1536 []).getD 0 (0, 0) = pk_w1536_1 ∧
    (E34AllUpper.certTab.rows.getD 1536 []).getD 1 (0, 0) = pk_w1536_2 ∧
    (E34AllUpper.certTab.rows.getD 2048 []).getD 0 (0, 0) = pk_w2048_1 ∧
    (E34AllUpper.certTab.rows.getD 2048 []).getD 1 (0, 0) = pk_w2048_2 ∧
    E34AllUpper.certTab.errRow 1 64 ≤ 10000000 ∧
    E34AllUpper.certTab.errRow 1 1536 ≤ 1000000000 ∧
    E34AllUpper.certTab.errRow 2 1536 ≤ 1000000000 ∧
    E34AllUpper.certTab.errRow 1 2048 ≤ 100000000 ∧
    E34AllUpper.certTab.errRow 2 2048 ≤ 1000000000 ∧
    E34AllUpper.certTab.tw_p = 3816632135 ∧
    E34AllUpper.certTab.tw_q = 1000000000000000 ∧
    E34AllUpper.certTab.K = 12 ∧
    E34AllUpper.certTab.S = 64 ∧
    E34AllUpper.certTab.Nhalf = 2048 ∧
    E34AllUpper.certTab.S * E34AllUpper.certTab.N = 262144 :=
  checkAllCertTab_sound E34AllUpper.certTab checkAllCertTab_ok

private theorem pk_certTab_rows_eq :
    (E34AllUpper.certTab.rows.getD 1536 []).getD 0 (0, 0) = pk_w1536_1 ∧
    (E34AllUpper.certTab.rows.getD 1536 []).getD 1 (0, 0) = pk_w1536_2 ∧
    (E34AllUpper.certTab.rows.getD 2048 []).getD 0 (0, 0) = pk_w2048_1 ∧
    (E34AllUpper.certTab.rows.getD 2048 []).getD 1 (0, 0) = pk_w2048_2 :=
  ⟨all_certTab_facts.2.1, all_certTab_facts.2.2.1,
   all_certTab_facts.2.2.2.1, all_certTab_facts.2.2.2.2.1⟩

private theorem pk_certTab_errs_le :
    E34AllUpper.certTab.errRow 1 1536 ≤ 1000000000 ∧
    E34AllUpper.certTab.errRow 2 1536 ≤ 1000000000 ∧
    E34AllUpper.certTab.errRow 1 2048 ≤ 1000000000 ∧
    E34AllUpper.certTab.errRow 2 2048 ≤ 1000000000 :=
  ⟨all_certTab_facts.2.2.2.2.2.2.1,
   all_certTab_facts.2.2.2.2.2.2.2.1,
   Nat.le_trans all_certTab_facts.2.2.2.2.2.2.2.2.1 (by decide),
   all_certTab_facts.2.2.2.2.2.2.2.2.2.1⟩

private theorem certTab_sec4_facts :
    (E34AllUpper.certTab.rows.getD 64 []).getD 0 (0, 0) = w64_int ∧
    (E34AllUpper.certTab.rows.getD 2048 []).getD 0 (0, 0) = w2048_int ∧
    E34AllUpper.certTab.errRow 1 64 ≤ 10000000 ∧
    E34AllUpper.certTab.errRow 1 2048 ≤ 100000000 ∧
    E34AllUpper.certTab.tw_p = 3816632135 ∧
    E34AllUpper.certTab.tw_q = 1000000000000000 ∧
    E34AllUpper.certTab.K = 12 ∧
    E34AllUpper.certTab.S = 64 ∧
    E34AllUpper.certTab.Nhalf = 2048 ∧
    E34AllUpper.certTab.S * E34AllUpper.certTab.N = 262144 :=
  ⟨all_certTab_facts.1, all_certTab_facts.2.2.2.1,
   all_certTab_facts.2.2.2.2.2.1, all_certTab_facts.2.2.2.2.2.2.2.2.1,
   all_certTab_facts.2.2.2.2.2.2.2.2.2.2.1,
   all_certTab_facts.2.2.2.2.2.2.2.2.2.2.2.1,
   all_certTab_facts.2.2.2.2.2.2.2.2.2.2.2.2.1,
   all_certTab_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   all_certTab_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   all_certTab_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem certTab_twp_val : E34AllUpper.certTab.tw_p = 3816632135 :=
  certTab_sec4_facts.2.2.2.2.1
private theorem certTab_twq_val : E34AllUpper.certTab.tw_q = 1000000000000000 :=
  certTab_sec4_facts.2.2.2.2.2.1
private theorem certTab_K_val : E34AllUpper.certTab.K = 12 :=
  certTab_sec4_facts.2.2.2.2.2.2.1
private theorem certTab_S_val : E34AllUpper.certTab.S = 64 :=
  certTab_sec4_facts.2.2.2.2.2.2.2.1
private theorem certTab_Nhalf_val : E34AllUpper.certTab.Nhalf = 2048 :=
  certTab_sec4_facts.2.2.2.2.2.2.2.2.1
private theorem certTab_SN_val : E34AllUpper.certTab.S * E34AllUpper.certTab.N = 262144 :=
  certTab_sec4_facts.2.2.2.2.2.2.2.2.2
private theorem certTab_twq_pos : 0 < E34AllUpper.certTab.tw_q :=
  checkHeaderCore_twq false E34AllUpper.certHeader E34AllUpper.h_header

private theorem pk_twp_val : E34AllUpper.certTab.tw_p = 3816632135 := certTab_twp_val
private theorem pk_twq_val : E34AllUpper.certTab.tw_q = 1000000000000000 := certTab_twq_val
private theorem pk_K_val : E34AllUpper.certTab.K = 12 := certTab_K_val
private theorem pk_S_val : E34AllUpper.certTab.S = 64 := certTab_S_val
private theorem pk_Nhalf_val : E34AllUpper.certTab.Nhalf = 2048 := certTab_Nhalf_val
private theorem pk_SN_val : E34AllUpper.certTab.S * E34AllUpper.certTab.N = 262144 := certTab_SN_val
private theorem pk_twq_pos : 0 < E34AllUpper.certTab.tw_q := certTab_twq_pos


/-! ## Counterexample 4: `piKiller` on `S_{24k+2}` (Refuting Naive `I_hi` Bolt on `InCurvedNon53Corner`) -/

/-- Exact `j`-index inside the middle block `M` (`0 ≤ q < 6k + 1`, grouped mod 3). -/
def piKillerMidJ (k q : Nat) : Nat :=
  if q < 2 * k + 1 then 3 * q
  else if q < 4 * k + 1 then 3 * (q - (2 * k + 1)) + 1
  else 3 * (q - (4 * k + 1)) + 2

/-- Pair left-entry `a(r)` for pair `0 ≤ r < 12k + 1` of `piKiller k`. -/
def piKillerA (k r : Nat) : Nat :=
  if r < 3 * k then r + 1
  else if r < 9 * k + 1 then 12 * k + 1 + piKillerMidJ k (r - 3 * k)
  else 6 * k + 1 + (r - (9 * k + 1))

/-- Pair right-entry `b(r)` for pair `0 ≤ r < 12k + 1` of `piKiller k`. -/
def piKillerB (k r : Nat) : Nat :=
  if r < 3 * k then 12 * k - r
  else if r < 9 * k + 1 then 24 * k + 2 - piKillerMidJ k (r - 3 * k)
  else 6 * k - (r - (9 * k + 1))

/-- Explicit counterexample `piKiller k` on `n = 24k + 2`:
    - `L` (`3k` pairs): pair sum `12k + 1`,
    - `M` (`6k + 1` pairs): pair sum `36k + 3 = 3(12k + 1)`, grouped mod 3 for balanced parity,
    - `R` (`3k` pairs): pair sum `12k + 1`. -/
def piKiller (k i : Nat) : Nat :=
  if i % 2 = 0 then piKillerA k (i / 2) else piKillerB k (i / 2)

private theorem piKillerMidJ_bounds (k q : Nat) (hq : q < 6 * k + 1) :
    piKillerMidJ k q < 6 * k + 1 := by
  unfold piKillerMidJ
  split
  · omega
  · split <;> omega

private theorem piKillerMidJ_inj (k q1 q2 : Nat) (_h1 : q1 < 6 * k + 1) (_h2 : q2 < 6 * k + 1)
    (heq : piKillerMidJ k q1 = piKillerMidJ k q2) : q1 = q2 := by
  unfold piKillerMidJ at heq
  by_cases h1a : q1 < 2 * k + 1 <;> by_cases h1b : q1 < 4 * k + 1 <;>
  by_cases h2a : q2 < 2 * k + 1 <;> by_cases h2b : q2 < 4 * k + 1 <;>
  simp only [h1a, h1b, h2a, h2b, ↓reduceIte] at heq <;> omega

private theorem piKillerMidJ_surj (k j : Nat) (hj : j < 6 * k + 1) :
    ∃ q, q < 6 * k + 1 ∧ piKillerMidJ k q = j := by
  have hmod := Nat.mod_lt j (by decide : 0 < 3)
  have hdm := Nat.div_add_mod j 3
  rcases (show j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 by omega) with h0 | h1 | h2
  · refine ⟨j / 3, by omega, ?_⟩; unfold piKillerMidJ; simp only [show j / 3 < 2 * k + 1 by omega, ↓reduceIte]; omega
  · refine ⟨2 * k + 1 + j / 3, by omega, ?_⟩
    unfold piKillerMidJ
    simp only [show ¬ (2 * k + 1 + j / 3 < 2 * k + 1) by omega, show 2 * k + 1 + j / 3 < 4 * k + 1 by omega, ↓reduceIte]
    omega
  · refine ⟨4 * k + 1 + j / 3, by omega, ?_⟩
    unfold piKillerMidJ
    simp only [show ¬ (4 * k + 1 + j / 3 < 2 * k + 1) by omega, show ¬ (4 * k + 1 + j / 3 < 4 * k + 1) by omega, ↓reduceIte]
    omega

theorem piKiller_isPerm (k : Nat) (_hk : 1 ≤ k) : IsPerm (24 * k + 2) (piKiller k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    unfold piKiller piKillerA piKillerB
    have hr : i / 2 < 12 * k + 1 := by omega
    by_cases hp : i % 2 = 0
    · simp only [hp, ↓reduceIte]
      split
      · omega
      · split
        · have := piKillerMidJ_bounds k (i / 2 - 3 * k) (by omega); omega
        · omega
    · simp only [hp, ↓reduceIte]
      split
      · omega
      · split
        · have := piKillerMidJ_bounds k (i / 2 - 3 * k) (by omega); omega
        · omega
  · intro i1 i2 h1 h2 heq
    unfold piKiller at heq
    have hbA : ∀ r, r < 12 * k + 1 →
        (r < 3 * k ∧ 1 ≤ piKillerA k r ∧ piKillerA k r ≤ 3 * k) ∨
        (3 * k ≤ r ∧ r < 9 * k + 1 ∧ 12 * k + 1 ≤ piKillerA k r ∧ piKillerA k r ≤ 18 * k + 1) ∨
        (9 * k + 1 ≤ r ∧ 6 * k + 1 ≤ piKillerA k r ∧ piKillerA k r ≤ 9 * k) := by
      intro r hr; unfold piKillerA
      by_cases hL : r < 3 * k
      · left; simp only [hL, ↓reduceIte]; exact ⟨trivial, by omega, by omega⟩
      · by_cases hM : r < 9 * k + 1
        · right; left; simp only [hL, hM, ↓reduceIte]
          have := piKillerMidJ_bounds k (r - 3 * k) (by omega)
          exact ⟨by omega, trivial, by omega, by omega⟩
        · right; right; simp only [hL, hM, ↓reduceIte]; exact ⟨by omega, by omega, by omega⟩
    have hbB : ∀ r, r < 12 * k + 1 →
        (r < 3 * k ∧ 9 * k + 1 ≤ piKillerB k r ∧ piKillerB k r ≤ 12 * k) ∨
        (3 * k ≤ r ∧ r < 9 * k + 1 ∧ 18 * k + 2 ≤ piKillerB k r ∧ piKillerB k r ≤ 24 * k + 2) ∨
        (9 * k + 1 ≤ r ∧ 3 * k + 1 ≤ piKillerB k r ∧ piKillerB k r ≤ 6 * k) := by
      intro r hr; unfold piKillerB
      by_cases hL : r < 3 * k
      · left; simp only [hL, ↓reduceIte]; exact ⟨trivial, by omega, by omega⟩
      · by_cases hM : r < 9 * k + 1
        · right; left; simp only [hL, hM, ↓reduceIte]
          have := piKillerMidJ_bounds k (r - 3 * k) (by omega)
          exact ⟨by omega, trivial, by omega, by omega⟩
        · right; right; simp only [hL, hM, ↓reduceIte]; exact ⟨by omega, by omega, by omega⟩
    by_cases p1 : i1 % 2 = 0 <;> by_cases p2 : i2 % 2 = 0
    · simp only [p1, p2, ↓reduceIte] at heq
      have hA1 := hbA (i1 / 2) (by omega); have hA2 := hbA (i2 / 2) (by omega)
      rcases hA1 with ⟨r1, _, _⟩ | ⟨r1a, r1b, _, _⟩ | ⟨r1, _, _⟩ <;>
      rcases hA2 with ⟨r2, _, _⟩ | ⟨r2a, r2b, _, _⟩ | ⟨r2, _, _⟩
      · unfold piKillerA at heq; simp only [r1, r2, ↓reduceIte] at heq; omega
      · omega
      · omega
      · omega
      · unfold piKillerA at heq
        simp only [show ¬ i1 / 2 < 3 * k by omega, r1b, show ¬ i2 / 2 < 3 * k by omega, r2b, ↓reduceIte] at heq
        have hj := piKillerMidJ_inj k (i1 / 2 - 3 * k) (i2 / 2 - 3 * k) (by omega) (by omega) (by omega)
        omega
      · omega
      · omega
      · omega
      · unfold piKillerA at heq
        simp only [show ¬ i1 / 2 < 3 * k by omega, show ¬ i1 / 2 < 9 * k + 1 by omega,
                   show ¬ i2 / 2 < 3 * k by omega, show ¬ i2 / 2 < 9 * k + 1 by omega, ↓reduceIte] at heq
        omega
    · simp only [p1, p2, ↓reduceIte] at heq
      have hA1 := hbA (i1 / 2) (by omega); have hB2 := hbB (i2 / 2) (by omega)
      rcases hA1 with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;>
      rcases hB2 with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> omega
    · simp only [p1, p2, ↓reduceIte] at heq
      have hB1 := hbB (i1 / 2) (by omega); have hA2 := hbA (i2 / 2) (by omega)
      rcases hB1 with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;>
      rcases hA2 with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> omega
    · simp only [p1, p2, ↓reduceIte] at heq
      have hB1 := hbB (i1 / 2) (by omega); have hB2 := hbB (i2 / 2) (by omega)
      rcases hB1 with ⟨r1, _, _⟩ | ⟨r1a, r1b, _, _⟩ | ⟨r1, _, _⟩ <;>
      rcases hB2 with ⟨r2, _, _⟩ | ⟨r2a, r2b, _, _⟩ | ⟨r2, _, _⟩
      · unfold piKillerB at heq; simp only [r1, r2, ↓reduceIte] at heq; omega
      · omega
      · omega
      · omega
      · unfold piKillerB at heq
        simp only [show ¬ i1 / 2 < 3 * k by omega, r1b, show ¬ i2 / 2 < 3 * k by omega, r2b, ↓reduceIte] at heq
        have hj1 := piKillerMidJ_bounds k (i1 / 2 - 3 * k) (by omega)
        have hj2 := piKillerMidJ_bounds k (i2 / 2 - 3 * k) (by omega)
        have hj := piKillerMidJ_inj k (i1 / 2 - 3 * k) (i2 / 2 - 3 * k) (by omega) (by omega) (by omega)
        omega
      · omega
      · omega
      · omega
      · unfold piKillerB at heq
        simp only [show ¬ i1 / 2 < 3 * k by omega, show ¬ i1 / 2 < 9 * k + 1 by omega,
                   show ¬ i2 / 2 < 3 * k by omega, show ¬ i2 / 2 < 9 * k + 1 by omega, ↓reduceIte] at heq
        omega
  · intro y hy1 hy2
    by_cases h1 : y ≤ 3 * k
    · refine ⟨2 * (y - 1), by omega, ?_⟩
      unfold piKiller piKillerA
      simp only [show 2 * (y - 1) % 2 = 0 by omega, show 2 * (y - 1) / 2 = y - 1 by omega,
                 show y - 1 < 3 * k by omega, ↓reduceIte]; omega
    · by_cases h2 : y ≤ 6 * k
      · refine ⟨2 * (9 * k + 1 + (6 * k - y)) + 1, by omega, ?_⟩
        unfold piKiller piKillerB
        simp only [show ¬ (2 * (9 * k + 1 + (6 * k - y)) + 1) % 2 = 0 by omega,
                   show (2 * (9 * k + 1 + (6 * k - y)) + 1) / 2 = 9 * k + 1 + (6 * k - y) by omega,
                   show ¬ (9 * k + 1 + (6 * k - y) < 3 * k) by omega,
                   show ¬ (9 * k + 1 + (6 * k - y) < 9 * k + 1) by omega, ↓reduceIte]; omega
      · by_cases h3 : y ≤ 9 * k
        · refine ⟨2 * (9 * k + 1 + (y - (6 * k + 1))), by omega, ?_⟩
          unfold piKiller piKillerA
          simp only [show (2 * (9 * k + 1 + (y - (6 * k + 1)))) % 2 = 0 by omega,
                     show (2 * (9 * k + 1 + (y - (6 * k + 1)))) / 2 = 9 * k + 1 + (y - (6 * k + 1)) by omega,
                     show ¬ (9 * k + 1 + (y - (6 * k + 1)) < 3 * k) by omega,
                     show ¬ (9 * k + 1 + (y - (6 * k + 1)) < 9 * k + 1) by omega, ↓reduceIte]; omega
        · by_cases h4 : y ≤ 12 * k
          · refine ⟨2 * (12 * k - y) + 1, by omega, ?_⟩
            unfold piKiller piKillerB
            simp only [show ¬ (2 * (12 * k - y) + 1) % 2 = 0 by omega,
                       show (2 * (12 * k - y) + 1) / 2 = 12 * k - y by omega,
                       show 12 * k - y < 3 * k by omega, ↓reduceIte]; omega
          · by_cases h5 : y ≤ 18 * k + 1
            · obtain ⟨q, hq, hqj⟩ := piKillerMidJ_surj k (y - (12 * k + 1)) (by omega)
              refine ⟨2 * (3 * k + q), by omega, ?_⟩
              unfold piKiller piKillerA
              simp only [show (2 * (3 * k + q)) % 2 = 0 by omega,
                         show (2 * (3 * k + q)) / 2 = 3 * k + q by omega,
                         show ¬ (3 * k + q < 3 * k) by omega,
                         show 3 * k + q < 9 * k + 1 by omega, ↓reduceIte]
              rw [show 3 * k + q - 3 * k = q by omega, hqj]; omega
            · obtain ⟨q, hq, hqj⟩ := piKillerMidJ_surj k (24 * k + 2 - y) (by omega)
              refine ⟨2 * (3 * k + q) + 1, by omega, ?_⟩
              unfold piKiller piKillerB
              simp only [show ¬ (2 * (3 * k + q) + 1) % 2 = 0 by omega,
                         show (2 * (3 * k + q) + 1) / 2 = 3 * k + q by omega,
                         show ¬ (3 * k + q < 3 * k) by omega,
                         show 3 * k + q < 9 * k + 1 by omega, ↓reduceIte]
              rw [show 3 * k + q - 3 * k = q by omega, hqj]; omega

/-- Exact closed form of every even-indexed prefix sum `P(2r)` of `piKiller k`:
    - `r ≤ 3k`: `r * (12k + 1)`
    - `3k ≤ r ≤ 9k + 1`: `(3 * r - 6 * k) * (12k + 1)`
    - `9k + 1 ≤ r ≤ 12k + 1`: `(r + 12 * k + 2) * (12k + 1)`. -/
theorem piKiller_prefix_even (k r : Nat) (hr : r ≤ 12 * k + 1) :
    rangeSum (piKiller k) 0 (2 * r) =
      (if r ≤ 3 * k then r
       else if r ≤ 9 * k + 1 then 3 * r - 6 * k
       else r + 12 * k + 2) * (12 * k + 1) := by
  induction r with
  | zero => simp [rangeSum]
  | succ r ih =>
    have hstep : rangeSum (piKiller k) 0 (2 * (r + 1)) =
        rangeSum (piKiller k) 0 (2 * r) + (piKiller k (2 * r) + piKiller k (2 * r + 1)) := by
      have e : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
      rw [e]; simp only [rangeSum, Nat.zero_add]; omega
    have hpair : piKiller k (2 * r) + piKiller k (2 * r + 1) =
        if r < 3 * k then 12 * k + 1
        else if r < 9 * k + 1 then 3 * (12 * k + 1)
        else 12 * k + 1 := by
      unfold piKiller piKillerA piKillerB
      simp only [show (2 * r) % 2 = 0 by omega, show (2 * r) / 2 = r by omega,
                 show ¬ (2 * r + 1) % 2 = 0 by omega, show (2 * r + 1) / 2 = r by omega, ↓reduceIte]
      by_cases h1 : r < 3 * k
      · simp only [h1, ↓reduceIte]; omega
      · by_cases h2 : r < 9 * k + 1
        · simp only [h1, h2, ↓reduceIte]
          have := piKillerMidJ_bounds k (r - 3 * k) (by omega); omega
        · simp only [h1, h2, ↓reduceIte]; omega
    rw [hstep, ih (by omega), hpair]
    by_cases h1 : r < 3 * k
    · simp only [h1, show r ≤ 3 * k by omega, show r + 1 ≤ 3 * k by omega, ↓reduceIte]
      rw [Nat.add_mul, Nat.one_mul]
    · by_cases h2 : r < 9 * k + 1
      · simp only [h1, h2, show ¬ (r + 1 ≤ 3 * k) by omega, show r + 1 ≤ 9 * k + 1 by omega, ↓reduceIte]
        by_cases he : r = 3 * k
        · subst he; simp only [Nat.le_refl, ↓reduceIte]
          have e1 : 3 * (3 * k + 1) - 6 * k = 3 * k + 3 := by omega
          rw [e1, Nat.add_mul]
        · simp only [show ¬ (r ≤ 3 * k) by omega, show r ≤ 9 * k + 1 by omega, ↓reduceIte]
          have e1 : 3 * (r + 1) - 6 * k = (3 * r - 6 * k) + 3 := by omega
          rw [e1, Nat.add_mul]
      · simp only [h1, h2, show ¬ (r ≤ 3 * k) by omega, show ¬ (r + 1 ≤ 3 * k) by omega,
                   show ¬ (r + 1 ≤ 9 * k + 1) by omega, ↓reduceIte]
        by_cases he : r = 9 * k + 1
        · subst he; simp only [Nat.le_refl, ↓reduceIte]
          have hsum : (3 * (9 * k + 1) - 6 * k) + 1 = 9 * k + 1 + 1 + 12 * k + 2 := by omega
          rw [← hsum, Nat.add_mul, Nat.one_mul]
        · simp only [show ¬ (r ≤ 9 * k + 1) by omega, ↓reduceIte]
          have hsum : (r + 12 * k + 2) + 1 = r + 1 + 12 * k + 2 := by omega
          conv => rhs; rw [← hsum, Nat.add_mul, Nat.one_mul]

/-- Exact parity-defect lower bound for `piKiller k` (`k ≥ 1`):
    for BOTH `c = 0` and `c = 1`, `parityDefect (24 * k + 2) c (piKiller k) ≥ 2 * k`,
    hence `24 * k + 2 < 500 * parityDefect (24 * k + 2) c (piKiller k)`. -/
theorem piKiller_parityDefect_ge (k : Nat) (hk : 1 ≤ k) :
    ∀ c, c < 2 → 24 * k + 2 < 500 * parityDefect (24 * k + 2) c (piKiller k) := by
  -- Helper: pair contribution `f(2r) + f(2r+1) = 1` whenever the unique even element in pair `r`
  -- sits at prefix parity `c`!
  let f : Nat → Nat → Nat := fun c i =>
    if piKiller k i % 2 = 0 ∧ rangeSum (piKiller k) 0 i % 2 = c then 1 else 0
  have hsum_pairs : ∀ c m, E34OE.sumTo (f c) (2 * m) = E34OE.sumTo (fun r => f c (2 * r) + f c (2 * r + 1)) m := by
    intro c m; induction m with
    | zero => rfl
    | succ m ih =>
      have e : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [e]; simp only [E34OE.sumTo, ih]; omega
  -- Clean exact unified pair lemma: if A + B is odd, then pair r contributes 1 to class `c`
  -- IFF `(P(2r) + A(r)) % 2 = c`!
  have hpair_exact : ∀ r c, r < 12 * k + 1 → c < 2 →
      (rangeSum (piKiller k) 0 (2 * r) + piKillerA k r) % 2 = c →
      f c (2 * r) + f c (2 * r + 1) = 1 := by
    intro r c hr hc hpar
    have hAB_odd : (piKillerA k r + piKillerB k r) % 2 = 1 := by
      unfold piKillerA piKillerB
      by_cases h1 : r < 3 * k
      · simp only [h1, ↓reduceIte]; omega
      · by_cases h2 : r < 9 * k + 1
        · simp only [h1, h2, ↓reduceIte]
          have := piKillerMidJ_bounds k (r - 3 * k) (by omega); omega
        · simp only [h1, h2, ↓reduceIte]; omega
    have hA : piKiller k (2 * r) = piKillerA k r := by
      unfold piKiller; simp only [show (2 * r) % 2 = 0 by omega, show (2 * r) / 2 = r by omega, ↓reduceIte]
    have hB : piKiller k (2 * r + 1) = piKillerB k r := by
      unfold piKiller; simp only [show ¬ (2 * r + 1) % 2 = 0 by omega, show (2 * r + 1) / 2 = r by omega, ↓reduceIte]
    have hP1 : rangeSum (piKiller k) 0 (2 * r + 1) = rangeSum (piKiller k) 0 (2 * r) + piKillerA k r := by
      simp only [rangeSum, Nat.zero_add, hA]
    dsimp [f]; rw [hA, hB, hP1]
    by_cases hAe : piKillerA k r % 2 = 0
    · have hP0 : rangeSum (piKiller k) 0 (2 * r) % 2 = c := by omega
      have hBo : ¬ piKillerB k r % 2 = 0 := by omega
      simp only [hAe, hP0, hBo, and_self, false_and, ↓reduceIte]
    · have hBe : piKillerB k r % 2 = 0 := by omega
      simp only [hAe, hBe, hpar, and_self, false_and, ↓reduceIte]
  have hge_sub : ∀ c (lo len : Nat), lo + len ≤ 12 * k + 1 →
      (∀ t, t < len → (rangeSum (piKiller k) 0 (2 * (lo + t)) + piKillerA k (lo + t)) % 2 = c) →
      c < 2 → len ≤ parityDefect (24 * k + 2) c (piKiller k) := by
    intro c lo len hfit hall hc
    have hdef : parityDefect (24 * k + 2) c (piKiller k) = E34OE.sumTo (f c) (2 * (12 * k + 1)) := by
      unfold parityDefect; rw [show 24 * k + 2 = 2 * (12 * k + 1) by omega]
    rw [hdef, hsum_pairs]
    have hstep : ∀ m, m ≤ 12 * k + 1 →
        (if m ≤ lo then 0 else if m ≤ lo + len then m - lo else len) ≤
        E34OE.sumTo (fun r => f c (2 * r) + f c (2 * r + 1)) m := by
      intro m; induction m with
      | zero => intro _; simp [E34OE.sumTo]
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        simp only [E34OE.sumTo]
        by_cases hlo : m < lo
        · simp only [show m + 1 ≤ lo by omega, ↓reduceIte]; omega
        · by_cases hhi : m < lo + len
          · have h1 := hpair_exact m c (by omega) hc (by
              have := hall (m - lo) (by omega)
              rwa [show lo + (m - lo) = m by omega] at this)
            simp only [show ¬ (m + 1 ≤ lo) by omega, show m + 1 ≤ lo + len by omega, ↓reduceIte]
            by_cases he : m = lo
            · subst he; simp only [Nat.le_refl, ↓reduceIte] at hprev; omega
            · simp only [show ¬ (m ≤ lo) by omega, show m ≤ lo + len by omega, ↓reduceIte] at hprev; omega
          · simp only [show ¬ (m + 1 ≤ lo) by omega, show ¬ (m + 1 ≤ lo + len) by omega, ↓reduceIte]
            by_cases he : m = lo + len
            · subst he
              by_cases hlen0 : len = 0
              · subst hlen0; omega
              · simp only [show ¬ (lo + len ≤ lo) by omega, Nat.le_refl, ↓reduceIte] at hprev; omega
            · simp only [show ¬ (m ≤ lo) by omega, show ¬ (m ≤ lo + len) by omega, ↓reduceIte] at hprev; omega
    have h := hstep (12 * k + 1) (Nat.le_refl _)
    by_cases h0 : 12 * k + 1 ≤ lo
    · omega
    · by_cases h1 : 12 * k + 1 ≤ lo + len
      · simp only [h0, h1, ↓reduceIte] at h; omega
      · simp only [h0, h1, ↓reduceIte] at h; exact h
  -- Evaluate (P(2r) + A(r)) % 2 on L (gives 1 for ALL k), R (gives k % 2), M_c0 (gives (k+1) % 2)!
  have hL_par : ∀ t, t < 3 * k → (rangeSum (piKiller k) 0 (2 * (0 + t)) + piKillerA k (0 + t)) % 2 = 1 := by
    intro t ht; simp only [Nat.zero_add]
    rw [piKiller_prefix_even k t (by omega)]
    simp only [show t ≤ 3 * k by omega, ↓reduceIte]
    unfold piKillerA; simp only [ht, ↓reduceIte]
    have hm : (t * (12 * k + 1)) % 2 = t % 2 := by rw [Nat.mul_mod]; simp [Nat.add_mod, Nat.mul_mod]
    omega
  have hR_par : ∀ t, t < 3 * k → (rangeSum (piKiller k) 0 (2 * ((9 * k + 1) + t)) + piKillerA k ((9 * k + 1) + t)) % 2 = k % 2 := by
    intro t ht
    rw [piKiller_prefix_even k (9 * k + 1 + t) (by omega)]
    unfold piKillerA
    simp only [show ¬ (9 * k + 1 + t < 3 * k) by omega, show ¬ (9 * k + 1 + t < 9 * k + 1) by omega,
               show ¬ (9 * k + 1 + t ≤ 3 * k) by omega, ↓reduceIte]
    by_cases ht0 : t = 0
    · subst ht0; simp only [Nat.add_zero, Nat.le_refl, ↓reduceIte]
      have hm : ((3 * (9 * k + 1) - 6 * k) * (12 * k + 1)) % 2 = (21 * k + 3) % 2 := by
        rw [show 3 * (9 * k + 1) - 6 * k = 21 * k + 3 by omega, Nat.mul_mod]; simp [Nat.add_mod, Nat.mul_mod]
      omega
    · simp only [show ¬ (9 * k + 1 + t ≤ 9 * k + 1) by omega, ↓reduceIte]
      have hm : ((9 * k + 1 + t + 12 * k + 2) * (12 * k + 1)) % 2 = (21 * k + 3 + t) % 2 := by
        rw [show 9 * k + 1 + t + 12 * k + 2 = 21 * k + 3 + t by omega, Nat.mul_mod]; simp [Nat.add_mod, Nat.mul_mod]
      omega
  have hM0_par : ∀ t, t < 2 * k + 1 → (rangeSum (piKiller k) 0 (2 * (3 * k + t)) + piKillerA k (3 * k + t)) % 2 = (k + 1) % 2 := by
    intro t ht
    rw [piKiller_prefix_even k (3 * k + t) (by omega)]
    unfold piKillerA piKillerMidJ
    simp only [show ¬ (3 * k + t < 3 * k) by omega, show 3 * k + t < 9 * k + 1 by omega,
               show 3 * k + t - 3 * k = t by omega, ht, ↓reduceIte]
    by_cases ht0 : t = 0
    · subst ht0; simp only [Nat.add_zero, Nat.le_refl, ↓reduceIte]
      have hm : (3 * k * (12 * k + 1)) % 2 = (3 * k) % 2 := by rw [Nat.mul_mod]; simp [Nat.add_mod, Nat.mul_mod]
      omega
    · simp only [show ¬ (3 * k + t ≤ 3 * k) by omega, show 3 * k + t ≤ 9 * k + 1 by omega, ↓reduceIte]
      have hm : ((3 * (3 * k + t) - 6 * k) * (12 * k + 1)) % 2 = (3 * k + 3 * t) % 2 := by
        rw [show 3 * (3 * k + t) - 6 * k = 3 * k + 3 * t by omega, Nat.mul_mod]; simp [Nat.add_mod, Nat.mul_mod]
      omega
  intro c hc
  have h1 : 3 * k ≤ parityDefect (24 * k + 2) 1 (piKiller k) := hge_sub 1 0 (3 * k) (by omega) hL_par (by decide)
  rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
  · have h0 : 3 * k ≤ parityDefect (24 * k + 2) 0 (piKiller k) :=
      hge_sub 0 (9 * k + 1) (3 * k) (by omega) (fun t ht => by rw [hR_par t ht, hk0]) (by decide)
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> omega
  · have h0 : 2 * k + 1 ≤ parityDefect (24 * k + 2) 0 (piKiller k) :=
      hge_sub 0 (3 * k) (2 * k + 1) (by omega) (fun t ht => by rw [hM0_par t ht]; omega) (by decide)
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> omega

/-! ## Counterexample 5: Gap-Blind Mod-15 Direct-Sum Cantor Tiling (`I(P) = 0` Identically!) -/

/-- **Gap-Blind Direct-Sum Counterexample (`gap_blind_mod15_I_zero`):**
    Because `{0, 1} - {0, 1} ∪ {5, 8} - {5, 8} = {0, 1, 3, 12, 14} (mod 15)` is 100% DISJOINT
    from `{0, 1} - {5, 8} ∪ {5, 8} - {0, 1} = {4, 5, 7, 8, 10, 11} (mod 15)`, **ANY** strictly
    increasing integer prefix walk `P : Nat → Nat` with `P(2r) % 15 ∈ {0, 1}` and
    `P(2r+1) % 15 ∈ {5, 8}` has ZERO odd-length / even-length overlap (`P(j₁) - P(i₁) ≠ P(j₂) - P(i₂)`
    whenever `j₁ - i₁` is odd and `j₂ - i₂` is even), even though BOTH residue pairs `{0, 1}` and
    `{5, 8}` contain even AND odd integers (so arbitrary macroscopic curvature AND arbitrary
    `parityDefect ≈ n/4` are simultaneously achievable when the bijection `ΔP = {1..n}` is dropped!). -/
theorem gap_blind_mod15_I_zero (P : Nat → Nat)
    (heven : ∀ k, k % 2 = 0 → P k % 15 = 0 ∨ P k % 15 = 1)
    (hodd : ∀ k, k % 2 = 1 → P k % 15 = 5 ∨ P k % 15 = 8)
    (i1 j1 i2 j2 : Nat) (h1 : i1 < j1) (h2 : i2 < j2)
    (hP1 : P i1 ≤ P j1) (hP2 : P i2 ≤ P j2)
    (ho : (j1 - i1) % 2 = 1) (he : (j2 - i2) % 2 = 0) :
    P j1 - P i1 ≠ P j2 - P i2 := by
  intro heq
  have hmod : (P j1 + P i2) % 15 = (P j2 + P i1) % 15 := by
    have : P j1 + P i2 = P j2 + P i1 := by omega
    rw [this]
  rcases Nat.mod_two_eq_zero_or_one i1 with hi1 | hi1 <;>
  rcases Nat.mod_two_eq_zero_or_one i2 with hi2 | hi2
  · have hj1 : j1 % 2 = 1 := by omega
    have hj2 : j2 % 2 = 0 := by omega
    rcases heven i1 hi1 with a1 | a1 <;> rcases hodd j1 hj1 with b1 | b1 <;>
    rcases heven i2 hi2 with a2 | a2 <;> rcases heven j2 hj2 with b2 | b2 <;> omega
  · have hj1 : j1 % 2 = 1 := by omega
    have hj2 : j2 % 2 = 1 := by omega
    rcases heven i1 hi1 with a1 | a1 <;> rcases hodd j1 hj1 with b1 | b1 <;>
    rcases hodd i2 hi2 with a2 | a2 <;> rcases hodd j2 hj2 with b2 | b2 <;> omega
  · have hj1 : j1 % 2 = 0 := by omega
    have hj2 : j2 % 2 = 0 := by omega
    rcases hodd i1 hi1 with a1 | a1 <;> rcases heven j1 hj1 with b1 | b1 <;>
    rcases heven i2 hi2 with a2 | a2 <;> rcases heven j2 hj2 with b2 | b2 <;> omega
  · have hj1 : j1 % 2 = 0 := by omega
    have hj2 : j2 % 2 = 1 := by omega
    rcases hodd i1 hi1 with a1 | a1 <;> rcases heven j1 hj1 with b1 | b1 <;>
    rcases hodd i2 hi2 with a2 | a2 <;> rcases hodd j2 hj2 with b2 | b2 <;> omega


/-- Exact `O(n)` upper bound on distinct even-length run sums of `piKiller k`:
    every even-length run sum lies in `1` arithmetic progression mod `12k + 1` (even-indexed starts)
    or at most `16` arithmetic progressions mod `12k + 2` (odd-indexed starts, since `P(2r+1) mod (12k+2)`
    takes ONLY the 4 residues `{1, 3k - 1, 9k + 1, 9k + 2}`!), yielding
    `|(evenLenRuns (24*k+2) (piKiller k)).eraseDups| ≤ 17 * (24*k + 4)`. -/
theorem piKiller_evenLen_linear (k : Nat) (hk : 1 ≤ k) :
    (evenLenRuns (24 * k + 2) (piKiller k)).eraseDups.length ≤ 17 * (24 * k + 4) := by
  let M1 := 12 * k + 1
  let M2 := 12 * k + 2
  let rems : List Nat := [1, 3 * k - 1, 9 * k + 1, 9 * k + 2]
  let diffRems : List Nat := rems.flatMap fun a => rems.map fun b => (a + M2 - b) % M2
  let U0 : List Nat := (List.range (24 * k + 4)).map fun q => q * M1
  let U1 : List Nat := diffRems.flatMap fun rem => (List.range (24 * k + 4)).map fun q => q * M2 + rem
  let U : List Nat := U0 ++ U1
  have hU_len : U.length = 17 * (24 * k + 4) := by
    dsimp [U, U0, U1, diffRems, rems]
    simp [List.length_append, List.length_map, List.length_range]
    omega
  have hP_odd_rem : ∀ r, r < 12 * k + 1 →
      rangeSum (piKiller k) 0 (2 * r + 1) % M2 ∈ rems := by
    intro r hr
    have hP1 : rangeSum (piKiller k) 0 (2 * r + 1) =
        rangeSum (piKiller k) 0 (2 * r) + piKillerA k r := by
      have hA : piKiller k (2 * r) = piKillerA k r := by
        unfold piKiller; simp only [show (2 * r) % 2 = 0 by omega, show (2 * r) / 2 = r by omega, ↓reduceIte]
      simp only [rangeSum, Nat.zero_add, hA]
    rw [hP1, piKiller_prefix_even k r (by omega)]
    unfold piKillerA piKillerMidJ
    dsimp [rems, M2]
    by_cases hL : r < 3 * k
    · simp only [hL, show r ≤ 3 * k by omega, ↓reduceIte]
      have e : r * (12 * k + 1) + (r + 1) = (12 * k + 2) * r + 1 := by grind
      rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; simp
    · by_cases hM : r < 9 * k + 1
      · have hev : (if r ≤ 3 * k then r else if r ≤ 9 * k + 1 then 3 * r - 6 * k else r + 12 * k + 2) = 3 * r - 6 * k := by
          by_cases h3 : r = 3 * k
          · subst h3; simp; omega
          · simp only [show ¬ r ≤ 3 * k by omega, show r ≤ 9 * k + 1 by omega, ↓reduceIte]
        rw [hev]
        simp only [hL, hM, ↓reduceIte]
        by_cases hM0 : r - 3 * k < 2 * k + 1
        · simp only [hM0, ↓reduceIte]
          have e : (3 * r - 6 * k) * (12 * k + 1) + (12 * k + 1 + 3 * (r - 3 * k)) =
              (12 * k + 2) * (3 * r - 6 * k) + (9 * k + 1) := by
            have hI : (((3 * r - 6 * k : Nat) : Int)) * (12 * (k : Int) + 1) +
                (12 * (k : Int) + 1 + 3 * (((r - 3 * k : Nat) : Int))) =
                (12 * (k : Int) + 2) * (((3 * r - 6 * k : Nat) : Int)) + (9 * (k : Int) + 1) := by
              have e1 : ((3 * r - 6 * k : Nat) : Int) = 3 * (r : Int) - 6 * (k : Int) := by omega
              have e2 : ((r - 3 * k : Nat) : Int) = (r : Int) - 3 * (k : Int) := by omega
              rw [e1, e2]; grind
            exact Int.ofNat.inj (show (((3 * r - 6 * k) * (12 * k + 1) + (12 * k + 1 + 3 * (r - 3 * k)) : Nat) : Int) =
              (((12 * k + 2) * (3 * r - 6 * k) + (9 * k + 1) : Nat) : Int) by
              simp only [Int.natCast_add, Int.natCast_mul]; exact hI)
          rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; simp
        · by_cases hM1 : r - 3 * k < 4 * k + 1
          · simp only [hM0, hM1, ↓reduceIte]
            have e : (3 * r - 6 * k) * (12 * k + 1) + (12 * k + 1 + (3 * (r - 3 * k - (2 * k + 1)) + 1)) =
                (12 * k + 2) * (3 * r - 6 * k) + (3 * k - 1) := by
              have hI : (((3 * r - 6 * k : Nat) : Int)) * (12 * (k : Int) + 1) +
                  (12 * (k : Int) + 1 + (3 * (((r - 3 * k - (2 * k + 1) : Nat) : Int)) + 1)) =
                  (12 * (k : Int) + 2) * (((3 * r - 6 * k : Nat) : Int)) + (((3 * k - 1 : Nat) : Int)) := by
                have e1 : ((3 * r - 6 * k : Nat) : Int) = 3 * (r : Int) - 6 * (k : Int) := by omega
                have e2 : ((r - 3 * k - (2 * k + 1) : Nat) : Int) = (r : Int) - 5 * (k : Int) - 1 := by omega
                have e3 : ((3 * k - 1 : Nat) : Int) = 3 * (k : Int) - 1 := by omega
                rw [e1, e2, e3]; grind
              exact Int.ofNat.inj (show (((3 * r - 6 * k) * (12 * k + 1) + (12 * k + 1 + (3 * (r - 3 * k - (2 * k + 1)) + 1)) : Nat) : Int) =
                (((12 * k + 2) * (3 * r - 6 * k) + (3 * k - 1) : Nat) : Int) by
                simp only [Int.natCast_add, Int.natCast_mul]; exact hI)
            rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; simp
          · simp only [hM0, hM1, ↓reduceIte]
            have e : (3 * r - 6 * k) * (12 * k + 1) + (12 * k + 1 + (3 * (r - 3 * k - (4 * k + 1)) + 2)) =
                (12 * k + 2) * (3 * r - 6 * k - 1) + (9 * k + 2) := by
              have hI : (((3 * r - 6 * k : Nat) : Int)) * (12 * (k : Int) + 1) +
                  (12 * (k : Int) + 1 + (3 * (((r - 3 * k - (4 * k + 1) : Nat) : Int)) + 2)) =
                  (12 * (k : Int) + 2) * (((3 * r - 6 * k - 1 : Nat) : Int)) + (9 * (k : Int) + 2) := by
                have e1 : ((3 * r - 6 * k : Nat) : Int) = 3 * (r : Int) - 6 * (k : Int) := by omega
                have e2 : ((r - 3 * k - (4 * k + 1) : Nat) : Int) = (r : Int) - 7 * (k : Int) - 1 := by omega
                have e3 : ((3 * r - 6 * k - 1 : Nat) : Int) = 3 * (r : Int) - 6 * (k : Int) - 1 := by omega
                rw [e1, e2, e3]; grind
              exact Int.ofNat.inj (show (((3 * r - 6 * k) * (12 * k + 1) + (12 * k + 1 + (3 * (r - 3 * k - (4 * k + 1)) + 2)) : Nat) : Int) =
                (((12 * k + 2) * (3 * r - 6 * k - 1) + (9 * k + 2) : Nat) : Int) by
                simp only [Int.natCast_add, Int.natCast_mul]; exact hI)
            rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; simp
      · have hev : (if r ≤ 3 * k then r else if r ≤ 9 * k + 1 then 3 * r - 6 * k else r + 12 * k + 2) = r + 12 * k + 2 := by
          by_cases h9 : r = 9 * k + 1
          · subst h9; simp only [show ¬ (9 * k + 1 ≤ 3 * k) by omega, Nat.le_refl, ↓reduceIte]; omega
          · simp only [show ¬ r ≤ 3 * k by omega, show ¬ r ≤ 9 * k + 1 by omega, ↓reduceIte]
        rw [hev]
        simp only [hL, hM, ↓reduceIte]
        have e : (r + 12 * k + 2) * (12 * k + 1) + (6 * k + 1 + (r - (9 * k + 1))) =
            (12 * k + 2) * (r + 12 * k) + (9 * k + 2) := by
          have hI : (((r + 12 * k + 2 : Nat) : Int)) * (12 * (k : Int) + 1) +
              (6 * (k : Int) + 1 + (((r - (9 * k + 1) : Nat) : Int))) =
              (12 * (k : Int) + 2) * (((r + 12 * k : Nat) : Int)) + (9 * (k : Int) + 2) := by
            have e1 : ((r - (9 * k + 1) : Nat) : Int) = (r : Int) - 9 * (k : Int) - 1 := by omega
            rw [e1]; simp only [Int.natCast_add, Int.natCast_mul]; grind
          exact Int.ofNat.inj (show (((r + 12 * k + 2) * (12 * k + 1) + (6 * k + 1 + (r - (9 * k + 1))) : Nat) : Int) =
            (((12 * k + 2) * (r + 12 * k) + (9 * k + 2) : Nat) : Int) by
            simp only [Int.natCast_add, Int.natCast_mul]; exact hI)
        rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; simp
  have hP_mono : ∀ a b, a ≤ b → rangeSum (piKiller k) 0 a ≤ rangeSum (piKiller k) 0 b := by
    intro a b hab
    have hgen : ∀ d, rangeSum (piKiller k) 0 a ≤ rangeSum (piKiller k) 0 (a + d) := by
      intro d; induction d with
      | zero => exact Nat.le_refl _
      | succ d ih =>
        rw [← Nat.add_assoc]
        simp only [rangeSum]; omega
    have h := hgen (b - a); rwa [Nat.add_sub_of_le hab] at h
  have hT_eq : rangeSum (piKiller k) 0 (24 * k + 2) = (24 * k + 3) * M1 := by
    have h := piKiller_prefix_even k (12 * k + 1) (Nat.le_refl _)
    simp only [show ¬ (12 * k + 1 ≤ 3 * k) by omega, show ¬ (12 * k + 1 ≤ 9 * k + 1) by omega, ↓reduceIte] at h
    rw [show 2 * (12 * k + 1) = 24 * k + 2 by omega] at h
    dsimp [M1]; rw [h]; congr 1; omega
  have hsub : ∀ s ∈ (evenLenRuns (24 * k + 2) (piKiller k)).eraseDups, s ∈ U := by
    intro s hs
    have hm := List.mem_eraseDups.mp hs
    unfold evenLenRuns at hm
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq] at hm
    obtain ⟨u, hu, d, ⟨hd, hpar⟩, rfl⟩ := hm
    have hseg := E34OE.seg_eq (piKiller k) u d
    have hle_T : segSum (piKiller k) u (u + d) ≤ (24 * k + 3) * M1 := by
      have h1 := hP_mono (u + (d + 1)) (24 * k + 2) (by omega)
      omega
    rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1
    · rw [List.mem_append]; left
      dsimp [U0]; rw [List.mem_map]
      let r1 := u / 2
      let r2 := (u + d + 1) / 2
      have hr2_le : r2 ≤ 12 * k + 1 := by dsimp [r2]; omega
      have h1 := piKiller_prefix_even k r1 (by omega)
      have h2 := piKiller_prefix_even k r2 hr2_le
      rw [show 2 * r1 = u by omega] at h1
      rw [show 2 * r2 = u + (d + 1) by omega] at h2
      let c1 := if r1 ≤ 3 * k then r1 else if r1 ≤ 9 * k + 1 then 3 * r1 - 6 * k else r1 + 12 * k + 2
      let c2 := if r2 ≤ 3 * k then r2 else if r2 ≤ 9 * k + 1 then 3 * r2 - 6 * k else r2 + 12 * k + 2
      have hc12 : c1 ≤ c2 := by
        dsimp [c1, c2]
        by_cases h1a : r1 ≤ 3 * k <;> by_cases h1b : r1 ≤ 9 * k + 1 <;>
        by_cases h2a : r2 ≤ 3 * k <;> by_cases h2b : r2 ≤ 9 * k + 1 <;>
        simp only [h1a, h1b, h2a, h2b, ↓reduceIte] <;> omega
      have hcdiff : c2 - c1 < 24 * k + 4 := by
        dsimp [c1, c2]
        by_cases h1a : r1 ≤ 3 * k <;> by_cases h1b : r1 ≤ 9 * k + 1 <;>
        by_cases h2a : r2 ≤ 3 * k <;> by_cases h2b : r2 ≤ 9 * k + 1 <;>
        simp only [h1a, h1b, h2a, h2b, ↓reduceIte] <;> omega
      refine ⟨c2 - c1, List.mem_range.mpr hcdiff, ?_⟩
      change (c2 - c1) * M1 = segSum (piKiller k) u (u + d)
      have hmul : (c2 - c1) * M1 + c1 * M1 = c2 * M1 := by rw [← Nat.add_mul, Nat.sub_add_cancel hc12]
      dsimp [M1, c1, c2] at hmul ⊢
      omega
    · rw [List.mem_append]; right
      dsimp [U1]; simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      let r1 := u / 2
      let r2 := (u + d + 1) / 2
      have er1 : 2 * r1 + 1 = u := by omega
      have er2 : 2 * r2 + 1 = u + (d + 1) := by omega
      have hr1_mem := hP_odd_rem r1 (by omega)
      have hr2_mem := hP_odd_rem r2 (by omega)
      rw [er1] at hr1_mem; rw [er2] at hr2_mem
      let s0 := segSum (piKiller k) u (u + d)
      have hP12 : rangeSum (piKiller k) 0 u ≤ rangeSum (piKiller k) 0 (u + (d + 1)) :=
        hP_mono u (u + (d + 1)) (by omega)
      have hadd_P : s0 + rangeSum (piKiller k) 0 u = rangeSum (piKiller k) 0 (u + (d + 1)) := by
        dsimp [s0]; omega
      have hrem_eq : s0 % M2 = (rangeSum (piKiller k) 0 (u + (d + 1)) % M2 + M2 - rangeSum (piKiller k) 0 u % M2) % M2 := by
        have hM2_pos : 0 < M2 := by dsimp [M2]; omega
        have h1 : (s0 + rangeSum (piKiller k) 0 u) % M2 = rangeSum (piKiller k) 0 (u + (d + 1)) % M2 := by rw [hadd_P]
        have h2 := Nat.mod_lt (rangeSum (piKiller k) 0 u) hM2_pos
        have h3 := Nat.mod_lt (rangeSum (piKiller k) 0 (u + (d + 1))) hM2_pos
        have h4 := Nat.mod_lt s0 hM2_pos
        have h5 : (s0 % M2 + rangeSum (piKiller k) 0 u % M2) % M2 = rangeSum (piKiller k) 0 (u + (d + 1)) % M2 := by
          rw [← Nat.add_mod, h1]
        by_cases hsum : s0 % M2 + rangeSum (piKiller k) 0 u % M2 < M2
        · rw [Nat.mod_eq_of_lt hsum] at h5
          have e : rangeSum (piKiller k) 0 (u + (d + 1)) % M2 + M2 - rangeSum (piKiller k) 0 u % M2 = s0 % M2 + M2 := by omega
          rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt h4]
        · have hlt2 : s0 % M2 + rangeSum (piKiller k) 0 u % M2 - M2 < M2 := by omega
          have heq : (s0 % M2 + rangeSum (piKiller k) 0 u % M2) % M2 = s0 % M2 + rangeSum (piKiller k) 0 u % M2 - M2 := by
            have e : s0 % M2 + rangeSum (piKiller k) 0 u % M2 = (s0 % M2 + rangeSum (piKiller k) 0 u % M2 - M2) + M2 := by omega
            conv => lhs; rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
          rw [heq] at h5
          have e : rangeSum (piKiller k) 0 (u + (d + 1)) % M2 + M2 - rangeSum (piKiller k) 0 u % M2 = s0 % M2 := by omega
          rw [e, Nat.mod_eq_of_lt h4]
      have hq_lt : s0 / M2 < 24 * k + 4 := by
        have hlt : s0 < (24 * k + 4) * M2 := by
          have : (24 * k + 3) * M1 < (24 * k + 4) * M2 := by
            dsimp [M1, M2]
            exact Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
          omega
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
      refine ⟨s0 % M2, ?_, s0 / M2, hq_lt, ?_⟩
      · dsimp [diffRems]; rw [List.mem_flatMap]
        refine ⟨rangeSum (piKiller k) 0 (u + (d + 1)) % M2, hr2_mem, ?_⟩
        rw [List.mem_map]
        exact ⟨rangeSum (piKiller k) 0 u % M2, hr1_mem, hrem_eq.symm⟩
      · have hdm := Nat.div_add_mod s0 M2
        rw [Nat.mul_comm] at hdm; exact hdm
  have hle := E34OE.length_le_of_nodup_subset (E34OE.nodup_eraseDups _) hsub
  omega

/-! ### Certifying `CurvedMacroShape (24*k+2) (piKiller k)` for all `k ≥ 10000` -/

private theorem pk_q_sq_nonneg (x : Q) : Q.zero ≤q x * x := by
  simp only [Q.zero, Q.ofInt, Q.mul_def, Q.mul, Q.le]
  have h1 : 0 ≤ x.p * x.p := by
    by_cases h : 0 ≤ x.p
    · exact Int.mul_nonneg h h
    · have : (-x.p) * (-x.p) = x.p * x.p := Int.neg_mul_neg x.p x.p
      rw [← this]; exact Int.mul_nonneg (by omega) (by omega)
  omega

private theorem pk_q_le_of_sub_nonneg {a b : Q} (h : Q.zero ≤q b - a) : a ≤q b := by
  simp only [Q.zero, Q.ofInt, Q.sub_def, Q.sub, Q.add, Q.neg, Q.le, Int.neg_mul] at h ⊢; omega

private theorem pk_q_mul_cancel_left {c a b : Q} (hc : 0 < c.p) (h : c * a ≤q c * b) : a ≤q b := by
  simp only [Q.mul_def, Q.mul, Q.le] at h ⊢
  have hcq : (0 : Int) < (c.q : Int) := Q.q_pos_int c
  have hpos : (0 : Int) < c.p * (c.q : Int) := Int.mul_pos hc hcq
  have hL : (c.p * a.p) * ((c.q * b.q : Nat) : Int) = (c.p * (c.q : Int)) * (a.p * (b.q : Int)) := by
    simp only [Int.natCast_mul]; grind
  have hR : (c.p * b.p) * ((c.q * a.q : Nat) : Int) = (c.p * (c.q : Int)) * (b.p * (a.q : Int)) := by
    simp only [Int.natCast_mul]; grind
  rw [hL, hR] at h
  have hsub : 0 ≤ (c.p * (c.q : Int)) * (b.p * (a.q : Int) - a.p * (b.q : Int)) := by grind
  exact Classical.byContradiction fun hlt => by
    have hneg : b.p * (a.q : Int) - a.p * (b.q : Int) < 0 := by omega
    have := Int.mul_neg_of_pos_of_neg hpos hneg
    omega

private theorem pk_qc_abs_im_le (X : QC) (e : Q) (he : Q.zero ≤q e) (h : normSq X ≤q e * e) :
    Q.abs X.im ≤q e := by
  have him : X.im * X.im ≤q e * e :=
    Q.le_trans (Q.le_of_eq_of_le (Q.zero_add _).symm (Q.add_le_add (pk_q_sq_nonneg X.re) (Q.le_refl _))) h
  have hsq : Q.abs X.im * Q.abs X.im ≤q e * e := by
    have h1 : Q.abs X.im * Q.abs X.im ≈ X.im * X.im := by
      simp only [Q.abs, Q.mul_def, Q.mul, Q.eq]
      change ((X.im.p.natAbs : Nat) : Int) * ((X.im.p.natAbs : Nat) : Int) * _ = _
      by_cases h0 : 0 ≤ X.im.p
      · rw [Int.ofNat_natAbs_of_nonneg h0]
      · rw [Int.ofNat_natAbs_of_nonpos (by omega), Int.neg_mul_neg]
    exact Q.le_of_eq_of_le h1 him
  have h0 : Q.zero ≤q e - Q.abs X.im := by
    have hfac : (e + Q.abs X.im) * (e - Q.abs X.im) ≈ e * e - Q.abs X.im * Q.abs X.im := by
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.add, Q.sub, Q.mul, Q.neg, Q.eq, Int.natCast_mul]; grind
    have hnn : Q.zero ≤q (e + Q.abs X.im) * (e - Q.abs X.im) :=
      Q.le_of_le_of_eq (by
        have h1 := Q.sub_le_sub hsq (Q.le_refl (Q.abs X.im * Q.abs X.im))
        exact Q.le_of_eq_of_le (Q.sub_self _).symm h1) hfac.symm
    by_cases hpos : 0 < (e + Q.abs X.im).p
    · exact pk_q_mul_cancel_left hpos (Q.le_of_eq_of_le (Q.mul_zero (e + Q.abs X.im)) hnn)
    · have ha : Q.zero ≤q Q.abs X.im := Q.abs_nonneg X.im
      simp only [Q.zero, Q.ofInt, Q.add_def, Q.add, Q.le] at he ha hpos ⊢
      have heq := Q.q_pos_int e; have haq := Q.q_pos_int (Q.abs X.im)
      have h1 : 0 ≤ e.p := by omega
      have h2 : 0 ≤ (Q.abs X.im).p := by omega
      have : e.p = 0 ∧ (Q.abs X.im).p = 0 := by
        have h3 := Int.mul_nonneg h1 (by omega : (0 : Int) ≤ (Q.abs X.im).q)
        have h4 := Int.mul_nonneg h2 (by omega : (0 : Int) ≤ e.q)
        have he0 : e.p * ((Q.abs X.im).q : Int) = 0 := by omega
        have ha0 : (Q.abs X.im).p * (e.q : Int) = 0 := by omega
        exact ⟨(Int.mul_eq_zero.mp he0).resolve_right (by omega), (Int.mul_eq_zero.mp ha0).resolve_right (by omega)⟩
      simp only [Q.sub_def, Q.sub, Q.neg, Q.add, this.1, this.2]; omega
  exact pk_q_le_of_sub_nonneg h0

private theorem pk_qc_abs_re_le (X : QC) (e : Q) (he : Q.zero ≤q e) (h : normSq X ≤q e * e) :
    Q.abs X.re ≤q e := by
  let Y : QC := ⟨X.im, X.re⟩
  have hY : normSq Y ≈ normSq X := by
    simp only [Y, normSq, Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; grind
  exact pk_qc_abs_im_le Y e he (Q.le_of_eq_of_le hY h)

private theorem pk_qc_sub_eq {a1 a2 b1 b2 : QC} (ha : a1 ≈c a2) (hb : b1 ≈c b2) :
    a1 - b1 ≈c a2 - b2 :=
  ⟨Q.sub_eq_sub ha.1 hb.1, Q.sub_eq_sub ha.2 hb.2⟩

private theorem pk_q_sumRange_even_odd (f : Nat → Q) (m : Nat) :
    Q.sumRange f (2 * m + 1) ≈
      Q.sumRange (fun r => f (2 * r)) (m + 1) + Q.sumRange (fun r => f (2 * r + 1)) m := by
  induction m with
  | zero =>
    simp only [Nat.mul_zero, Q.sumRange]
    simp only [Q.add_def, Q.zero, Q.ofInt, Q.add, Q.eq, Int.natCast_mul]; grind
  | succ m ih =>
    have e : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
    rw [e]
    simp only [Q.sumRange]
    have h1 := Q.add_eq_add (Q.add_eq_add ih (Q.eq_refl (f (2 * m + 1)))) (Q.eq_refl (f (2 * m + 2)))
    have h2 : ∀ a b c d : Q, ((a + b) + c) + d ≈ (a + d) + (b + c) := fun a b c d => by
      simp only [Q.add_def, Q.add, Q.eq]; simp only [Int.natCast_mul]; grind
    have e2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [e2]
    exact Q.eq_trans h1 (h2 _ _ _ _)

/-- Exact unit-circle Euler telescoping identity: for ANY `u : QC` with `normSq u ≈ 1`,
    `(2 * u.im) * ∑_{j < L} Re(a * (u²)^j) ≈ Im(a * (u²)^L * conj u) - Im(a * conj u)`. -/
private theorem geom_re_telescoping (u a : QC) (hu : normSq u ≈ Q.one) (L : Nat) :
    (Q.ofInt 2 * u.im) * Q.sumRange (fun j => (a * pow (u * u) j).re) L ≈
      (a * pow (u * u) L * conj u).im - (a * conj u).im := by
  have hu_step : (u * u) * conj u - conj u ≈c ⟨Q.zero, Q.ofInt 2 * u.im⟩ := by
    have h1 : u * conj u ≈c QC.one := by
      constructor
      · have : (u * conj u).re ≈ normSq u := by
          simp only [QC.mul_def, QC.mul, conj, normSq, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def,
            Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; simp only [Int.natCast_mul]; grind
        exact Q.eq_trans this hu
      · simp only [QC.mul_def, QC.mul, conj, QC.one, Q.add_def, Q.mul_def, Q.neg_def, Q.zero, Q.ofInt,
          Q.add, Q.mul, Q.neg, Q.eq]; simp only [Int.natCast_mul]; grind
    have h2 : (u * u) * conj u ≈c u := by
      have ha : (u * u) * conj u ≈c u * (u * conj u) := by
        constructor <;> (simp only [QC.mul_def, QC.mul, Q.add_def, Q.sub_def, Q.mul_def,
          Q.add, Q.sub, Q.mul, Q.neg, Q.eq]; simp only [Int.natCast_mul]; grind)
      exact QC.eq_trans ha (QC.eq_trans (QC.mul_eq_mul (QC.eq_refl u) h1) (QC.mul_one u))
    have h3 : u - conj u ≈c ⟨Q.zero, Q.ofInt 2 * u.im⟩ := by
      constructor <;> (simp only [QC.sub_def, QC.sub, conj, Q.sub_def, Q.neg_def, Q.mul_def, Q.zero, Q.ofInt,
        Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; simp only [Int.natCast_mul]; grind)
    exact QC.eq_trans (pk_qc_sub_eq h2 (QC.eq_refl _)) h3
  induction L with
  | zero =>
    simp only [Q.sumRange, pow]
    have h1 : a * QC.one * conj u ≈c a * conj u := QC.mul_eq_mul (QC.mul_one a) (QC.eq_refl _)
    exact Q.eq_trans (Q.mul_zero _) (Q.eq_trans (Q.sub_self _).symm (Q.sub_eq_sub h1.2.symm (Q.eq_refl _)))
  | succ L ih =>
    simp only [Q.sumRange]
    have hdist : (Q.ofInt 2 * u.im) * (Q.sumRange (fun j => (a * pow (u * u) j).re) L + (a * pow (u * u) L).re) ≈
        (Q.ofInt 2 * u.im) * Q.sumRange (fun j => (a * pow (u * u) j).re) L +
        (Q.ofInt 2 * u.im) * (a * pow (u * u) L).re := by
      simp only [Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; simp only [Int.natCast_mul]; grind
    have hterm : (Q.ofInt 2 * u.im) * (a * pow (u * u) L).re ≈
        (a * pow (u * u) (L + 1) * conj u).im - (a * pow (u * u) L * conj u).im := by
      have h1 : (a * pow (u * u) L * ⟨Q.zero, Q.ofInt 2 * u.im⟩).im ≈ (Q.ofInt 2 * u.im) * (a * pow (u * u) L).re := by
        simp only [QC.mul_def, QC.mul, Q.add_def, Q.mul_def, Q.zero, Q.ofInt, Q.add, Q.mul, Q.eq]; simp only [Int.natCast_mul]; grind
      have h2 : a * pow (u * u) L * ((u * u) * conj u - conj u) ≈c
          a * pow (u * u) (L + 1) * conj u - a * pow (u * u) L * conj u := by
        simp only [pow]
        constructor <;> (simp only [QC.sub_def, QC.mul_def, QC.sub, QC.mul,
          Q.sub_def, Q.add_def, Q.mul_def, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; simp only [Int.natCast_mul]; grind)
      have h3 := QC.mul_eq_mul (QC.eq_refl (a * pow (u * u) L)) hu_step
      exact Q.eq_trans h1.symm (Q.eq_trans h3.2.symm h2.2)
    have hcomb := Q.eq_trans hdist (Q.add_eq_add ih hterm)
    have htel : ∀ x y z : Q, (y - x) + (z - y) ≈ z - x := fun x y z => by
      simp only [Q.add_def, Q.sub_def, Q.add, Q.sub, Q.neg, Q.eq]; simp only [Int.natCast_mul]; grind
    exact Q.eq_trans hcomb (htel _ _ _)

/-- Linear small-angle bound `|(pow (psi t) D).im - 2 D t| ≤ 5 D² t²` for `0 ≤ t`, `D t ≤ 1/100`. -/
private theorem pow_psi_im_approx (t : Q) (ht0 : Q.zero ≤q t) (D : Nat)
    (hDt : Q.ofNat D * t ≤q qOfScaled 1 100 (by decide)) :
    Q.abs ((pow (psi t) D).im - Q.ofNat (2 * D) * t) ≤q Q.ofNat (5 * D * D) * (t * t) := by
  have htp : 0 ≤ t.p := by simp only [Q.zero, Q.ofInt, Q.le] at ht0; omega
  have htq : (0 : Int) < (t.q : Int) := Q.q_pos_int t
  have hden_pos : 0 < (t.q : Int) * (t.q : Int) + t.p * t.p := by
    have := Int.mul_pos htq htq; have := Int.mul_nonneg htp htp; omega
  have hden_cast : ((((t.q : Int) * (t.q : Int) + t.p * t.p).toNat : Nat) : Int) =
      (t.q : Int) * (t.q : Int) + t.p * t.p := Int.toNat_of_nonneg (by omega)
  have hre_sub : Q.abs ((psi t).re - Q.one) ≤q Q.ofInt 2 * (t * t) := by
    rw [Q.abs_le_iff]
    have hsq : 0 ≤ t.p * t.p := Int.mul_nonneg htp htp
    have hq2 : 0 ≤ (t.q : Int) * (t.q : Int) := Int.mul_nonneg (by omega) (by omega)
    constructor
    · simp only [psi, Q.one, Q.ofInt, Q.sub_def, Q.neg_def, Q.mul_def, Q.sub, Q.add, Q.mul, Q.neg, Q.le,
        Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl]
      rw [hden_cast]
      have h4 : 0 ≤ (t.p * t.p) * (t.p * t.p) := Int.mul_nonneg hsq hsq
      have hgen : ∀ (p q : Int), 0 ≤ (p * p) * (p * p) →
          -(2 * (p * p)) * (q * q + p * p) ≤ (q * q - p * p - (q * q + p * p)) * (q * q) := fun p q h4 => by grind
      have hspec := hgen t.p (t.q : Int) h4
      have hL : (-(2 * (t.p * t.p)) * ((t.q : Int) * (t.q : Int) + t.p * t.p)) =
          -(2 * (t.p * t.p)) * ((t.q : Int) * (t.q : Int) + t.p * t.p) := rfl
      grind
    · simp only [psi, Q.one, Q.ofInt, Q.sub_def, Q.mul_def, Q.sub, Q.add, Q.mul, Q.neg, Q.le,
        Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl]
      rw [hden_cast]
      have h1 : 0 ≤ (t.p * t.p) * ((t.q : Int) * (t.q : Int)) := Int.mul_nonneg hsq hq2
      have h2 : 0 ≤ (t.p * t.p) * (t.p * t.p) := Int.mul_nonneg hsq hsq
      grind
  have him_le : Q.abs (psi t).im ≤q Q.ofInt 2 * t := by
    rw [Q.abs_le_iff]
    have hsq : 0 ≤ t.p * t.p := Int.mul_nonneg htp htp
    have hq2 : 0 ≤ (t.q : Int) * (t.q : Int) := Int.mul_nonneg (by omega) (by omega)
    have hpq : 0 ≤ t.p * (t.q : Int) := Int.mul_nonneg htp (by omega)
    constructor
    · simp only [psi, Q.ofInt, Q.neg_def, Q.mul_def, Q.mul, Q.neg, Q.le,
        Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl]
      rw [hden_cast]
      have h1 : 0 ≤ (t.p * (t.q : Int)) * (t.q : Int) := Int.mul_nonneg hpq (by omega)
      have h2 : 0 ≤ t.p * (t.p * t.p) := Int.mul_nonneg htp hsq
      have h3 : 0 ≤ (t.p * (t.q : Int)) * ((t.q : Int) * (t.q : Int) + t.p * t.p) := Int.mul_nonneg hpq (by omega)
      grind
    · simp only [psi, Q.ofInt, Q.mul_def, Q.mul, Q.le,
        Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl]
      rw [hden_cast]
      have h3 : 0 ≤ t.p * (t.p * t.p) := Int.mul_nonneg htp hsq
      grind
  have him_sub : Q.abs ((psi t).im - Q.ofInt 2 * t) ≤q Q.ofInt 2 * (t * (t * t)) := by
    rw [Q.abs_le_iff]
    have hsq : 0 ≤ t.p * t.p := Int.mul_nonneg htp htp
    have hq2 : 0 ≤ (t.q : Int) * (t.q : Int) := Int.mul_nonneg (by omega) (by omega)
    have h3 : 0 ≤ t.p * (t.p * t.p) := Int.mul_nonneg htp hsq
    constructor
    · simp only [psi, Q.ofInt, Q.sub_def, Q.neg_def, Q.mul_def, Q.sub, Q.add, Q.mul, Q.neg, Q.le,
        Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl]
      rw [hden_cast]
      have h5 : 0 ≤ (t.p * (t.p * t.p)) * (t.p * t.p) := Int.mul_nonneg h3 hsq
      have h5q : 0 ≤ ((t.p * (t.p * t.p)) * (t.p * t.p)) * (t.q : Int) := Int.mul_nonneg h5 (by omega)
      grind
    · simp only [psi, Q.ofInt, Q.sub_def, Q.mul_def, Q.sub, Q.add, Q.mul, Q.neg, Q.le,
        Int.natCast_mul, show ((1 : Nat) : Int) = 1 from rfl]
      rw [hden_cast]
      have h3q : 0 ≤ (t.p * (t.p * t.p)) * (t.q : Int) := Int.mul_nonneg h3 (by omega)
      have h3q3 : 0 ≤ ((t.p * (t.p * t.p)) * (t.q : Int)) * ((t.q : Int) * (t.q : Int)) := Int.mul_nonneg h3q hq2
      have h5q : 0 ≤ ((t.p * (t.p * t.p)) * (t.q : Int)) * (t.p * t.p) := Int.mul_nonneg h3q hsq
      grind
  induction D with
  | zero =>
    simp only [pow, QC.one, Nat.mul_zero, Q.ofNat, Q.zero, Q.ofInt]
    have h0 : Q.zero - Q.zero * t ≈ Q.zero := by
      simp only [Q.sub_def, Q.mul_def, Q.zero, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; grind
    have h1 : Q.zero * (t * t) ≈ Q.zero := Q.zero_mul _
    exact Q.le_of_eq_of_le (Q.eq_trans (Q.abs_eq_of_eq h0) (by decide : Q.abs Q.zero ≈ Q.zero)) (Q.le_of_eq h1.symm)
  | succ D ih =>
    have hDt_prev : Q.ofNat D * t ≤q qOfScaled 1 100 (by decide) :=
      Q.le_trans (Q.mul_le_mul_of_nonneg_right ht0 (by simp only [Q.ofNat, Q.le]; omega)) hDt
    have ht_small : t ≤q qOfScaled 1 100 (by decide) := by
      have h1 : Q.ofNat 1 * t ≤q Q.ofNat (D + 1) * t :=
        Q.mul_le_mul_of_nonneg_right ht0 (by simp only [Q.ofNat, Q.le]; omega)
      exact Q.le_trans (Q.le_of_eq (Q.one_mul t).symm) (Q.le_trans h1 hDt)
    have hih := ih hDt_prev
    let z := psi t
    let zD := pow z D
    have hdec : (pow z (D + 1)).im - Q.ofNat (2 * (D + 1)) * t ≈
        (zD.im - Q.ofNat (2 * D) * t) +
        (zD.im * (z.re - Q.one) + (zD.re - Q.one) * z.im + (z.im - Q.ofInt 2 * t)) := by
      simp only [pow, zD, QC.mul, Q.sub_def, Q.add_def, Q.mul_def, Q.one, Q.ofNat, Q.ofInt,
        Q.sub, Q.add, Q.mul, Q.neg, Q.eq, Int.natCast_mul, Int.natCast_add]; grind
    have hnorm := pow_psi_sub_one_normSq t D
    have h2Dt_nn : Q.zero ≤q Q.ofNat (2 * D) * t :=
      Q.le_of_eq_of_le (Q.eq_symm (Q.mul_zero (Q.ofNat (2 * D))))
        (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) ht0)
    have hzD_im : Q.abs zD.im ≤q Q.ofNat (2 * D) * t := by
      have heq : (zD - QC.one).im ≈ zD.im := by
        simp only [QC.sub_def, QC.sub, QC.one, Q.sub_def, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg, Q.eq]; grind
      exact Q.le_of_eq_of_le (Q.abs_eq_of_eq heq).symm (pk_qc_abs_im_le _ _ h2Dt_nn hnorm)
    have hzD_re : Q.abs (zD.re - Q.one) ≤q Q.ofNat (2 * D) * t :=
      pk_qc_abs_re_le _ _ h2Dt_nn hnorm
    have hT1 : Q.abs (zD.im * (z.re - Q.one)) ≤q Q.ofNat (4 * D) * (t * (t * t)) := by
      have h1 := Q.le_of_eq_of_le (Q.abs_mul _ _)
        (Q.le_trans (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg _) hre_sub)
          (Q.mul_le_mul_of_nonneg_right (by
            have := pk_q_sq_nonneg t
            exact Q.le_of_eq_of_le (Q.eq_symm (Q.mul_zero (Q.ofInt 2))) (Q.mul_le_mul_of_nonneg_left (by decide) this)) hzD_im))
      have h2 : (Q.ofNat (2 * D) * t) * (Q.ofInt 2 * (t * t)) ≈ Q.ofNat (4 * D) * (t * (t * t)) := by
        simp only [Q.mul_def, Q.ofNat, Q.ofInt, Q.mul, Q.eq, Int.natCast_mul]; grind
      exact Q.le_of_le_of_eq h1 h2
    have hT1' : Q.abs (zD.im * (z.re - Q.one)) ≤q Q.ofNat D * (t * t) := by
      have h1 : Q.ofNat (4 * D) * (t * (t * t)) ≤q Q.ofNat D * (t * t) := by
        have h4t : Q.ofInt 4 * t ≤q Q.one :=
          Q.le_trans (Q.mul_le_mul_of_nonneg_left (by decide) ht_small) (by decide)
        have hDtt_nn : Q.zero ≤q Q.ofNat D * (t * t) :=
          Q.le_of_eq_of_le (Q.eq_symm (Q.mul_zero (Q.ofNat D)))
            (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) (pk_q_sq_nonneg t))
        have hstep := Q.mul_le_mul_of_nonneg_left hDtt_nn h4t
        have hL : (Q.ofNat D * (t * t)) * (Q.ofInt 4 * t) ≈ Q.ofNat (4 * D) * (t * (t * t)) := by
          simp only [Q.mul_def, Q.ofNat, Q.ofInt, Q.mul, Q.eq, Int.natCast_mul]; grind
        exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq hstep (Q.mul_one _))
      exact Q.le_trans hT1 h1
    have hT2 : Q.abs ((zD.re - Q.one) * z.im) ≤q Q.ofNat (4 * D) * (t * t) := by
      have h1 := Q.le_of_eq_of_le (Q.abs_mul _ _)
        (Q.le_trans (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg _) him_le)
          (Q.mul_le_mul_of_nonneg_right (Q.le_of_eq_of_le (Q.eq_symm (Q.mul_zero (Q.ofInt 2)))
            (Q.mul_le_mul_of_nonneg_left (by decide) ht0)) hzD_re))
      have h2 : (Q.ofNat (2 * D) * t) * (Q.ofInt 2 * t) ≈ Q.ofNat (4 * D) * (t * t) := by
        simp only [Q.mul_def, Q.ofNat, Q.ofInt, Q.mul, Q.eq, Int.natCast_mul]; grind
      exact Q.le_of_le_of_eq h1 h2
    have hT3 : Q.abs (z.im - Q.ofInt 2 * t) ≤q Q.ofNat 1 * (t * t) := by
      have h2t : Q.ofInt 2 * t ≤q Q.one :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_left (by decide) ht_small) (by decide)
      have hstep := Q.mul_le_mul_of_nonneg_right (pk_q_sq_nonneg t) h2t
      have hL : Q.ofInt 2 * (t * (t * t)) ≈ (Q.ofInt 2 * t) * (t * t) := by
        simp only [Q.mul_def, Q.ofInt, Q.mul, Q.eq, Int.natCast_mul]; grind
      have hR : Q.one * (t * t) ≈ Q.ofNat 1 * (t * t) := Q.mul_eq_mul (by decide) (Q.eq_refl _)
      exact Q.le_trans him_sub (Q.le_of_eq_of_le hL (Q.le_of_le_of_eq hstep hR))
    have htri := Q.le_of_eq_of_le (Q.abs_eq_of_eq hdec)
      (Q.le_trans (Q.abs_add_le _ _)
        (Q.add_le_add hih (Q.le_trans (Q.abs_add_le _ _)
          (Q.add_le_add (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add hT1' hT2)) hT3))))
    have hsum : Q.ofNat (5 * D * D) * (t * t) + (Q.ofNat D * (t * t) + Q.ofNat (4 * D) * (t * t) + Q.ofNat 1 * (t * t)) ≤q
        Q.ofNat (5 * (D + 1) * (D + 1)) * (t * t) := by
      have hL : Q.ofNat (5 * D * D) * (t * t) + (Q.ofNat D * (t * t) + Q.ofNat (4 * D) * (t * t) + Q.ofNat 1 * (t * t)) ≈
          Q.ofNat (5 * D * D + 5 * D + 1) * (t * t) := by
        simp only [Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.eq, Int.natCast_mul, Int.natCast_add]; grind
      have hcoef : Q.ofNat (5 * D * D + 5 * D + 1) ≤q Q.ofNat (5 * (D + 1) * (D + 1)) := by
        simp only [Q.ofNat, Q.le]
        have hnat : 5 * (D + 1) * (D + 1) = 5 * D * D + 10 * D + 5 := by grind
        omega
      exact Q.le_of_eq_of_le hL (Q.mul_le_mul_of_nonneg_right (pk_q_sq_nonneg t) hcoef)
    exact Q.le_trans htri hsum

private theorem pk_q_abs_sub_le (x y : Q) : Q.abs (x - y) ≤q Q.abs x + Q.abs y := by
  have h1 : x - y ≈ x + (-y) := by
    simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.eq]
  have h2 : Q.abs (-y) ≈ Q.abs y := by
    simp only [Q.abs, Q.neg_def, Q.neg, Q.eq, Int.natAbs_neg]
  exact Q.le_of_eq_of_le (Q.abs_eq_of_eq h1) (Q.le_of_le_of_eq (Q.abs_add_le x (-y)) (Q.add_eq_add (Q.eq_refl _) h2))


private theorem pk_pow_zh_row_im_approx (B m idx K : Nat) (hB : 100000 ≤ B)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 2) (hidx : idx ≤ 2048)
    (row : Int × Int)
    (hrow : (E34AllUpper.certTab.rows.getD idx []).getD (m - 1) (0, 0) = row)
    (herr : E34AllUpper.certTab.errRow m idx ≤ 1000000000)
    (hK_lo : m * idx * 128 * B ≤ K)
    (hK_diff : Q.ofNat (2 * (K - m * idx * 128 * B)) *
      Q.divPos ⟨(E34AllUpper.certTab.tw_p : Int), E34AllUpper.certTab.tw_q, pk_twq_pos⟩ (Q.ofNat B) (by simp only [Q.ofNat]; omega)
      ≤q qOfScaled 5 10000 (by decide)) :
    let tw_sub : Q := ⟨(E34AllUpper.certTab.tw_p : Int), E34AllUpper.certTab.tw_q, pk_twq_pos⟩
    let t_half : Q := Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)
    let zh : QC := psi t_half
    Q.abs ((pow zh K).im - (qcOfInt row).im) ≤q qOfScaled 1 1000 (by decide) := by
  intro tw_sub t_half zh
  have htab := checkTrigTable_sound E34AllUpper.certTab (checkHeaderCore_tab false E34AllUpper.certHeader E34AllUpper.h_header)
  let w : QC := pow (psi tw_sub) (2 * E34AllUpper.certTab.S)
  have hu_zh : normSq zh ≈ Q.one := normSq_psi t_half
  have hu_w : normSq w ≈ Q.one := normSq_pow (psi tw_sub) (normSq_psi tw_sub) _
  have hS := pk_S_val
  have hNh := pk_Nhalf_val
  have hM := pk_K_val
  -- 1. |pow zh (m * idx * 128 * B) - pow w (m * idx)| ≤ 1 / 10000
  have htw_nn : Q.zero ≤q tw_sub := by
    dsimp only [tw_sub, Q.zero, Q.ofInt, Q.le]; rw [pk_twp_val]; omega
  have htw_le10 : tw_sub ≤q ⟨1, 10, by decide⟩ := by
    dsimp only [tw_sub, Q.le]; rw [pk_twp_val, pk_twq_val]; omega
  have h2H := pow_zhalf_2H_approx tw_sub htw_nn htw_le10 E34AllUpper.certTab.S B (by omega)
  have hstep1 : normSq (pow zh (m * idx * 128 * B) - pow w (m * idx)) ≤q
      qOfScaled 1 10000 (by decide) * qOfScaled 1 10000 (by decide) := by
    have heq : pow zh (m * idx * 128 * B) ≈c pow (pow zh (2 * (E34AllUpper.certTab.S * B))) (m * idx) := by
      have e : m * idx * 128 * B = 2 * (E34AllUpper.certTab.S * B) * (m * idx) := by rw [hS]; grind
      rw [e]; exact pow_mul zh _ (m * idx)
    have hdiff := pow_diff_normSq (pow zh (2 * (E34AllUpper.certTab.S * B))) w
      (normSq_pow zh hu_zh _) hu_w (m * idx)
    have h1 := Q.le_trans (Q.le_of_eq_of_le (normSq_sub_eq_left _ heq) hdiff)
      (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) h2H)
    have hmi_le : Q.ofNat ((m * idx) * (m * idx)) ≤q Q.ofNat (4096 * 4096) := by
      have hmi : m * idx ≤ 4096 := Nat.le_trans (Nat.mul_le_mul hm2 hidx) (by decide)
      have hmi2 : (m * idx) * (m * idx) ≤ 4096 * 4096 := Nat.mul_le_mul hmi hmi
      simp only [Q.ofNat, Q.le]; omega
    have htw : tw_sub ≤q qOfScaled 4 1000000 (by decide) := by
      dsimp only [tw_sub, qOfScaled, Q.le]; rw [pk_twp_val, pk_twq_val]; omega
    have htw2 : tw_sub * tw_sub ≤q qOfScaled 4 1000000 (by decide) * qOfScaled 4 1000000 (by decide) :=
      Q.le_trans (Q.mul_le_mul_of_nonneg_left htw_nn htw) (Q.mul_le_mul_of_nonneg_right (by decide) htw)
    have htw3 : tw_sub * (tw_sub * tw_sub) ≤q qOfScaled 64 1000000000000000000 (by decide) :=
      Q.le_trans (Q.mul_le_mul_of_nonneg_left htw_nn htw2)
        (Q.le_trans (Q.mul_le_mul_of_nonneg_right (by decide) htw) (by simp only [qOfScaled, Q.mul_def, Q.mul, Q.le]; omega))
    have hlin : Q.ofNat (4 * E34AllUpper.certTab.S) * (tw_sub * (tw_sub * tw_sub)) ≤q qOfScaled 1 100000000 (by decide) := by
      rw [hS]; exact Q.le_trans (Q.mul_le_mul_of_nonneg_left (by decide) htw3)
        (by simp only [qOfScaled, Q.ofNat, Q.mul_def, Q.mul, Q.le]; omega)
    have hlin_nn : Q.zero ≤q Q.ofNat (4 * E34AllUpper.certTab.S) * (tw_sub * (tw_sub * tw_sub)) := by
      rw [hS]; dsimp only [tw_sub, Q.zero, Q.ofInt, Q.ofNat, Q.mul_def, Q.mul, Q.le]; rw [pk_twp_val]; omega
    have hsq := Q.le_trans (Q.mul_le_mul_of_nonneg_left hlin_nn hlin) (Q.mul_le_mul_of_nonneg_right (by decide) hlin)
    have hnum : Q.ofNat ((m * idx) * (m * idx)) * ((Q.ofNat (4 * E34AllUpper.certTab.S) * (tw_sub * (tw_sub * tw_sub))) *
        (Q.ofNat (4 * E34AllUpper.certTab.S) * (tw_sub * (tw_sub * tw_sub)))) ≤q
        qOfScaled 1 10000 (by decide) * qOfScaled 1 10000 (by decide) :=
      Q.le_trans (Q.mul_le_mul_of_nonneg_right (pk_q_sq_nonneg _) hmi_le)
        (Q.le_trans (Q.mul_le_mul_of_nonneg_left (by decide) hsq)
          (by decide))
    exact Q.le_trans h1 hnum
  -- 2. |pow w (m * idx) - qcOfInt row| ≤ 1 / 10000
  have hr := htab.2.2.2.2.2.2 m hm1 (by rw [hM]; omega) idx (by rw [hNh]; omega)
  rw [hrow] at hr
  have herr_q : qOfScaled (E34AllUpper.certTab.errRow m idx : Int) SC SC_pos ≤q qOfScaled 1 10000 (by decide) := by
    simp only [qOfScaled, Q.le]; have hSC : SC = 1000000000000000 := rfl; rw [hSC]; omega
  have hstep2 : normSq (pow w (m * idx) - qcOfInt row) ≤q
      qOfScaled 1 10000 (by decide) * qOfScaled 1 10000 (by decide) := by
    have hsym : ∀ X Y : QC, normSq (X - Y) ≈ normSq (Y - X) := fun X Y => by
      simp only [normSq, QC.sub_def, QC.sub, Q.sub_def, Q.add_def, Q.mul_def, Q.sub, Q.add, Q.mul, Q.neg, Q.eq, Int.natCast_mul]; grind
    exact Q.le_of_eq_of_le (hsym _ _) (normSq_le_mono (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega) herr_q hr)
  -- 3. |pow zh (K - m * idx * 128 * B) - 1| ≤ 5 / 10000
  let rem := K - m * idx * 128 * B
  have hstep3 : normSq (pow zh rem - QC.one) ≤q qOfScaled 5 10000 (by decide) * qOfScaled 5 10000 (by decide) := by
    have h1 := pow_psi_sub_one_normSq t_half rem
    have hnn : Q.zero ≤q Q.ofNat (2 * rem) * t_half := by
      dsimp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]; rw [pk_twp_val]; omega
    exact normSq_le_mono hnn hK_diff h1
  -- Combine via 3-way triangle inequality
  have h3xyz : ∀ (X Y Z : QC), normSq (X + Y + Z) ≤q Q.ofInt 3 * (normSq X + normSq Y + normSq Z) := by
    intro X Y Z
    have hsc : ∀ (a b c : Q), (a + b + c) * (a + b + c) ≤q Q.ofInt 3 * (a * a + b * b + c * c) := fun a b c => by
      have h0 : Q.zero ≤q (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) :=
        Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add
          (Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add (pk_q_sq_nonneg _) (pk_q_sq_nonneg _)))
          (pk_q_sq_nonneg _))
      have hid : (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) ≈
          Q.ofInt 3 * (a * a + b * b + c * c) - (a + b + c) * (a + b + c) := by
        simp only [Q.sub_def, Q.add_def, Q.mul_def, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq, Int.natCast_mul]; grind
      exact pk_q_le_of_sub_nonneg (Q.le_of_le_of_eq h0 hid)
    have hcomb := Q.add_le_add (hsc X.re Y.re Z.re) (hsc X.im Y.im Z.im)
    have hR : Q.ofInt 3 * (X.re * X.re + Y.re * Y.re + Z.re * Z.re) +
        Q.ofInt 3 * (X.im * X.im + Y.im * Y.im + Z.im * Z.im) ≈
        Q.ofInt 3 * (normSq X + normSq Y + normSq Z) := by
      simp only [normSq, Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.eq, Int.natCast_mul]; grind
    exact Q.le_of_le_of_eq hcomb hR
  let A := pow zh (m * idx * 128 * B)
  let R := pow zh rem
  have hK_eq : K = m * idx * 128 * B + rem := by dsimp [rem]; omega
  have hdec : pow zh K - qcOfInt row ≈c A * (R - QC.one) + (A - pow w (m * idx)) + (pow w (m * idx) - qcOfInt row) := by
    have hp : pow zh K ≈c A * R := by rw [hK_eq]; exact pow_add zh _ _
    have hs : ∀ X Y W Z : QC, X * Y - Z ≈c X * (Y - QC.one) + (X - W) + (W - Z) := fun X Y W Z => by
      constructor <;> (simp only [QC.sub_def, QC.add_def, QC.mul_def, QC.one, QC.sub, QC.add, QC.mul,
        Q.sub_def, Q.add_def, Q.mul_def, Q.one, Q.zero, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; grind)
    exact QC.eq_trans (pk_qc_sub_eq hp (QC.eq_refl _)) (hs A R (pow w (m * idx)) (qcOfInt row))
  have hAR : normSq (A * (R - QC.one)) ≤q qOfScaled 5 10000 (by decide) * qOfScaled 5 10000 (by decide) := by
    have h1 := Q.eq_trans (normSq_mul A (R - QC.one)) (Q.eq_trans (Q.mul_eq_mul (normSq_pow zh hu_zh _) (Q.eq_refl _)) (Q.one_mul _))
    exact Q.le_of_eq_of_le h1 hstep3
  have htot := Q.le_trans (Q.le_of_eq_of_le (normSq_eq hdec) (h3xyz _ _ _))
    (Q.mul_le_mul_of_nonneg_left (by decide) (Q.add_le_add (Q.add_le_add hAR hstep1) hstep2))
  have hbd : normSq (pow zh K - qcOfInt row) ≤q
      qOfScaled 1 1000 (by decide) * qOfScaled 1 1000 (by decide) :=
    Q.le_trans htot (by decide)
  exact pk_qc_abs_im_le _ _ (by decide) hbd

private theorem pk_q_sub_add (x y : Q) : (x - y) + y ≈ x := by
  simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq, Int.natCast_mul]; grind

private theorem pk_q_neg_add (x y : Q) : -x + y ≈ y - x := by
  simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.eq, Int.natCast_mul]; grind

private theorem pk_q_sub_zero (x : Q) : x - Q.zero ≈ x := by
  simp only [Q.sub_def, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg, Q.eq]; grind

private theorem pk_q_neg_one_mul (x : Q) : Q.ofInt (-1) * x ≈ -x := by
  simp only [Q.neg_def, Q.mul_def, Q.ofInt, Q.neg, Q.mul, Q.eq]; grind

private theorem pk_q_mul_nat_assoc (a b : Nat) (x : Q) : Q.ofNat a * (Q.ofNat b * x) ≈ Q.ofNat (a * b) * x := by
  simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq, Int.natCast_mul]; grind

private theorem pk_q_add_mul_nat (a b c : Nat) (x : Q) :
    Q.ofNat a * x + Q.ofNat b * (Q.ofNat c * x) ≈ Q.ofNat (a + b * c) * x := by
  simp only [Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.eq, Int.natCast_mul, Int.natCast_add]; grind

private theorem pk_q_mul_comm_3 (a b c : Q) : a * (b * c) ≈ c * (b * a) := by
  simp only [Q.mul_def, Q.mul, Q.eq, Int.natCast_mul]; grind

private theorem pk_q_mul_left_comm (a b c : Q) : a * (b * c) ≈ b * (a * c) := by
  simp only [Q.mul_def, Q.mul, Q.eq, Int.natCast_mul]; grind

private theorem pk_q_div_cancel (a b : Nat) (ha : 0 < a) (hb : 0 < b) (c s : Q) :
    qOfScaled (a : Int) b hb * ((qOfScaled (b : Int) a ha * c) * s) ≈ c * s := by
  simp only [qOfScaled, Q.mul_def, Q.mul, Q.eq, Int.natCast_mul]; grind

private theorem pk_q_div_neg (u c S L U : Q)
    (hcp : 0 < c.p) (hulo : qOfScaled 999 1000 (by decide) * c ≤q u)
    (huhi : u ≤q qOfScaled 1001 1000 (by decide) * c)
    (hL : L ≤q u * S) (hU : u * S ≤q U) (hU0 : U ≤q Q.zero) :
    qOfScaled 1000 999 (by decide) * L ≤q c * S ∧ c * S ≤q qOfScaled 1000 1001 (by decide) * U := by
  have hu_pos : 0 < u.p := by
    simp only [qOfScaled, Q.mul_def, Q.mul, Q.le] at hulo
    have hcq := Q.q_pos_int c; have huq := Q.q_pos_int u
    have hpos : 0 < (999 * c.p) * (u.q : Int) := Int.mul_pos (by omega) huq
    have h1 : 0 < u.p * ((1000 * c.q : Nat) : Int) := by omega
    exact Classical.byContradiction fun hle => by
      have := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : u.p ≤ 0) (by simp only [Int.natCast_mul]; omega : (0 : Int) ≤ ((1000 * c.q : Nat) : Int))
      omega
  have hS0 : S ≤q Q.zero :=
    pk_q_mul_cancel_left hu_pos (Q.le_trans hU (Q.le_of_le_of_eq hU0 (Q.eq_symm (Q.mul_zero u))))
  have hmul_nonpos : ∀ {a b x : Q}, x ≤q Q.zero → a ≤q b → b * x ≤q a * x := by
    intro a b x hx hab
    have hx0 : Q.zero ≤q -x := by simp only [Q.zero, Q.ofInt, Q.neg_def, Q.neg, Q.le] at hx ⊢; omega
    have h1 := Q.mul_le_mul_of_nonneg_right hx0 hab
    simp only [Q.mul_def, Q.neg_def, Q.mul, Q.neg, Q.le] at h1 ⊢; grind
  have h1 : u * S ≤q (qOfScaled 999 1000 (by decide) * c) * S := hmul_nonpos hS0 hulo
  have h2 : (qOfScaled 1001 1000 (by decide) * c) * S ≤q u * S := hmul_nonpos hS0 huhi
  exact ⟨Q.le_of_le_of_eq (Q.mul_le_mul_of_nonneg_left (by decide) (Q.le_trans hL h1))
           (pk_q_div_cancel 1000 999 (by decide) (by decide) c S),
         Q.le_of_eq_of_le (Q.eq_symm (pk_q_div_cancel 1000 1001 (by decide) (by decide) c S))
           (Q.mul_le_mul_of_nonneg_left (by decide) (Q.le_trans h2 hU))⟩

private theorem pk_q_div_pos (u c S L U : Q)
    (hcp : 0 < c.p) (hulo : qOfScaled 999 1000 (by decide) * c ≤q u)
    (huhi : u ≤q qOfScaled 1001 1000 (by decide) * c)
    (hL : L ≤q u * S) (hU : u * S ≤q U) (hL0 : Q.zero ≤q L) :
    qOfScaled 1000 1001 (by decide) * L ≤q c * S ∧ c * S ≤q qOfScaled 1000 999 (by decide) * U := by
  have hu_pos : 0 < u.p := by
    simp only [qOfScaled, Q.mul_def, Q.mul, Q.le] at hulo
    have hcq := Q.q_pos_int c; have huq := Q.q_pos_int u
    have hpos : 0 < (999 * c.p) * (u.q : Int) := Int.mul_pos (by omega) huq
    have h1 : 0 < u.p * ((1000 * c.q : Nat) : Int) := by omega
    exact Classical.byContradiction fun hle => by
      have := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : u.p ≤ 0) (by simp only [Int.natCast_mul]; omega : (0 : Int) ≤ ((1000 * c.q : Nat) : Int))
      omega
  have hS0 : Q.zero ≤q S :=
    pk_q_mul_cancel_left hu_pos (Q.le_trans (Q.le_of_eq (Q.mul_zero u)) (Q.le_trans hL0 hL))
  have h1 : (qOfScaled 999 1000 (by decide) * c) * S ≤q u * S := Q.mul_le_mul_of_nonneg_right hS0 hulo
  have h2 : u * S ≤q (qOfScaled 1001 1000 (by decide) * c) * S := Q.mul_le_mul_of_nonneg_right hS0 huhi
  exact ⟨Q.le_of_le_of_eq (Q.mul_le_mul_of_nonneg_left (by decide) (Q.le_trans hL h2))
           (pk_q_div_cancel 1000 1001 (by decide) (by decide) c S),
         Q.le_of_eq_of_le (Q.eq_symm (pk_q_div_cancel 1000 999 (by decide) (by decide) c S))
           (Q.mul_le_mul_of_nonneg_left (by decide) (Q.le_trans h1 hU))⟩

private theorem pk_pow_eq_pow {x y : QC} (h : x ≈c y) : ∀ k : Nat, pow x k ≈c pow y k
  | 0 => QC.eq_refl QC.one
  | k + 1 => QC.mul_eq_mul (pk_pow_eq_pow h k) h

private theorem pk_q_mul_nonpos_left {x a b : Q} (hx : x ≤q Q.zero) (hab : a ≤q b) : x * b ≤q x * a := by
  have hx0 : Q.zero ≤q -x := by simp only [Q.zero, Q.ofInt, Q.neg_def, Q.neg, Q.le] at hx ⊢; omega
  have h1 := Q.mul_le_mul_of_nonneg_left hx0 hab
  simp only [Q.mul_def, Q.neg_def, Q.mul, Q.neg, Q.le] at h1 ⊢; grind

private theorem pk_q_even_odd_diff (Se So Se0 last : Q) (hSe : Se ≈ Se0 + last) :
    (Se + So) - Q.ofInt 2 * Se ≈ (So - Se0) - last := by
  have h1 : ∀ a b : Q, (a + b) - Q.ofInt 2 * a ≈ b - a := fun a b => by
    simp only [Q.sub_def, Q.add_def, Q.mul_def, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq, Int.natCast_mul]; grind
  have h2 : ∀ a b c : Q, a - (b + c) ≈ (a - b) - c := fun a b c => by
    simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq, Int.natCast_mul]; grind
  exact Q.eq_trans (h1 Se So) (Q.eq_trans (Q.sub_eq_sub (Q.eq_refl _) hSe) (h2 So Se0 last))

private theorem pk_q_double_sl_sm (SL SM : Q) : (SL + SM) + SL ≈ Q.ofInt 2 * SL + SM := by
  simp only [Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.eq, Int.natCast_mul]; grind

private theorem pk_q_neg_sub_neg (a b : Q) : -a - -b ≈ b - a := by
  simp only [Q.sub_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.eq]; grind

private theorem pk_q_sub_neg_self (a : Q) : a - -a ≈ Q.ofInt 2 * a := by
  simp only [Q.sub_def, Q.neg_def, Q.mul_def, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; grind

private theorem pk_q_mul_two_assoc (a b : Q) : Q.ofInt 2 * (a * b) ≈ (Q.ofInt 2 * a) * b := by
  simp only [Q.mul_def, Q.ofInt, Q.mul, Q.eq, Int.natCast_mul]; grind

private theorem pk_q_mul_2_distrib (a b c : Q) : a * (Q.ofInt 2 * (Q.ofInt 2 * b + c)) ≈ a * (Q.ofInt 4 * b) + a * (Q.ofInt 2 * c) := by
  simp only [Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.eq, Int.natCast_mul]; grind

private theorem pk_q_5DD_sq (D : Nat) (t : Q) :
    Q.ofNat (5 * D * D) * (t * t) ≈ (Q.ofInt 5 * (Q.ofNat D * t)) * (Q.ofNat D * t) := by
  simp only [Q.mul_def, Q.ofNat, Q.ofInt, Q.mul, Q.eq, Int.natCast_mul]; grind

private theorem pk_q_1_1000_2D (D : Nat) (t : Q) :
    qOfScaled 1 1000 (by decide) * (Q.ofNat (2 * D) * t) ≈ qOfScaled 2 1000 (by decide) * (Q.ofNat D * t) := by
  simp only [qOfScaled, Q.mul_def, Q.ofNat, Q.mul, Q.eq, Int.natCast_mul]; grind

private theorem pk_q_999_1000 (X : Q) :
    qOfScaled 999 1000 (by decide) * X ≈ -(qOfScaled 1 1000 (by decide) * X) + X := by
  simp only [qOfScaled, Q.add_def, Q.mul_def, Q.neg_def, Q.add, Q.mul, Q.neg, Q.eq, Int.natCast_mul]; grind

private theorem pk_q_1001_1000 (X : Q) :
    qOfScaled 1 1000 (by decide) * X + X ≈ qOfScaled 1001 1000 (by decide) * X := by
  simp only [qOfScaled, Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq, Int.natCast_mul]; grind

private theorem pk_q_shift_lo (n R : Q) :
    n * R ≈ -(n * qOfScaled 1 1000 (by decide)) + n * (R + qOfScaled 1 1000 (by decide)) := by
  simp only [Q.add_def, Q.mul_def, Q.neg_def, Q.add, Q.mul, Q.neg, Q.eq, Int.natCast_mul]; grind

private theorem pk_q_shift_hi (n R : Q) :
    n * qOfScaled 1 1000 (by decide) + n * (R - qOfScaled 1 1000 (by decide)) ≈ n * R := by
  simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.add, Q.sub, Q.mul, Q.neg, Q.eq, Int.natCast_mul]; grind

private theorem pk_q_scale_m1_SL (M : Nat) (t S : Q) :
    (Q.ofInt 2 * (Q.ofNat (2 * 1 * M) * t)) * S ≈ (Q.ofNat M * t) * (Q.ofInt 4 * S) := by
  simp only [Q.mul_def, Q.ofInt, Q.ofNat, Q.mul, Q.eq, Int.natCast_mul]; grind

private theorem pk_q_scale_m1_SM (M : Nat) (t S : Q) :
    qOfScaled 1 3 (by decide) * ((Q.ofNat (6 * 1 * M) * t) * S) ≈ (Q.ofNat M * t) * (Q.ofInt 2 * S) := by
  simp only [qOfScaled, Q.mul_def, Q.ofInt, Q.ofNat, Q.mul, Q.eq, Int.natCast_mul]; grind

private theorem pk_q_scale_m2_SL (M : Nat) (t S : Q) :
    qOfScaled 1 2 (by decide) * ((Q.ofInt 2 * (Q.ofNat (2 * 2 * M) * t)) * S) ≈ (Q.ofNat M * t) * (Q.ofInt 4 * S) := by
  simp only [qOfScaled, Q.mul_def, Q.ofInt, Q.ofNat, Q.mul, Q.eq, Int.natCast_mul]; grind

private theorem pk_q_scale_m2_SM (M : Nat) (t S : Q) :
    qOfScaled 1 6 (by decide) * ((Q.ofNat (6 * 2 * M) * t) * S) ≈ (Q.ofNat M * t) * (Q.ofInt 2 * S) := by
  simp only [qOfScaled, Q.mul_def, Q.ofInt, Q.ofNat, Q.mul, Q.eq, Int.natCast_mul]; grind

private theorem pk_q_hsum_reassoc (k m n M : Nat) (hM : M = 12 * k + 1) (t : Q) :
    Q.ofNat (12 * k + 1) * (Q.ofNat (4 * m * n) * t) ≈ Q.ofNat (4 * m) * (Q.ofNat n * (Q.ofNat M * t)) := by
  subst hM; simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq, Int.natCast_mul]; grind

/-- **Curved Macroscopic Shape Certificate for `piKiller k` (`k ≥ 10000`):**
    For every `k ≥ 10000` (`n = 24k + 2`), `piKiller k` lies strictly inside `CurvedMacroShape n (piKiller k)`:
    - `certGpRe(1)/n ∈ [0.230, 0.255] ⊂ [0.145, 0.295]`,
    - `|certGpIm(1)|/n ≤ 0.001 ≤ 0.117`,
    - `certGpRe(2)/n ∈ [-0.440, -0.410] ⊂ [-0.597, -0.186]`. -/
theorem piKiller_curvedMacroShape (k : Nat) (hk : 10000 ≤ k) :
    CurvedMacroShape (24 * k + 2) (piKiller k) := by
  let n := 24 * k + 2
  let M := 12 * k + 1
  let T := (24 * k + 3) * M
  let B := T / 262144
  have hT_eq : rangeSum (piKiller k) 0 n = T := by
    have h := piKiller_prefix_even k (12 * k + 1) (Nat.le_refl _)
    simp only [show ¬ (12 * k + 1 ≤ 3 * k) by omega, show ¬ (12 * k + 1 ≤ 9 * k + 1) by omega, ↓reduceIte] at h
    dsimp [n, T, M]; rw [show 24 * k + 2 = 2 * (12 * k + 1) by omega, h]
    congr 1; omega
  have hB_ge : 100000 ≤ B := by
    dsimp [B, T, M]
    have h1 : 240003 * 120001 ≤ (24 * k + 3) * (12 * k + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hB_lo : 262144 * B ≤ T := by dsimp [B]; exact Nat.mul_div_le T 262144
  have hB_hi : T < 262144 * (B + 1) := by
    dsimp [B]; have := Nat.div_add_mod T 262144; have := Nat.mod_lt T (by decide : 0 < 262144); omega
  let tw_sub : Q := ⟨(E34AllUpper.certTab.tw_p : Int), E34AllUpper.certTab.tw_q, pk_twq_pos⟩
  let t_half : Q := Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)
  let zh : QC := psi t_half
  have hu_zh : normSq zh ≈ Q.one := normSq_psi t_half
  have ht_pos : 0 < t_half.p := by
    dsimp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.ofNat, Q.mul]
    rw [pk_twp_val]; omega
  have ht_nn : Q.zero ≤q t_half := by rw [Q.nonneg_iff]; omega
  have hphase_eq : certPhase E34AllUpper.certHeader E34AllUpper.h_header n (piKiller k) = zh := by
    unfold certPhase
    have hSN : E34AllUpper.certHeader.tab.S * E34AllUpper.certHeader.tab.N = 262144 := pk_SN_val
    have hBp : 0 < rangeSum (piKiller k) 0 n / (E34AllUpper.certHeader.tab.S * E34AllUpper.certHeader.tab.N) := by
      rw [hT_eq, hSN]; change 0 < B; omega
    simp only [hBp, ↓reduceDIte]
    congr 1; simp only [hT_eq, hSN]; rfl
  -- Bounds on `T * t_half` and `n * (M * t_half)` and `M * t_half`:
  have hT_th_hi : Q.ofNat T * t_half ≤q qOfScaled 10006 10000 (by decide) := by
    dsimp only [t_half, tw_sub, qOfScaled, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.mul, Q.le]
    have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
    have h1 := pk_twp_val
    have h2 := pk_twq_val
    rw [h1, h2]
    have hcast : ((1 * (1000000000000000 * (B : Int).toNat) : Nat) : Int) = 1000000000000000 * (B : Int) := by
      rw [Nat.one_mul, Int.natCast_mul, hBn]; rfl
    rw [hcast]; omega
  have hnM_th_lo : Q.one ≤q Q.ofNat n * (Q.ofNat M * t_half) := by
    dsimp only [t_half, tw_sub, Q.one, Q.ofInt, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.mul, Q.le]
    have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
    have h1 := pk_twp_val
    have h2 := pk_twq_val
    rw [h1, h2]
    have hcast : ((1 * (1 * (1000000000000000 * (B : Int).toNat)) : Nat) : Int) = 1000000000000000 * (B : Int) := by
      rw [Nat.one_mul, Nat.one_mul, Int.natCast_mul, hBn]; rfl
    rw [hcast]
    have hnM_ge : 240002 * T ≤ 240003 * (n * M) := by
      dsimp [T, n]
      have hmul := Nat.mul_le_mul_right M (show 240002 * (24 * k + 3) ≤ 240003 * (24 * k + 2) by omega)
      rw [Nat.mul_assoc, Nat.mul_assoc] at hmul; exact hmul
    have hB_T : 240002 * (262144 * B) ≤ 240003 * (n * M) :=
      Nat.le_trans (Nat.mul_le_mul_left 240002 hB_lo) hnM_ge
    have hI : (240002 : Int) * 262144 * (B : Int) ≤ 240003 * ((n : Int) * (M : Int)) := by
      have h := Int.ofNat_le.mpr hB_T
      simp only [Int.natCast_mul] at h
      have eL : (240002 : Int) * (262144 * (B : Int)) = (240002 : Int) * 262144 * (B : Int) := (Int.mul_assoc _ _ _).symm
      rw [← eL]; exact h
    simp only [show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one, Int.one_mul]
    have hprod : (n : Int) * ((M : Int) * ((3816632135 : Nat) : Int)) = ((n : Int) * (M : Int)) * 3816632135 := by
      rw [← Int.mul_assoc]; rfl
    rw [hprod]
    omega
  have hnM_th_hi : Q.ofNat n * (Q.ofNat M * t_half) ≤q qOfScaled 10006 10000 (by decide) := by
    have hle : Q.ofNat n * (Q.ofNat M * t_half) ≤q Q.ofNat T * t_half := by
      have hnm : Q.ofNat (n * M) ≤q Q.ofNat T := by
        have h : n * M ≤ T := by dsimp [T, n]; exact Nat.mul_le_mul_right M (by omega)
        simp only [Q.ofNat, Q.le]; omega
      exact Q.le_of_eq_of_le (pk_q_mul_nat_assoc n M t_half) (Q.mul_le_mul_of_nonneg_right ht_nn hnm)
    exact Q.le_trans hle hT_th_hi
  have h6M_th : Q.ofNat (6 * M) * t_half ≤q qOfScaled 1 10000 (by decide) := by
    have h1 : Q.ofNat 240000 * (Q.ofNat (6 * M) * t_half) ≤q Q.ofNat 6 * (Q.ofNat T * t_half) := by
      have hle : 240000 * (6 * M) ≤ 6 * T := by
        dsimp [T]
        have h := Nat.mul_le_mul_right M (show 240000 * 6 ≤ 6 * (24 * k + 3) by omega)
        rw [Nat.mul_assoc, Nat.mul_assoc] at h; exact h
      exact Q.le_of_eq_of_le (pk_q_mul_nat_assoc 240000 (6 * M) t_half)
        (Q.le_of_le_of_eq (Q.mul_le_mul_of_nonneg_right ht_nn (by simp only [Q.ofNat, Q.le]; omega))
          (pk_q_mul_nat_assoc 6 T t_half).symm)
    have h2 : Q.ofNat 240000 * (Q.ofNat (6 * M) * t_half) ≤q Q.ofNat 240000 * qOfScaled 1 10000 (by decide) :=
      Q.le_trans h1 (Q.le_trans (Q.mul_le_mul_of_nonneg_left (by decide) hT_th_hi) (by decide))
    exact pk_q_mul_cancel_left (by decide : 0 < (Q.ofNat 240000).p) h2
  -- Exact antisymmetry of `P(2r)`: `P(2*(12k+1-r)) + P(2*r) = T` for all `r ≤ 12k+1`!
  have hP_anti : ∀ r, r ≤ 12 * k + 1 →
      rangeSum (piKiller k) 0 (2 * (12 * k + 1 - r)) + rangeSum (piKiller k) 0 (2 * r) = T := by
    intro r hr
    rw [piKiller_prefix_even k (12 * k + 1 - r) (by omega), piKiller_prefix_even k r hr]
    dsimp [T, M]; rw [← Nat.add_mul]
    congr 1
    by_cases h1a : 12 * k + 1 - r ≤ 3 * k <;> by_cases h1b : 12 * k + 1 - r ≤ 9 * k + 1 <;>
    by_cases h2a : r ≤ 3 * k <;> by_cases h2b : r ≤ 9 * k + 1 <;>
    simp only [h1a, h1b, h2a, h2b, ↓reduceIte] <;> omega
  have hzeta_anti : ∀ m r, r ≤ 12 * k + 1 →
      zetaPhase zh T m (rangeSum (piKiller k) 0 (2 * (12 * k + 1 - r))) ≈c
      conj (zetaPhase zh T m (rangeSum (piKiller k) 0 (2 * r))) := by
    intro m r hr
    have ha := hP_anti r hr
    unfold zetaPhase
    have hInt : ((rangeSum (piKiller k) 0 (2 * (12 * k + 1 - r)) : Nat) : Int) +
        ((rangeSum (piKiller k) 0 (2 * r) : Nat) : Int) = (T : Int) := by
      have h := congrArg (fun x : Nat => (x : Int)) ha
      simpa only [Int.natCast_add] using h
    have hgen : ∀ (mI a b t : Int), a + b = t → mI * (2 * a - t) = -(mI * (2 * b - t)) := fun mI a b t hab => by grind
    rw [hgen (m : Int) _ _ (T : Int) hInt]
    exact zpow_neg zh _
  -- Odd-index shift proximity: `|certGpRe m - 2 * E_re m| ≤ 20` and `|certGpIm 1 - 2 * E_im 1| ≤ 20`!
  have hodd_step_bd : ∀ m, m ≤ 2 →
      Q.abs (certGpRe E34AllUpper.certHeader E34AllUpper.h_header n (piKiller k) m -
        Q.ofInt 2 * Q.sumRange (fun r => (zetaPhase zh T m (rangeSum (piKiller k) 0 (2 * r))).re) (12 * k + 2)) ≤q
        Q.ofInt 20 ∧
      Q.abs (certGpIm E34AllUpper.certHeader E34AllUpper.h_header n (piKiller k) m -
        Q.ofInt 2 * Q.sumRange (fun r => (zetaPhase zh T m (rangeSum (piKiller k) 0 (2 * r))).im) (12 * k + 2)) ≤q
        Q.ofInt 20 := by
    intro m hm2
    have hshift : ∀ r, r < 12 * k + 1 →
        Q.abs ((zetaPhase zh T m (rangeSum (piKiller k) 0 (2 * r + 1))).re -
               (zetaPhase zh T m (rangeSum (piKiller k) 0 (2 * r))).re) ≤q Q.ofNat (4 * m * n) * t_half ∧
        Q.abs ((zetaPhase zh T m (rangeSum (piKiller k) 0 (2 * r + 1))).im -
               (zetaPhase zh T m (rangeSum (piKiller k) 0 (2 * r))).im) ≤q Q.ofNat (4 * m * n) * t_half := by
      intro r hr
      have hP1 : rangeSum (piKiller k) 0 (2 * r + 1) = rangeSum (piKiller k) 0 (2 * r) + piKillerA k r := by
        have hA : piKiller k (2 * r) = piKillerA k r := by
          unfold piKiller; simp only [show (2 * r) % 2 = 0 by omega, show (2 * r) / 2 = r by omega, ↓reduceIte]
        simp only [rangeSum, Nat.zero_add, hA]
      rw [hP1]
      have hA_le : piKillerA k r ≤ n := by
        have hp := (piKiller_isPerm k (by omega)).1 (2 * r) (by omega)
        have hA : piKiller k (2 * r) = piKillerA k r := by
          unfold piKiller; simp only [show (2 * r) % 2 = 0 by omega, show (2 * r) / 2 = r by omega, ↓reduceIte]
        dsimp [n]; rw [hA] at hp; omega
      have hsb := zetaPhase_shift_bound t_half ht_nn T m (rangeSum (piKiller k) 0 (2 * r)) (piKillerA k r)
      have hle_m : Q.ofNat (4 * m * piKillerA k r) * t_half ≤q Q.ofNat (4 * m * n) * t_half := by
        have h := Nat.mul_le_mul_left (4 * m) hA_le
        exact Q.mul_le_mul_of_nonneg_right ht_nn (by simp only [Q.ofNat, Q.le]; omega)
      exact ⟨Q.le_trans hsb.1 hle_m, Q.le_trans hsb.2 hle_m⟩
    have hsum_bd : Q.ofNat (12 * k + 1) * (Q.ofNat (4 * m * n) * t_half) ≤q Q.ofInt 18 := by
      have hL := pk_q_hsum_reassoc k m n M rfl t_half
      have hm_le : Q.ofNat (4 * m) ≤q Q.ofNat 8 := by simp only [Q.ofNat, Q.le]; omega
      have hnn : Q.zero ≤q Q.ofNat n * (Q.ofNat M * t_half) := Q.le_trans (by decide) hnM_th_lo
      exact Q.le_of_eq_of_le hL (Q.le_trans (Q.mul_le_mul_of_nonneg_right hnn hm_le)
        (Q.le_trans (Q.mul_le_mul_of_nonneg_left (by decide) hnM_th_hi) (by decide)))
    have hcore : ∀ (c : QC → Q),
        (∀ z, normSq z ≈ Q.one → Q.abs (c z) ≤q Q.one) →
        (∀ r, r < 12 * k + 1 → Q.abs (c (zetaPhase zh T m (rangeSum (piKiller k) 0 (2 * r + 1))) -
                                      c (zetaPhase zh T m (rangeSum (piKiller k) 0 (2 * r)))) ≤q Q.ofNat (4 * m * n) * t_half) →
        Q.abs (Q.sumRange (fun j => c (zetaPhase zh T m (rangeSum (piKiller k) 0 j))) (n + 1) -
               Q.ofInt 2 * Q.sumRange (fun r => c (zetaPhase zh T m (rangeSum (piKiller k) 0 (2 * r)))) (12 * k + 2)) ≤q
        Q.ofInt 20 := by
      intro c hc1 hcd
      have hn1 : n + 1 = 2 * (12 * k + 1) + 1 := by dsimp [n]; omega
      have hsp := pk_q_sumRange_even_odd (fun j => c (zetaPhase zh T m (rangeSum (piKiller k) 0 j))) (12 * k + 1)
      rw [← hn1] at hsp
      let Se := Q.sumRange (fun r => c (zetaPhase zh T m (rangeSum (piKiller k) 0 (2 * r)))) (12 * k + 2)
      let So := Q.sumRange (fun r => c (zetaPhase zh T m (rangeSum (piKiller k) 0 (2 * r + 1)))) (12 * k + 1)
      let Se0 := Q.sumRange (fun r => c (zetaPhase zh T m (rangeSum (piKiller k) 0 (2 * r)))) (12 * k + 1)
      let last := c (zetaPhase zh T m (rangeSum (piKiller k) 0 (2 * (12 * k + 1))))
      have hdiff := pk_q_even_odd_diff Se So Se0 last (Q.eq_refl _)
      have hsub_eq : So - Se0 ≈ Q.sumRange (fun r =>
          c (zetaPhase zh T m (rangeSum (piKiller k) 0 (2 * r + 1))) -
          c (zetaPhase zh T m (rangeSum (piKiller k) 0 (2 * r)))) (12 * k + 1) :=
        (Q.sumRange_sub _ _ (12 * k + 1)).symm
      have hSoSe : Q.abs (So - Se0) ≤q Q.ofInt 18 := by
        have h1 := Q.le_of_eq_of_le (Q.abs_eq_of_eq hsub_eq) (Q.sumRange_abs_le _ (12 * k + 1))
        have h2 := Q.sumRange_add_le _ (fun _ => Q.ofNat (4 * m * n) * t_half) (12 * k + 1) hcd
        exact Q.le_trans h1 (Q.le_trans (Q.le_of_le_of_eq h2 (Q.sumRange_const _ _)) hsum_bd)
      have hlast : Q.abs last ≤q Q.one := hc1 _ (normSq_zetaPhase zh hu_zh T m _)
      have hfin := Q.le_of_eq_of_le (Q.abs_eq_of_eq (Q.eq_trans (Q.sub_eq_sub hsp (Q.eq_refl _)) hdiff))
        (Q.le_trans (pk_q_abs_sub_le _ _) (Q.add_le_add hSoSe hlast))
      exact Q.le_trans hfin (by decide)
    constructor
    · unfold certGpRe; rw [hphase_eq, hT_eq]
      exact hcore (fun z => z.re) (fun z hz => unit_abs_re_le_one z hz) (fun r hr => (hshift r hr).1)
    · unfold certGpIm; rw [hphase_eq, hT_eq]
      exact hcore (fun z => z.im) (fun z hz => pk_qc_abs_im_le z Q.one (by decide)
        (Q.le_of_eq (Q.eq_trans hz (Q.mul_one Q.one).symm))) (fun r hr => (hshift r hr).2)
  -- 1. Imaginary part bound for `m = 1`: `E_im(1) ≈ 0` by exact antisymmetry!
  have him1_bd : Q.abs (certGpIm E34AllUpper.certHeader E34AllUpper.h_header n (piKiller k) 1) ≤q
      Q.ofNat n * qOfScaled 117 1000 (by decide) := by
    let fim : Nat → Q := fun r => (zetaPhase zh T 1 (rangeSum (piKiller k) 0 (2 * r))).im
    have hEim0 : Q.sumRange fim (12 * k + 2) ≈ Q.zero := by
      have hrev := Q.sumRange_rev fim (12 * k + 2)
      have hneg : Q.sumRange (fun r => fim (12 * k + 2 - 1 - r)) (12 * k + 2) ≈
          Q.sumRange (fun r => -fim r) (12 * k + 2) :=
        Q.sumRange_eq _ _ (12 * k + 2) (fun r hr => by
          dsimp [fim]; exact (hzeta_anti 1 r (by omega)).2)
      have hsn : Q.sumRange (fun r => -fim r) (12 * k + 2) ≈ -Q.sumRange fim (12 * k + 2) := by
        have h1 := Q.sumRange_mul_left (Q.ofInt (-1)) fim (12 * k + 2)
        have h2 := Q.sumRange_eq (fun r => -fim r) (fun r => Q.ofInt (-1) * fim r) (12 * k + 2)
          (fun r _ => (pk_q_neg_one_mul (fim r)).symm)
        exact Q.eq_trans h2 (Q.eq_trans h1 (pk_q_neg_one_mul _))
      have hself : Q.sumRange fim (12 * k + 2) ≈ -Q.sumRange fim (12 * k + 2) :=
        Q.eq_trans hrev.symm (Q.eq_trans hneg hsn)
      have hq := Q.q_pos_int (Q.sumRange fim (12 * k + 2))
      simp only [Q.neg_def, Q.zero, Q.ofInt, Q.neg, Q.eq, Int.neg_mul] at hself ⊢
      have hmul0 : (Q.sumRange fim (12 * k + 2)).p * ((Q.sumRange fim (12 * k + 2)).q : Int) = 0 := by omega
      have hp0 : (Q.sumRange fim (12 * k + 2)).p = 0 := (Int.mul_eq_zero.mp hmul0).resolve_right (by omega)
      omega
    have hbd := (hodd_step_bd 1 (by decide)).2
    have h0 := Q.eq_trans (Q.mul_eq_mul (Q.eq_refl (Q.ofInt 2)) hEim0) (Q.mul_zero (Q.ofInt 2))
    have hEq := Q.eq_trans (Q.sub_eq_sub (Q.eq_refl (certGpIm E34AllUpper.certHeader E34AllUpper.h_header n (piKiller k) 1)) h0)
      (pk_q_sub_zero _)
    have h20 := Q.le_of_eq_of_le (Q.abs_eq_of_eq hEq).symm hbd
    exact Q.le_trans h20 (by simp only [Q.ofInt, Q.ofNat, qOfScaled, Q.mul_def, Q.mul, Q.le, n]; omega)
  -- 2. Unified real-part evaluation for `m ∈ {1, 2}` via `geom_re_telescoping` + `pk_pow_zh_row_im_approx`!
  have hEre_eval : ∀ (m : Nat) (hm1 : 1 ≤ m) (hm2 : m ≤ 2)
      (r1536 r2048 : Int × Int)
      (h1536 : (E34AllUpper.certTab.rows.getD 1536 []).getD (m - 1) (0, 0) = r1536)
      (h2048 : (E34AllUpper.certTab.rows.getD 2048 []).getD (m - 1) (0, 0) = r2048)
      (he1536 : E34AllUpper.certTab.errRow m 1536 ≤ 1000000000)
      (he2048 : E34AllUpper.certTab.errRow m 2048 ≤ 1000000000)
      (s2048_lo s2048_hi s1536_lo s1536_hi : Q),
      s2048_lo ≤q (qcOfInt r2048).im - qOfScaled 1 1000 (by decide) →
      (qcOfInt r2048).im + qOfScaled 1 1000 (by decide) ≤q s2048_hi →
      s1536_lo ≤q (qcOfInt r1536).im - qOfScaled 1 1000 (by decide) →
      (qcOfInt r1536).im + qOfScaled 1 1000 (by decide) ≤q s1536_hi →
      let fre : Nat → Q := fun r => (zetaPhase zh T m (rangeSum (piKiller k) 0 (2 * r))).re
      let E := Q.sumRange fre (12 * k + 2)
      let SL := Q.sumRange fre (3 * k)
      let SM := Q.sumRange (fun t => fre (3 * k + t)) (6 * k + 2)
      let u1 := pow zh (m * M)
      let uM := pow zh (3 * m * M)
      E ≈ Q.ofInt 2 * SL + SM ∧
      (s2048_lo - s1536_hi ≤q (Q.ofInt 2 * u1.im) * SL ∧ (Q.ofInt 2 * u1.im) * SL ≤q s2048_hi - s1536_lo) ∧
      (s1536_lo ≤q uM.im * SM ∧ uM.im * SM ≤q s1536_hi) ∧
      (qOfScaled 999 1000 (by decide) * (Q.ofNat (2 * m * M) * t_half) ≤q u1.im ∧
       u1.im ≤q qOfScaled 1001 1000 (by decide) * (Q.ofNat (2 * m * M) * t_half)) ∧
      (qOfScaled 999 1000 (by decide) * (Q.ofNat (6 * m * M) * t_half) ≤q uM.im ∧
       uM.im ≤q qOfScaled 1001 1000 (by decide) * (Q.ofNat (6 * m * M) * t_half)) := by
    intro m hm1 hm2 r1536 r2048 h1536 h2048 he1536 he2048 s2048_lo s2048_hi s1536_lo s1536_hi
      h20_lo h20_hi h15_lo h15_hi fre E SL SM u1 uM
    have hE_split : E ≈ Q.ofInt 2 * SL + SM := by
      have h1 : 12 * k + 2 = (3 * k + (6 * k + 2)) + 3 * k := by omega
      have hsp : E ≈ (SL + SM) + Q.sumRange (fun t => fre (3 * k + (6 * k + 2) + t)) (3 * k) := by
        dsimp [E, SL, SM]; conv => lhs; rw [h1]
        exact Q.eq_trans (Q.sumRange_split fre (3 * k + (6 * k + 2)) (3 * k))
          (Q.add_eq_add (Q.sumRange_split fre (3 * k) (6 * k + 2)) (Q.eq_refl _))
      have hSR : Q.sumRange (fun t => fre (3 * k + (6 * k + 2) + t)) (3 * k) ≈ SL := by
        have hrev := Q.sumRange_rev (fun t => fre (3 * k + (6 * k + 2) + t)) (3 * k)
        have hcongr : Q.sumRange (fun t => fre (3 * k + (6 * k + 2) + (3 * k - 1 - t))) (3 * k) ≈ SL :=
          Q.sumRange_eq _ _ (3 * k) (fun t ht => by
            dsimp [fre]; rw [show 3 * k + (6 * k + 2) + (3 * k - 1 - t) = 12 * k + 1 - t by omega]
            exact (hzeta_anti m t (by omega)).1)
        exact Q.eq_trans hrev.symm hcongr
      exact Q.eq_trans (Q.eq_trans hsp (Q.add_eq_add (Q.eq_refl _) hSR)) (pk_q_double_sl_sm SL SM)
    have hrow_bd : ∀ (idx K : Nat) (row : Int × Int) (lo hi : Q),
        idx ≤ 2048 →
        (E34AllUpper.certTab.rows.getD idx []).getD (m - 1) (0, 0) = row →
        E34AllUpper.certTab.errRow m idx ≤ 1000000000 →
        m * idx * 128 * B ≤ K → K - m * idx * 128 * B ≤ 600000 + 12 * M →
        lo ≤q (qcOfInt row).im - qOfScaled 1 1000 (by decide) →
        (qcOfInt row).im + qOfScaled 1 1000 (by decide) ≤q hi →
        lo ≤q (pow zh K).im ∧ (pow zh K).im ≤q hi := by
      intro idx K row lo hi hidx hr he hKlo hKhi hlo hhi
      have hdiff_bd : Q.ofNat (2 * (K - m * idx * 128 * B)) * t_half ≤q qOfScaled 5 10000 (by decide) := by
        have h1 : 2 * (K - m * idx * 128 * B) ≤ 1200000 + 4 * (6 * M) := by omega
        have hstep1 : Q.ofNat (2 * (K - m * idx * 128 * B)) * t_half ≤q
            Q.ofNat 1200000 * t_half + Q.ofNat 4 * (Q.ofNat (6 * M) * t_half) :=
          Q.le_of_le_of_eq (Q.mul_le_mul_of_nonneg_right ht_nn (by simp only [Q.ofNat, Q.le]; omega))
            (pk_q_add_mul_nat 1200000 4 (6 * M) t_half).symm
        have hA : Q.ofNat 1200000 * t_half ≤q qOfScaled 1 10000 (by decide) := by
          dsimp only [t_half, tw_sub, qOfScaled, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.mul, Q.le]
          have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
          have h1 := pk_twp_val
          have h2 := pk_twq_val
          rw [h1, h2]
          have hcast : ((1 * (1000000000000000 * (B : Int).toNat) : Nat) : Int) = 1000000000000000 * (B : Int) := by
            rw [Nat.one_mul, Int.natCast_mul, hBn]; rfl
          rw [hcast]; omega
        have hB2 := Q.mul_le_mul_of_nonneg_left (by decide : Q.zero ≤q Q.ofNat 4) h6M_th
        exact Q.le_trans hstep1 (Q.le_trans (Q.add_le_add hA hB2) (by decide))
      have habs := pk_pow_zh_row_im_approx B m idx K hB_ge hm1 hm2 hidx row hr he hKlo hdiff_bd
      have hpair := Q.abs_le_iff.mp habs
      exact ⟨Q.le_trans hlo (Q.le_of_eq_of_le (pk_q_neg_add _ _).symm
               (Q.le_of_le_of_eq (Q.add_le_add hpair.1 (Q.le_refl _)) (pk_q_sub_add _ _))),
             Q.le_trans (Q.le_of_eq_of_le (pk_q_sub_add _ _).symm
               (Q.le_of_le_of_eq (Q.add_le_add hpair.2 (Q.le_refl _)) (Q.add_comm _ _))) hhi⟩
    -- Telescope SL using u1 = pow zh (m * M)
    have hSL_tel : (Q.ofInt 2 * u1.im) * SL ≈
        (pow zh (m * (24 * k + 4) * M)).im - (pow zh (m * (18 * k + 4) * M)).im := by
      let aL := zpow zh (-((m * (24 * k + 3) * M : Nat) : Int))
      have hcongr : SL ≈ Q.sumRange (fun r => (aL * pow (u1 * u1) r).re) (3 * k) :=
        Q.sumRange_eq _ _ (3 * k) (fun r hr => by
          dsimp [fre, aL, u1]; unfold zetaPhase
          rw [piKiller_prefix_even k r (by omega)]
          simp only [show r ≤ 3 * k by omega, ↓reduceIte]
          have hp1 : pow (pow zh (m * M) * pow zh (m * M)) r ≈c zpow zh ((2 * m * M * r : Nat) : Int) := by
            have hsq : pow zh (m * M) * pow zh (m * M) ≈c pow zh (2 * (m * M)) := by
              rw [show 2 * (m * M) = m * M + m * M by omega]; exact QC.eq_symm (pow_add zh (m * M) (m * M))
            have hp := QC.eq_trans (pk_pow_eq_pow hsq r) (QC.eq_symm (pow_mul zh (2 * (m * M)) r))
            have e : 2 * (m * M) * r = 2 * m * M * r := (fun a b c : Nat => by grind) m M r
            rw [e] at hp; exact hp
          have hmul := QC.eq_trans (QC.mul_eq_mul (QC.eq_refl aL) hp1)
            (QC.eq_symm (zpow_add zh hu_zh (-((m * (24 * k + 3) * M : Nat) : Int)) ((2 * m * M * r : Nat) : Int)))
          have hexp : (m : Int) * (2 * ((r * M : Nat) : Int) - (T : Int)) =
              -((m * (24 * k + 3) * M : Nat) : Int) + ((2 * m * M * r : Nat) : Int) := by
            dsimp [T]
            have hgen : ∀ (mI rI kI mM : Nat),
                (mI : Int) * (2 * ((rI * mM : Nat) : Int) - (((24 * kI + 3) * mM : Nat) : Int)) =
                -((mI * (24 * kI + 3) * mM : Nat) : Int) + ((2 * mI * mM * rI : Nat) : Int) :=
              fun mI rI kI mM => by simp only [Int.natCast_mul, Int.natCast_add]; grind
            exact hgen m r k M
          rw [hexp]; exact Q.eq_symm hmul.1)
      have htel := Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) hcongr)
        (geom_re_telescoping u1 aL (normSq_pow zh hu_zh _) (3 * k))
      have hterm1 : (aL * pow (u1 * u1) (3 * k) * conj u1).im ≈ -(pow zh (m * (18 * k + 4) * M)).im := by
        have hp1 : pow (u1 * u1) (3 * k) ≈c zpow zh ((6 * k * m * M : Nat) : Int) := by
          dsimp [u1]
          have hsq : pow zh (m * M) * pow zh (m * M) ≈c pow zh (2 * (m * M)) := by
            rw [show 2 * (m * M) = m * M + m * M by omega]; exact QC.eq_symm (pow_add zh (m * M) (m * M))
          have hp := QC.eq_trans (pk_pow_eq_pow hsq (3 * k)) (QC.eq_symm (pow_mul zh (2 * (m * M)) (3 * k)))
          have e : 2 * (m * M) * (3 * k) = 6 * k * m * M := (fun a b c : Nat => by grind) m M k
          rw [e] at hp; exact hp
        have hcu : conj u1 ≈c zpow zh (-((m * M : Nat) : Int)) := QC.eq_symm (zpow_neg zh ((m * M : Nat) : Int))
        have hprod1 := QC.eq_trans (QC.mul_eq_mul (QC.eq_refl aL) hp1)
          (QC.eq_symm (zpow_add zh hu_zh (-((m * (24 * k + 3) * M : Nat) : Int)) ((6 * k * m * M : Nat) : Int)))
        have hprod := QC.eq_trans (QC.mul_eq_mul hprod1 hcu)
          (QC.eq_symm (zpow_add zh hu_zh (-((m * (24 * k + 3) * M : Nat) : Int) + ((6 * k * m * M : Nat) : Int)) (-((m * M : Nat) : Int))))
        have hexp : (-((m * (24 * k + 3) * M : Nat) : Int) + ((6 * k * m * M : Nat) : Int)) + -((m * M : Nat) : Int) =
            -((m * (18 * k + 4) * M : Nat) : Int) :=
          (fun a b c : Nat => by simp only [Int.natCast_mul, Int.natCast_add]; grind) m k M
        rw [hexp] at hprod
        exact (QC.eq_trans hprod (zpow_neg zh ((m * (18 * k + 4) * M : Nat) : Int))).2
      have hterm2 : (aL * conj u1).im ≈ -(pow zh (m * (24 * k + 4) * M)).im := by
        have hcu : conj u1 ≈c zpow zh (-((m * M : Nat) : Int)) := QC.eq_symm (zpow_neg zh ((m * M : Nat) : Int))
        have hprod := QC.eq_trans (QC.mul_eq_mul (QC.eq_refl aL) hcu)
          (QC.eq_symm (zpow_add zh hu_zh (-((m * (24 * k + 3) * M : Nat) : Int)) (-((m * M : Nat) : Int))))
        have hexp : -((m * (24 * k + 3) * M : Nat) : Int) + -((m * M : Nat) : Int) =
            -((m * (24 * k + 4) * M : Nat) : Int) :=
          (fun a b c : Nat => by simp only [Int.natCast_mul, Int.natCast_add]; grind) m k M
        rw [hexp] at hprod
        exact (QC.eq_trans hprod (zpow_neg zh ((m * (24 * k + 4) * M : Nat) : Int))).2
      exact Q.eq_trans htel (Q.eq_trans (Q.sub_eq_sub hterm1 hterm2) (pk_q_neg_sub_neg _ _))
    -- Telescope SM using uM = pow zh (3 * m * M)
    have hSM_tel : uM.im * SM ≈ (pow zh (m * (18 * k + 6) * M)).im := by
      let aM := zpow zh (-((m * (18 * k + 3) * M : Nat) : Int))
      have hcongr : SM ≈ Q.sumRange (fun t => (aM * pow (uM * uM) t).re) (6 * k + 2) :=
        Q.sumRange_eq _ _ (6 * k + 2) (fun t ht => by
          dsimp [fre, aM, uM]; unfold zetaPhase
          rw [piKiller_prefix_even k (3 * k + t) (by omega)]
          have hc : (if 3 * k + t ≤ 3 * k then 3 * k + t else if 3 * k + t ≤ 9 * k + 1 then 3 * (3 * k + t) - 6 * k else 3 * k + t + 12 * k + 2) = 3 * k + 3 * t := by
            by_cases ht0 : t = 0
            · subst ht0; simp
            · simp only [show ¬ 3 * k + t ≤ 3 * k by omega, show 3 * k + t ≤ 9 * k + 1 by omega, ↓reduceIte]; omega
          rw [hc]
          have hp1 : pow (pow zh (3 * m * M) * pow zh (3 * m * M)) t ≈c zpow zh ((6 * m * M * t : Nat) : Int) := by
            have hsq : pow zh (3 * m * M) * pow zh (3 * m * M) ≈c pow zh (2 * (3 * m * M)) := by
              rw [show 2 * (3 * m * M) = 3 * m * M + 3 * m * M by omega]; exact QC.eq_symm (pow_add zh (3 * m * M) (3 * m * M))
            have hp := QC.eq_trans (pk_pow_eq_pow hsq t) (QC.eq_symm (pow_mul zh (2 * (3 * m * M)) t))
            have e : 2 * (3 * m * M) * t = 6 * m * M * t := (fun a b c : Nat => by grind) m M t
            rw [e] at hp; exact hp
          have hmul := QC.eq_trans (QC.mul_eq_mul (QC.eq_refl aM) hp1)
            (QC.eq_symm (zpow_add zh hu_zh (-((m * (18 * k + 3) * M : Nat) : Int)) ((6 * m * M * t : Nat) : Int)))
          have hexp : (m : Int) * (2 * (((3 * k + 3 * t) * M : Nat) : Int) - (T : Int)) =
              -((m * (18 * k + 3) * M : Nat) : Int) + ((6 * m * M * t : Nat) : Int) := by
            dsimp [T]
            have hgen : ∀ (mI tI kI mM : Nat),
                (mI : Int) * (2 * (((3 * kI + 3 * tI) * mM : Nat) : Int) - (((24 * kI + 3) * mM : Nat) : Int)) =
                -((mI * (18 * kI + 3) * mM : Nat) : Int) + ((6 * mI * mM * tI : Nat) : Int) :=
              fun mI tI kI mM => by simp only [Int.natCast_mul, Int.natCast_add]; grind
            exact hgen m t k M
          rw [hexp]; exact Q.eq_symm hmul.1)
      have htel := Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) hcongr)
        (geom_re_telescoping uM aM (normSq_pow zh hu_zh _) (6 * k + 2))
      have hterm1 : (aM * pow (uM * uM) (6 * k + 2) * conj uM).im ≈ (pow zh (m * (18 * k + 6) * M)).im := by
        have hp1 : pow (uM * uM) (6 * k + 2) ≈c zpow zh ((6 * (6 * k + 2) * m * M : Nat) : Int) := by
          dsimp [uM]
          have hsq : pow zh (3 * m * M) * pow zh (3 * m * M) ≈c pow zh (2 * (3 * m * M)) := by
            rw [show 2 * (3 * m * M) = 3 * m * M + 3 * m * M by omega]; exact QC.eq_symm (pow_add zh (3 * m * M) (3 * m * M))
          have hp := QC.eq_trans (pk_pow_eq_pow hsq (6 * k + 2)) (QC.eq_symm (pow_mul zh (2 * (3 * m * M)) (6 * k + 2)))
          have e : 2 * (3 * m * M) * (6 * k + 2) = 6 * (6 * k + 2) * m * M := (fun a b c : Nat => by grind) m M k
          rw [e] at hp; exact hp
        have hcu : conj uM ≈c zpow zh (-((3 * m * M : Nat) : Int)) := QC.eq_symm (zpow_neg zh ((3 * m * M : Nat) : Int))
        have hprod1 := QC.eq_trans (QC.mul_eq_mul (QC.eq_refl aM) hp1)
          (QC.eq_symm (zpow_add zh hu_zh (-((m * (18 * k + 3) * M : Nat) : Int)) ((6 * (6 * k + 2) * m * M : Nat) : Int)))
        have hprod := QC.eq_trans (QC.mul_eq_mul hprod1 hcu)
          (QC.eq_symm (zpow_add zh hu_zh (-((m * (18 * k + 3) * M : Nat) : Int) + ((6 * (6 * k + 2) * m * M : Nat) : Int)) (-((3 * m * M : Nat) : Int))))
        have hexp : (-((m * (18 * k + 3) * M : Nat) : Int) + ((6 * (6 * k + 2) * m * M : Nat) : Int)) + -((3 * m * M : Nat) : Int) =
            ((m * (18 * k + 6) * M : Nat) : Int) :=
          (fun a b c : Nat => by simp only [Int.natCast_mul, Int.natCast_add]; grind) m k M
        rw [hexp] at hprod; exact hprod.2
      have hterm2 : (aM * conj uM).im ≈ -(pow zh (m * (18 * k + 6) * M)).im := by
        have hcu : conj uM ≈c zpow zh (-((3 * m * M : Nat) : Int)) := QC.eq_symm (zpow_neg zh ((3 * m * M : Nat) : Int))
        have hprod := QC.eq_trans (QC.mul_eq_mul (QC.eq_refl aM) hcu)
          (QC.eq_symm (zpow_add zh hu_zh (-((m * (18 * k + 3) * M : Nat) : Int)) (-((3 * m * M : Nat) : Int))))
        have hexp : -((m * (18 * k + 3) * M : Nat) : Int) + -((3 * m * M : Nat) : Int) =
            -((m * (18 * k + 6) * M : Nat) : Int) :=
          (fun a b c : Nat => by simp only [Int.natCast_mul, Int.natCast_add]; grind) m k M
        rw [hexp] at hprod
        exact (QC.eq_trans hprod (zpow_neg zh ((m * (18 * k + 6) * M : Nat) : Int))).2
      have h2eq := Q.eq_trans (pk_q_mul_two_assoc uM.im SM)
        (Q.eq_trans htel (Q.eq_trans (Q.sub_eq_sub hterm1 hterm2) (pk_q_sub_neg_self _)))
      exact Q.le_antisymm
        (pk_q_mul_cancel_left (by decide : 0 < (Q.ofInt 2).p) (Q.le_of_eq h2eq))
        (pk_q_mul_cancel_left (by decide : 0 < (Q.ofInt 2).p) (Q.le_of_eq h2eq.symm))
    -- Endpoint phase bounds via `hrow_bd`
    have hK24 : m * 2048 * 128 * B ≤ m * (24 * k + 4) * M ∧ m * (24 * k + 4) * M - m * 2048 * 128 * B ≤ 600000 + 12 * M := by
      have e1 : m * 2048 * 128 * B = m * (262144 * B) := (fun a b : Nat => by grind) m B
      have e2 : m * (24 * k + 4) * M = m * T + m * M := by dsimp [T]; exact (fun a b c : Nat => by grind) m k M
      rw [e1, e2]
      have hm_lo := Nat.mul_le_mul_left m hB_lo
      have hm_hi : m * T ≤ m * (262144 * B) + m * 262144 := by
        have := Nat.mul_le_mul_left m (show T ≤ 262144 * B + 262144 by omega); rw [Nat.mul_add] at this; exact this
      have hmM : m * M ≤ 12 * M := Nat.mul_le_mul_right M (by omega)
      omega
    have hK18_4 : m * 1536 * 128 * B ≤ m * (18 * k + 4) * M ∧ m * (18 * k + 4) * M - m * 1536 * 128 * B ≤ 600000 + 12 * M := by
      have e1 : 4 * (m * 1536 * 128 * B) = 3 * (m * (262144 * B)) := (fun a b : Nat => by grind) m B
      have e2 : 4 * (m * (18 * k + 4) * M) = 3 * (m * T) + 7 * (m * M) := by dsimp [T]; exact (fun a b c : Nat => by grind) m k M
      have hm_lo := Nat.mul_le_mul_left m hB_lo
      have hm_hi : m * T ≤ m * (262144 * B) + m * 262144 := by
        have := Nat.mul_le_mul_left m (show T ≤ 262144 * B + 262144 by omega); rw [Nat.mul_add] at this; exact this
      have hmM : m * M ≤ 2 * M := Nat.mul_le_mul_right M hm2
      omega
    have hK18_6 : m * 1536 * 128 * B ≤ m * (18 * k + 6) * M ∧ m * (18 * k + 6) * M - m * 1536 * 128 * B ≤ 600000 + 12 * M := by
      have e1 : 4 * (m * 1536 * 128 * B) = 3 * (m * (262144 * B)) := (fun a b : Nat => by grind) m B
      have e2 : 4 * (m * (18 * k + 6) * M) = 3 * (m * T) + 15 * (m * M) := by dsimp [T]; exact (fun a b c : Nat => by grind) m k M
      have hm_lo := Nat.mul_le_mul_left m hB_lo
      have hm_hi : m * T ≤ m * (262144 * B) + m * 262144 := by
        have := Nat.mul_le_mul_left m (show T ≤ 262144 * B + 262144 by omega); rw [Nat.mul_add] at this; exact this
      have hmM : m * M ≤ 2 * M := Nat.mul_le_mul_right M hm2
      omega
    have hp24 := hrow_bd 2048 (m * (24 * k + 4) * M) r2048 s2048_lo s2048_hi (by decide) h2048 he2048 hK24.1 hK24.2 h20_lo h20_hi
    have hp18_4 := hrow_bd 1536 (m * (18 * k + 4) * M) r1536 s1536_lo s1536_hi (by decide) h1536 he1536 hK18_4.1 hK18_4.2 h15_lo h15_hi
    have hp18_6 := hrow_bd 1536 (m * (18 * k + 6) * M) r1536 s1536_lo s1536_hi (by decide) h1536 he1536 hK18_6.1 hK18_6.2 h15_lo h15_hi
    -- Small-angle bounds for u1.im and uM.im
    have hu_bd : ∀ D, D ≤ 6 * M →
        qOfScaled 999 1000 (by decide) * (Q.ofNat (2 * D) * t_half) ≤q (pow zh D).im ∧
        (pow zh D).im ≤q qOfScaled 1001 1000 (by decide) * (Q.ofNat (2 * D) * t_half) := by
      intro D hD
      have hDt : Q.ofNat D * t_half ≤q qOfScaled 1 10000 (by decide) :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_right ht_nn (by simp only [Q.ofNat, Q.le]; omega)) h6M_th
      have happ := pow_psi_im_approx t_half ht_nn D (Q.le_trans hDt (by decide))
      have herr_rel : Q.ofNat (5 * D * D) * (t_half * t_half) ≤q
          qOfScaled 1 1000 (by decide) * (Q.ofNat (2 * D) * t_half) := by
        have h5 : Q.ofInt 5 * (Q.ofNat D * t_half) ≤q qOfScaled 2 1000 (by decide) :=
          Q.le_trans (Q.mul_le_mul_of_nonneg_left (by decide) hDt) (by decide)
        have hDt_nn : Q.zero ≤q Q.ofNat D * t_half :=
          Q.le_of_eq_of_le (Q.eq_symm (Q.mul_zero (Q.ofNat D)))
            (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) ht_nn)
        exact Q.le_of_eq_of_le (pk_q_5DD_sq D t_half)
          (Q.le_of_le_of_eq (Q.mul_le_mul_of_nonneg_right hDt_nn h5) (pk_q_1_1000_2D D t_half).symm)
      have hpair := Q.abs_le_iff.mp (Q.le_trans happ herr_rel)
      let X := Q.ofNat (2 * D) * t_half
      exact ⟨Q.le_of_eq_of_le (pk_q_999_1000 X)
               (Q.le_of_le_of_eq (Q.add_le_add hpair.1 (Q.le_refl X)) (pk_q_sub_add _ _)),
             Q.le_of_eq_of_le (pk_q_sub_add _ _).symm
               (Q.le_of_le_of_eq (Q.add_le_add hpair.2 (Q.le_refl X)) (pk_q_1001_1000 X))⟩
    have hu1_bd := hu_bd (m * M) (Nat.le_trans (Nat.mul_le_mul_right M hm2) (by omega))
    have h3m_le : 3 * m * M ≤ 6 * M := Nat.mul_le_mul_right M (by omega)
    have huM_bd := hu_bd (3 * m * M) h3m_le
    have h2m : 2 * (m * M) = 2 * m * M := (Nat.mul_assoc 2 m M).symm
    have h6m : 2 * (3 * m * M) = 6 * m * M := (fun a b : Nat => by grind) m M
    rw [h2m] at hu1_bd; rw [h6m] at huM_bd
    exact ⟨hE_split,
      ⟨Q.le_of_le_of_eq (Q.sub_le_sub hp24.1 hp18_4.2) hSL_tel.symm,
       Q.le_of_eq_of_le hSL_tel (Q.sub_le_sub hp24.2 hp18_4.1)⟩,
      ⟨Q.le_of_le_of_eq hp18_6.1 hSM_tel.symm, Q.le_of_eq_of_le hSM_tel hp18_6.2⟩,
      hu1_bd, huM_bd⟩
  have hMt_pos : 0 < (Q.ofNat M * t_half).p := by
    simp only [Q.mul_def, Q.ofNat, Q.mul]; exact Int.mul_pos (by dsimp [M]; omega) ht_pos
  have h_from_E : ∀ (m : Nat) (hm2 : m ≤ 2) (Elo Ehi Rlo Rhi : Q),
      let fre : Nat → Q := fun r => (zetaPhase zh T m (rangeSum (piKiller k) 0 (2 * r))).re
      let E := Q.sumRange fre (12 * k + 2)
      Elo ≤q (Q.ofNat M * t_half) * (Q.ofInt 2 * E) →
      (Q.ofNat M * t_half) * (Q.ofInt 2 * E) ≤q Ehi →
      (Rlo + qOfScaled 1 1000 (by decide)) * (Q.ofNat n * (Q.ofNat M * t_half)) ≤q Elo →
      Ehi ≤q (Rhi - qOfScaled 1 1000 (by decide)) * (Q.ofNat n * (Q.ofNat M * t_half)) →
      Q.ofNat n * Rlo ≤q certGpRe E34AllUpper.certHeader E34AllUpper.h_header n (piKiller k) m ∧
      certGpRe E34AllUpper.certHeader E34AllUpper.h_header n (piKiller k) m ≤q Q.ofNat n * Rhi := by
    intro m hm2 Elo Ehi Rlo Rhi fre E hElo hEhi hLo_cmp hHi_cmp
    have h20 := Q.abs_le_iff.mp (hodd_step_bd m hm2).1
    have h20_n : Q.ofInt 20 ≤q Q.ofNat n * qOfScaled 1 1000 (by decide) := by
      simp only [Q.ofInt, Q.ofNat, qOfScaled, Q.mul_def, Q.mul, Q.le, n]; omega
    have hE_ge : Q.ofNat n * (Rlo + qOfScaled 1 1000 (by decide)) ≤q Q.ofInt 2 * E :=
      pk_q_mul_cancel_left hMt_pos (Q.le_of_eq_of_le (pk_q_mul_comm_3 _ _ _) (Q.le_trans hLo_cmp hElo))
    have hE_le : Q.ofInt 2 * E ≤q Q.ofNat n * (Rhi - qOfScaled 1 1000 (by decide)) :=
      pk_q_mul_cancel_left hMt_pos (Q.le_of_le_of_eq (Q.le_trans hEhi hHi_cmp) (pk_q_mul_comm_3 _ _ _).symm)
    have hneg : -(Q.ofNat n * qOfScaled 1 1000 (by decide)) ≤q -Q.ofInt 20 := by
      simp only [Q.neg_def, Q.neg, Q.le, Int.neg_mul] at h20_n ⊢; omega
    exact ⟨Q.le_of_eq_of_le (pk_q_shift_lo (Q.ofNat n) Rlo)
             (Q.le_trans (Q.add_le_add hneg hE_ge) (Q.le_of_le_of_eq (Q.add_le_add h20.1 (Q.le_refl _)) (pk_q_sub_add _ _))),
           Q.le_of_eq_of_le (pk_q_sub_add _ _).symm
             (Q.le_trans (Q.le_trans (Q.add_le_add h20.2 (Q.le_refl _)) (Q.add_le_add h20_n hE_le)) (Q.le_of_eq (pk_q_shift_hi (Q.ofNat n) Rhi)))⟩
  -- 3. Mode `m = 1`: `certGpRe 1 ∈ [0.145 n, 0.295 n]`!
  have hre1_bd : Q.ofNat n * qOfScaled 145 1000 (by decide) ≤q
      certGpRe E34AllUpper.certHeader E34AllUpper.h_header n (piKiller k) 1 ∧
      certGpRe E34AllUpper.certHeader E34AllUpper.h_header n (piKiller k) 1 ≤q
      Q.ofNat n * qOfScaled 295 1000 (by decide) := by
    have hev := hEre_eval 1 (by decide) (by decide) pk_w1536_1 pk_w2048_1
      pk_certTab_rows_eq.1 pk_certTab_rows_eq.2.2.1
      pk_certTab_errs_le.1 pk_certTab_errs_le.2.2.1
      (qOfScaled 907 1000 (by decide)) (qOfScaled 910 1000 (by decide))
      (qOfScaled 996 1000 (by decide)) (qOfScaled 999 1000 (by decide))
      (by decide) (by decide) (by decide) (by decide)
    dsimp only at hev
    let fre := fun r => (zetaPhase zh T 1 (rangeSum (piKiller k) 0 (2 * r))).re
    let E := Q.sumRange fre (12 * k + 2)
    let SL := Q.sumRange fre (3 * k)
    let SM := Q.sumRange (fun t => fre (3 * k + t)) (6 * k + 2)
    let u1 := pow zh (1 * M)
    let uM := pow zh (3 * 1 * M)
    have hc1_pos : 0 < (Q.ofInt 2 * (Q.ofNat (2 * 1 * M) * t_half)).p := by
      simp only [Q.mul_def, Q.ofInt, Q.ofNat, Q.mul]; exact Int.mul_pos (by omega) (Int.mul_pos (by dsimp [M]; omega) ht_pos)
    have hcM_pos : 0 < (Q.ofNat (6 * 1 * M) * t_half).p := by
      simp only [Q.mul_def, Q.ofNat, Q.mul]; exact Int.mul_pos (by dsimp [M]; omega) ht_pos
    have hu1_2lo := Q.le_of_eq_of_le (pk_q_mul_left_comm _ _ _) (Q.mul_le_mul_of_nonneg_left (by decide : Q.zero ≤q Q.ofInt 2) hev.2.2.2.1.1)
    have hu1_2hi := Q.le_of_le_of_eq (Q.mul_le_mul_of_nonneg_left (by decide : Q.zero ≤q Q.ofInt 2) hev.2.2.2.1.2) (pk_q_mul_left_comm _ _ _)
    have hSL := pk_q_div_neg (Q.ofInt 2 * u1.im) (Q.ofInt 2 * (Q.ofNat (2 * 1 * M) * t_half)) SL
      (qOfScaled 907 1000 (by decide) - qOfScaled 999 1000 (by decide))
      (qOfScaled 910 1000 (by decide) - qOfScaled 996 1000 (by decide))
      hc1_pos hu1_2lo hu1_2hi hev.2.1.1 hev.2.1.2 (by decide)
    have hSM := pk_q_div_pos uM.im (Q.ofNat (6 * 1 * M) * t_half) SM
      (qOfScaled 996 1000 (by decide)) (qOfScaled 999 1000 (by decide))
      hcM_pos hev.2.2.2.2.1 hev.2.2.2.2.2 hev.2.2.1.1 hev.2.2.1.2 (by decide)
    have hSL_s : qOfScaled (-93) 1000 (by decide) ≤q (Q.ofNat M * t_half) * (Q.ofInt 4 * SL) ∧
        (Q.ofNat M * t_half) * (Q.ofInt 4 * SL) ≤q qOfScaled (-85) 1000 (by decide) :=
      ⟨Q.le_trans (by decide) (Q.le_of_le_of_eq hSL.1 (pk_q_scale_m1_SL M t_half SL)),
       Q.le_trans (Q.le_of_eq_of_le (pk_q_scale_m1_SL M t_half SL).symm hSL.2) (by decide)⟩
    have hSM_s : qOfScaled 331 1000 (by decide) ≤q (Q.ofNat M * t_half) * (Q.ofInt 2 * SM) ∧
        (Q.ofNat M * t_half) * (Q.ofInt 2 * SM) ≤q qOfScaled 334 1000 (by decide) :=
      ⟨Q.le_trans (by decide) (Q.le_of_le_of_eq (Q.mul_le_mul_of_nonneg_left (by decide) hSM.1) (pk_q_scale_m1_SM M t_half SM)),
       Q.le_trans (Q.le_of_eq_of_le (pk_q_scale_m1_SM M t_half SM).symm (Q.mul_le_mul_of_nonneg_left (by decide) hSM.2)) (by decide)⟩
    have hE_eq := Q.eq_trans (Q.mul_eq_mul (Q.eq_refl (Q.ofNat M * t_half)) (Q.mul_eq_mul (Q.eq_refl (Q.ofInt 2)) hev.1))
      (pk_q_mul_2_distrib (Q.ofNat M * t_half) SL SM)
    have hElo : qOfScaled 238 1000 (by decide) ≤q (Q.ofNat M * t_half) * (Q.ofInt 2 * E) :=
      Q.le_trans (by decide) (Q.le_of_le_of_eq (Q.add_le_add hSL_s.1 hSM_s.1) hE_eq.symm)
    have hEhi : (Q.ofNat M * t_half) * (Q.ofInt 2 * E) ≤q qOfScaled 249 1000 (by decide) :=
      Q.le_trans (Q.le_of_eq_of_le hE_eq (Q.add_le_add hSL_s.2 hSM_s.2)) (by decide)
    apply h_from_E 1 (by decide) (qOfScaled 238 1000 (by decide)) (qOfScaled 249 1000 (by decide))
      (qOfScaled 145 1000 (by decide)) (qOfScaled 295 1000 (by decide)) hElo hEhi
    · exact Q.le_trans (Q.mul_le_mul_of_nonneg_left (by decide) hnM_th_hi) (by decide)
    · exact Q.le_trans (by decide) (Q.mul_le_mul_of_nonneg_left (by decide) hnM_th_lo)
  -- 4. Mode `m = 2`: `certGpRe 2 ∈ [-0.597 n, -0.186 n]`!
  have hre2_bd : Q.ofNat n * qOfScaled (-597) 1000 (by decide) ≤q
      certGpRe E34AllUpper.certHeader E34AllUpper.h_header n (piKiller k) 2 ∧
      certGpRe E34AllUpper.certHeader E34AllUpper.h_header n (piKiller k) 2 ≤q
      Q.ofNat n * qOfScaled (-186) 1000 (by decide) := by
    have hev := hEre_eval 2 (by decide) (by decide) pk_w1536_2 pk_w2048_2
      pk_certTab_rows_eq.2.1 pk_certTab_rows_eq.2.2.2
      pk_certTab_errs_le.2.1 pk_certTab_errs_le.2.2.2
      (qOfScaled (-760) 1000 (by decide)) (qOfScaled (-756) 1000 (by decide))
      (qOfScaled 138 1000 (by decide)) (qOfScaled 142 1000 (by decide))
      (by decide) (by decide) (by decide) (by decide)
    dsimp only at hev
    let fre := fun r => (zetaPhase zh T 2 (rangeSum (piKiller k) 0 (2 * r))).re
    let E := Q.sumRange fre (12 * k + 2)
    let SL := Q.sumRange fre (3 * k)
    let SM := Q.sumRange (fun t => fre (3 * k + t)) (6 * k + 2)
    let u1 := pow zh (2 * M)
    let uM := pow zh (3 * 2 * M)
    have hc1_pos : 0 < (Q.ofInt 2 * (Q.ofNat (2 * 2 * M) * t_half)).p := by
      simp only [Q.mul_def, Q.ofInt, Q.ofNat, Q.mul]; exact Int.mul_pos (by omega) (Int.mul_pos (by dsimp [M]; omega) ht_pos)
    have hcM_pos : 0 < (Q.ofNat (6 * 2 * M) * t_half).p := by
      simp only [Q.mul_def, Q.ofNat, Q.mul]; exact Int.mul_pos (by dsimp [M]; omega) ht_pos
    have hu1_2lo := Q.le_of_eq_of_le (pk_q_mul_left_comm _ _ _) (Q.mul_le_mul_of_nonneg_left (by decide : Q.zero ≤q Q.ofInt 2) hev.2.2.2.1.1)
    have hu1_2hi := Q.le_of_le_of_eq (Q.mul_le_mul_of_nonneg_left (by decide : Q.zero ≤q Q.ofInt 2) hev.2.2.2.1.2) (pk_q_mul_left_comm _ _ _)
    have hSL := pk_q_div_neg (Q.ofInt 2 * u1.im) (Q.ofInt 2 * (Q.ofNat (2 * 2 * M) * t_half)) SL
      (qOfScaled (-760) 1000 (by decide) - qOfScaled 142 1000 (by decide))
      (qOfScaled (-756) 1000 (by decide) - qOfScaled 138 1000 (by decide))
      hc1_pos hu1_2lo hu1_2hi hev.2.1.1 hev.2.1.2 (by decide)
    have hSM := pk_q_div_pos uM.im (Q.ofNat (6 * 2 * M) * t_half) SM
      (qOfScaled 138 1000 (by decide)) (qOfScaled 142 1000 (by decide))
      hcM_pos hev.2.2.2.2.1 hev.2.2.2.2.2 hev.2.2.1.1 hev.2.2.1.2 (by decide)
    have hSL_s : qOfScaled (-452) 1000 (by decide) ≤q (Q.ofNat M * t_half) * (Q.ofInt 4 * SL) ∧
        (Q.ofNat M * t_half) * (Q.ofInt 4 * SL) ≤q qOfScaled (-446) 1000 (by decide) :=
      ⟨Q.le_trans (by decide) (Q.le_of_le_of_eq (Q.mul_le_mul_of_nonneg_left (by decide) hSL.1) (pk_q_scale_m2_SL M t_half SL)),
       Q.le_trans (Q.le_of_eq_of_le (pk_q_scale_m2_SL M t_half SL).symm (Q.mul_le_mul_of_nonneg_left (by decide) hSL.2)) (by decide)⟩
    have hSM_s : qOfScaled 22 1000 (by decide) ≤q (Q.ofNat M * t_half) * (Q.ofInt 2 * SM) ∧
        (Q.ofNat M * t_half) * (Q.ofInt 2 * SM) ≤q qOfScaled 25 1000 (by decide) :=
      ⟨Q.le_trans (by decide) (Q.le_of_le_of_eq (Q.mul_le_mul_of_nonneg_left (by decide) hSM.1) (pk_q_scale_m2_SM M t_half SM)),
       Q.le_trans (Q.le_of_eq_of_le (pk_q_scale_m2_SM M t_half SM).symm (Q.mul_le_mul_of_nonneg_left (by decide) hSM.2)) (by decide)⟩
    have hE_eq := Q.eq_trans (Q.mul_eq_mul (Q.eq_refl (Q.ofNat M * t_half)) (Q.mul_eq_mul (Q.eq_refl (Q.ofInt 2)) hev.1))
      (pk_q_mul_2_distrib (Q.ofNat M * t_half) SL SM)
    have hElo : qOfScaled (-430) 1000 (by decide) ≤q (Q.ofNat M * t_half) * (Q.ofInt 2 * E) :=
      Q.le_trans (by decide) (Q.le_of_le_of_eq (Q.add_le_add hSL_s.1 hSM_s.1) hE_eq.symm)
    have hEhi : (Q.ofNat M * t_half) * (Q.ofInt 2 * E) ≤q qOfScaled (-421) 1000 (by decide) :=
      Q.le_trans (Q.le_of_eq_of_le hE_eq (Q.add_le_add hSL_s.2 hSM_s.2)) (by decide)
    apply h_from_E 2 (by decide) (qOfScaled (-430) 1000 (by decide)) (qOfScaled (-421) 1000 (by decide))
      (qOfScaled (-597) 1000 (by decide)) (qOfScaled (-186) 1000 (by decide)) hElo hEhi
    · exact Q.le_trans (pk_q_mul_nonpos_left (by decide) hnM_th_lo) (by decide)
    · exact Q.le_trans (by decide) (pk_q_mul_nonpos_left (by decide) hnM_th_hi)
  exact ⟨hre1_bd.1, hre1_bd.2, him1_bd, hre2_bd.1, hre2_bd.2⟩



/-- Upper-half odd/even overlap is bounded above by the total number of distinct even-length run sums. -/
theorem upperHalfOddEvenOverlap_le_evenLenRuns (n : Nat) (π : Nat → Nat)
    (hpos : ∀ i, i < n → 1 ≤ π i) :
    upperHalfOddEvenOverlap n π ≤ (evenLenRuns n π).eraseDups.length := by
  have hbd_all : ∀ x ∈ allConsecSums n π, 1 ≤ x ∧ x ≤ rangeSum π 0 n :=
    fun x hx => E34OE.sum_bounds n π hpos x hx
  have hbd_even : ∀ x ∈ evenLenRuns n π, 1 ≤ x ∧ x ≤ rangeSum π 0 n := by
    intro x hx
    obtain ⟨u, d, hu, hd, _, rfl⟩ := (mem_evenLenRuns_iff n π x).mp hx
    exact hbd_all _ (by simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]; exact ⟨u, hu, d, hd, rfl⟩)
  rw [eraseDups_length_eq_sum_indicator (evenLenRuns n π) (rangeSum π 0 n) hbd_even]
  unfold upperHalfOddEvenOverlap runMultEven
  exact sumTo_le _ _ _ (fun s _ => by split <;> split <;> omega)

/-- **Formal Refutation of the Naive `I_hi` Bolt on `InCurvedNon53Corner` (`naive_oddEvenOverlap_bolt_false`):**
    For EVERY positive rational threshold `ε = eps_num / eps_den > 0`, it is **FALSE** that
    `InCurvedNon53Corner n π` alone forces `upperHalfOddEvenOverlap n π ≥ ε n² - O(n)`!
    Witnessed unconditionally by `piKiller k` on `S_{24k+2}` for all `k ≥ 10000`, which satisfies
    `IsPerm`, `CurvedMacroShape`, and `parityDefect ≥ 2k > n / 500` in both parity classes,
    yet has `upperHalfOddEvenOverlap ≤ |(evenLenRuns (24k+2) (piKiller k)).eraseDups| ≤ 17 * (24k + 4) = O(n)`. -/
theorem naive_oddEvenOverlap_bolt_false (eps_num eps_den : Nat) (hpos : 0 < eps_num) :
    ¬ (∃ N_b C_b : Nat, ∀ (n : Nat) (π : Nat → Nat),
        IsPerm n π → N_b ≤ n → InCurvedNon53Corner n π →
        eps_num * (n * n) ≤ eps_den * upperHalfOddEvenOverlap n π + C_b * n) := by
  intro ⟨N_b, C_b, hbolt⟩
  let k := max 10000 (max N_b (34 * eps_den + C_b + 10))
  have hk10 : 10000 ≤ k := Nat.le_max_left _ _
  have hkNb : N_b ≤ k := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hkC : 34 * eps_den + C_b + 10 ≤ k := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  let n := 24 * k + 2
  have hperm := piKiller_isPerm k (by omega)
  have hcor : InCurvedNon53Corner n (piKiller k) :=
    ⟨piKiller_curvedMacroShape k hk10, piKiller_parityDefect_ge k (by omega)⟩
  have hle_ov : upperHalfOddEvenOverlap n (piKiller k) ≤ (evenLenRuns n (piKiller k)).eraseDups.length :=
    upperHalfOddEvenOverlap_le_evenLenRuns n (piKiller k) (fun i hi => (hperm.1 i hi).1)
  have hlin := piKiller_evenLen_linear k (by omega)
  have hstep := hbolt n (piKiller k) hperm (by dsimp [n]; omega) hcor
  have h1 : eps_den * upperHalfOddEvenOverlap n (piKiller k) ≤ eps_den * (17 * (n + 2)) :=
    Nat.mul_le_mul_left eps_den (Nat.le_trans hle_ov (by dsimp [n]; exact hlin))
  have h2 : 17 * (n + 2) ≤ 34 * n := by dsimp [n]; omega
  have h3 : eps_den * (17 * (n + 2)) ≤ (34 * eps_den) * n := by
    have := Nat.mul_le_mul_left eps_den h2
    have e : eps_den * (34 * n) = (34 * eps_den) * n := by grind
    omega
  have h4 : eps_num * (n * n) ≤ (34 * eps_den + C_b) * n := by
    have e : (34 * eps_den + C_b) * n = (34 * eps_den) * n + C_b * n := Nat.add_mul _ _ _
    omega
  have h5 : 1 * (n * n) ≤ eps_num * (n * n) := Nat.mul_le_mul_right (n * n) hpos
  have h6 : (34 * eps_den + C_b) * n < n * n := by
    have : 34 * eps_den + C_b < n := by dsimp [n]; omega
    exact Nat.mul_lt_mul_of_pos_right this (by dsimp [n]; omega)
  omega


/-! ## Section 3: Exact Divisor-Snake Classification of Global `I(π) = 0` on `S_{2m}` -/

def divisorSnakeA (g k : Nat) : Nat :=
  2 * g * (k / g) + (k % g) + 1

def divisorSnake (m g i : Nat) : Nat :=
  if i % 2 = 0 then divisorSnakeA g (i / 2)
  else 2 * m + 1 - divisorSnakeA g (i / 2)

theorem divisorSnakeA_bounds (m g k : Nat) (hg : 1 ≤ g) (hdvd : g ∣ m) (hk : k < m) :
    1 ≤ divisorSnakeA g k ∧ divisorSnakeA g k ≤ 2 * m := by
  obtain ⟨q, rfl⟩ := hdvd
  unfold divisorSnakeA
  have hdiv : k / g < q := Nat.div_lt_of_lt_mul hk
  have hmod : k % g < g := Nat.mod_lt k (by omega)
  have h1 : g * (k / g + 1) ≤ g * q := Nat.mul_le_mul_left g (by omega)
  have e1 : 2 * g * (k / g) + 2 * g = 2 * (g * (k / g + 1)) := by grind
  omega

theorem divisorSnakeA_strict_mono (g i j : Nat) (hg : 1 ≤ g) (hij : i < j) :
    divisorSnakeA g i < divisorSnakeA g j := by
  unfold divisorSnakeA
  have hmi : i % g < g := Nat.mod_lt i (by omega)
  have hmj : j % g < g := Nat.mod_lt j (by omega)
  have hdi : i = g * (i / g) + i % g := (Nat.div_add_mod i g).symm
  have hdj : j = g * (j / g) + j % g := (Nat.div_add_mod j g).symm
  by_cases hq : i / g = j / g
  · rw [hq] at hdi ⊢; omega
  · have hlt : i / g < j / g := by
      apply Classical.byContradiction; intro hge
      have h1 : j / g + 1 ≤ i / g := by omega
      have h2 := Nat.mul_le_mul_left g h1
      have : g * (j / g + 1) = g * (j / g) + g := by grind
      omega
    have h2 := Nat.mul_le_mul_left (2 * g) (show i / g + 1 ≤ j / g by omega)
    have : 2 * g * (i / g + 1) = 2 * g * (i / g) + 2 * g := by grind
    omega

theorem divisorSnakeA_disj_comp (m g i j : Nat) (hg : 1 ≤ g) (hdvd : g ∣ m)
    (hi : i < m) (hj : j < m) :
    divisorSnakeA g i + divisorSnakeA g j ≠ 2 * m + 1 := by
  obtain ⟨q, rfl⟩ := hdvd
  intro heq
  unfold divisorSnakeA at heq
  have hmi : i % g < g := Nat.mod_lt i (by omega)
  have hmj : j % g < g := Nat.mod_lt j (by omega)
  have h1 : 2 * g * (i / g + j / g) + (i % g + j % g) = 2 * g * q - 1 := by
    have : 2 * g * (i / g) + 2 * g * (j / g) = 2 * g * (i / g + j / g) := by grind
    have : 2 * (g * q) = 2 * g * q := by grind
    omega
  have h2 : (2 * g * (i / g + j / g) + (i % g + j % g)) % (2 * g) = (i % g + j % g) := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hqpos : 1 ≤ q := by
    cases q with | zero => simp at hi | succ _ => omega
  have h3 : (2 * g * q - 1) % (2 * g) = 2 * g - 1 := by
    have he : 2 * g * q - 1 = 2 * g * (q - 1) + (2 * g - 1) := by
      have : 2 * g * q = 2 * g * (q - 1) + 2 * g := by
        have e : q = (q - 1) + 1 := by omega
        conv => lhs; rw [e]; rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [h1] at h2
  omega

theorem divisorSnake_isPerm (m g : Nat) (hg : 1 ≤ g) (hdvd : g ∣ m) :
    IsPerm (2 * m) (divisorSnake m g) := by
  have hpos : ∀ i, i < 2 * m → 1 ≤ divisorSnake m g i ∧ divisorSnake m g i ≤ 2 * m := by
    intro i hi
    unfold divisorSnake
    have hb := divisorSnakeA_bounds m g (i / 2) hg hdvd (by omega)
    split <;> omega
  have hinj : ∀ i j, i < 2 * m → j < 2 * m → divisorSnake m g i = divisorSnake m g j → i = j := by
    intro i j hi hj heq
    unfold divisorSnake at heq
    rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1 <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
    · simp only [hi0, hj0, ↓reduceIte] at heq
      by_cases hlt : i / 2 < j / 2
      · have := divisorSnakeA_strict_mono g (i / 2) (j / 2) hg hlt; omega
      · by_cases hgt : j / 2 < i / 2
        · have := divisorSnakeA_strict_mono g (j / 2) (i / 2) hg hgt; omega
        · omega
    · simp only [hi0, hj1, ↓reduceIte, show (1 : Nat) = 0 ↔ False by decide] at heq
      have hb := divisorSnakeA_bounds m g (j / 2) hg hdvd (by omega)
      have hdisj := divisorSnakeA_disj_comp m g (i / 2) (j / 2) hg hdvd (by omega) (by omega)
      omega
    · simp only [hi1, hj0, ↓reduceIte, show (1 : Nat) = 0 ↔ False by decide] at heq
      have hb := divisorSnakeA_bounds m g (i / 2) hg hdvd (by omega)
      have hdisj := divisorSnakeA_disj_comp m g (i / 2) (j / 2) hg hdvd (by omega) (by omega)
      omega
    · simp only [hi1, hj1, ↓reduceIte, show (1 : Nat) = 0 ↔ False by decide] at heq
      have hbi := divisorSnakeA_bounds m g (i / 2) hg hdvd (by omega)
      have hbj := divisorSnakeA_bounds m g (j / 2) hg hdvd (by omega)
      by_cases hlt : i / 2 < j / 2
      · have := divisorSnakeA_strict_mono g (i / 2) (j / 2) hg hlt; omega
      · by_cases hgt : j / 2 < i / 2
        · have := divisorSnakeA_strict_mono g (j / 2) (i / 2) hg hgt; omega
        · omega
  refine ⟨hpos, hinj, fun y hy1 hy2 => ?_⟩
  obtain ⟨q, rfl⟩ := hdvd
  let r := (y - 1) / (2 * g)
  let s := (y - 1) % (2 * g)
  have h2g : 0 < 2 * g := by omega
  have hs_lt : s < 2 * g := Nat.mod_lt (y - 1) h2g
  have hy_eq : y - 1 = 2 * g * r + s := (Nat.div_add_mod (y - 1) (2 * g)).symm
  have hr_lt : r < q := Nat.div_lt_of_lt_mul (by
    have : 2 * g * q = 2 * (g * q) := by grind
    omega)
  by_cases hsg : s < g
  · let k := r * g + s
    have hk_lt : k < g * q := by
      have h1 : g * (r + 1) ≤ g * q := Nat.mul_le_mul_left g (by omega)
      have : r * g + g = g * (r + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
      omega
    refine ⟨2 * k, by omega, ?_⟩
    unfold divisorSnake divisorSnakeA
    have hk_div : k / g = r := by
      dsimp [k]; rw [Nat.mul_comm r g, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hsg]; omega
    have hk_mod : k % g = s := by
      dsimp [k]; rw [Nat.mul_comm r g, Nat.mul_add_mod, Nat.mod_eq_of_lt hsg]
    simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right k (by decide : 0 < 2), hk_div, hk_mod]
    omega
  · let r' := q - 1 - r
    let s' := 2 * g - 1 - s
    let k := r' * g + s'
    have hs'_lt : s' < g := by dsimp [s']; omega
    have hr'_lt : r' < q := Nat.lt_of_le_of_lt (Nat.sub_le (q - 1) r) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le r) hr_lt) (by decide))
    have hk_lt : k < g * q := by
      have h1 : g * (r' + 1) ≤ g * q := Nat.mul_le_mul_left g (by omega)
      have : r' * g + g = g * (r' + 1) := by grind
      omega
    refine ⟨2 * k + 1, by omega, ?_⟩
    unfold divisorSnake divisorSnakeA
    have hk_div : k / g = r' := by
      dsimp [k]; rw [Nat.mul_comm r' g, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs'_lt]; omega
    have hk_mod : k % g = s' := by
      dsimp [k]; rw [Nat.mul_comm r' g, Nat.mul_add_mod, Nat.mod_eq_of_lt hs'_lt]
    have h2k1_mod : (2 * k + 1) % 2 = 1 := by omega
    have h2k1_div : (2 * k + 1) / 2 = k := by omega
    simp only [h2k1_mod, show (1 : Nat) = 0 ↔ False by decide, ↓reduceIte, h2k1_div, hk_div, hk_mod]
    have hmul : 2 * g * r' + 2 * g * r + 2 * g = 2 * (g * q) := by
      have h1 : r' + r + 1 = q := by dsimp [r']; omega
      calc 2 * g * r' + 2 * g * r + 2 * g = 2 * g * (r' + r + 1) := by grind
        _ = 2 * g * q := by rw [h1]
        _ = 2 * (g * q) := by grind
    have hs_eq : s' + s + 1 = 2 * g := by dsimp [s']; omega
    omega

theorem divisorSnake_constPairSum (m g : Nat) (hg : 1 ≤ g) (hdvd : g ∣ m) :
    ConstPairSum m (divisorSnake m g) := by
  refine ⟨divisorSnake_isPerm m g hg hdvd, fun k hk => ?_⟩
  unfold divisorSnake
  have hb := divisorSnakeA_bounds m g k hg hdvd hk
  have h1 : (2 * k) % 2 = 0 := by omega
  have h2 : (2 * k) / 2 = k := by omega
  have h3 : (2 * k + 1) % 2 = 1 := by omega
  have h4 : (2 * k + 1) / 2 = k := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte, show (1 : Nat) = 0 ↔ False by decide]
  omega

private theorem constPairSum_prefix_odd_eq (m : Nat) (π : Nat → Nat) (hc : ConstPairSum m π)
    (k : Nat) (hk : k < m) :
    rangeSum π 0 (2 * k + 1) = k * (2 * m + 1) + π (2 * k) := by
  simp only [rangeSum, Nat.zero_add, E34TwoAxis.constPairSum_prefix_even m π hc k (by omega)]

private theorem constPairSum_segSum_even_even (m : Nat) (π : Nat → Nat) (hc : ConstPairSum m π)
    (i r : Nat) (hir : i + r ≤ m) :
    rangeSum π 0 (2 * (i + r)) - rangeSum π 0 (2 * i) = r * (2 * m + 1) := by
  rw [E34TwoAxis.constPairSum_prefix_even m π hc (i + r) hir,
      E34TwoAxis.constPairSum_prefix_even m π hc i (by omega)]
  have : (i + r) * (2 * m + 1) = i * (2 * m + 1) + r * (2 * m + 1) := Nat.add_mul i r (2 * m + 1)
  omega

private theorem constPairSum_segSum_even_odd (m : Nat) (π : Nat → Nat) (hc : ConstPairSum m π)
    (i r : Nat) (hir : i + r < m) :
    rangeSum π 0 (2 * (i + r) + 1) - rangeSum π 0 (2 * i) = r * (2 * m + 1) + π (2 * (i + r)) := by
  rw [constPairSum_prefix_odd_eq m π hc (i + r) hir,
      E34TwoAxis.constPairSum_prefix_even m π hc i (by omega)]
  have : (i + r) * (2 * m + 1) = i * (2 * m + 1) + r * (2 * m + 1) := Nat.add_mul i r (2 * m + 1)
  omega

private theorem constPairSum_segSum_odd_even (m : Nat) (π : Nat → Nat) (hc : ConstPairSum m π)
    (i r : Nat) (hir : i + r + 1 ≤ m) (hbd : π (2 * i) ≤ 2 * m + 1) :
    rangeSum π 0 (2 * (i + r + 1)) - rangeSum π 0 (2 * i + 1) = r * (2 * m + 1) + (2 * m + 1 - π (2 * i)) := by
  rw [E34TwoAxis.constPairSum_prefix_even m π hc (i + r + 1) hir,
      constPairSum_prefix_odd_eq m π hc i (by omega)]
  have : (i + r + 1) * (2 * m + 1) = i * (2 * m + 1) + r * (2 * m + 1) + (2 * m + 1) := by grind
  omega

private theorem constPairSum_segSum_odd_odd (m : Nat) (π : Nat → Nat) (hc : ConstPairSum m π)
    (i q : Nat) (hiq : i + q < m) (hmono : π (2 * i) < π (2 * (i + q))) :
    rangeSum π 0 (2 * (i + q) + 1) - rangeSum π 0 (2 * i + 1) =
      q * (2 * m + 1) + (π (2 * (i + q)) - π (2 * i)) := by
  rw [constPairSum_prefix_odd_eq m π hc (i + q) hiq,
      constPairSum_prefix_odd_eq m π hc i (by omega)]
  have : (i + q) * (2 * m + 1) = i * (2 * m + 1) + q * (2 * m + 1) := Nat.add_mul i q (2 * m + 1)
  omega

theorem divisorSnake_oddEvenOverlap_zero (m g : Nat) (hg : 1 ≤ g) (hdvd : g ∣ m) :
    ∀ s, s ∈ oddLenRuns (2 * m) (divisorSnake m g) →
         s ∉ evenLenRuns (2 * m) (divisorSnake m g) := by
  intro s ho he
  have hc := divisorSnake_constPairSum m g hg hdvd
  have hM : 0 < 2 * m + 1 := by omega
  have hpi_even : ∀ k, k < m → divisorSnake m g (2 * k) = divisorSnakeA g k := by
    intro k _; unfold divisorSnake
    simp [Nat.mul_mod_right, Nat.mul_div_right k (by decide : 0 < 2)]
  obtain ⟨u1, d1, hu1, hd1, hpar1, hs1⟩ := (mem_oddLenRuns_iff (2 * m) _ s).mp ho
  obtain ⟨u2, d2, hu2, hd2, hpar2, hs2⟩ := (mem_evenLenRuns_iff (2 * m) _ s).mp he
  have hdiff1 : s = rangeSum (divisorSnake m g) 0 (u1 + (d1 + 1)) - rangeSum (divisorSnake m g) 0 u1 := by
    have := E34OE.seg_eq (divisorSnake m g) u1 d1; omega
  have hdiff2 : s = rangeSum (divisorSnake m g) 0 (u2 + (d2 + 1)) - rangeSum (divisorSnake m g) 0 u2 := by
    have := E34OE.seg_eq (divisorSnake m g) u2 d2; omega
  let r1 := d1 / 2
  have hd1_eq : d1 = 2 * r1 := by omega
  have hodd_form : ∃ rem1, 1 ≤ rem1 ∧ rem1 ≤ 2 * m ∧ s = r1 * (2 * m + 1) + rem1 ∧
      ((∃ k, r1 ≤ k ∧ k < m ∧ rem1 = divisorSnakeA g k) ∨
       (∃ i, i + r1 < m ∧ rem1 = 2 * m + 1 - divisorSnakeA g i)) := by
    rcases Nat.mod_two_eq_zero_or_one u1 with hu0 | hu1'
    · let i1 := u1 / 2
      have hu_eq : u1 = 2 * i1 := by omega
      have h1 : u1 + (d1 + 1) = 2 * (i1 + r1) + 1 := by omega
      rw [h1, hu_eq] at hdiff1
      rw [constPairSum_segSum_even_odd m _ hc i1 r1 (by omega), hpi_even (i1 + r1) (by omega)] at hdiff1
      have hb := divisorSnakeA_bounds m g (i1 + r1) hg hdvd (by omega)
      exact ⟨divisorSnakeA g (i1 + r1), hb.1, hb.2, hdiff1, Or.inl ⟨i1 + r1, by omega, by omega, rfl⟩⟩
    · let i1 := u1 / 2
      have hu_eq : u1 = 2 * i1 + 1 := by omega
      have h1 : u1 + (d1 + 1) = 2 * (i1 + r1 + 1) := by omega
      rw [h1, hu_eq] at hdiff1
      have hba := divisorSnakeA_bounds m g i1 hg hdvd (by omega)
      rw [constPairSum_segSum_odd_even m _ hc i1 r1 (by omega) (by rw [hpi_even i1 (by omega)]; omega),
          hpi_even i1 (by omega)] at hdiff1
      exact ⟨2 * m + 1 - divisorSnakeA g i1, by omega, by omega, hdiff1, Or.inr ⟨i1, by omega, rfl⟩⟩
  obtain ⟨rem1, hrem1_lo, hrem1_hi, hs_odd, hrem1_cases⟩ := hodd_form
  let q := d2 / 2 + 1
  have hd2_eq : d2 + 1 = 2 * q := by omega
  rcases Nat.mod_two_eq_zero_or_one u2 with hu2_0 | hu2_1
  · let i2 := u2 / 2
    have hu_eq : u2 = 2 * i2 := by omega
    have h1 : u2 + (d2 + 1) = 2 * (i2 + q) := by omega
    rw [h1, hu_eq] at hdiff2
    rw [constPairSum_segSum_even_even m _ hc i2 q (by omega)] at hdiff2
    have hm1 : s % (2 * m + 1) = rem1 := by
      rw [hs_odd, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hm2 : s % (2 * m + 1) = 0 := by
      rw [hdiff2, Nat.mul_comm, Nat.mul_mod_right]
    omega
  · let i2 := u2 / 2
    have hu_eq : u2 = 2 * i2 + 1 := by omega
    have h1 : u2 + (d2 + 1) = 2 * (i2 + q) + 1 := by omega
    rw [h1, hu_eq] at hdiff2
    have hmono := divisorSnakeA_strict_mono g i2 (i2 + q) hg (by omega)
    have hpi_i2 : divisorSnake m g (2 * i2) = divisorSnakeA g i2 := hpi_even i2 (by omega)
    have hpi_iq : divisorSnake m g (2 * (i2 + q)) = divisorSnakeA g (i2 + q) := hpi_even (i2 + q) (by omega)
    have hseg_oo := constPairSum_segSum_odd_odd m _ hc i2 q (by omega) (by rw [hpi_i2, hpi_iq]; exact hmono)
    rw [hseg_oo, hpi_i2, hpi_iq] at hdiff2
    have hbi := divisorSnakeA_bounds m g i2 hg hdvd (by omega)
    have hbq := divisorSnakeA_bounds m g (i2 + q) hg hdvd (by omega)
    have hr1_eq_q : r1 = q := by
      have hq1 : s / (2 * m + 1) = r1 := by
        rw [hs_odd, Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hq2 : s / (2 * m + 1) = q := by
        rw [hdiff2, Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      omega
    have hrem_eq : rem1 = divisorSnakeA g (i2 + q) - divisorSnakeA g i2 := by
      rw [hr1_eq_q] at hs_odd; omega
    obtain ⟨d, rfl⟩ := hdvd
    let t := q / g
    let u := q % g
    let r2 := i2 / g
    let v := i2 % g
    have hu_lt : u < g := Nat.mod_lt q (by omega)
    have hv_lt : v < g := Nat.mod_lt i2 (by omega)
    have hq_eq : q = g * t + u := (Nat.div_add_mod q g).symm
    have hi2_eq : i2 = g * r2 + v := (Nat.div_add_mod i2 g).symm
    have hdiff_cases :
        (v + u < g ∧ rem1 = 2 * g * t + u) ∨
        (g ≤ v + u ∧ 1 ≤ u ∧ rem1 = 2 * g * t + g + u) := by
      rw [hrem_eq]; unfold divisorSnakeA
      by_cases hvu : v + u < g
      · left; refine ⟨hvu, ?_⟩
        have hdiv : (i2 + q) / g = r2 + t := by
          have e : i2 + q = g * (r2 + t) + (v + u) := by rw [hi2_eq, hq_eq, Nat.mul_add]; omega
          rw [e, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hvu, Nat.add_zero]
        have hmod : (i2 + q) % g = v + u := by
          have e : i2 + q = g * (r2 + t) + (v + u) := by rw [hi2_eq, hq_eq, Nat.mul_add]; omega
          rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt hvu]
        rw [hdiv, hmod]
        have hm1 : 2 * g * (r2 + t) = 2 * g * r2 + 2 * g * t := Nat.mul_add (2 * g) r2 t
        rw [hm1]
        change 2 * g * r2 + 2 * g * t + (v + u) + 1 - (2 * g * r2 + v + 1) = 2 * g * t + u
        omega
      · right; refine ⟨by omega, by omega, ?_⟩
        have hdiv : (i2 + q) / g = r2 + t + 1 := by
          have e : i2 + q = g * (r2 + t + 1) + (v + u - g) := by rw [hi2_eq, hq_eq, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
          rw [e, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hmod : (i2 + q) % g = v + u - g := by
          have e : i2 + q = g * (r2 + t + 1) + (v + u - g) := by rw [hi2_eq, hq_eq, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
          rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hdiv, hmod]
        have hm1 : 2 * g * (r2 + t + 1) = 2 * g * r2 + 2 * g * t + 2 * g := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        rw [hm1]
        change 2 * g * r2 + 2 * g * t + 2 * g + (v + u - g) + 1 - (2 * g * r2 + v + 1) = 2 * g * t + g + u
        omega
    have hcomp_gt : ∀ i, i + q < g * d → 2 * g * t + g + u < 2 * (g * d) + 1 - divisorSnakeA g i := by
      intro i hiq
      have ht_lt : t < d := Nat.div_lt_of_lt_mul (by omega)
      have hmax : i ≤ g * (d - 1 - t) + (g - 1 - u) := by
        have : g * (d - 1 - t) + g * t + g = g * d := by
          have h1 : (d - 1 - t) + t + 1 = d := by omega
          calc g * (d - 1 - t) + g * t + g = g * ((d - 1 - t) + t + 1) := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
            _ = g * d := by rw [h1]
        omega
      have ha_le : divisorSnakeA g i ≤ divisorSnakeA g (g * (d - 1 - t) + (g - 1 - u)) := by
        by_cases he : i = g * (d - 1 - t) + (g - 1 - u)
        · rw [he]; exact Nat.le_refl _
        · exact Nat.le_of_lt (divisorSnakeA_strict_mono g i _ hg (by omega))
      have ha_val : divisorSnakeA g (g * (d - 1 - t) + (g - 1 - u)) = 2 * g * (d - 1 - t) + (g - 1 - u) + 1 := by
        unfold divisorSnakeA
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
            Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        simp only [Nat.add_zero]
      have hmul2 : 2 * g * (d - 1 - t) + 2 * g * t + 2 * g = 2 * (g * d) := by
        have h1 : (d - 1 - t) + t + 1 = d := by omega
        calc 2 * g * (d - 1 - t) + 2 * g * t + 2 * g = 2 * g * ((d - 1 - t) + t + 1) := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
          _ = 2 * g * d := by rw [h1]
          _ = 2 * (g * d) := Nat.mul_assoc 2 g d
      omega
    rcases hrem1_cases with ⟨k, hqk, hkm, rfl⟩ | ⟨i, hiq, rfl⟩
    · have hqk' : q ≤ k := by omega
      rcases hdiff_cases with ⟨_, hval⟩ | ⟨_, hu1', hval⟩
      · have ha_ge : divisorSnakeA g q ≤ divisorSnakeA g k := by
          by_cases he : q = k
          · rw [he]; exact Nat.le_refl _
          · exact Nat.le_of_lt (divisorSnakeA_strict_mono g q k hg (by omega))
        have ha_q : divisorSnakeA g q = 2 * g * t + u + 1 := rfl
        omega
      · have hmL : (divisorSnakeA g k - 1) % (2 * g) = k % g := by
          unfold divisorSnakeA
          have : 2 * g * (k / g) + k % g + 1 - 1 = 2 * g * (k / g) + k % g := by omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt k (by omega : 0 < g); omega)]
        have hmR : (2 * g * t + g + u - 1) % (2 * g) = g + u - 1 := by
          have : 2 * g * t + g + u - 1 = 2 * g * t + (g + u - 1) := by omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hkmod : k % g < g := Nat.mod_lt k (by omega)
        rw [hval] at hmL
        omega
    · have hgt := hcomp_gt i (by omega)
      rcases hdiff_cases with ⟨_, hval⟩ | ⟨_, _, hval⟩ <;> omega

theorem zero_oddEvenOverlap_forces_constPairSum_and_mono (m : Nat) (π : Nat → Nat)
    (hp : IsPerm (2 * m) π)
    (hdisj : ∀ s, s ∈ oddLenRuns (2 * m) π → s ∉ evenLenRuns (2 * m) π) :
    ConstPairSum m π ∧ (∀ k, k + 1 < m → π (2 * k) < π (2 * (k + 1))) := by
  have hpair_ge : ∀ i, i + 1 < 2 * m → 2 * m + 1 ≤ π i + π (i + 1) := by
    intro i hi
    apply Classical.byContradiction; intro hlt
    have hpos_i : 1 ≤ π i := (hp.1 i (by omega)).1
    have hsum_le : π i + π (i + 1) ≤ 2 * m := by omega
    obtain ⟨u, hu, hpiu⟩ := hp.2.2 (π i + π (i + 1)) (by omega) hsum_le
    have hodd : π i + π (i + 1) ∈ oddLenRuns (2 * m) π := by
      rw [mem_oddLenRuns_iff]
      refine ⟨u, 0, hu, by omega, rfl, ?_⟩
      unfold segSum; simp [rangeSum, hpiu]
    have heven : π i + π (i + 1) ∈ evenLenRuns (2 * m) π := by
      rw [mem_evenLenRuns_iff]
      refine ⟨i, 1, by omega, by omega, rfl, ?_⟩
      unfold segSum
      have e : i + 1 + 1 - i = 2 := by omega
      rw [e]; simp [rangeSum]
    exact hdisj _ hodd heven
  have htot : E34OE.sumTo (fun k => π (2 * k) + π (2 * k + 1)) m = m * (2 * m + 1) := by
    have hpair_eq : ∀ r, E34OE.sumTo (fun k => π (2 * k) + π (2 * k + 1)) r = rangeSum π 0 (2 * r) := by
      intro r; induction r with
      | zero => rfl
      | succ r ih =>
        simp only [E34OE.sumTo, ih]
        have e : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
        rw [e]; simp only [rangeSum, Nat.zero_add]; omega
    rw [hpair_eq m]
    have h2T := E34OddFlat.perm_total_sum_exact (2 * m) π hp
    have : 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) := Nat.mul_assoc 2 m (2 * m + 1)
    omega
  have hconst_p : ∀ k, k < m → π (2 * k) + π (2 * k + 1) = 2 * m + 1 := by
    intro k hk
    have hge_all : ∀ j, j < m → 2 * m + 1 ≤ π (2 * j) + π (2 * j + 1) := fun j hj => hpair_ge (2 * j) (by omega)
    apply Classical.byContradiction; intro hne
    have hgt : 2 * m + 2 ≤ π (2 * k) + π (2 * k + 1) := by have := hge_all k hk; omega
    have hsum_gt : E34OE.sumTo (fun j => 2 * m + 1 + if j = k then 1 else 0) m ≤
        E34OE.sumTo (fun j => π (2 * j) + π (2 * j + 1)) m :=
      sumTo_le _ _ m (fun j hj => by
        by_cases hjk : j = k
        · subst hjk; simp only [↓reduceIte]; omega
        · simp only [hjk, ↓reduceIte, Nat.add_zero]; exact hge_all j hj)
    rw [sumTo_add, sumTo_const] at hsum_gt
    have hind : 1 ≤ E34OE.sumTo (fun j => if j = k then 1 else 0) m := by
      have hgen : ∀ r, k < r → 1 ≤ E34OE.sumTo (fun j => if j = k then 1 else 0) r := by
        intro r; induction r with
        | zero => omega
        | succ r ih =>
          intro hkr; simp only [E34OE.sumTo]
          by_cases he : r = k
          · simp [he]
          · have := ih (by omega); omega
      exact hgen m hk
    omega
  refine ⟨⟨hp, hconst_p⟩, fun k hk => ?_⟩
  have hcross := hpair_ge (2 * k + 1) (by omega)
  have hck := hconst_p k (by omega)
  have hne : π (2 * k) ≠ π (2 * (k + 1)) := fun heq => by
    have := hp.2.1 (2 * k) (2 * (k + 1)) (by omega) (by omega) heq; omega
  have e : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  rw [e] at hcross
  omega

theorem zero_oddEvenOverlap_is_divisorSnake (m : Nat) (hm : 1 ≤ m) (π : Nat → Nat)
    (hp : IsPerm (2 * m) π)
    (hdisj : ∀ s, s ∈ oddLenRuns (2 * m) π → s ∉ evenLenRuns (2 * m) π) :
    ∃ g, 1 ≤ g ∧ g ∣ m ∧
      ((∀ i, i < 2 * m → π i = divisorSnake m g i) ∨
       (∀ i, i < 2 * m → E34MomentChirality.revPerm (2 * m) π i = divisorSnake m g i)) := by
  have hnorm : ∀ (σ : Nat → Nat), IsPerm (2 * m) σ → σ 0 = 1 →
      (∀ s, s ∈ oddLenRuns (2 * m) σ → s ∉ evenLenRuns (2 * m) σ) →
      ∃ g, 1 ≤ g ∧ g ∣ m ∧ ∀ i, i < 2 * m → σ i = divisorSnake m g i := by
    intro σ hps h0 hds
    obtain ⟨hc, hmono⟩ := zero_oddEvenOverlap_forces_constPairSum_and_mono m σ hps hds
    let a : Nat → Nat := fun k => σ (2 * k)
    have ha_mono : ∀ i j, i < j → j < m → a i < a j := by
      intro i j hij hjm
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases he : i = j
        · subst he; exact hmono i (by omega)
        · exact Nat.lt_trans (ih (by omega) (by omega)) (hmono j (by omega))
    have ha_bd : ∀ k, k < m → 1 ≤ a k ∧ a k ≤ 2 * m := fun k hk => hps.1 (2 * k) (by omega)
    have ha_disj : ∀ i j, i < m → j < m → a i + a j ≠ 2 * m + 1 := by
      intro i j hi hj heq
      have h1 : σ (2 * j + 1) = a i := by have := hc.2 j hj; dsimp [a] at heq ⊢; omega
      have h2 := hps.2.1 (2 * i) (2 * j + 1) (by omega) (by omega) h1.symm
      omega
    have hpart : ∀ v, 1 ≤ v → v ≤ 2 * m → (∃ k, k < m ∧ a k = v) ∨ (∃ k, k < m ∧ a k = 2 * m + 1 - v) := by
      intro v hv1 hv2
      obtain ⟨idx, hidx, hsig⟩ := hps.2.2 v hv1 hv2
      rcases Nat.mod_two_eq_zero_or_one idx with h0' | h1'
      · left; refine ⟨idx / 2, by omega, ?_⟩; dsimp [a]; rw [show 2 * (idx / 2) = idx by omega]; exact hsig
      · right; refine ⟨idx / 2, by omega, ?_⟩
        have hck := hc.2 (idx / 2) (by omega)
        have he : 2 * (idx / 2) + 1 = idx := by omega
        rw [he, hsig] at hck; dsimp [a]; omega
    let D := 2 * m + 1 - a (m - 1)
    have hgap : ∀ i, i + 1 < m → a (i + 1) - a i = 1 ∨ a (i + 1) - a i = D := by
      intro i hi
      let gap := a (i + 1) - a i
      have hgap_pos : 1 ≤ gap := by have := hmono i hi; dsimp [gap, a] at *; omega
      have hgap_le : gap ≤ 2 * m := by have := ha_bd (i + 1) (by omega); dsimp [gap] at *; omega
      have hev : (2 * m + 1) + gap ∈ evenLenRuns (2 * m) σ := by
        rw [mem_evenLenRuns_iff]
        refine ⟨2 * i + 1, 1, by omega, by omega, rfl, ?_⟩
        have hseg := E34OE.seg_eq σ (2 * i + 1) 1
        have e : 2 * i + 1 + (1 + 1) = 2 * (i + 1) + 1 := by omega
        rw [e] at hseg
        have hdiff := constPairSum_segSum_odd_odd m σ hc i 1 (by omega) (hmono i hi)
        simp only [Nat.one_mul] at hdiff; dsimp [gap, a]; omega
      rcases hpart gap hgap_pos hgap_le with ⟨k, hkm, hkeq⟩ | ⟨j, hjm, hjeq⟩
      · by_cases hk0 : k = 0
        · left; subst hk0; dsimp [a] at hkeq; omega
        · exfalso
          have hodd : (2 * m + 1) + gap ∈ oddLenRuns (2 * m) σ := by
            rw [mem_oddLenRuns_iff]
            refine ⟨2 * (k - 1), 2, by omega, by omega, rfl, ?_⟩
            have hseg := E34OE.seg_eq σ (2 * (k - 1)) 2
            have e : 2 * (k - 1) + (2 + 1) = 2 * ((k - 1) + 1) + 1 := by omega
            rw [e] at hseg
            have hdiff := constPairSum_segSum_even_odd m σ hc (k - 1) 1 (by omega)
            have ek : (k - 1) + 1 = k := by omega
            have hmi : σ (2 * i) < σ (2 * (i + 1)) := hmono i hi
            rw [ek, Nat.one_mul] at hdiff
            rw [ek] at hseg
            dsimp [a, gap] at hkeq ⊢; omega
          exact hds _ hodd hev
      · by_cases hjm1 : j = m - 1
        · right; subst hjm1; dsimp [D]; omega
        · exfalso
          have hodd : (2 * m + 1) + gap ∈ oddLenRuns (2 * m) σ := by
            rw [mem_oddLenRuns_iff]
            refine ⟨2 * j + 1, 2, by omega, by omega, rfl, ?_⟩
            have hseg := E34OE.seg_eq σ (2 * j + 1) 2
            have e : 2 * j + 1 + (2 + 1) = 2 * (j + 1 + 1) := by omega
            rw [e] at hseg
            have hbdj := ha_bd j hjm
            have hdiff := constPairSum_segSum_odd_even m σ hc j 1 (by omega) (by dsimp [a] at hbdj; omega)
            have hmi : σ (2 * i) < σ (2 * (i + 1)) := hmono i hi
            rw [Nat.one_mul] at hdiff
            dsimp [a, gap] at hjeq hgap_le hbdj ⊢; omega
          exact hds _ hodd hev
    by_cases hall1 : ∀ k, k < m → a k = k + 1
    · refine ⟨m, hm, Nat.dvd_refl m, fun i hi => ?_⟩
      unfold divisorSnake divisorSnakeA
      have hdiv : (i / 2) / m = 0 := Nat.div_eq_of_lt (by omega)
      have hmod : (i / 2) % m = i / 2 := Nat.mod_eq_of_lt (by omega)
      have ha_val := hall1 (i / 2) (by omega)
      rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
      · simp only [hi0, ↓reduceIte, hdiv, hmod, Nat.mul_zero, Nat.zero_add]
        have e : 2 * (i / 2) = i := by omega
        dsimp [a] at ha_val; rwa [e] at ha_val
      · simp only [hi1, ↓reduceIte, show (1 : Nat) = 0 ↔ False by decide, hdiv, hmod, Nat.mul_zero, Nat.zero_add]
        have hck := hc.2 (i / 2) (by omega)
        have e : 2 * (i / 2) + 1 = i := by omega
        rw [e] at hck; dsimp [a] at ha_val; omega
    · have hex_g : ∃ g, 1 ≤ g ∧ g < m ∧ (∀ k, k < g → a k = k + 1) ∧ a g ≠ g + 1 := by
        have hgen : ∀ r, r ≤ m → (∃ k, k < r ∧ a k ≠ k + 1) →
            ∃ g, g < r ∧ (∀ k, k < g → a k = k + 1) ∧ a g ≠ g + 1 := by
          intro r; induction r with
          | zero => intro _ ⟨k, hk, _⟩; omega
          | succ r ih =>
            intro hr hex
            by_cases hpre : ∃ k, k < r ∧ a k ≠ k + 1
            · obtain ⟨g, hgr, h1, h2⟩ := ih (by omega) hpre
              exact ⟨g, by omega, h1, h2⟩
            · obtain ⟨k, hkr, hne⟩ := hex
              have hkr_eq : k = r := by
                apply Classical.byContradiction; intro hk'
                exact hpre ⟨k, by omega, hne⟩
              subst hkr_eq
              refine ⟨k, by omega, fun j hj => ?_, hne⟩
              apply Classical.byContradiction; intro hne'
              exact hpre ⟨j, hj, hne'⟩
        have hex0 : ∃ k, k < m ∧ a k ≠ k + 1 :=
          Classical.byContradiction fun h => hall1 fun k hk =>
            Classical.byContradiction fun hne => h ⟨k, hk, hne⟩
        obtain ⟨g, hgm, hpre, hne⟩ := hgen m (Nat.le_refl m) hex0
        have hg1 : 1 ≤ g := by
          by_cases hg0 : g = 0
          · subst hg0; exfalso; exact hne h0
          · omega
        exact ⟨g, hg1, hgm, hpre, hne⟩
      obtain ⟨g, hg1, hgm, hpre, hg_ne⟩ := hex_g
      have hg_gt : g + 1 < a g := by
        have h1 := hmono (g - 1) (by omega)
        have hprev := hpre (g - 1) (by omega)
        have e : g - 1 + 1 = g := by omega
        dsimp [a] at h1 hprev hg_ne ⊢; rw [e] at h1; omega
      have hnot_gp1 : ∀ k, k < m → a k ≠ g + 1 := by
        intro k hkm
        by_cases hkg : k < g
        · have := hpre k hkg; omega
        · by_cases hke : k = g
          · subst hke; omega
          · have := ha_mono g k (by omega) hkm; omega
      have hD_le : D ≤ g + 1 := by
        rcases hpart (g + 1) (by omega) (by omega) with ⟨k, hkm, hkeq⟩ | ⟨k, hkm, hkeq⟩
        · exact absurd hkeq (hnot_gp1 k hkm)
        · have hle : a k ≤ a (m - 1) := by
            by_cases he : k = m - 1
            · rw [he]; exact Nat.le_refl _
            · exact Nat.le_of_lt (ha_mono k (m - 1) (by omega) (by omega))
          dsimp [D]; omega
      have hD_ge : g + 1 ≤ D := by
        apply Classical.byContradiction; intro hlt
        have hD_pos : 1 ≤ D := by have := ha_bd (m - 1) (by omega); dsimp [D]; omega
        have hprev := hpre (D - 1) (by omega)
        have hdis := ha_disj (D - 1) (m - 1) (by omega) (by omega)
        dsimp [D] at hdis hprev; omega
      have hD_eq : D = g + 1 := by omega
      have ham1_eq : a (m - 1) = 2 * m - g := by
        have := ha_bd (m - 1) (by omega); dsimp [D] at hD_eq; omega
      let inA : Nat → Prop := fun x => ∃ k, k < m ∧ a k = x
      have hinA_iff : ∀ x, 1 ≤ x → x ≤ 2 * m → (inA x ↔ ¬ inA (2 * m + 1 - x)) := by
        intro x hx1 hx2
        constructor
        · rintro ⟨k, hkm, hkeq⟩ ⟨j, hjm, hjeq⟩
          exact ha_disj k j hkm hjm (by omega)
        · intro hnot
          rcases hpart x hx1 hx2 with h1 | h2
          · exact h1
          · exact absurd h2 hnot
      have hnot2m : ¬ inA (2 * m) := fun ⟨k, hkm, hkeq⟩ => by
        have hle : a k ≤ a (m - 1) := by
          by_cases he : k = m - 1
          · rw [he]; exact Nat.le_refl _
          · exact Nat.le_of_lt (ha_mono k (m - 1) (by omega) (by omega))
        omega
      have hgap_block : ∀ x, 1 ≤ x → x < 2 * m → inA x → ¬ inA (x + 1) →
          (∀ t, 1 ≤ t → t ≤ g → x + t ≤ 2 * m ∧ ¬ inA (x + t)) ∧
          (x + g + 1 ≤ 2 * m → inA (x + g + 1)) := by
        intro x hx1 hx2 ⟨i, him, hix⟩ hnot1
        by_cases hilast : i = m - 1
        · have hx_eq : x = 2 * m - g := by subst hilast; omega
          refine ⟨fun t ht1 htg => ⟨by omega, fun ⟨k, hkm, hkeq⟩ => ?_⟩, fun hle => by omega⟩
          have hle : a k ≤ a (m - 1) := by
            by_cases he : k = m - 1
            · rw [he]; exact Nat.le_refl _
            · exact Nat.le_of_lt (ha_mono k (m - 1) (by omega) (by omega))
          omega
        · have hne1 : a (i + 1) - a i ≠ 1 := fun h1 => hnot1 ⟨i + 1, by omega, by omega⟩
          have hstep : a (i + 1) = x + g + 1 := by
            rcases hgap i (by omega) with h1 | h2
            · exact absurd h1 hne1
            · have := hmono i (by omega); dsimp [a] at this hix h2 ⊢; omega
          have hbd_next := ha_bd (i + 1) (by omega)
          refine ⟨fun t ht1 htg => ⟨by omega, fun ⟨k, hkm, hkeq⟩ => ?_⟩, fun _ => ⟨i + 1, by omega, hstep⟩⟩
          by_cases hki : k ≤ i
          · have hle : a k ≤ a i := by
              by_cases he : k = i
              · rw [he]; exact Nat.le_refl _
              · exact Nat.le_of_lt (ha_mono k i (by omega) (by omega))
            omega
          · have hge : a (i + 1) ≤ a k := by
              by_cases he : i + 1 = k
              · rw [he]; exact Nat.le_refl _
              · exact Nat.le_of_lt (ha_mono (i + 1) k (by omega) hkm)
            omega
      have hrun_block : ∀ x, 1 ≤ x → x < 2 * m → ¬ inA x → inA (x + 1) →
          (∀ t, 1 ≤ t → t ≤ g → x + t ≤ 2 * m ∧ inA (x + t)) ∧
          (x + g + 1 ≤ 2 * m → ¬ inA (x + g + 1)) := by
        intro x hx1 hx2 hnotx hinx1
        have hex_z : ∃ z, x + 1 ≤ z ∧ z < 2 * m ∧ (∀ u, x + 1 ≤ u → u ≤ z → inA u) ∧ ¬ inA (z + 1) := by
          have hgen : ∀ rem r, 2 * m - (x + 1 + r) = rem → 1 ≤ r → x + 1 + r ≤ 2 * m →
              (∀ u, x + 1 ≤ u → u < x + 1 + r → inA u) →
              ∃ z, x + 1 ≤ z ∧ z < 2 * m ∧ (∀ u, x + 1 ≤ u → u ≤ z → inA u) ∧ ¬ inA (z + 1) := by
            intro rem
            induction rem with
            | zero =>
              intro r hd hr1 hle hall
              have he : x + 1 + r = 2 * m := by omega
              refine ⟨2 * m - 1, by omega, by omega, fun u hu1 hu2 => hall u hu1 (by omega), ?_⟩
              rwa [show 2 * m - 1 + 1 = 2 * m by omega]
            | succ rem ih =>
              intro r hd hr1 hle hall
              by_cases hnext : inA (x + 1 + r)
              · exact ih (r + 1) (by omega) (by omega) (by omega) (fun u hu1 hu2 => by
                  by_cases he : u = x + 1 + r
                  · subst he; exact hnext
                  · exact hall u hu1 (by omega))
              · refine ⟨x + r, by omega, by omega, fun u hu1 hu2 => hall u hu1 (by omega), ?_⟩
                rwa [show x + r + 1 = x + 1 + r by omega]
          by_cases hx1_eq : x + 1 = 2 * m
          · exfalso; rw [hx1_eq] at hinx1; exact hnot2m hinx1
          · exact hgen (2 * m - (x + 2)) 1 (by omega) (by omega) (by omega)
              (fun u hu1 hu2 => by rw [show u = x + 1 by omega]; exact hinx1)
        obtain ⟨z, hxz, hz2m, hrun_z, hnot_z1⟩ := hex_z
        let y := 2 * m - z
        have hy1 : 1 ≤ y := by omega
        have hy2m : y < 2 * m := by omega
        have hy_in : inA y := (hinA_iff y hy1 (by omega)).mpr (by rwa [show 2 * m + 1 - y = z + 1 by dsimp [y]; omega])
        have hy1_not : ¬ inA (y + 1) := fun h =>
          ((hinA_iff (y + 1) (by omega) (by omega)).mp h)
            (by rw [show 2 * m + 1 - (y + 1) = z by dsimp [y]; omega]; exact hrun_z z hxz (Nat.le_refl z))
        have ⟨hgb1, hgb2⟩ := hgap_block y hy1 hy2m hy_in hy1_not
        have hy_g_le : y + g ≤ 2 * m := (hgb1 g (by omega) (Nat.le_refl g)).1
        have hz_le_xg : z ≤ x + g := by
          apply Classical.byContradiction; intro hgt
          have h1 : y + g + 1 ≤ 2 * m := by omega
          have hin_yg1 : inA (y + g + 1) := hgb2 h1
          have hnot_zg : ¬ inA (z - g) := by
            have := (hinA_iff (y + g + 1) (by omega) (by omega)).mp hin_yg1
            rwa [show 2 * m + 1 - (y + g + 1) = z - g by dsimp [y]; omega] at this
          exact hnot_zg (hrun_z (z - g) (by omega) (by omega))
        have hz_ge_xg : x + g ≤ z := by
          apply Classical.byContradiction; intro hlt
          have hnot_yt := (hgb1 (z + 1 - x) (by omega) (by omega)).2
          have hsub_eq : 2 * m + 1 - x = y + (z + 1 - x) := by
            have haux : ∀ M a b : Nat, a ≤ b → b ≤ M → M + 1 - a = (M - b) + (b + 1 - a) := fun M a b _ _ => by omega
            exact haux (2 * m) x z (by omega) (by omega)
          have hinx : inA x := (hinA_iff x hx1 (by omega)).mpr (by rwa [hsub_eq])
          exact hnotx hinx
        have hz_eq : z = x + g := by omega
        refine ⟨fun t ht1 htg => ⟨by omega, hrun_z (x + t) (by omega) (by omega)⟩, fun _ => ?_⟩
        rwa [← hz_eq]
      have hperiodic : ∀ r, 2 * g * r < 2 * m →
          2 * g * (r + 1) ≤ 2 * m ∧
          (∀ s, 1 ≤ s → s ≤ g → inA (2 * g * r + s)) ∧
          (∀ s, 1 ≤ s → s ≤ g → ¬ inA (2 * g * r + g + s)) := by
        intro r
        induction r with
        | zero =>
          intro _
          have hA0 : ∀ s, 1 ≤ s → s ≤ g → inA s := fun s hs1 hsg => ⟨s - 1, by omega, by have := hpre (s - 1) (by omega); omega⟩
          have hnot_g1 : ¬ inA (g + 1) := fun ⟨k, hkm, hkeq⟩ => hnot_gp1 k hkm hkeq
          have ⟨hgb1, _⟩ := hgap_block g (by omega) (by omega) (hA0 g (by omega) (Nat.le_refl g)) hnot_g1
          refine ⟨by have := (hgb1 g (by omega) (Nat.le_refl g)).1; omega,
                  fun s hs1 hsg => by simpa using hA0 s hs1 hsg,
                  fun s hs1 hsg => by simpa using (hgb1 s hs1 hsg).2⟩
        | succ r ih =>
          intro hlt
          have hprev_lt : 2 * g * r < 2 * m := by
            have : 2 * g * (r + 1) = 2 * g * r + 2 * g := by rw [Nat.mul_add, Nat.mul_one]
            omega
          have ⟨hle_prev, hA_prev, hnot_prev⟩ := ih hprev_lt
          have hprev_in : inA (2 * g * r + g) := hA_prev g (by omega) (Nat.le_refl g)
          have hprev_not1 : ¬ inA (2 * g * r + g + 1) := hnot_prev 1 (by omega) (by omega)
          have hmul_step : 2 * g * (r + 1) = 2 * g * r + 2 * g := by rw [Nat.mul_add, Nat.mul_one]
          have ⟨_, hnext_in⟩ := hgap_block (2 * g * r + g) (by omega) (by omega) hprev_in hprev_not1
          have hstart_in : inA (2 * g * (r + 1) + 1) := by
            have e : 2 * g * r + g + g + 1 = 2 * g * (r + 1) + 1 := by omega
            rw [← e]; exact hnext_in (by omega)
          have hprev_end_not : ¬ inA (2 * g * (r + 1)) := by
            have e : 2 * g * r + g + g = 2 * g * (r + 1) := by omega
            rw [← e]; exact hnot_prev g (by omega) (Nat.le_refl g)
          have ⟨hrb1, hrb2⟩ := hrun_block (2 * g * (r + 1)) (by omega) hlt hprev_end_not hstart_in
          have hmid_in : inA (2 * g * (r + 1) + g) := (hrb1 g (by omega) (Nat.le_refl g)).2
          have hmid_le : 2 * g * (r + 1) + g < 2 * m := by
            have hle' := (hrb1 g (by omega) (Nat.le_refl g)).1
            by_cases heq : 2 * g * (r + 1) + g = 2 * m
            · rw [heq] at hmid_in; exact absurd hmid_in hnot2m
            · omega
          have hmid_not1 : ¬ inA (2 * g * (r + 1) + g + 1) := hrb2 (by omega)
          have ⟨hgb1', _⟩ := hgap_block (2 * g * (r + 1) + g) (by omega) hmid_le hmid_in hmid_not1
          have hmul_step2 : 2 * g * (r + 1 + 1) = 2 * g * (r + 1) + 2 * g := by rw [Nat.mul_add, Nat.mul_one]
          refine ⟨by have := (hgb1' g (by omega) (Nat.le_refl g)).1; omega,
                  fun s hs1 hsg => (hrb1 s hs1 hsg).2,
                  fun s hs1 hsg => (hgb1' s hs1 hsg).2⟩
      have hdvd : g ∣ m := by
        by_cases hrem : m % g = 0
        · exact Nat.dvd_of_mod_eq_zero hrem
        · exfalso
          have hdm := Nat.div_add_mod m g
          have hlt : 2 * g * (m / g) < 2 * m := by
            have : 2 * g * (m / g) = 2 * (g * (m / g)) := Nat.mul_assoc 2 g (m / g)
            omega
          have hle := (hperiodic (m / g) hlt).1
          have : 2 * g * (m / g + 1) = 2 * (g * (m / g)) + 2 * g := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
          have hmod_lt : m % g < g := Nat.mod_lt m (by omega)
          omega
      have ha_eq_ds : ∀ k, k < m → a k = divisorSnakeA g k := by
        have hmem_iff : ∀ x, 1 ≤ x → x ≤ 2 * m → (inA x ↔ ∃ k, k < m ∧ divisorSnakeA g k = x) := by
          intro x hx1 hx2
          obtain ⟨q, hm_eq⟩ := hdvd
          let r := (x - 1) / (2 * g)
          let s := (x - 1) % (2 * g)
          have h2g : 0 < 2 * g := by omega
          have hs_lt : s < 2 * g := Nat.mod_lt (x - 1) h2g
          have hx_eq : x - 1 = 2 * g * r + s := (Nat.div_add_mod (x - 1) (2 * g)).symm
          have hr_lt : 2 * g * r < 2 * m := by omega
          have ⟨_, h1, h2⟩ := hperiodic r hr_lt
          constructor
          · intro hinx
            have hsg : s < g := by
              apply Classical.byContradiction; intro hge
              have hnot := h2 (s + 1 - g) (by omega) (by omega)
              have ex : 2 * g * r + g + (s + 1 - g) = x := by omega
              rw [ex] at hnot; exact hnot hinx
            refine ⟨r * g + s, ?_, ?_⟩
            · have hrq : r < q := by
                have h2gq : 2 * g * q = 2 * m := by rw [hm_eq, Nat.mul_assoc]
                apply Classical.byContradiction; intro hge
                have := Nat.mul_le_mul_left (2 * g) (show q ≤ r by omega)
                omega
              have hle' : g * (r + 1) ≤ g * q := Nat.mul_le_mul_left g (by omega)
              have : r * g + g = g * (r + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
              omega
            · unfold divisorSnakeA
              rw [Nat.mul_comm r g, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hsg,
                  Nat.mul_add_mod, Nat.mod_eq_of_lt hsg]
              simp only [Nat.add_zero]; omega
          · rintro ⟨k, hkm, rfl⟩
            have hkm' : k % g < g := Nat.mod_lt k (by omega)
            have hsub1 : divisorSnakeA g k - 1 = 2 * g * (k / g) + k % g := by unfold divisorSnakeA; omega
            have hkr : r = k / g := by
              dsimp [r]
              have hlt' : k % g < 2 * g := by omega
              rw [hsub1, Nat.mul_add_div h2g, Nat.div_eq_of_lt hlt', Nat.add_zero]
            have hmem := h1 (k % g + 1) (by omega) (by omega)
            rw [hkr] at hmem
            have he : 2 * g * (k / g) + (k % g + 1) = divisorSnakeA g k := by unfold divisorSnakeA; omega
            rwa [he] at hmem
        have hstrict_eq : ∀ (f1 f2 : Nat → Nat),
            (∀ i j, i < j → j < m → f1 i < f1 j) →
            (∀ i j, i < j → j < m → f2 i < f2 j) →
            (∀ k, k < m → ∃ j, j < m ∧ f2 j = f1 k) →
            (∀ k, k < m → ∃ j, j < m ∧ f1 j = f2 k) →
            ∀ k, k < m → f1 k = f2 k := by
          intro f1 f2 hm1 hm2 h12 h21 k
          induction k with
          | zero =>
            intro h0m
            obtain ⟨j1, hj1, he1⟩ := h12 0 h0m
            obtain ⟨j2, hj2, he2⟩ := h21 0 h0m
            have hle1 : f2 0 ≤ f1 0 := by
              rw [← he1]; by_cases hj : j1 = 0
              · rw [hj]; exact Nat.le_refl _
              · exact Nat.le_of_lt (hm2 0 j1 (by omega) hj1)
            have hle2 : f1 0 ≤ f2 0 := by
              rw [← he2]; by_cases hj : j2 = 0
              · rw [hj]; exact Nat.le_refl _
              · exact Nat.le_of_lt (hm1 0 j2 (by omega) hj2)
            omega
          | succ k ih =>
            intro hkm
            have ih' := ih (by omega)
            obtain ⟨j1, hj1, he1⟩ := h12 (k + 1) hkm
            obtain ⟨j2, hj2, he2⟩ := h21 (k + 1) hkm
            have hj1_ge : k + 1 ≤ j1 := by
              apply Classical.byContradiction; intro hlt
              have h1 := hm1 k (k + 1) (by omega) hkm
              have h2 : f2 j1 ≤ f2 k := by
                by_cases he : j1 = k
                · rw [he]; exact Nat.le_refl _
                · exact Nat.le_of_lt (hm2 j1 k (by omega) (by omega))
              omega
            have hj2_ge : k + 1 ≤ j2 := by
              apply Classical.byContradiction; intro hlt
              have h1 := hm2 k (k + 1) (by omega) hkm
              have h2 : f1 j2 ≤ f1 k := by
                by_cases he : j2 = k
                · rw [he]; exact Nat.le_refl _
                · exact Nat.le_of_lt (hm1 j2 k (by omega) (by omega))
              omega
            have hle1 : f2 (k + 1) ≤ f1 (k + 1) := by
              rw [← he1]; by_cases he : k + 1 = j1
              · rw [he]; exact Nat.le_refl _
              · exact Nat.le_of_lt (hm2 (k + 1) j1 (by omega) hj1)
            have hle2 : f1 (k + 1) ≤ f2 (k + 1) := by
              rw [← he2]; by_cases he : k + 1 = j2
              · rw [he]; exact Nat.le_refl _
              · exact Nat.le_of_lt (hm1 (k + 1) j2 (by omega) hj2)
            omega
        exact hstrict_eq a (divisorSnakeA g) ha_mono
          (fun i j hij _ => divisorSnakeA_strict_mono g i j hg1 hij)
          (fun k hk => (hmem_iff (a k) (ha_bd k hk).1 (ha_bd k hk).2).mp ⟨k, hk, rfl⟩)
          (fun k hk => (hmem_iff (divisorSnakeA g k) (divisorSnakeA_bounds m g k hg1 hdvd hk).1
            (divisorSnakeA_bounds m g k hg1 hdvd hk).2).mpr ⟨k, hk, rfl⟩)
      refine ⟨g, hg1, hdvd, fun i hi => ?_⟩
      unfold divisorSnake
      have ha_val := ha_eq_ds (i / 2) (by omega)
      rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
      · simp only [hi0, ↓reduceIte]
        have e : 2 * (i / 2) = i := by omega
        dsimp [a] at ha_val; rwa [e] at ha_val
      · simp only [hi1, ↓reduceIte, show (1 : Nat) = 0 ↔ False by decide]
        have hck := hc.2 (i / 2) (by omega)
        have e : 2 * (i / 2) + 1 = i := by omega
        rw [e] at hck; dsimp [a] at ha_val; omega
  obtain ⟨hc, hmono⟩ := zero_oddEvenOverlap_forces_constPairSum_and_mono m π hp hdisj
  obtain ⟨idx, hidx, hpi1⟩ := hp.2.2 1 (by decide) (by omega)
  rcases Nat.mod_two_eq_zero_or_one idx with hi0 | hi1
  · have h0 : π 0 = 1 := by
      by_cases hkz : idx / 2 = 0
      · have : idx = 0 := by omega
        subst this; exact hpi1
      · exfalso
        have hlt : π 0 < π (2 * (idx / 2)) := by
          have hgen : ∀ r, 0 < r → r < m → π 0 < π (2 * r) := by
            intro r; induction r with
            | zero => omega
            | succ r ih =>
              intro _ hrm
              by_cases hr0 : r = 0
              · subst hr0; exact hmono 0 (by omega)
              · exact Nat.lt_trans (ih (by omega) (by omega)) (hmono r (by omega))
          exact hgen (idx / 2) (by omega) (by omega)
        have e : 2 * (idx / 2) = idx := by omega
        rw [e, hpi1] at hlt
        have := (hp.1 0 (by omega)).1; omega
    obtain ⟨g, hg1, hdvd, heq⟩ := hnorm π hp h0 hdisj
    exact ⟨g, hg1, hdvd, Or.inl heq⟩
  · have hlast : idx = 2 * m - 1 := by
      have hck := hc.2 (idx / 2) (by omega)
      have e : 2 * (idx / 2) + 1 = idx := by omega
      rw [e, hpi1] at hck
      by_cases hkm : idx / 2 = m - 1
      · omega
      · exfalso
        have hlt : π (2 * (idx / 2)) < π (2 * (m - 1)) := by
          have hgen : ∀ r, idx / 2 < r → r < m → π (2 * (idx / 2)) < π (2 * r) := by
            intro r; induction r with
            | zero => omega
            | succ r ih =>
              intro hir hrm
              by_cases he : idx / 2 = r
              · subst he; exact hmono (idx / 2) (by omega)
              · exact Nat.lt_trans (ih (by omega) (by omega)) (hmono r (by omega))
          exact hgen (m - 1) (by omega) (by omega)
        have hbd := (hp.1 (2 * (m - 1)) (by omega)).2
        omega
    have hrev0 : E34MomentChirality.revPerm (2 * m) π 0 = 1 := by
      unfold E34MomentChirality.revPerm; rw [Nat.sub_zero, ← hlast]; exact hpi1
    have hrev_perm : IsPerm (2 * m) (E34MomentChirality.revPerm (2 * m) π) := by
      refine ⟨fun i hi => hp.1 (2 * m - 1 - i) (by omega),
              fun i j hi hj heq => by have := hp.2.1 _ _ (by omega) (by omega) heq; omega,
              fun y hy1 hy2 => ?_⟩
      obtain ⟨j, hj, hpy⟩ := hp.2.2 y hy1 hy2
      refine ⟨2 * m - 1 - j, by omega, ?_⟩
      unfold E34MomentChirality.revPerm
      rwa [show 2 * m - 1 - (2 * m - 1 - j) = j by omega]
    have hrev_disj : ∀ s, s ∈ oddLenRuns (2 * m) (E34MomentChirality.revPerm (2 * m) π) →
        s ∉ evenLenRuns (2 * m) (E34MomentChirality.revPerm (2 * m) π) := by
      have hseg_rev : ∀ u d, u < 2 * m → d < 2 * m - u →
          segSum (E34MomentChirality.revPerm (2 * m) π) u (u + d) =
          segSum π (2 * m - 1 - (u + d)) (2 * m - 1 - u) := by
        intro u d hu hd
        unfold segSum
        have e1 : u + d + 1 - u = d + 1 := by omega
        have e2 : 2 * m - 1 - u + 1 - (2 * m - 1 - (u + d)) = d + 1 := by omega
        rw [e1, e2]
        have hgen : ∀ k, u + k ≤ 2 * m →
            rangeSum (E34MomentChirality.revPerm (2 * m) π) u k = rangeSum π (2 * m - u - k) k := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ih =>
            intro huk
            simp only [rangeSum]
            rw [ih (by omega)]
            unfold E34MomentChirality.revPerm
            have hadd := E34OE.rangeSum_add π (2 * m - u - (k + 1)) 1 k
            have e3 : 1 + k = k + 1 := by omega
            have e4 : 2 * m - u - (k + 1) + 1 = 2 * m - u - k := by omega
            have e5 : 2 * m - 1 - (u + k) = 2 * m - u - (k + 1) := by omega
            rw [e3, e4] at hadd
            simp only [rangeSum, Nat.add_zero, Nat.zero_add] at hadd
            rw [hadd, e5]; omega
        have := hgen (d + 1) (by omega)
        rwa [show 2 * m - u - (d + 1) = 2 * m - 1 - (u + d) by omega] at this
      intro s ho he
      obtain ⟨u1, d1, hu1, hd1, hp1, rfl⟩ := (mem_oddLenRuns_iff (2 * m) _ s).mp ho
      obtain ⟨u2, d2, hu2, hd2, hp2, heq⟩ := (mem_evenLenRuns_iff (2 * m) _ _).mp he
      rw [hseg_rev u1 d1 hu1 hd1] at heq
      rw [hseg_rev u2 d2 hu2 hd2] at heq
      have ho' : segSum π (2 * m - 1 - (u1 + d1)) (2 * m - 1 - u1) ∈ oddLenRuns (2 * m) π := by
        rw [mem_oddLenRuns_iff]
        refine ⟨2 * m - 1 - (u1 + d1), d1, by omega, by omega, hp1, ?_⟩
        rw [show 2 * m - 1 - (u1 + d1) + d1 = 2 * m - 1 - u1 by omega]
      have he' : segSum π (2 * m - 1 - (u2 + d2)) (2 * m - 1 - u2) ∈ evenLenRuns (2 * m) π := by
        rw [mem_evenLenRuns_iff]
        refine ⟨2 * m - 1 - (u2 + d2), d2, by omega, by omega, hp2, ?_⟩
        rw [show 2 * m - 1 - (u2 + d2) + d2 = 2 * m - 1 - u2 by omega]
      rw [heq] at ho'
      exact hdisj _ ho' he'
    obtain ⟨g, hg1, hdvd, heq⟩ := hnorm _ hrev_perm hrev0 hrev_disj
    exact ⟨g, hg1, hdvd, Or.inr heq⟩

/-- **Exact Closed-Form Counts & Universal `1/4` Ceiling for `divisorSnake m g` (`g ∣ m`):**
    1. `(oddLenRuns (2m) (divisorSnake m g)).eraseDups.length = m * (m + 1)`.
    2. `(evenLenRuns (2m) (divisorSnake m g)).eraseDups.length = 3 * m - g - m / g`.
    3. `distinctSumCount (2m) (divisorSnake m g) = m * m + 4 * m - g - m / g`.
    4. Every `IsPerm (2m) π` with `I(π) = 0` satisfies `distinctSumCount (2m) π ≤ m * m + 4 * m - 2`! -/
theorem divisorSnake_exact_counts (m g : Nat) (hg : 1 ≤ g) (hdvd : g ∣ m) :
    (oddLenRuns (2 * m) (divisorSnake m g)).eraseDups.length = m * (m + 1) ∧
    (evenLenRuns (2 * m) (divisorSnake m g)).eraseDups.length = 3 * m - g - m / g ∧
    distinctSumCount (2 * m) (divisorSnake m g) = m * m + 4 * m - g - m / g := by
  -- Use explicit Nodup target lists for both `oddLenRuns` and `evenLenRuns`!
  have hc := divisorSnake_constPairSum m g hg hdvd
  have hpi_e : ∀ k, k < m → divisorSnake m g (2 * k) = divisorSnakeA g k := by
    intro k _; unfold divisorSnake
    simp [Nat.mul_mod_right, Nat.mul_div_right k (by decide : 0 < 2)]
  -- 1. Exact Nodup target list for oddLenRuns (length `m*(m+1)`):
  -- For each `r < m`: `rM + a_k` (`r ≤ k < m`, count `m - r`) and `rM + (M - a_i)` (`i < m - r`, count `m - r`).
  let T_odd : List Nat := (List.range m).flatMap fun r =>
    ((List.range (m - r)).map fun t => r * (2 * m + 1) + divisorSnakeA g (r + t)) ++
    ((List.range (m - r)).map fun i => r * (2 * m + 1) + (2 * m + 1 - divisorSnakeA g i))
  have hT_odd_len : T_odd.length = m * (m + 1) := by
    dsimp [T_odd]
    have hgen : ∀ k, k ≤ m →
        ((List.range k).flatMap fun r =>
          ((List.range (m - r)).map fun t => r * (2 * m + 1) + divisorSnakeA g (r + t)) ++
          ((List.range (m - r)).map fun i => r * (2 * m + 1) + (2 * m + 1 - divisorSnakeA g i))).length =
        k * (2 * m + 1 - k) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.flatMap_append, List.length_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.length_map, List.length_range]
        have := ih (by omega)
        have e1 : 2 * m + 1 - k = (2 * m + 1 - (k + 1)) + 1 := by omega
        have e2 : (k + 1) * (2 * m + 1 - (k + 1)) = k * (2 * m + 1 - k) + 2 * (m - k) := by
          rw [e1]; grind
        omega
    have h := hgen m (Nat.le_refl m)
    rwa [show 2 * m + 1 - m = m + 1 by omega] at h
  have hT_odd_nd : T_odd.Nodup := by
    have happ : ∀ {α : Type} (l1 l2 : List α), l1.Nodup → l2.Nodup → (∀ x ∈ l1, x ∉ l2) → (l1 ++ l2).Nodup := by
      intro α l1 l2 hl1 hl2 hdj; induction l1 with
      | nil => exact hl2
      | cons a as iha =>
        rw [List.nodup_cons] at hl1; simp only [List.cons_append, List.nodup_cons]
        refine ⟨fun hm => ?_, iha hl1.2 (fun y hy => hdj y (List.mem_cons_of_mem a hy))⟩
        rcases List.mem_append.mp hm with h1 | h2
        · exact hl1.1 h1
        · exact hdj a (List.mem_cons_self ..) h2
    have hgen : ∀ k, k ≤ m →
        ((List.range k).flatMap fun r =>
          ((List.range (m - r)).map fun t => r * (2 * m + 1) + divisorSnakeA g (r + t)) ++
          ((List.range (m - r)).map fun i => r * (2 * m + 1) + (2 * m + 1 - divisorSnakeA g i))).Nodup := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.flatMap_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hnd1 := ih (by omega)
        have hndA : ((List.range (m - k)).map fun t => k * (2 * m + 1) + divisorSnakeA g (k + t)).Nodup :=
          E34TwoAxis.nodup_range_map _ _ (fun t1 t2 _ _ heq => by
            by_cases h1 : t1 < t2
            · have := divisorSnakeA_strict_mono g (k + t1) (k + t2) hg (by omega); omega
            · by_cases h2 : t2 < t1
              · have := divisorSnakeA_strict_mono g (k + t2) (k + t1) hg (by omega); omega
              · omega)
        have hndB : ((List.range (m - k)).map fun i => k * (2 * m + 1) + (2 * m + 1 - divisorSnakeA g i)).Nodup :=
          E34TwoAxis.nodup_range_map _ _ (fun i1 i2 hi1 hi2 heq => by
            have hb1 := divisorSnakeA_bounds m g i1 hg hdvd (by omega)
            have hb2 := divisorSnakeA_bounds m g i2 hg hdvd (by omega)
            by_cases h1 : i1 < i2
            · have := divisorSnakeA_strict_mono g i1 i2 hg h1; omega
            · by_cases h2 : i2 < i1
              · have := divisorSnakeA_strict_mono g i2 i1 hg h2; omega
              · omega)
        have hdisjAB : ∀ x ∈ ((List.range (m - k)).map fun t => k * (2 * m + 1) + divisorSnakeA g (k + t)),
            x ∉ ((List.range (m - k)).map fun i => k * (2 * m + 1) + (2 * m + 1 - divisorSnakeA g i)) := by
          intro x hx1 hx2
          simp only [List.mem_map, List.mem_range] at hx1 hx2
          obtain ⟨t, ht, rfl⟩ := hx1; obtain ⟨i, hi, heq⟩ := hx2
          have hb := divisorSnakeA_bounds m g i hg hdvd (by omega)
          have := divisorSnakeA_disj_comp m g (k + t) i hg hdvd (by omega) (by omega)
          omega
        have hnd2 := happ _ _ hndA hndB hdisjAB
        have hdisj12 : ∀ x ∈ ((List.range k).flatMap fun r =>
              ((List.range (m - r)).map fun t => r * (2 * m + 1) + divisorSnakeA g (r + t)) ++
              ((List.range (m - r)).map fun i => r * (2 * m + 1) + (2 * m + 1 - divisorSnakeA g i))),
            x ∉ (((List.range (m - k)).map fun t => k * (2 * m + 1) + divisorSnakeA g (k + t)) ++
                 ((List.range (m - k)).map fun i => k * (2 * m + 1) + (2 * m + 1 - divisorSnakeA g i))) := by
          intro x hx1 hx2
          simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_range] at hx1 hx2
          obtain ⟨r, hr, hrx⟩ := hx1
          have hq1 : x / (2 * m + 1) = r := by
            rcases hrx with ⟨t, ht, rfl⟩ | ⟨i, hi, rfl⟩
            · have hb := divisorSnakeA_bounds m g (r + t) hg hdvd (by omega)
              rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
            · have hb := divisorSnakeA_bounds m g i hg hdvd (by omega)
              rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hq2 : x / (2 * m + 1) = k := by
            rcases hx2 with ⟨t, ht, rfl⟩ | ⟨i, hi, rfl⟩
            · have hb := divisorSnakeA_bounds m g (k + t) hg hdvd (by omega)
              rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
            · have hb := divisorSnakeA_bounds m g i hg hdvd (by omega)
              rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
          omega
        exact happ _ _ hnd1 hnd2 hdisj12
    exact hgen m (Nat.le_refl m)
  have hodd_iff : ∀ s, s ∈ oddLenRuns (2 * m) (divisorSnake m g) ↔ s ∈ T_odd := by
    intro s; rw [mem_oddLenRuns_iff]
    dsimp [T_odd]
    simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨u, d, hu, hd, hpar, rfl⟩
      have hseg := E34OE.seg_eq (divisorSnake m g) u d
      let r := d / 2
      refine ⟨r, by omega, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1
      · left; let i := u / 2
        refine ⟨i, by omega, ?_⟩
        have h1 := constPairSum_segSum_even_odd m _ hc i r (by omega)
        rw [hpi_e (i + r) (by omega)] at h1
        have e1 : 2 * i = u := by omega
        have e2 : 2 * (i + r) + 1 = u + (d + 1) := by omega
        rw [e1, e2] at h1; rw [Nat.add_comm r i]; omega
      · right; let i := u / 2
        refine ⟨i, by omega, ?_⟩
        have hba := divisorSnakeA_bounds m g i hg hdvd (by omega)
        have h1 := constPairSum_segSum_odd_even m _ hc i r (by omega) (by rw [hpi_e i (by omega)]; omega)
        rw [hpi_e i (by omega)] at h1
        have e1 : 2 * i + 1 = u := by omega
        have e2 : 2 * (i + r + 1) = u + (d + 1) := by omega
        rw [e1, e2] at h1; omega
    · rintro ⟨r, hr, ⟨t, ht, rfl⟩ | ⟨i, hi, rfl⟩⟩
      · refine ⟨2 * t, 2 * r, by omega, by omega, by omega, ?_⟩
        have hseg := E34OE.seg_eq (divisorSnake m g) (2 * t) (2 * r)
        have h1 := constPairSum_segSum_even_odd m _ hc t r (by omega)
        rw [hpi_e (t + r) (by omega)] at h1
        have e1 : 2 * t + (2 * r + 1) = 2 * (r + t) + 1 := by omega
        rw [e1] at hseg; rw [Nat.add_comm t r] at h1; omega
      · refine ⟨2 * i + 1, 2 * r, by omega, by omega, by omega, ?_⟩
        have hseg := E34OE.seg_eq (divisorSnake m g) (2 * i + 1) (2 * r)
        have hba := divisorSnakeA_bounds m g i hg hdvd (by omega)
        have h1 := constPairSum_segSum_odd_even m _ hc i r (by omega) (by rw [hpi_e i (by omega)]; omega)
        rw [hpi_e i (by omega)] at h1
        have e1 : 2 * i + 1 + (2 * r + 1) = 2 * (i + r + 1) := by omega
        rw [e1] at hseg; omega
  have hodd_len : (oddLenRuns (2 * m) (divisorSnake m g)).eraseDups.length = m * (m + 1) := by
    have h1 := E34OE.length_le_of_nodup_subset (E34OE.nodup_eraseDups _) (fun x hx => (hodd_iff x).mp (List.mem_eraseDups.mp hx))
    have h2 := E34OE.length_le_of_nodup_subset hT_odd_nd (fun x hx => List.mem_eraseDups.mpr ((hodd_iff x).mpr hx))
    omega
  let T_ev0 : List Nat := (List.range m).map fun r => (r + 1) * (2 * m + 1)
  let T_ev1 : List Nat := (List.range (m - 1)).map fun r =>
    (r + 1) * (2 * m + 1) + (2 * g * ((r + 1) / g) + (r + 1) % g)
  let T_ev2 : List Nat := ((List.range (m - 1)).filter (fun r => decide (1 ≤ (r + 1) % g ∧ (r + 1) + g ≤ m))).map fun r =>
    (r + 1) * (2 * m + 1) + (2 * g * ((r + 1) / g) + g + (r + 1) % g)
  let T_ev : List Nat := T_ev0 ++ T_ev1 ++ T_ev2
  have hT_ev_len : T_ev.length = 3 * m - g - m / g := by
    obtain ⟨d, rfl⟩ := hdvd
    have hdiv : (g * d) / g = d := Nat.mul_div_right d (by omega)
    dsimp [T_ev, T_ev0, T_ev1, T_ev2]
    simp only [List.length_append, List.length_map, List.length_range]
    have hcnt2 : ((List.range (g * d - 1)).filter (fun r => decide (1 ≤ (r + 1) % g ∧ r + 1 + g ≤ g * d))).length =
        (g - 1) * (d - 1) := by
      by_cases hd0 : d = 0
      · subst hd0; simp
      · have hfilt : ∀ k, k ≤ g * d - 1 →
            ((List.range k).filter (fun r => decide (1 ≤ (r + 1) % g ∧ r + 1 + g ≤ g * d))).length =
            if k ≤ g * (d - 1) then k - k / g else (g - 1) * (d - 1) := by
          intro k; induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            rw [List.range_succ, List.filter_append, List.length_append, ih (by omega)]
            simp only [List.filter_cons, List.filter_nil]
            have hgd : g * (d - 1) + g = g * d := by
              have : (d - 1) + 1 = d := by omega
              calc g * (d - 1) + g = g * ((d - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
                _ = g * d := by rw [this]
            by_cases hle : k + 1 ≤ g * (d - 1)
            · have hle_prev : k ≤ g * (d - 1) := by omega
              simp only [hle_prev, hle, ↓reduceIte]
              by_cases hmod : 1 ≤ (k + 1) % g
              · have hdt : decide (1 ≤ (k + 1) % g ∧ k + 1 + g ≤ g * d) = true := decide_eq_true ⟨hmod, by omega⟩
                rw [hdt]; simp only [↓reduceIte, List.length_singleton]
                have hdiv_eq : (k + 1) / g = k / g := by
                  have h1 := Nat.div_add_mod k g
                  have h2 : k % g + 1 < g := by
                    have hkm : k % g < g := Nat.mod_lt k (by omega)
                    by_cases he : k % g + 1 = g
                    · exfalso
                      have : k + 1 = g * (k / g + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
                      rw [this, Nat.mul_mod_right] at hmod; omega
                    · omega
                  have : k + 1 = g * (k / g) + (k % g + 1) := by omega
                  rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2, Nat.add_zero]
                have hdiv_le : k / g ≤ k := Nat.div_le_self k g
                omega
              · have hdf : decide (1 ≤ (k + 1) % g ∧ k + 1 + g ≤ g * d) = false := decide_eq_false (by omega)
                rw [hdf]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
                have hdiv_eq : (k + 1) / g = k / g + 1 := by
                  have hm0 : (k + 1) % g = 0 := by omega
                  have h1 := Nat.div_add_mod (k + 1) g
                  have h2 := Nat.div_add_mod k g
                  have hkm : k % g < g := Nat.mod_lt k (by omega)
                  have : g * ((k + 1) / g) = g * (k / g) + (k % g + 1) := by omega
                  have hlt : k / g < (k + 1) / g := by
                    apply Classical.byContradiction; intro hge
                    have := Nat.mul_le_mul_left g (show (k + 1) / g ≤ k / g by omega); omega
                  have hle' : (k + 1) / g ≤ k / g + 1 := by
                    apply Classical.byContradiction; intro hgt
                    have := Nat.mul_le_mul_left g (show k / g + 2 ≤ (k + 1) / g by omega)
                    have : g * (k / g + 2) = g * (k / g) + 2 * g := by rw [Nat.mul_add, Nat.mul_comm g 2]
                    omega
                  omega
                have hdiv_le : k / g + 1 ≤ k + 1 := by have := Nat.div_le_self k g; omega
                omega
            · have hdf : decide (1 ≤ (k + 1) % g ∧ k + 1 + g ≤ g * d) = false := decide_eq_false (by omega)
              rw [hdf]; simp only [hle, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
              by_cases hprev : k ≤ g * (d - 1)
              · simp only [hprev, ↓reduceIte]
                have hk_eq : k = g * (d - 1) := by omega
                rw [hk_eq, Nat.mul_div_right (d - 1) (by omega)]
                have : (g - 1) * (d - 1) + (d - 1) = g * (d - 1) := by
                  have e : (g - 1) + 1 = g := by omega
                  calc (g - 1) * (d - 1) + (d - 1) = ((g - 1) + 1) * (d - 1) := by rw [Nat.add_mul, Nat.one_mul]
                    _ = g * (d - 1) := by rw [e]
                omega
              · simp only [hprev, ↓reduceIte]
        have h := hfilt (g * d - 1) (Nat.le_refl _)
        have hgd : g * (d - 1) + g = g * d := by
          have : (d - 1) + 1 = d := by omega
          calc g * (d - 1) + g = g * ((d - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ = g * d := by rw [this]
        by_cases hg1 : g = 1
        · subst hg1; simp at h ⊢
          have : (d - 1) - (d - 1) / 1 = 0 := by simp
          by_cases hc' : d - 1 ≤ d - 1 <;> simp_all
        · simp only [show ¬ g * d - 1 ≤ g * (d - 1) by omega, ↓reduceIte] at h
          exact h
    rw [hcnt2, hdiv]
    by_cases hd0 : d = 0
    · subst hd0; simp
    · have : (g - 1) * (d - 1) + g + d = g * d + 1 := by
        have hI : (((g - 1 : Nat) : Int)) * (((d - 1 : Nat) : Int)) + (g : Int) + (d : Int) = (g : Int) * (d : Int) + 1 := by
          have eg : ((g - 1 : Nat) : Int) = (g : Int) - 1 := by omega
          have ed : ((d - 1 : Nat) : Int) = (d : Int) - 1 := by omega
          rw [eg, ed]; grind
        have hN : (((g - 1) * (d - 1) + g + d : Nat) : Int) = ((g * d + 1 : Nat) : Int) := by push_cast; exact hI
        omega
      have hgd1 : 1 ≤ g * d := Nat.mul_pos hg (by omega)
      omega
  have hT_ev_nd : T_ev.Nodup := by
    have happ : ∀ {α : Type} (l1 l2 : List α), l1.Nodup → l2.Nodup → (∀ x ∈ l1, x ∉ l2) → (l1 ++ l2).Nodup := by
      intro α l1 l2 hl1 hl2 hdj; induction l1 with
      | nil => exact hl2
      | cons a as iha =>
        rw [List.nodup_cons] at hl1; simp only [List.cons_append, List.nodup_cons]
        refine ⟨fun hm => ?_, iha hl1.2 (fun y hy => hdj y (List.mem_cons_of_mem a hy))⟩
        rcases List.mem_append.mp hm with h1 | h2
        · exact hl1.1 h1
        · exact hdj a (List.mem_cons_self ..) h2
    have hrem1_lt : ∀ r, r < m - 1 → 1 ≤ 2 * g * ((r + 1) / g) + (r + 1) % g ∧ 2 * g * ((r + 1) / g) + (r + 1) % g ≤ 2 * m := by
      intro r hr
      have hdm := Nat.div_add_mod (r + 1) g
      have hmod := Nat.mod_lt (r + 1) (by omega : 0 < g)
      have : 2 * g * ((r + 1) / g) = 2 * (g * ((r + 1) / g)) := Nat.mul_assoc 2 g ((r + 1) / g)
      omega
    have hrem2_lt : ∀ r, r < m - 1 → 1 ≤ (r + 1) % g → (r + 1) + g ≤ m →
        1 ≤ 2 * g * ((r + 1) / g) + g + (r + 1) % g ∧ 2 * g * ((r + 1) / g) + g + (r + 1) % g ≤ 2 * m := by
      intro r hr _ hle
      have hdm := Nat.div_add_mod (r + 1) g
      have hmod := Nat.mod_lt (r + 1) (by omega : 0 < g)
      have : 2 * g * ((r + 1) / g) = 2 * (g * ((r + 1) / g)) := Nat.mul_assoc 2 g ((r + 1) / g)
      omega
    have hnd0 : T_ev0.Nodup := E34TwoAxis.nodup_range_map _ _ (fun a b _ _ h => by
      have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * m + 1) h; omega)
    have hnd1 : T_ev1.Nodup := E34TwoAxis.nodup_range_map _ _ (fun a b ha hb h => by
      have h1 := hrem1_lt a ha; have h2 := hrem1_lt b hb
      have hqa : ((a + 1) * (2 * m + 1) + (2 * g * ((a + 1) / g) + (a + 1) % g)) / (2 * m + 1) = a + 1 := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hqb : ((b + 1) * (2 * m + 1) + (2 * g * ((b + 1) / g) + (b + 1) % g)) / (2 * m + 1) = b + 1 := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      rw [h] at hqa; omega)
    have hnd2 : T_ev2.Nodup := by
      dsimp [T_ev2]
      apply E34OE.nodup_map_on
      · exact E34OddFlat.nodup_filter_local _ _ List.nodup_range
      · intro a ha b hb h
        rw [List.mem_filter, List.mem_range] at ha hb
        have ha2 := of_decide_eq_true ha.2; have hb2 := of_decide_eq_true hb.2
        have h1 := hrem2_lt a ha.1 ha2.1 ha2.2; have h2 := hrem2_lt b hb.1 hb2.1 hb2.2
        have hqa : ((a + 1) * (2 * m + 1) + (2 * g * ((a + 1) / g) + g + (a + 1) % g)) / (2 * m + 1) = a + 1 := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hqb : ((b + 1) * (2 * m + 1) + (2 * g * ((b + 1) / g) + g + (b + 1) % g)) / (2 * m + 1) = b + 1 := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        rw [h] at hqa; omega
    have hd01 : ∀ x ∈ T_ev0, x ∉ T_ev1 := by
      intro x hx0 hx1
      simp only [T_ev0, T_ev1, List.mem_map, List.mem_range] at hx0 hx1
      obtain ⟨a, _, rfl⟩ := hx0; obtain ⟨b, hb, heq⟩ := hx1
      have h1 := hrem1_lt b hb
      have hm0 : ((a + 1) * (2 * m + 1)) % (2 * m + 1) = 0 := by rw [Nat.mul_comm, Nat.mul_mod_right]
      have hm1 : ((b + 1) * (2 * m + 1) + (2 * g * ((b + 1) / g) + (b + 1) % g)) % (2 * m + 1) = 2 * g * ((b + 1) / g) + (b + 1) % g := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [heq] at hm1; omega
    have hd01_2 : ∀ x ∈ T_ev0 ++ T_ev1, x ∉ T_ev2 := by
      intro x hx hx2
      simp only [T_ev0, T_ev1, T_ev2, List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at hx hx2
      obtain ⟨b, ⟨hb, hbc⟩, heq2⟩ := hx2
      have hb2 := of_decide_eq_true hbc
      have h2 := hrem2_lt b hb hb2.1 hb2.2
      rcases hx with ⟨a, _, rfl⟩ | ⟨a, ha, rfl⟩
      · have hm0 : ((a + 1) * (2 * m + 1)) % (2 * m + 1) = 0 := by rw [Nat.mul_comm, Nat.mul_mod_right]
        have hm2 : ((b + 1) * (2 * m + 1) + (2 * g * ((b + 1) / g) + g + (b + 1) % g)) % (2 * m + 1) = 2 * g * ((b + 1) / g) + g + (b + 1) % g := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [heq2] at hm2; omega
      · have h1 := hrem1_lt a ha
        have hqa : ((a + 1) * (2 * m + 1) + (2 * g * ((a + 1) / g) + (a + 1) % g)) / (2 * m + 1) = a + 1 := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hqb : ((b + 1) * (2 * m + 1) + (2 * g * ((b + 1) / g) + g + (b + 1) % g)) / (2 * m + 1) = b + 1 := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        rw [heq2] at hqb
        have hab : a = b := by omega
        subst hab; omega
    exact happ _ _ (happ _ _ hnd0 hnd1 hd01) hnd2 hd01_2
  have heven_iff : ∀ s, s ∈ evenLenRuns (2 * m) (divisorSnake m g) ↔ s ∈ T_ev := by
    intro s; rw [mem_evenLenRuns_iff]
    dsimp [T_ev, T_ev0, T_ev1, T_ev2]
    simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨u, d, hu, hd, hpar, rfl⟩
      have hseg := E34OE.seg_eq (divisorSnake m g) u d
      let q := d / 2 + 1
      rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1
      · left; left; refine ⟨q - 1, by omega, ?_⟩
        let i := u / 2
        have h1 := constPairSum_segSum_even_even m _ hc i q (by omega)
        have e1 : 2 * i = u := by omega
        have e2 : 2 * (i + q) = u + (d + 1) := by omega
        rw [e1, e2] at h1; rw [show q - 1 + 1 = q by omega]; omega
      · let i := u / 2
        have hmono := divisorSnakeA_strict_mono g i (i + q) hg (by omega)
        have hpi_i := hpi_e i (by omega)
        have hpi_iq := hpi_e (i + q) (by omega)
        have h1 := constPairSum_segSum_odd_odd m _ hc i q (by omega) (by rw [hpi_i, hpi_iq]; exact hmono)
        rw [hpi_i, hpi_iq] at h1
        have e1 : 2 * i + 1 = u := by omega
        have e2 : 2 * (i + q) + 1 = u + (d + 1) := by omega
        rw [e1, e2] at h1
        let t := q / g; let rem := q % g; let r2 := i / g; let v := i % g
        have hrem_lt : rem < g := Nat.mod_lt q (by omega)
        have hv_lt : v < g := Nat.mod_lt i (by omega)
        have hq_dm : q = g * t + rem := (Nat.div_add_mod q g).symm
        have hi_dm : i = g * r2 + v := (Nat.div_add_mod i g).symm
        by_cases hvr : v + rem < g
        · left; right; refine ⟨q - 1, by omega, ?_⟩
          have hdiv : (i + q) / g = r2 + t := by
            have e : i + q = g * (r2 + t) + (v + rem) := by rw [hi_dm, hq_dm, Nat.mul_add]; omega
            rw [e, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hvr, Nat.add_zero]
          have hmod : (i + q) % g = v + rem := by
            have e : i + q = g * (r2 + t) + (v + rem) := by rw [hi_dm, hq_dm, Nat.mul_add]; omega
            rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt hvr]
          rw [show q - 1 + 1 = q by omega]
          unfold divisorSnakeA at h1; rw [hdiv, hmod] at h1
          have hm1 : 2 * g * (r2 + t) = 2 * g * r2 + 2 * g * t := Nat.mul_add (2 * g) r2 t
          rw [hm1] at h1
          change q * (2 * m + 1) + (2 * g * t + rem) = _
          have hsub : 2 * g * r2 + 2 * g * t + (v + rem) + 1 - (2 * g * r2 + v + 1) = 2 * g * t + rem := by omega
          change rangeSum (divisorSnake m g) 0 (u + (d + 1)) - rangeSum (divisorSnake m g) 0 u =
            q * (2 * m + 1) + (2 * g * r2 + 2 * g * t + (v + rem) + 1 - (2 * g * r2 + v + 1)) at h1
          omega
        · right
          have hq1 : q - 1 + 1 = q := by omega
          have hrem_pos : 1 ≤ rem := by omega
          have hqgm : q + g ≤ m := by
            obtain ⟨d0, hm_eq⟩ := hdvd
            have hlt_iq : g * (r2 + t + 1) ≤ i + q := by
              have : g * (r2 + t + 1) = g * r2 + g * t + g := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
              omega
            have hlt_d : r2 + t + 1 < d0 := by
              apply Classical.byContradiction; intro hge
              have := Nat.mul_le_mul_left g (show d0 ≤ r2 + t + 1 by omega); omega
            have ht2_le : t + 2 ≤ d0 := by
              have hr2_nn : 0 ≤ r2 := Nat.zero_le r2
              omega
            have hle_m : g * (t + 2) ≤ g * d0 := Nat.mul_le_mul_left g ht2_le
            have : g * (t + 2) = g * t + g + g := by rw [Nat.mul_add]; omega
            omega
          refine ⟨q - 1, ⟨by omega, decide_eq_true ⟨by rw [hq1]; exact hrem_pos, by rw [hq1]; exact hqgm⟩⟩, ?_⟩
          have hdiv : (i + q) / g = r2 + t + 1 := by
            have e : i + q = g * (r2 + t + 1) + (v + rem - g) := by rw [hi_dm, hq_dm, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
            rw [e, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hmod : (i + q) % g = v + rem - g := by
            have e : i + q = g * (r2 + t + 1) + (v + rem - g) := by rw [hi_dm, hq_dm, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
            rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hq1]
          unfold divisorSnakeA at h1; rw [hdiv, hmod] at h1
          have hm1 : 2 * g * (r2 + t + 1) = 2 * g * r2 + 2 * g * t + 2 * g := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
          rw [hm1] at h1
          change q * (2 * m + 1) + (2 * g * t + g + rem) = _
          change rangeSum (divisorSnake m g) 0 (u + (d + 1)) - rangeSum (divisorSnake m g) 0 u =
            q * (2 * m + 1) + (2 * g * r2 + 2 * g * t + 2 * g + (v + rem - g) + 1 - (2 * g * r2 + v + 1)) at h1
          omega
    · rintro ((⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨r, ⟨hr, hcond⟩, rfl⟩)
      · refine ⟨0, 2 * r + 1, by omega, by omega, by omega, ?_⟩
        have hseg := E34OE.seg_eq (divisorSnake m g) 0 (2 * r + 1)
        have h1 := constPairSum_segSum_even_even m _ hc 0 (r + 1) (by omega)
        have hz : rangeSum (divisorSnake m g) 0 0 = 0 := rfl
        simp only [Nat.zero_add, hz, Nat.sub_zero] at hseg h1 ⊢
        have e : 2 * (r + 1) = 2 * r + 1 + 1 := by omega
        rw [e] at h1; omega
      · refine ⟨1, 2 * r + 1, by omega, by omega, by omega, ?_⟩
        have hseg := E34OE.seg_eq (divisorSnake m g) 1 (2 * r + 1)
        have hmono := divisorSnakeA_strict_mono g 0 (r + 1) hg (by omega)
        have h1 := constPairSum_segSum_odd_odd m _ hc 0 (r + 1) (by omega)
          (by simp only [Nat.zero_add]; rw [hpi_e 0 (by omega), hpi_e (r + 1) (by omega)]; exact hmono)
        simp only [Nat.zero_add, Nat.mul_zero] at h1
        rw [hpi_e 0 (by omega), hpi_e (r + 1) (by omega)] at h1
        have e : 2 * (r + 1) + 1 = 1 + (2 * r + 1 + 1) := by omega
        rw [e] at h1
        have ha0 : divisorSnakeA g 0 = 1 := by unfold divisorSnakeA; simp
        rw [ha0] at h1; unfold divisorSnakeA at h1; omega
      · have hc2 := of_decide_eq_true hcond
        refine ⟨2 * (g - 1) + 1, 2 * r + 1, by omega, by omega, by omega, ?_⟩
        have hseg := E34OE.seg_eq (divisorSnake m g) (2 * (g - 1) + 1) (2 * r + 1)
        have hmono := divisorSnakeA_strict_mono g (g - 1) ((g - 1) + (r + 1)) hg (by omega)
        have h1 := constPairSum_segSum_odd_odd m _ hc (g - 1) (r + 1) (by omega)
          (by rw [hpi_e (g - 1) (by omega), hpi_e ((g - 1) + (r + 1)) (by omega)]; exact hmono)
        rw [hpi_e (g - 1) (by omega), hpi_e ((g - 1) + (r + 1)) (by omega)] at h1
        have e : 2 * ((g - 1) + (r + 1)) + 1 = 2 * (g - 1) + 1 + (2 * r + 1 + 1) := by omega
        rw [e] at h1
        have ha_gm1 : divisorSnakeA g (g - 1) = g := by
          unfold divisorSnakeA
          rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hq_dm := (Nat.div_add_mod (r + 1) g).symm
        have hq_mod_lt : (r + 1) % g < g := Nat.mod_lt (r + 1) (by omega)
        have hrem_m1_lt : (r + 1) % g - 1 < g := by omega
        have hdiv : ((g - 1) + (r + 1)) / g = (r + 1) / g + 1 := by
          have e1 : (g - 1) + (r + 1) = g * ((r + 1) / g + 1) + ((r + 1) % g - 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          rw [e1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem_m1_lt, Nat.add_zero]
        have hmod : ((g - 1) + (r + 1)) % g = (r + 1) % g - 1 := by
          have e1 : (g - 1) + (r + 1) = g * ((r + 1) / g + 1) + ((r + 1) % g - 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          rw [e1, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_m1_lt]
        rw [ha_gm1] at h1; unfold divisorSnakeA at h1; rw [hdiv, hmod] at h1
        have : 2 * g * ((r + 1) / g + 1) = 2 * g * ((r + 1) / g) + 2 * g := by rw [Nat.mul_add, Nat.mul_one]
        omega
  have heven_len : (evenLenRuns (2 * m) (divisorSnake m g)).eraseDups.length = 3 * m - g - m / g := by
    have h1 := E34OE.length_le_of_nodup_subset (E34OE.nodup_eraseDups _) (fun x hx => (heven_iff x).mp (List.mem_eraseDups.mp hx))
    have h2 := E34OE.length_le_of_nodup_subset hT_ev_nd (fun x hx => List.mem_eraseDups.mpr ((heven_iff x).mpr hx))
    omega
  have hS_eq : distinctSumCount (2 * m) (divisorSnake m g) =
      (oddLenRuns (2 * m) (divisorSnake m g)).eraseDups.length +
      (evenLenRuns (2 * m) (divisorSnake m g)).eraseDups.length := by
    have happ : ∀ {α : Type} (l1 l2 : List α), l1.Nodup → l2.Nodup → (∀ x ∈ l1, x ∉ l2) → (l1 ++ l2).Nodup := by
      intro α l1 l2 hl1 hl2 hdj; induction l1 with
      | nil => exact hl2
      | cons a as iha =>
        rw [List.nodup_cons] at hl1; simp only [List.cons_append, List.nodup_cons]
        refine ⟨fun hm => ?_, iha hl1.2 (fun y hy => hdj y (List.mem_cons_of_mem a hy))⟩
        rcases List.mem_append.mp hm with h1 | h2
        · exact hl1.1 h1
        · exact hdj a (List.mem_cons_self ..) h2
    have hdisj := divisorSnake_oddEvenOverlap_zero m g hg hdvd
    have hnd_u : ((oddLenRuns (2 * m) (divisorSnake m g)).eraseDups ++
                  (evenLenRuns (2 * m) (divisorSnake m g)).eraseDups).Nodup :=
      happ _ _ (E34OE.nodup_eraseDups _) (E34OE.nodup_eraseDups _)
        (fun x hx1 hx2 => hdisj x (List.mem_eraseDups.mp hx1) (List.mem_eraseDups.mp hx2))
    have hsub1 : ∀ x ∈ (allConsecSums (2 * m) (divisorSnake m g)).eraseDups,
        x ∈ (oddLenRuns (2 * m) (divisorSnake m g)).eraseDups ++ (evenLenRuns (2 * m) (divisorSnake m g)).eraseDups := by
      intro x hx
      obtain ⟨u, d, hu, hd, rfl⟩ := E34OE.mem_all (2 * m) _ x (List.mem_eraseDups.mp hx)
      rw [List.mem_append, List.mem_eraseDups, List.mem_eraseDups]
      rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
      · exact Or.inl ((mem_oddLenRuns_iff _ _ _).mpr ⟨u, d, hu, hd, h0, rfl⟩)
      · exact Or.inr ((mem_evenLenRuns_iff _ _ _).mpr ⟨u, d, hu, hd, h1, rfl⟩)
    have hsub2 : ∀ x ∈ (oddLenRuns (2 * m) (divisorSnake m g)).eraseDups ++ (evenLenRuns (2 * m) (divisorSnake m g)).eraseDups,
        x ∈ (allConsecSums (2 * m) (divisorSnake m g)).eraseDups := by
      intro x hx
      rw [List.mem_eraseDups]
      rw [List.mem_append, List.mem_eraseDups, List.mem_eraseDups] at hx
      rcases hx with ho | he
      · obtain ⟨u, d, hu, hd, _, rfl⟩ := (mem_oddLenRuns_iff _ _ _).mp ho
        simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]; exact ⟨u, hu, d, hd, rfl⟩
      · obtain ⟨u, d, hu, hd, _, rfl⟩ := (mem_evenLenRuns_iff _ _ _).mp he
        simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]; exact ⟨u, hu, d, hd, rfl⟩
    have hle1 := E34OE.length_le_of_nodup_subset (E34OE.nodup_eraseDups _) hsub1
    have hle2 := E34OE.length_le_of_nodup_subset hnd_u hsub2
    rw [List.length_append] at hle1 hle2
    unfold distinctSumCount; omega
  refine ⟨hodd_len, heven_len, ?_⟩
  rw [hS_eq, hodd_len, heven_len]
  obtain ⟨d, rfl⟩ := hdvd
  have hdiv : (g * d) / g = d := Nat.mul_div_right d (by omega)
  rw [hdiv]
  by_cases hd0 : d = 0
  · subst hd0; simp
  · have h1 : g ≤ g * d := Nat.le_mul_of_pos_right g (by omega)
    have h2 : d ≤ g * d := Nat.le_mul_of_pos_left d hg
    have : g * d * (g * d + 1) = g * d * (g * d) + g * d := by rw [Nat.mul_add, Nat.mul_one]
    omega

theorem zero_oddEvenOverlap_upper_quarter (m : Nat) (hm : 1 ≤ m) (π : Nat → Nat)
    (hp : IsPerm (2 * m) π)
    (hdisj : ∀ s, s ∈ oddLenRuns (2 * m) π → s ∉ evenLenRuns (2 * m) π) :
    distinctSumCount (2 * m) π ≤ m * m + 4 * m - 2 := by
  obtain ⟨g, hg1, hdvd, hcases⟩ := zero_oddEvenOverlap_is_divisorSnake m hm π hp hdisj
  have hcnt := (divisorSnake_exact_counts m g hg1 hdvd).2.2
  have hdiv_ge : 1 ≤ m / g := by
    obtain ⟨d, rfl⟩ := hdvd
    rw [Nat.mul_div_right d (by omega)]
    cases d with | zero => simp at hm | succ _ => omega
  have hS_eq : distinctSumCount (2 * m) π = distinctSumCount (2 * m) (divisorSnake m g) := by
    have hcongr : ∀ (σ1 σ2 : Nat → Nat), (∀ i, i < 2 * m → σ1 i = σ2 i) →
        distinctSumCount (2 * m) σ1 = distinctSumCount (2 * m) σ2 := by
      intro σ1 σ2 heq
      have hall : allConsecSums (2 * m) σ1 = allConsecSums (2 * m) σ2 := by
        unfold allConsecSums
        have hseg : ∀ u d, u < 2 * m → d < 2 * m - u → segSum σ1 u (u + d) = segSum σ2 u (u + d) := by
          intro u d hu hd; unfold segSum
          have hgen : ∀ k, u + k ≤ 2 * m → rangeSum σ1 u k = rangeSum σ2 u k := by
            intro k; induction k with
            | zero => intro _; rfl
            | succ k ih => intro huk; simp only [rangeSum, ih (by omega), heq (u + k) (by omega)]
          exact hgen _ (by omega)
        have hfm : ∀ (l : List Nat) (f1 f2 : Nat → List Nat), (∀ x ∈ l, f1 x = f2 x) → l.flatMap f1 = l.flatMap f2 := by
          intro l f1 f2 h; induction l with | nil => rfl | cons a as ih =>
            simp only [List.flatMap_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]
        apply hfm; intro u hu
        have hu' := List.mem_range.mp hu
        have hm : ∀ (l : List Nat) (g1 g2 : Nat → Nat), (∀ x ∈ l, g1 x = g2 x) → l.map g1 = l.map g2 := by
          intro l g1 g2 h; induction l with | nil => rfl | cons a as ih =>
            simp only [List.map_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]
        apply hm; intro d hd
        exact hseg u d hu' (List.mem_range.mp hd)
      unfold distinctSumCount; rw [hall]
    rcases hcases with h1 | h2
    · exact hcongr π (divisorSnake m g) h1
    · rw [← E34MomentChirality.distinctSumCount_rev (2 * m) π]
      exact hcongr (E34MomentChirality.revPerm (2 * m) π) (divisorSnake m g) h2
  omega

def pi7Witness : Nat → Nat
  | 0 => 1
  | 1 => 7
  | 2 => 3
  | 3 => 5
  | 4 => 4
  | 5 => 6
  | 6 => 2
  | _ => 0

theorem odd_n_non_constPairSum_I_zero_witness :
    IsPerm 7 pi7Witness ∧
    (∀ s, s ∈ oddLenRuns 7 pi7Witness → s ∉ evenLenRuns 7 pi7Witness) ∧
    distinctSumCount 7 pi7Witness = 22 ∧
    sameLenCount 7 pi7Witness = 22 ∧
    pi7Witness 0 + pi7Witness 1 ≠ pi7Witness 4 + pi7Witness 5 := by
  have h1 : ∀ i, i < 7 → 1 ≤ pi7Witness i ∧ pi7Witness i ≤ 7 := by decide
  have h2 : ∀ i, i < 7 → ∀ j, j < 7 → pi7Witness i = pi7Witness j → i = j := by decide
  have h3 : ∀ y, y < 8 → 1 ≤ y → ∃ i, i < 7 ∧ pi7Witness i = y := by decide
  have hchk : (oddLenRuns 7 pi7Witness).all (fun s => !((evenLenRuns 7 pi7Witness).contains s)) = true := by decide
  have hmem_c : ∀ (L : List Nat) (x : Nat), x ∈ L → L.contains x = true := by
    intro L x hx; induction L with
    | nil => cases hx
    | cons a as ih =>
      · rcases List.mem_cons.mp hx with rfl | h'
        · simp [List.contains, List.elem]
        · simp only [List.contains, List.elem]
          cases (x == a)
          · exact ih h'
          · rfl
  refine ⟨⟨h1, fun i j hi hj heq => h2 i hi j hj heq, fun y hy1 hy2 => h3 y (by omega) hy1⟩, ?_, by decide, by decide, by decide⟩
  intro s ho he
  rw [List.all_eq_true] at hchk
  have hs := hchk s ho
  have hc := hmem_c _ s he
  rw [hc] at hs; exact Bool.noConfusion hs


/-! ## Section 4A: Rational Cauchy–Schwarz & Windowed Cosine Sums in `Q` -/

private theorem q_sq_nonneg (a : Q) : Q.zero ≤q a * a := by
  simp only [Q.zero, Q.ofInt, Q.mul_def, Q.mul, Q.le]
  have h : 0 ≤ a.p * a.p := by
    by_cases hp : 0 ≤ a.p
    · exact Int.mul_nonneg hp hp
    · have hn : 0 ≤ -a.p := by omega
      have h2 := Int.mul_nonneg hn hn
      rw [Int.neg_mul_neg] at h2; exact h2
  omega

private theorem q_le_of_sub_nonneg {a b : Q} (h : Q.zero ≤q b - a) : a ≤q b := by
  simp only [Q.zero, Q.sub_def, Q.sub, Q.add, Q.neg, Q.ofInt, Q.le] at h ⊢
  have hneg : (-a.p) * (b.q : Int) = -(a.p * (b.q : Int)) := Int.neg_mul a.p (b.q : Int)
  omega

private theorem q_le_of_two_mul_sub_nonneg {a b : Q} (h : Q.zero ≤q Q.ofInt 2 * (b - a)) : a ≤q b := by
  simp only [Q.zero, Q.mul_def, Q.sub_def, Q.mul, Q.sub, Q.add, Q.neg, Q.ofInt, Q.le] at h ⊢
  have hneg : (-a.p) * (b.q : Int) = -(a.p * (b.q : Int)) := Int.neg_mul a.p (b.q : Int)
  omega

private theorem q_sub_zero (a : Q) : a - Q.zero ≈ a := by
  simp only [Q.sub_def, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg, Q.eq]; grind

private theorem q_mul_cancel_left {c a b : Q} (hc : 0 < c.p) (h : c * a ≤q c * b) : a ≤q b := by
  simp only [Q.mul_def, Q.mul, Q.le] at h ⊢
  have hq : (0 : Int) < (c.q : Int) := Q.q_pos_int c
  have hcp : (0 : Int) < c.p * (c.q : Int) := Int.mul_pos hc hq
  have e1 : c.p * a.p * ((c.q * b.q : Nat) : Int) = (c.p * (c.q : Int)) * (a.p * (b.q : Int)) := by
    push_cast; grind
  have e2 : c.p * b.p * ((c.q * a.q : Nat) : Int) = (c.p * (c.q : Int)) * (b.p * (a.q : Int)) := by
    push_cast; grind
  rw [e1, e2] at h
  exact Int.le_of_mul_le_mul_left h hcp

private theorem q_mul_le_of_nonpos_right {a b c : Q} (hab : a ≤q b) (hc : c ≤q Q.zero) :
    b * c ≤q a * c := by
  simp only [Q.mul_def, Q.zero, Q.ofInt, Q.mul, Q.le] at hab hc ⊢
  have hcp : c.p ≤ 0 := by omega
  have hqc : (0 : Int) < (c.q : Int) := Q.q_pos_int c
  have hm := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonpos_right hab hcp) (Int.le_of_lt hqc)
  have e1 : b.p * c.p * ((a.q * c.q : Nat) : Int) = (b.p * (a.q : Int)) * c.p * (c.q : Int) := by
    push_cast; grind
  have e2 : a.p * c.p * ((b.q * c.q : Nat) : Int) = (a.p * (b.q : Int)) * c.p * (c.q : Int) := by
    push_cast; grind
  rw [e1, e2]; exact hm

private theorem q_abs_sub_le (x y : Q) : Q.abs (x - y) ≤q Q.abs x + Q.abs y := by
  have h1 : x - y ≈ x + (-y) := by
    simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.eq]
  have h2 : Q.abs (-y) ≈ Q.abs y := by
    simp only [Q.abs, Q.neg_def, Q.neg, Q.eq, Int.natAbs_neg]
  exact Q.le_of_eq_of_le (Q.abs_eq_of_eq h1) (Q.le_of_le_of_eq (Q.abs_add_le x (-y)) (Q.add_eq_add (Q.eq_refl _) h2))

private theorem qc_conj_eq {x y : QC} (h : x ≈c y) : conj x ≈c conj y :=
  ⟨h.1, Q.neg_eq_neg h.2⟩

private theorem qc_sub_eq {x1 x2 y1 y2 : QC} (hx : x1 ≈c x2) (hy : y1 ≈c y2) :
    x1 - y1 ≈c x2 - y2 :=
  ⟨Q.sub_eq_sub hx.1 hy.1, Q.sub_eq_sub hx.2 hy.2⟩

private theorem q_sumRange_nonneg (f : Nat → Q) (n : Nat) (h : ∀ i, i < n → Q.zero ≤q f i) :
    Q.zero ≤q Q.sumRange f n := by
  induction n with
  | zero => exact Q.le_refl _
  | succ k ih =>
    simp only [Q.sumRange]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    exact Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add h1 h2)

private theorem q_sumRange_ofInt (f : Nat → Int) (n : Nat) :
    Q.sumRange (fun i => Q.ofInt (f i)) n ≈ Q.ofInt (sumI n f) := by
  induction n with
  | zero => exact Q.eq_refl _
  | succ k ih =>
    simp only [Q.sumRange, sumI]
    have hadd : Q.ofInt (sumI k f) + Q.ofInt (f k) ≈ Q.ofInt (sumI k f + f k) := by
      simp only [Q.add_def, Q.ofInt, Q.add, Q.eq]; omega
    exact Q.eq_trans (Q.add_eq_add ih (Q.eq_refl _)) hadd

private theorem q_sumRange_swap (m n : Nat) (f : Nat → Nat → Q) :
    Q.sumRange (fun i => Q.sumRange (fun j => f i j) n) m ≈
    Q.sumRange (fun j => Q.sumRange (fun i => f i j) m) n := by
  induction m with
  | zero =>
    simp only [Q.sumRange]
    have hz : Q.sumRange (fun _ => Q.zero) n ≈ Q.zero := by
      exact Q.eq_trans (Q.sumRange_const Q.zero n) (Q.mul_zero _)
    exact hz.symm
  | succ k ih =>
    simp only [Q.sumRange]
    have h1 := Q.add_eq_add ih (Q.eq_refl (Q.sumRange (fun j => f k j) n))
    have h2 := (Q.sumRange_add (fun j => Q.sumRange (fun i => f i j) k) (fun j => f k j) n).symm
    exact Q.eq_trans h1 h2

/-- Exact Cauchy–Schwarz in `Q`: `(∑_{i<n} a_i b_i)^2 ≤ (∑ a_i^2)(∑ b_i^2)`. -/
theorem cauchy_schwarz_Q (n : Nat) (a b : Nat → Q) :
    Q.sumRange (fun i => a i * b i) n * Q.sumRange (fun i => a i * b i) n ≤q
      Q.sumRange (fun i => a i * a i) n * Q.sumRange (fun i => b i * b i) n := by
  -- Prove 0 ≤ ∑_i ∑_j (a_i b_j - a_j b_i)^2 = 2 (∑ a^2)(∑ b^2) - 2 (∑ ab)^2
  have hnn : Q.zero ≤q Q.sumRange (fun i => Q.sumRange (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i)) n) n :=
    q_sumRange_nonneg _ n (fun i _ => q_sumRange_nonneg _ n (fun j _ => q_sq_nonneg _))
  have hid : Q.sumRange (fun i => Q.sumRange (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i)) n) n ≈
      Q.ofInt 2 * (Q.sumRange (fun i => a i * a i) n * Q.sumRange (fun i => b i * b i) n -
                   Q.sumRange (fun i => a i * b i) n * Q.sumRange (fun i => a i * b i) n) := by
    have hpt : ∀ i j, (a i * b j - a j * b i) * (a i * b j - a j * b i) ≈
        (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i) -
        Q.ofInt 2 * ((a i * b i) * (a j * b j)) := fun i j => by
      simp only [Q.sub_def, Q.add_def, Q.mul_def, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]
      push_cast; grind
    have hinner : ∀ i, Q.sumRange (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i)) n ≈
        (a i * a i) * Q.sumRange (fun j => b j * b j) n +
        (b i * b i) * Q.sumRange (fun j => a j * a j) n -
        Q.ofInt 2 * ((a i * b i) * Q.sumRange (fun j => a j * b j) n) := by
      intro i
      have h1 := Q.sumRange_eq _ _ n (fun j _ => hpt i j)
      have h2 := Q.sumRange_sub (fun j => (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i))
        (fun j => Q.ofInt 2 * ((a i * b i) * (a j * b j))) n
      have h3 := Q.sumRange_add (fun j => (a i * a i) * (b j * b j)) (fun j => (a j * a j) * (b i * b i)) n
      have h4 := Q.sumRange_mul_left (a i * a i) (fun j => b j * b j) n
      have h5 : Q.sumRange (fun j => (a j * a j) * (b i * b i)) n ≈
          (b i * b i) * Q.sumRange (fun j => a j * a j) n :=
        Q.eq_trans (Q.sumRange_eq _ _ n (fun j _ => Q.mul_comm _ _))
          (Q.sumRange_mul_left (b i * b i) (fun j => a j * a j) n)
      have h6 : Q.sumRange (fun j => Q.ofInt 2 * ((a i * b i) * (a j * b j))) n ≈
          Q.ofInt 2 * ((a i * b i) * Q.sumRange (fun j => a j * b j) n) :=
        Q.eq_trans (Q.sumRange_mul_left (Q.ofInt 2) _ n)
          (Q.mul_eq_mul (Q.eq_refl _) (Q.sumRange_mul_left (a i * b i) (fun j => a j * b j) n))
      exact Q.eq_trans h1 (Q.eq_trans h2 (Q.sub_eq_sub (Q.eq_trans h3 (Q.add_eq_add h4 h5)) h6))
    have houter := Q.sumRange_eq _ _ n (fun i _ => hinner i)
    let SA := Q.sumRange (fun j => a j * a j) n
    let SB := Q.sumRange (fun j => b j * b j) n
    let SAB := Q.sumRange (fun j => a j * b j) n
    have hS := Q.sumRange_sub (fun i => (a i * a i) * SB + (b i * b i) * SA)
      (fun i => Q.ofInt 2 * ((a i * b i) * SAB)) n
    have hS1 := Q.sumRange_add (fun i => (a i * a i) * SB) (fun i => (b i * b i) * SA) n
    have hSA : Q.sumRange (fun i => (a i * a i) * SB) n ≈ SA * SB :=
      Q.eq_trans (Q.sumRange_eq _ _ n (fun i _ => Q.mul_comm _ _))
        (Q.eq_trans (Q.sumRange_mul_left SB (fun i => a i * a i) n) (Q.mul_comm _ _))
    have hSB : Q.sumRange (fun i => (b i * b i) * SA) n ≈ SA * SB :=
      Q.eq_trans (Q.sumRange_eq _ _ n (fun i _ => Q.mul_comm _ _))
        (Q.sumRange_mul_left SA (fun i => b i * b i) n)
    have hSAB : Q.sumRange (fun i => Q.ofInt 2 * ((a i * b i) * SAB)) n ≈ Q.ofInt 2 * (SAB * SAB) :=
      Q.eq_trans (Q.sumRange_mul_left (Q.ofInt 2) _ n)
        (Q.mul_eq_mul (Q.eq_refl _)
          (Q.eq_trans (Q.sumRange_eq _ _ n (fun i _ => Q.mul_comm _ _))
            (Q.sumRange_mul_left SAB (fun i => a i * b i) n)))
    have hfin : (SA * SB + SA * SB) - Q.ofInt 2 * (SAB * SAB) ≈ Q.ofInt 2 * (SA * SB - SAB * SAB) := by
      simp only [Q.sub_def, Q.add_def, Q.mul_def, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]
      push_cast; grind
    exact Q.eq_trans houter (Q.eq_trans hS (Q.eq_trans (Q.sub_eq_sub (Q.eq_trans hS1 (Q.add_eq_add hSA hSB)) hSAB) hfin))
  exact q_le_of_two_mul_sub_nonneg (Q.le_of_le_of_eq hnn hid)

/-- Centered Cauchy–Schwarz in `Q`: for `B > 0`, integer bin counts `c`, and rational test function `φ`,
    `B * (B * ⟨c, φ⟩ - M * S₁)² ≤ V_c * (B * S₂ - S₁²)`. -/
theorem centered_cs_Q (B : Nat) (hB : 0 < B) (c : Nat → Int) (φ : Nat → Q) :
    let M : Int := sumI B c
    let Vc : Int := sumI B (fun w => ((B : Int) * c w - M) ^ 2)
    let S1 : Q := Q.sumRange φ B
    let S2 : Q := Q.sumRange (fun w => φ w * φ w) B
    let IP : Q := Q.sumRange (fun w => Q.ofInt (c w) * φ w) B
    Q.ofNat B * ((Q.ofNat B * IP - Q.ofInt M * S1) * (Q.ofNat B * IP - Q.ofInt M * S1)) ≤q
      Q.ofInt Vc * (Q.ofNat B * S2 - S1 * S1) := by
  intro M Vc S1 S2 IP
  let a : Nat → Q := fun w => Q.ofNat B * Q.ofInt (c w) - Q.ofInt M
  let b : Nat → Q := fun w => Q.ofNat B * φ w - S1
  have hcs := cauchy_schwarz_Q B a b
  have hM : Q.sumRange (fun w => Q.ofInt (c w)) B ≈ Q.ofInt M := q_sumRange_ofInt c B
  have hL : Q.sumRange (fun w => a w * b w) B ≈ Q.ofNat B * (Q.ofNat B * IP - Q.ofInt M * S1) := by
    have hpt : ∀ w, a w * b w ≈
        (Q.ofNat B * Q.ofNat B) * (Q.ofInt (c w) * φ w) -
        (Q.ofNat B * S1) * Q.ofInt (c w) -
        (Q.ofNat B * Q.ofInt M) * φ w +
        Q.ofInt M * S1 := fun w => by
      dsimp [a, b]
      simp only [Q.ofNat, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]
      push_cast; grind
    have h1 := Q.sumRange_eq _ _ B (fun w _ => hpt w)
    have h2 := Q.sumRange_add (fun w => (Q.ofNat B * Q.ofNat B) * (Q.ofInt (c w) * φ w) -
        (Q.ofNat B * S1) * Q.ofInt (c w) - (Q.ofNat B * Q.ofInt M) * φ w) (fun _ => Q.ofInt M * S1) B
    have h3 := Q.sumRange_sub (fun w => (Q.ofNat B * Q.ofNat B) * (Q.ofInt (c w) * φ w) -
        (Q.ofNat B * S1) * Q.ofInt (c w)) (fun w => (Q.ofNat B * Q.ofInt M) * φ w) B
    have h4 := Q.sumRange_sub (fun w => (Q.ofNat B * Q.ofNat B) * (Q.ofInt (c w) * φ w))
      (fun w => (Q.ofNat B * S1) * Q.ofInt (c w)) B
    have hA1 := Q.sumRange_mul_left (Q.ofNat B * Q.ofNat B) (fun w => Q.ofInt (c w) * φ w) B
    have hA2 := Q.eq_trans (Q.sumRange_mul_left (Q.ofNat B * S1) (fun w => Q.ofInt (c w)) B)
      (Q.mul_eq_mul (Q.eq_refl _) hM)
    have hA3 := Q.sumRange_mul_left (Q.ofNat B * Q.ofInt M) φ B
    have hA4 := Q.sumRange_const (Q.ofInt M * S1) B
    have hcomb := Q.eq_trans h1 (Q.eq_trans h2 (Q.add_eq_add
      (Q.eq_trans h3 (Q.sub_eq_sub (Q.eq_trans h4 (Q.sub_eq_sub hA1 hA2)) hA3)) hA4))
    have hfin : (Q.ofNat B * Q.ofNat B) * IP - (Q.ofNat B * S1) * Q.ofInt M -
        (Q.ofNat B * Q.ofInt M) * S1 + Q.ofNat B * (Q.ofInt M * S1) ≈
        Q.ofNat B * (Q.ofNat B * IP - Q.ofInt M * S1) := by
      simp only [Q.sub_def, Q.add_def, Q.mul_def, Q.ofNat, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]
      push_cast; grind
    exact Q.eq_trans hcomb hfin
  have hR1 : Q.sumRange (fun w => a w * a w) B ≈ Q.ofInt Vc := by
    have hpt : ∀ w, a w * a w ≈ Q.ofInt (((B : Int) * c w - M) ^ 2) := fun w => by
      dsimp [a]
      simp only [Q.ofNat, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]
      push_cast; grind
    exact Q.eq_trans (Q.sumRange_eq _ _ B (fun w _ => hpt w)) (q_sumRange_ofInt _ B)
  have hR2 : Q.sumRange (fun w => b w * b w) B ≈ Q.ofNat B * (Q.ofNat B * S2 - S1 * S1) := by
    have hpt : ∀ w, b w * b w ≈
        (Q.ofNat B * Q.ofNat B) * (φ w * φ w) - (Q.ofInt 2 * (Q.ofNat B * S1)) * φ w + S1 * S1 := fun w => by
      dsimp [b]
      simp only [Q.ofNat, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]
      push_cast; grind
    have h1 := Q.sumRange_eq _ _ B (fun w _ => hpt w)
    have h2 := Q.sumRange_add (fun w => (Q.ofNat B * Q.ofNat B) * (φ w * φ w) -
        (Q.ofInt 2 * (Q.ofNat B * S1)) * φ w) (fun _ => S1 * S1) B
    have h3 := Q.sumRange_sub (fun w => (Q.ofNat B * Q.ofNat B) * (φ w * φ w))
      (fun w => (Q.ofInt 2 * (Q.ofNat B * S1)) * φ w) B
    have hA1 := Q.sumRange_mul_left (Q.ofNat B * Q.ofNat B) (fun w => φ w * φ w) B
    have hA2 := Q.sumRange_mul_left (Q.ofInt 2 * (Q.ofNat B * S1)) φ B
    have hA3 := Q.sumRange_const (S1 * S1) B
    have hcomb := Q.eq_trans h1 (Q.eq_trans h2 (Q.add_eq_add (Q.eq_trans h3 (Q.sub_eq_sub hA1 hA2)) hA3))
    have hfin : (Q.ofNat B * Q.ofNat B) * S2 - (Q.ofInt 2 * (Q.ofNat B * S1)) * S1 + Q.ofNat B * (S1 * S1) ≈
        Q.ofNat B * (Q.ofNat B * S2 - S1 * S1) := by
      simp only [Q.sub_def, Q.add_def, Q.mul_def, Q.ofNat, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]
      push_cast; grind
    exact Q.eq_trans hcomb hfin
  have hle := Q.le_of_eq_of_le (Q.mul_eq_mul hL.symm hL.symm) (Q.le_of_le_of_eq hcs (Q.mul_eq_mul hR1 hR2))
  have hL_fac : Q.ofNat B * (Q.ofNat B * ((Q.ofNat B * IP - Q.ofInt M * S1) * (Q.ofNat B * IP - Q.ofInt M * S1))) ≈
      (Q.ofNat B * (Q.ofNat B * IP - Q.ofInt M * S1)) * (Q.ofNat B * (Q.ofNat B * IP - Q.ofInt M * S1)) := by
    have hgen : ∀ x y : Q, x * (x * (y * y)) ≈ (x * y) * (x * y) := fun x y => by
      simp only [Q.mul_def, Q.mul, Q.eq]; grind
    exact hgen _ _
  have hR_fac : Q.ofInt Vc * (Q.ofNat B * (Q.ofNat B * S2 - S1 * S1)) ≈
      Q.ofNat B * (Q.ofInt Vc * (Q.ofNat B * S2 - S1 * S1)) := by
    have hgen : ∀ x y z : Q, x * (y * z) ≈ y * (x * z) := fun x y z => by
      simp only [Q.mul_def, Q.mul, Q.eq]; grind
    exact hgen _ _ _
  exact q_mul_cancel_left (by simp only [Q.ofNat]; omega : 0 < (Q.ofNat B).p)
    (Q.le_of_eq_of_le hL_fac (Q.le_of_le_of_eq hle hR_fac))

/-! ## Section 4B: Exact Symmetric Cosine Sums & Windowed Bin-Count Factorization -/

/-- Exact bin-count inner product in `Q`:
    `∑_{w < N + W} c_w * φ(w) ≈ ∑_{j = 0}^n ∑_{u < W} φ(S(j) + u)`. -/
private theorem sumRange_binCount_phi (n N W : Nat) (S : Nat → Int)
    (hS : ∀ k, k ≤ n → 0 ≤ S k ∧ S k ≤ (N : Int)) (φ : Nat → Q) :
    Q.sumRange (fun w => Q.ofInt (binCount n S W w) * φ w) (N + W) ≈
    Q.sumRange (fun j => Q.sumRange (fun u => φ ((S j).toNat + u)) W) (n + 1) := by
  have h1 : Q.sumRange (fun w => Q.ofInt (binCount n S W w) * φ w) (N + W) ≈
      Q.sumRange (fun w => Q.sumRange (fun j =>
        (if S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int) then Q.one else Q.zero) * φ w) (n + 1)) (N + W) := by
    apply Q.sumRange_eq; intro w _
    unfold binCount
    have hsm : Q.ofInt (sumI (n + 1) (fun j => if S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int) then (1 : Int) else 0)) ≈
        Q.sumRange (fun j => if S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int) then Q.one else Q.zero) (n + 1) := by
      refine Q.eq_trans (q_sumRange_ofInt _ (n + 1)).symm (Q.sumRange_eq _ _ (n + 1) fun j _ => ?_)
      split <;> exact Q.eq_refl _
    have hmul := Q.mul_eq_mul hsm (Q.eq_refl (φ w))
    have hdist : Q.sumRange (fun j => if S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int) then Q.one else Q.zero) (n + 1) * φ w ≈
        Q.sumRange (fun j => (if S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int) then Q.one else Q.zero) * φ w) (n + 1) := by
      exact Q.eq_trans (Q.mul_comm _ _)
        (Q.eq_trans (Q.sumRange_mul_left (φ w) _ (n + 1)).symm
          (Q.sumRange_eq _ _ (n + 1) (fun j _ => Q.mul_comm _ _)))
    exact Q.eq_trans hmul hdist
  refine Q.eq_trans h1 (Q.eq_trans (q_sumRange_swap (N + W) (n + 1) _) (Q.sumRange_eq _ _ (n + 1) fun j hj => ?_))
  have hSj := hS j (by omega)
  let a := (S j).toNat
  have ha_cast : (a : Int) = S j := by dsimp [a]; omega
  have ha_le : a + W ≤ N + W := by dsimp [a]; omega
  have hsp1 : N + W = (a + W) + (N + W - (a + W)) := by omega
  have hsp2 : Q.sumRange (fun w => (if S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int) then Q.one else Q.zero) * φ w) (N + W) ≈
      Q.sumRange (fun w => (if S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int) then Q.one else Q.zero) * φ w) a +
      Q.sumRange (fun u => (if S j ≤ ((a + u : Nat) : Int) ∧ ((a + u : Nat) : Int) < S j + (W : Int) then Q.one else Q.zero) * φ (a + u)) W +
      Q.sumRange (fun v => (if S j ≤ ((a + W + v : Nat) : Int) ∧ ((a + W + v : Nat) : Int) < S j + (W : Int) then Q.one else Q.zero) * φ (a + W + v)) (N + W - (a + W)) := by
    conv => lhs; rw [hsp1]
    exact Q.eq_trans (Q.sumRange_split _ (a + W) (N + W - (a + W)))
      (Q.add_eq_add (Q.sumRange_split _ a W) (Q.eq_refl _))
  have hz1 : Q.sumRange (fun w => (if S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int) then Q.one else Q.zero) * φ w) a ≈ Q.zero := by
    refine Q.eq_trans (Q.sumRange_eq _ (fun _ => Q.zero) a fun w hw => ?_)
      (Q.eq_trans (Q.sumRange_const Q.zero a) (Q.mul_zero _))
    have hn : ¬ (S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int)) := by omega
    simp only [hn, ↓reduceIte]; exact Q.zero_mul _
  have hz3 : Q.sumRange (fun v => (if S j ≤ ((a + W + v : Nat) : Int) ∧ ((a + W + v : Nat) : Int) < S j + (W : Int) then Q.one else Q.zero) * φ (a + W + v)) (N + W - (a + W)) ≈ Q.zero := by
    refine Q.eq_trans (Q.sumRange_eq _ (fun _ => Q.zero) _ fun v _ => ?_)
      (Q.eq_trans (Q.sumRange_const Q.zero _) (Q.mul_zero _))
    have hn : ¬ (S j ≤ ((a + W + v : Nat) : Int) ∧ ((a + W + v : Nat) : Int) < S j + (W : Int)) := by omega
    simp only [hn, ↓reduceIte]; exact Q.zero_mul _
  have hmid : Q.sumRange (fun u => (if S j ≤ ((a + u : Nat) : Int) ∧ ((a + u : Nat) : Int) < S j + (W : Int) then Q.one else Q.zero) * φ (a + u)) W ≈
      Q.sumRange (fun u => φ (a + u)) W := by
    apply Q.sumRange_eq; intro u hu
    have hy : S j ≤ ((a + u : Nat) : Int) ∧ ((a + u : Nat) : Int) < S j + (W : Int) := by omega
    simp only [hy]; exact Q.one_mul _
  refine Q.eq_trans hsp2 ?_
  have hcomb := Q.add_eq_add (Q.add_eq_add hz1 hmid) hz3
  exact Q.eq_trans hcomb (Q.eq_trans (Q.add_zero _) (Q.zero_add _))

/-- Symmetric Dirichlet-like sum `∑_{u = 0}^{2H} zpow zh (u - H)` has ZERO imaginary part
    and real part bounded in absolute value by `2 H + 1`! -/
private theorem symm_zpow_sum_real (zh : QC) (hu : normSq zh ≈ Q.one) (H : Nat) :
    Q.sumRange (fun u => (zpow zh ((u : Int) - (H : Int))).im) (2 * H + 1) ≈ Q.zero ∧
    Q.abs (Q.sumRange (fun u => (zpow zh ((u : Int) - (H : Int))).re) (2 * H + 1)) ≤q Q.ofNat (2 * H + 1) ∧
    Q.sumRange (fun u => (zpow zh ((u : Int) - (H : Int))).re) (2 * H + 1) ≈
      Q.one + Q.ofInt 2 * (sumPow zh H).re := by
  -- Split into u = 0..H-1 (reversing gives r = 1..H with -r), u = H (gives 0), u = H+1..2H (r = 1..H with +r)
  have hsp : 2 * H + 1 = H + (1 + H) := by omega
  have hre_spl : Q.sumRange (fun u => (zpow zh ((u : Int) - (H : Int))).re) (2 * H + 1) ≈
      Q.sumRange (fun u => (zpow zh ((u : Int) - (H : Int))).re) H +
      (zpow zh 0).re +
      Q.sumRange (fun r => (zpow zh ((r + 1 : Nat) : Int)).re) H := by
    rw [hsp]
    have h1 := Q.sumRange_split (fun u => (zpow zh ((u : Int) - (H : Int))).re) H (1 + H)
    have h2 := Q.sumRange_split (fun k => (zpow zh (((H + k : Nat) : Int) - (H : Int))).re) 1 H
    have h0 : Q.sumRange (fun k => (zpow zh (((H + k : Nat) : Int) - (H : Int))).re) 1 ≈ (zpow zh 0).re := by
      simp only [Q.sumRange]
      have : ((H + 0 : Nat) : Int) - (H : Int) = 0 := by omega
      rw [this]; exact Q.zero_add _
    have h3 : Q.sumRange (fun r => (zpow zh (((H + (1 + r) : Nat) : Int) - (H : Int))).re) H ≈
        Q.sumRange (fun r => (zpow zh ((r + 1 : Nat) : Int)).re) H :=
      Q.sumRange_eq _ _ H (fun r _ => by
        have : ((H + (1 + r) : Nat) : Int) - (H : Int) = ((r + 1 : Nat) : Int) := by omega
        rw [this]; exact Q.eq_refl _)
    have hcomb := Q.eq_trans h1 (Q.add_eq_add (Q.eq_refl _) (Q.eq_trans h2 (Q.add_eq_add h0 h3)))
    exact Q.eq_trans hcomb (Q.add_assoc _ _ _).symm
  have him_spl : Q.sumRange (fun u => (zpow zh ((u : Int) - (H : Int))).im) (2 * H + 1) ≈
      Q.sumRange (fun u => (zpow zh ((u : Int) - (H : Int))).im) H +
      (zpow zh 0).im +
      Q.sumRange (fun r => (zpow zh ((r + 1 : Nat) : Int)).im) H := by
    rw [hsp]
    have h1 := Q.sumRange_split (fun u => (zpow zh ((u : Int) - (H : Int))).im) H (1 + H)
    have h2 := Q.sumRange_split (fun k => (zpow zh (((H + k : Nat) : Int) - (H : Int))).im) 1 H
    have h0 : Q.sumRange (fun k => (zpow zh (((H + k : Nat) : Int) - (H : Int))).im) 1 ≈ (zpow zh 0).im := by
      simp only [Q.sumRange]
      have : ((H + 0 : Nat) : Int) - (H : Int) = 0 := by omega
      rw [this]; exact Q.zero_add _
    have h3 : Q.sumRange (fun r => (zpow zh (((H + (1 + r) : Nat) : Int) - (H : Int))).im) H ≈
        Q.sumRange (fun r => (zpow zh ((r + 1 : Nat) : Int)).im) H :=
      Q.sumRange_eq _ _ H (fun r _ => by
        have : ((H + (1 + r) : Nat) : Int) - (H : Int) = ((r + 1 : Nat) : Int) := by omega
        rw [this]; exact Q.eq_refl _)
    have hcomb := Q.eq_trans h1 (Q.add_eq_add (Q.eq_refl _) (Q.eq_trans h2 (Q.add_eq_add h0 h3)))
    exact Q.eq_trans hcomb (Q.add_assoc _ _ _).symm
  have hrev_re : Q.sumRange (fun u => (zpow zh ((u : Int) - (H : Int))).re) H ≈
      Q.sumRange (fun r => (zpow zh ((r + 1 : Nat) : Int)).re) H := by
    refine Q.eq_trans (Q.eq_symm (Q.sumRange_rev (fun u => (zpow zh ((u : Int) - (H : Int))).re) H))
      (Q.sumRange_eq _ _ H fun r hr => ?_)
    have e : (((H - 1 - r : Nat) : Int) - (H : Int)) = -(((r + 1 : Nat) : Int)) := by omega
    rw [e]; exact (zpow_neg zh ((r + 1 : Nat) : Int)).1
  have hrev_im : Q.sumRange (fun u => (zpow zh ((u : Int) - (H : Int))).im) H ≈
      -Q.sumRange (fun r => (zpow zh ((r + 1 : Nat) : Int)).im) H := by
    refine Q.eq_trans (Q.eq_symm (Q.sumRange_rev (fun u => (zpow zh ((u : Int) - (H : Int))).im) H))
      (Q.eq_trans (Q.sumRange_eq _ _ H fun r hr => ?_) (Q.sumRange_neg _ H))
    have e : (((H - 1 - r : Nat) : Int) - (H : Int)) = -(((r + 1 : Nat) : Int)) := by omega
    rw [e]; exact (zpow_neg zh ((r + 1 : Nat) : Int)).2
  have hsp_re_gen : ∀ K, Q.sumRange (fun r => (zpow zh ((r + 1 : Nat) : Int)).re) K ≈ (sumPow zh K).re := fun K => by
    induction K with
    | zero => exact Q.eq_refl _
    | succ k ih =>
      simp only [Q.sumRange, sumPow]
      exact Q.add_eq_add ih (Q.eq_refl _)
  have hsp_re := hsp_re_gen H
  refine ⟨?_, ?_, ?_⟩
  · have hz0 : (zpow zh 0).im = Q.zero := rfl
    refine Q.eq_trans him_spl ?_
    rw [hz0]
    have h1 := Q.add_eq_add (Q.add_eq_add hrev_im (Q.eq_refl Q.zero))
      (Q.eq_refl (Q.sumRange (fun r => (zpow zh ((r + 1 : Nat) : Int)).im) H))
    refine Q.eq_trans h1 ?_
    have hgen : ∀ X : Q, (-X + Q.zero) + X ≈ Q.zero := fun X => by
      simp only [Q.add_def, Q.neg_def, Q.zero, Q.ofInt, Q.add, Q.neg, Q.eq]; grind
    exact hgen _
  · have htri := Q.sumRange_abs_le (fun u => (zpow zh ((u : Int) - (H : Int))).re) (2 * H + 1)
    have hbd : Q.sumRange (fun u => Q.abs (zpow zh ((u : Int) - (H : Int))).re) (2 * H + 1) ≤q
        Q.sumRange (fun _ => Q.one) (2 * H + 1) :=
      Q.sumRange_add_le _ _ _ (fun u _ => unit_abs_re_le_one _ (normSq_zpow zh hu _))
    have hone : Q.sumRange (fun _ => Q.one) (2 * H + 1) ≈ Q.ofNat (2 * H + 1) :=
      Q.eq_trans (Q.sumRange_const Q.one _) (Q.mul_one _)
    exact Q.le_trans htri (Q.le_of_le_of_eq hbd hone)
  · have hz0 : (zpow zh 0).re = Q.one := rfl
    refine Q.eq_trans hre_spl ?_
    rw [hz0]
    have h1 := Q.add_eq_add (Q.add_eq_add (Q.eq_trans hrev_re hsp_re) (Q.eq_refl Q.one)) hsp_re
    refine Q.eq_trans h1 ?_
    have hgen : ∀ X : Q, (X + Q.one) + X ≈ Q.one + Q.ofInt 2 * X := fun X => by
      simp only [Q.add_def, Q.mul_def, Q.one, Q.ofInt, Q.add, Q.mul, Q.eq]; grind
    exact hgen _

/-- Exact window factorization:
    `∑_{u = 0}^{2H} Re(zh^{a + u - H}) ≈ D_H * Re(zh^a)` where `D_H = 1 + 2 * (sumPow zh H).re`. -/
private theorem window_factor_zpow_re (zh : QC) (hu : normSq zh ≈ Q.one) (H : Nat) (a : Int) :
    Q.sumRange (fun u => (zpow zh (a + ((u : Int) - (H : Int)))).re) (2 * H + 1) ≈
    (Q.one + Q.ofInt 2 * (sumPow zh H).re) * (zpow zh a).re := by
  have hsym := symm_zpow_sum_real zh hu H
  have hpt : ∀ u, (zpow zh (a + ((u : Int) - (H : Int)))).re ≈
      (zpow zh a).re * (zpow zh ((u : Int) - (H : Int))).re -
      (zpow zh a).im * (zpow zh ((u : Int) - (H : Int))).im := fun u => by
    exact (zpow_add zh hu a ((u : Int) - (H : Int))).1
  have h1 := Q.sumRange_eq _ _ (2 * H + 1) (fun u _ => hpt u)
  have h2 := Q.sumRange_sub (fun u => (zpow zh a).re * (zpow zh ((u : Int) - (H : Int))).re)
    (fun u => (zpow zh a).im * (zpow zh ((u : Int) - (H : Int))).im) (2 * H + 1)
  have h3 := Q.sumRange_mul_left (zpow zh a).re (fun u => (zpow zh ((u : Int) - (H : Int))).re) (2 * H + 1)
  have h4 := Q.sumRange_mul_left (zpow zh a).im (fun u => (zpow zh ((u : Int) - (H : Int))).im) (2 * H + 1)
  have hcomb := Q.eq_trans h1 (Q.eq_trans h2 (Q.sub_eq_sub
    (Q.eq_trans h3 (Q.mul_eq_mul (Q.eq_refl _) hsym.2.2))
    (Q.eq_trans h4 (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) hsym.1) (Q.mul_zero _)))))
  exact Q.eq_trans hcomb (Q.eq_trans (q_sub_zero _) (Q.mul_comm _ _))

/-- Exact square-cosine identity on the unit circle: `2 * (Re z)^2 ≈ 1 + Re(z^2)`. -/
private theorem unit_two_re_sq (z : QC) (hu : normSq z ≈ Q.one) :
    Q.ofInt 2 * (z.re * z.re) ≈ Q.one + (z * z).re := by
  simp only [normSq, QC.mul_def, QC.mul, Q.add_def, Q.sub_def, Q.mul_def, Q.one, Q.ofInt,
    Q.add, Q.sub, Q.mul, Q.neg, Q.eq] at hu ⊢
  grind

/-- Exact symmetric square-cosine sum:
    `2 * ∑_{u = 0}^{2K} (Re(zpow zh (u - K)))^2 ≈ (2K + 2) + 2 * (sumPow (zh * zh) K).re`. -/
private theorem symm_zpow_sq_sum (zh : QC) (hu : normSq zh ≈ Q.one) (K : Nat) :
    Q.ofInt 2 * Q.sumRange (fun u => (zpow zh ((u : Int) - (K : Int))).re * (zpow zh ((u : Int) - (K : Int))).re) (2 * K + 1) ≈
    Q.ofNat (2 * K + 2) + Q.ofInt 2 * (sumPow (zh * zh) K).re := by
  have hu2 : normSq (zh * zh) ≈ Q.one :=
    Q.eq_trans (normSq_mul zh zh) (Q.eq_trans (Q.mul_eq_mul hu hu) (Q.mul_one Q.one))
  have hsym2 := (symm_zpow_sum_real (zh * zh) hu2 K).2.2
  have hzp2 : ∀ r : Int, zpow zh r * zpow zh r ≈c zpow (zh * zh) r := by
    intro r
    have h1 := zpow_add zh hu r r
    have h3 : zpow (zh * zh) r ≈c zpow (pow zh 2) r := by
      have hsq : zh * zh ≈c pow zh 2 := by
        show zh * zh ≈c (QC.one * zh) * zh
        exact mul_eq_mul (QC.eq_symm (one_mul _)) (eq_refl _)
      have hpow_eq : ∀ k : Nat, pow (zh * zh) k ≈c pow (pow zh 2) k := fun k => by
        induction k with
        | zero => exact eq_refl QC.one
        | succ k ih => simp only [pow]; exact mul_eq_mul ih hsq
      cases r with
      | ofNat k => exact hpow_eq k
      | negSucc k => exact qc_conj_eq (hpow_eq (k + 1))
    -- zpow (pow zh 2) r ≈c zpow zh (2 * r)
    have h4 : ∀ (z : QC), normSq z ≈ Q.one → ∀ (k : Int), zpow (pow z 2) k ≈c zpow z (2 * k) := by
      intro z _ k
      cases k with
      | ofNat m =>
        have e : (2 : Int) * Int.ofNat m = Int.ofNat (2 * m) := by
          change (2 : Int) * (m : Int) = ((2 * m : Nat) : Int); push_cast; rfl
        rw [e]; exact QC.eq_symm (pow_mul z 2 m)
      | negSucc m =>
        have e1 : (2 : Int) * Int.negSucc m = -(((2 * (m + 1) : Nat) : Int)) := by
          push_cast; omega
        rw [e1]
        have hpm := QC.eq_symm (pow_mul z 2 (m + 1))
        have hneg := zpow_neg z ((2 * (m + 1) : Nat) : Int)
        exact eq_trans (qc_conj_eq hpm) (QC.eq_symm hneg)
    have h5 : (2 : Int) * r = r + r := by omega
    have h4' : zpow (pow zh 2) r ≈c zpow zh (r + r) := by rw [← h5]; exact h4 zh hu r
    exact eq_trans (QC.eq_symm h1) (eq_trans (QC.eq_symm h4') (QC.eq_symm h3))
  have hpt : ∀ u, Q.ofInt 2 * ((zpow zh ((u : Int) - (K : Int))).re * (zpow zh ((u : Int) - (K : Int))).re) ≈
      Q.one + (zpow (zh * zh) ((u : Int) - (K : Int))).re := fun u => by
    have hsq := unit_two_re_sq (zpow zh ((u : Int) - (K : Int))) (normSq_zpow zh hu _)
    exact Q.eq_trans hsq (Q.add_eq_add (Q.eq_refl Q.one) (hzp2 _).1)
  have h1 := Q.eq_trans (Q.sumRange_mul_left (Q.ofInt 2) _ (2 * K + 1)).symm
    (Q.sumRange_eq _ _ (2 * K + 1) (fun u _ => hpt u))
  have h2 := Q.sumRange_add (fun _ => Q.one) (fun u => (zpow (zh * zh) ((u : Int) - (K : Int))).re) (2 * K + 1)
  have hc := Q.eq_trans (Q.sumRange_const Q.one (2 * K + 1)) (Q.mul_one _)
  have hcomb := Q.eq_trans h1 (Q.eq_trans h2 (Q.add_eq_add hc hsym2))
  refine Q.eq_trans hcomb ?_
  have hgen : ∀ X : Q, Q.ofNat (2 * K + 1) + (Q.one + Q.ofInt 2 * X) ≈
      Q.ofNat (2 * K + 2) + Q.ofInt 2 * X := fun X => by
    simp only [Q.add_def, Q.mul_def, Q.one, Q.ofNat, Q.ofInt, Q.add, Q.mul, Q.eq]; push_cast; grind
  exact hgen _

/-! ## Section 4C: Certifying `m_phi ≥ 0.425` and `m_cos2 ≤ 0.401` on `E34AllUpper.certTab` -/

private theorem certTab_ok : checkTrigTable E34AllUpper.certTab = true :=
  checkHeaderCore_tab false E34AllUpper.certHeader E34AllUpper.h_header

private theorem q_add_sq_le (a b : Q) :
    (a + b) * (a + b) ≤q Q.ofInt 2 * (a * a + b * b) := by
  have h0 : Q.zero ≤q (a - b) * (a - b) := q_sq_nonneg (a - b)
  have hid : (a - b) * (a - b) ≈ Q.ofInt 2 * (a * a + b * b) - (a + b) * (a + b) := by
    simp only [Q.sub_def, Q.add_def, Q.mul_def, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]
    push_cast; grind
  exact q_le_of_sub_nonneg (Q.le_of_le_of_eq h0 hid)

private theorem qc_normSq_add_le (X Y : QC) :
    normSq (X + Y) ≤q Q.ofInt 2 * (normSq X + normSq Y) := by
  have h1 := q_add_sq_le X.re Y.re
  have h2 := q_add_sq_le X.im Y.im
  have hsum := Q.add_le_add h1 h2
  have hR : Q.ofInt 2 * (X.re * X.re + Y.re * Y.re) + Q.ofInt 2 * (X.im * X.im + Y.im * Y.im) ≈
      Q.ofInt 2 * (normSq X + normSq Y) := by
    simp only [normSq, Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.eq]; push_cast; grind
  exact Q.le_of_le_of_eq hsum hR


private theorem qc_normSq_sub_comm (X Y : QC) :
    normSq (X - Y) ≈ normSq (Y - X) := by
  simp only [normSq, QC.sub_def, QC.sub, Q.sub_def, Q.add_def, Q.mul_def,
    Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; push_cast; grind

private theorem qc_prod_sub_prod (X Y A B : QC) :
    X * Y - A * B ≈c (X - A) * Y + A * (Y - B) := by
  constructor <;> (simp only [QC.sub_def, QC.add_def, QC.mul_def, QC.sub, QC.add, QC.mul,
    Q.sub_def, Q.add_def, Q.mul_def, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; grind)

private theorem qc_three_way_split (A R W Z : QC) :
    A * R - Z ≈c A * (R - QC.one) + (A - W) + (W - Z) := by
  constructor <;> (simp only [QC.sub_def, QC.add_def, QC.mul_def, QC.one, QC.sub, QC.add, QC.mul,
    Q.sub_def, Q.add_def, Q.mul_def, Q.one, Q.zero, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; grind)

/-- Master rational evaluation of `pow zh (T + H + 1)` against `w2112 = w2048 * w64`
    (error `< 10⁻³` for all `B ≥ 5000`). -/
private theorem pow_zh_TH1_approx (T B : Nat) (hB : 5000 ≤ B)
    (hB_lo : 262144 * B ≤ T) (hB_hi : T < 262144 * (B + 1)) :
    let tw_sub : Q := ⟨(E34AllUpper.certTab.tw_p : Int), E34AllUpper.certTab.tw_q, certTab_twq_pos⟩
    let t_half : Q := Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)
    let zh : QC := psi t_half
    let H : Nat := 8192 * B
    let w2112 : QC := qcOfInt w2048_int * qcOfInt w64_int
    normSq (pow zh (T + H + 1) - w2112) ≤q qOfScaled 1 1000 (by decide) * qOfScaled 1 1000 (by decide) := by
  intro tw_sub t_half zh H w2112
  have htab := checkTrigTable_sound E34AllUpper.certTab certTab_ok
  let w : QC := pow (psi tw_sub) (2 * E34AllUpper.certTab.S)
  have hu_zh : normSq zh ≈ Q.one := normSq_psi t_half
  have hu_w : normSq w ≈ Q.one := normSq_pow (psi tw_sub) (normSq_psi tw_sub) _
  have htwp := certTab_twp_val
  have htwq := certTab_twq_val
  have hK := certTab_K_val
  have hS := certTab_S_val
  have hNh := certTab_Nhalf_val
  let r := T - 262144 * B
  have hr_lt : r < 262144 := by dsimp [r]; omega
  have hTH1 : T + H + 1 = 2112 * (2 * E34AllUpper.certTab.S * B) + (r + 1) := by
    rw [hS]; dsimp [H, r]; omega
  -- 1. |pow zh (2112 * 128 * B) - pow w 2112| ≤ 1 / 10000
  have htw_nn0 : Q.zero ≤q tw_sub := by
    dsimp only [tw_sub, Q.zero, Q.ofInt, Q.le]; rw [htwp]; omega
  have htw_le10 : tw_sub ≤q ⟨1, 10, by omega⟩ := by
    dsimp only [tw_sub, Q.le]; rw [htwp, htwq]; omega
  have h2H := pow_zhalf_2H_approx tw_sub htw_nn0 htw_le10 E34AllUpper.certTab.S B (by omega)
  have hpow_step : normSq (pow zh (2112 * (2 * E34AllUpper.certTab.S * B)) - pow w 2112) ≤q
      qOfScaled 1 10000 (by decide) * qOfScaled 1 10000 (by decide) := by
    have heq : pow zh (2112 * (2 * E34AllUpper.certTab.S * B)) ≈c pow (pow zh (2 * (E34AllUpper.certTab.S * B))) 2112 := by
      have e : 2112 * (2 * E34AllUpper.certTab.S * B) = 2 * (E34AllUpper.certTab.S * B) * 2112 := by grind
      rw [e]; exact pow_mul zh _ 2112
    have hdiff := pow_diff_normSq (pow zh (2 * (E34AllUpper.certTab.S * B))) w
      (normSq_pow zh hu_zh _) hu_w 2112
    have h1 := Q.le_trans (Q.le_of_eq_of_le (normSq_sub_eq_left _ heq) hdiff)
      (Q.mul_le_mul_of_nonneg_left (by decide) h2H)
    have hnum : Q.ofNat (2112 * 2112) * ((Q.ofNat (4 * E34AllUpper.certTab.S) * (tw_sub * (tw_sub * tw_sub))) *
        (Q.ofNat (4 * E34AllUpper.certTab.S) * (tw_sub * (tw_sub * tw_sub)))) ≤q
        qOfScaled 1 10000 (by decide) * qOfScaled 1 10000 (by decide) := by
      rw [hS]
      have htw : tw_sub ≤q qOfScaled 4 1000000 (by decide) := by
        dsimp only [tw_sub, qOfScaled, Q.le]; rw [htwp, htwq]; omega
      have htw_nn : Q.zero ≤q tw_sub := htw_nn0
      have htw2 : tw_sub * tw_sub ≤q qOfScaled 4 1000000 (by decide) * qOfScaled 4 1000000 (by decide) :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_left htw_nn htw) (Q.mul_le_mul_of_nonneg_right (by decide) htw)
      have htw3 : tw_sub * (tw_sub * tw_sub) ≤q qOfScaled 64 1000000000000000000 (by decide) :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_left htw_nn htw2)
          (Q.le_trans (Q.mul_le_mul_of_nonneg_right (by decide) htw) (by
            simp only [qOfScaled, Q.mul_def, Q.mul, Q.le]; omega))
      have hlin : Q.ofNat (4 * 64) * (tw_sub * (tw_sub * tw_sub)) ≤q qOfScaled 1 100000000 (by decide) :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_left (by decide) htw3)
          (by simp only [qOfScaled, Q.ofNat, Q.mul_def, Q.mul, Q.le]; omega)
      have hlin_nn : Q.zero ≤q Q.ofNat (4 * 64) * (tw_sub * (tw_sub * tw_sub)) := by
        dsimp only [tw_sub, Q.zero, Q.ofInt, Q.ofNat, Q.mul_def, Q.mul, Q.le]; rw [htwp]; omega
      have hsq : (Q.ofNat (4 * 64) * (tw_sub * (tw_sub * tw_sub))) * (Q.ofNat (4 * 64) * (tw_sub * (tw_sub * tw_sub))) ≤q
          qOfScaled 1 100000000 (by decide) * qOfScaled 1 100000000 (by decide) :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_left hlin_nn hlin) (Q.mul_le_mul_of_nonneg_right (by decide) hlin)
      exact Q.le_trans (Q.mul_le_mul_of_nonneg_left (by decide) hsq)
        (by simp only [qOfScaled, Q.ofNat, Q.mul_def, Q.mul, Q.le]; omega)
    exact Q.le_trans h1 hnum
  -- 2. |pow w 2112 - w2112| ≤ 1 / 10000
  have hr64 := htab.2.2.2.2.2.2 1 (by omega) (by rw [hK]; omega) 64 (by rw [hNh]; omega)
  have hr2048 := htab.2.2.2.2.2.2 1 (by omega) (by rw [hK]; omega) 2048 (by rw [hNh]; omega)
  rw [certTab_sec4_facts.1, Nat.one_mul] at hr64
  rw [certTab_sec4_facts.2.1, Nat.one_mul] at hr2048
  have h104 : qOfScaled (E34AllUpper.certTab.errRow 1 64 : Int) SC SC_pos ≤q qOfScaled 1 100000 (by decide) := by
    have := certTab_sec4_facts.2.2.1
    simp only [qOfScaled, Q.le]; have hSC : SC = 1000000000000000 := rfl; rw [hSC]; omega
  have h204 : qOfScaled (E34AllUpper.certTab.errRow 1 2048 : Int) SC SC_pos ≤q qOfScaled 1 100000 (by decide) := by
    have := certTab_sec4_facts.2.2.2.1
    simp only [qOfScaled, Q.le]; have hSC : SC = 1000000000000000 := rfl; rw [hSC]; omega
  have hr64' : normSq (pow w 64 - qcOfInt w64_int) ≤q qOfScaled 1 100000 (by decide) * qOfScaled 1 100000 (by decide) :=
    Q.le_of_eq_of_le (qc_normSq_sub_comm _ _) (normSq_le_mono (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega) h104 hr64)
  have hr2048' : normSq (pow w 2048 - qcOfInt w2048_int) ≤q qOfScaled 1 100000 (by decide) * qOfScaled 1 100000 (by decide) :=
    Q.le_of_eq_of_le (qc_normSq_sub_comm _ _) (normSq_le_mono (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega) h204 hr2048)
  have h2xy := qc_normSq_add_le
  have hw2112_diff : normSq (pow w 2112 - w2112) ≤q
      qOfScaled 1 10000 (by decide) * qOfScaled 1 10000 (by decide) := by
    have hspw : pow w 2112 ≈c pow w 2048 * pow w 64 := pow_add w 2048 64
    have hid : pow w 2048 * pow w 64 - w2112 ≈c
        (pow w 2048 - qcOfInt w2048_int) * pow w 64 + qcOfInt w2048_int * (pow w 64 - qcOfInt w64_int) :=
      qc_prod_sub_prod (pow w 2048) (pow w 64) (qcOfInt w2048_int) (qcOfInt w64_int)
    have hX : normSq ((pow w 2048 - qcOfInt w2048_int) * pow w 64) ≤q
        qOfScaled 1 100000 (by decide) * qOfScaled 1 100000 (by decide) := by
      have h1 := Q.eq_trans (normSq_mul (pow w 2048 - qcOfInt w2048_int) (pow w 64))
        (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl (normSq (pow w 2048 - qcOfInt w2048_int))) (normSq_pow w hu_w 64)) (Q.mul_one _))
      exact Q.le_of_eq_of_le h1 hr2048'
    have hw2048_bd : normSq (qcOfInt w2048_int) ≤q Q.ofInt 4 := by
      simp only [normSq, qcOfInt, w2048_int, SC, Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.le]; omega
    have hY : normSq (qcOfInt w2048_int * (pow w 64 - qcOfInt w64_int)) ≤q
        qOfScaled 2 100000 (by decide) * qOfScaled 2 100000 (by decide) := by
      have h1 := Q.le_trans (Q.le_of_eq_of_le (normSq_mul _ _) (Q.mul_le_mul_of_nonneg_right (normSq_nonneg _) hw2048_bd))
        (Q.mul_le_mul_of_nonneg_left (by decide) hr64')
      have h2 : Q.ofInt 4 * (qOfScaled 1 100000 (by decide) * qOfScaled 1 100000 (by decide)) ≈
          qOfScaled 2 100000 (by decide) * qOfScaled 2 100000 (by decide) := by
        simp only [qOfScaled, Q.mul_def, Q.ofInt, Q.mul, Q.eq]; omega
      exact Q.le_of_le_of_eq h1 h2
    have hsum := Q.le_trans (Q.le_of_eq_of_le (normSq_eq (eq_trans (qc_sub_eq hspw (eq_refl w2112)) hid))
      (h2xy _ _)) (Q.mul_le_mul_of_nonneg_left (by decide) (Q.add_le_add hX hY))
    exact Q.le_trans hsum (by simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.le]; omega)
  -- 3. |pow zh (r + 1) - 1| ≤ 5 / 10000 (since B ≥ 5000 and r + 1 ≤ 262144)
  have hR_diff : normSq (pow zh (r + 1) - QC.one) ≤q
      qOfScaled 5 10000 (by decide) * qOfScaled 5 10000 (by decide) := by
    have h1 := pow_psi_sub_one_normSq t_half (r + 1)
    have hle : Q.ofNat (2 * (r + 1)) * t_half ≤q qOfScaled 5 10000 (by decide) := by
      dsimp only [t_half, tw_sub, qOfScaled, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.mul, Q.le]
      have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
      have htwp := certTab_twp_val
      have htwq := certTab_twq_val
      rw [htwp, htwq]
      have hcast1 : ((1 * (1000000000000000 * (B : Int).toNat) : Nat) : Int) = 1000000000000000 * (B : Int) := by
        rw [Nat.one_mul, Int.natCast_mul, hBn]; rfl
      rw [hcast1]
      have : 2 * (r + 1) ≤ 524288 := by omega
      omega
    have hnn : Q.zero ≤q Q.ofNat (2 * (r + 1)) * t_half := by
      dsimp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]
      have htwp := certTab_twp_val
      rw [htwp]; omega
    exact normSq_le_mono hnn hle h1
  -- Combine all 3 pieces via normSq(X + Y + Z) ≤ 3 (normSq X + normSq Y + normSq Z)
  have h3xyz : ∀ (X Y Z : QC), normSq (X + Y + Z) ≤q Q.ofInt 3 * (normSq X + normSq Y + normSq Z) := by
    intro X Y Z
    have hsc : ∀ (a b c : Q), (a + b + c) * (a + b + c) ≤q Q.ofInt 3 * (a * a + b * b + c * c) := fun a b c => by
      have h0 : Q.zero ≤q (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) :=
        Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add
          (Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add (q_sq_nonneg _) (q_sq_nonneg _)))
          (q_sq_nonneg _))
      have hid : (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) ≈
          Q.ofInt 3 * (a * a + b * b + c * c) - (a + b + c) * (a + b + c) := by
        simp only [Q.sub_def, Q.add_def, Q.mul_def, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]
        push_cast; grind
      exact q_le_of_sub_nonneg (Q.le_of_le_of_eq h0 hid)
    have hre := hsc X.re Y.re Z.re
    have him := hsc X.im Y.im Z.im
    have hcomb := Q.add_le_add hre him
    have hR : Q.ofInt 3 * (X.re * X.re + Y.re * Y.re + Z.re * Z.re) +
        Q.ofInt 3 * (X.im * X.im + Y.im * Y.im + Z.im * Z.im) ≈
        Q.ofInt 3 * (normSq X + normSq Y + normSq Z) := by
      simp only [normSq, Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.eq]; push_cast; grind
    exact Q.le_of_le_of_eq hcomb hR
  let A := pow zh (2112 * (2 * E34AllUpper.certTab.S * B))
  let R := pow zh (r + 1)
  have hdec : pow zh (T + H + 1) - w2112 ≈c
      A * (R - QC.one) + (A - pow w 2112) + (pow w 2112 - w2112) := by
    have hp : pow zh (T + H + 1) ≈c A * R := by rw [hTH1]; exact pow_add zh _ _
    exact eq_trans (qc_sub_eq hp (eq_refl w2112)) (qc_three_way_split A R (pow w 2112) w2112)
  have hAR : normSq (A * (R - QC.one)) ≤q qOfScaled 5 10000 (by decide) * qOfScaled 5 10000 (by decide) := by
    have h1 := Q.eq_trans (normSq_mul A (R - QC.one)) (Q.eq_trans (Q.mul_eq_mul (normSq_pow zh hu_zh _) (Q.eq_refl _)) (Q.one_mul _))
    exact Q.le_of_eq_of_le h1 hR_diff
  have htot := Q.le_trans (Q.le_of_eq_of_le (normSq_eq hdec) (h3xyz _ _ _))
    (Q.mul_le_mul_of_nonneg_left (by decide) (Q.add_le_add (Q.add_le_add hAR hpow_step) hw2112_diff))
  exact Q.le_trans htot (by simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.le]; omega)

/-- Uniform mean `S_1 ≥ 0.425 * B_len` and second moment `S_2 ≤ 0.401 * B_len` for `φ(w) = Re(zh^{w-H-T})`
    on `w ∈ [0, B_len)` (`B_len = n² + 2n + 2H + 1`, `n ≥ 100000`). -/
private theorem uniform_phi_moments (n : Nat) (hn : 100000 ≤ n) :
    let T : Nat := n * (n + 1) / 2
    let B : Nat := T / 262144
    have hB : 5000 ≤ B := by
      dsimp [B, T]
      have : 100000 * 100001 ≤ n * (n + 1) := Nat.mul_le_mul hn (by omega)
      omega
    let tw_sub : Q := ⟨(E34AllUpper.certTab.tw_p : Int), E34AllUpper.certTab.tw_q, certTab_twq_pos⟩
    let t_half : Q := Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)
    let zh : QC := psi t_half
    let H : Nat := 8192 * B
    let W : Nat := 2 * H + 1
    let B_len : Nat := n * n + 2 * n + W
    let φ : Nat → Q := fun w => (zpow zh ((w : Int) - (H : Int) - (T : Int))).re
    let S1 : Q := Q.sumRange φ B_len
    let S2 : Q := Q.sumRange (fun w => φ w * φ w) B_len
    Q.ofNat B_len * qOfScaled 425 1000 (by decide) ≤q S1 ∧
    S2 ≤q Q.ofNat B_len * qOfScaled 401 1000 (by decide) := by
  intro T B hB tw_sub t_half zh H W B_len φ S1 S2
  have h2T : 2 * T = n * (n + 1) := by
    dsimp [T]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have hne : n = 2 * (n / 2) := by omega
      have : n * (n + 1) = 2 * ((n / 2) * (n + 1)) := by grind
      omega
    · have hne : n + 1 = 2 * ((n + 1) / 2) := by omega
      have : n * (n + 1) = 2 * (n * ((n + 1) / 2)) := by grind
      omega
  have hB_lo : 262144 * B ≤ T := by dsimp [B]; exact Nat.mul_div_le T 262144
  have hB_hi : T < 262144 * (B + 1) := by
    dsimp [B]
    have := Nat.div_add_mod T 262144
    have := Nat.mod_lt T (by decide : 0 < 262144)
    omega
  have hu_zh : normSq zh ≈ Q.one := normSq_psi t_half
  have hBlen_eq : B_len = (2 * (T + H) + 1) + n := by
    dsimp [B_len, W]; have : n * (n + 1) = n * n + n := by grind
    omega
  have hBlen_lo : 540672 * B ≤ B_len := by dsimp [B_len, W, H]; omega
  have hBlen_hi : B_len ≤ 540672 * B + 524288 + n := by dsimp [B_len, W, H]; omega
  have hn_le_B : 1000 * n ≤ 540672 * B := by
    have h1 : 100000 * n ≤ n * (n + 1) := Nat.le_trans (Nat.mul_le_mul_right n hn) (Nat.mul_le_mul_left n (by omega))
    omega
  -- Split S1 and S2 at 2*(T+H)+1
  have hS1_tail : Q.abs (S1 - (Q.one + Q.ofInt 2 * (sumPow zh (T + H)).re)) ≤q Q.ofNat n := by
    have hsp := Q.sumRange_split φ (2 * (T + H) + 1) n
    rw [← hBlen_eq] at hsp
    have hmain : Q.sumRange φ (2 * (T + H) + 1) ≈ Q.one + Q.ofInt 2 * (sumPow zh (T + H)).re := by
      have hcongr : Q.sumRange φ (2 * (T + H) + 1) ≈
          Q.sumRange (fun u => (zpow zh ((u : Int) - ((T + H : Nat) : Int))).re) (2 * (T + H) + 1) :=
        Q.sumRange_eq _ _ _ (fun u _ => by
          dsimp [φ]
          have : (u : Int) - (H : Int) - (T : Int) = (u : Int) - ((T + H : Nat) : Int) := by push_cast; omega
          rw [this]; exact Q.eq_refl _)
      exact Q.eq_trans hcongr (symm_zpow_sum_real zh hu_zh (T + H)).2.2
    have hdiff : S1 - (Q.one + Q.ofInt 2 * (sumPow zh (T + H)).re) ≈
        Q.sumRange (fun k => φ (2 * (T + H) + 1 + k)) n := by
      have h1 := Q.sub_eq_sub hsp (Q.eq_refl (Q.one + Q.ofInt 2 * (sumPow zh (T + H)).re))
      have h2 := Q.sub_eq_sub (Q.add_eq_add hmain (Q.eq_refl (Q.sumRange (fun k => φ (2 * (T + H) + 1 + k)) n)))
        (Q.eq_refl (Q.one + Q.ofInt 2 * (sumPow zh (T + H)).re))
      have h3 : ∀ x y : Q, (x + y) - x ≈ y := fun x y => by
        simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
      exact Q.eq_trans h1 (Q.eq_trans h2 (h3 _ _))
    have htri := Q.sumRange_abs_le (fun k => φ (2 * (T + H) + 1 + k)) n
    have hbd : Q.sumRange (fun k => Q.abs (φ (2 * (T + H) + 1 + k))) n ≤q Q.sumRange (fun _ => Q.one) n :=
      Q.sumRange_add_le _ _ n (fun k _ => unit_abs_re_le_one _ (normSq_zpow zh hu_zh _))
    exact Q.le_of_eq_of_le (Q.abs_eq_of_eq hdiff)
      (Q.le_trans htri (Q.le_of_le_of_eq hbd (Q.eq_trans (Q.sumRange_const Q.one n) (Q.mul_one _))))
  have hS2_tail : Q.ofInt 2 * S2 ≤q Q.ofNat (2 * (T + H) + 2 + 2 * n) + Q.ofInt 2 * (sumPow (zh * zh) (T + H)).re := by
    have hsp := Q.sumRange_split (fun w => φ w * φ w) (2 * (T + H) + 1) n
    rw [← hBlen_eq] at hsp
    have hmain : Q.ofInt 2 * Q.sumRange (fun w => φ w * φ w) (2 * (T + H) + 1) ≈
        Q.ofNat (2 * (T + H) + 2) + Q.ofInt 2 * (sumPow (zh * zh) (T + H)).re := by
      have hcongr : Q.sumRange (fun w => φ w * φ w) (2 * (T + H) + 1) ≈
          Q.sumRange (fun u => (zpow zh ((u : Int) - ((T + H : Nat) : Int))).re *
                               (zpow zh ((u : Int) - ((T + H : Nat) : Int))).re) (2 * (T + H) + 1) :=
        Q.sumRange_eq _ _ _ (fun u _ => by
          dsimp [φ]
          have : (u : Int) - (H : Int) - (T : Int) = (u : Int) - ((T + H : Nat) : Int) := by push_cast; omega
          rw [this]; exact Q.eq_refl _)
      exact Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) hcongr) (symm_zpow_sq_sum zh hu_zh (T + H))
    have htail : Q.sumRange (fun k => φ (2 * (T + H) + 1 + k) * φ (2 * (T + H) + 1 + k)) n ≤q Q.ofNat n := by
      have h1 : Q.sumRange (fun k => φ (2 * (T + H) + 1 + k) * φ (2 * (T + H) + 1 + k)) n ≤q Q.sumRange (fun _ => Q.one) n :=
        Q.sumRange_add_le _ _ n (fun k _ =>
          Q.le_of_le_of_eq (re_sq_le_normSq _) (normSq_zpow zh hu_zh _))
      exact Q.le_of_le_of_eq h1 (Q.eq_trans (Q.sumRange_const Q.one n) (Q.mul_one _))
    have hdist : Q.ofInt 2 * S2 ≈ Q.ofInt 2 * Q.sumRange (fun w => φ w * φ w) (2 * (T + H) + 1) +
        Q.ofInt 2 * Q.sumRange (fun k => φ (2 * (T + H) + 1 + k) * φ (2 * (T + H) + 1 + k)) n := by
      have hm := Q.mul_eq_mul (Q.eq_refl (Q.ofInt 2)) hsp
      have hd : ∀ a b : Q, Q.ofInt 2 * (a + b) ≈ Q.ofInt 2 * a + Q.ofInt 2 * b := fun a b => by
        simp only [Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.eq]; grind
      exact Q.eq_trans hm (hd _ _)
    have hsum := Q.add_le_add (Q.le_of_eq hmain) (Q.mul_le_mul_of_nonneg_left (by decide : Q.zero ≤q Q.ofInt 2) htail)
    have hrhs : (Q.ofNat (2 * (T + H) + 2) + Q.ofInt 2 * (sumPow (zh * zh) (T + H)).re) + Q.ofInt 2 * Q.ofNat n ≈
        Q.ofNat (2 * (T + H) + 2 + 2 * n) + Q.ofInt 2 * (sumPow (zh * zh) (T + H)).re := by
      simp only [Q.add_def, Q.mul_def, Q.ofNat, Q.ofInt, Q.add, Q.mul, Q.eq]; push_cast; grind
    exact Q.le_of_eq_of_le hdist (Q.le_of_le_of_eq hsum hrhs)
  -- Evaluate pow zh (T + H + 1) ≈ w2112 (error ≤ 1 / 1000)
  have happrox := pow_zh_TH1_approx T B hB hB_lo hB_hi
  let w2112 : QC := qcOfInt w2048_int * qcOfInt w64_int
  have ht_pos : 0 < t_half.p := by
    dsimp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.ofNat, Q.mul]
    rw [certTab_twp_val]; omega
  have ht_nn : Q.zero ≤q t_half := by rw [Q.nonneg_iff]; omega
  have ht_small : t_half ≤q qOfScaled 1 1000000 (by decide) := by
    dsimp only [t_half, tw_sub, qOfScaled, Q.divPos, Q.invPos, Q.ofNat, Q.mul, Q.le]
    have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
    have htwp := certTab_twp_val
    have htwq := certTab_twq_val
    rw [htwp, htwq]
    have hcast1 : ((1000000000000000 * (B : Int).toNat : Nat) : Int) = 1000000000000000 * (B : Int) := by
      rw [Int.natCast_mul, hBn]; rfl
    rw [hcast1]; omega
  -- Part 1: Lower bound on 2 * (sumPow zh (T + H)).re via geom_sum_psi_re!
  have hsum1_lb : Q.ofNat B_len * qOfScaled 425 1000 (by decide) ≤q S1 := by
    have hgeom := geom_sum_psi_re t_half ht_pos (T + H)
    have him_err : Q.abs ((pow zh (T + H + 1)).im - w2112.im) ≤q qOfScaled 1 1000 (by decide) :=
      qc_abs_im_le _ _ (by decide) happrox
    have hw2112_im_lb : qOfScaled 881 1000 (by decide) ≤q w2112.im := by
      simp only [w2112, qcOfInt, w2048_int, w64_int, qOfScaled, SC, QC.mul_def, QC.mul,
        Q.add_def, Q.mul_def, Q.add, Q.mul, Q.le]; omega
    have hzh_im : Q.abs zh.im ≤q qOfScaled 1 100000 (by decide) := by
      have h1 : normSq (zh - QC.one) ≤q (Q.ofNat 2 * t_half) * (Q.ofNat 2 * t_half) := by
        have hp := pow_psi_sub_one_normSq t_half 1
        have h1' : pow (psi t_half) 1 ≈c psi t_half := QC.one_mul _
        exact Q.le_of_eq_of_le (normSq_sub_eq_left _ (QC.eq_symm h1')) hp
      have him := qc_abs_im_le _ (Q.ofNat 2 * t_half) (by
        simp only [Q.zero, Q.ofInt, Q.ofNat, Q.mul_def, Q.mul, Q.le]; omega) h1
      have hzh0 : (zh - QC.one).im ≈ zh.im := by
        simp only [QC.sub_def, QC.one, QC.sub,
          Q.sub_def, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg, Q.eq]; grind
      exact Q.le_trans (Q.le_of_eq_of_le (Q.abs_eq_of_eq hzh0).symm him)
        (Q.le_trans (Q.mul_le_mul_of_nonneg_left (by decide) ht_small) (by decide))
    have hDre_bd : Q.abs ((pow zh (T + H + 1) - zh).re) ≤q Q.ofInt 2 := by
      have h1 := q_abs_sub_le (pow zh (T + H + 1)).re zh.re
      have h2 := unit_abs_re_le_one _ (normSq_pow zh hu_zh (T + H + 1))
      have h3 := unit_abs_re_le_one _ hu_zh
      exact Q.le_trans h1 (Q.le_of_le_of_eq (Q.add_le_add h2 h3) (by decide))
    have hD_lb : qOfScaled 879 1000 (by decide) ≤q
        (pow zh (T + H + 1) - zh).im - t_half * (pow zh (T + H + 1) - zh).re := by
      have h1 : w2112.im - qOfScaled 1 1000 (by decide) ≤q (pow zh (T + H + 1)).im := by
        have h := (Q.abs_le_iff.mp him_err).1
        have hadd := Q.add_le_add h (Q.le_refl w2112.im)
        have hL : -qOfScaled 1 1000 (by decide) + w2112.im ≈ w2112.im - qOfScaled 1 1000 (by decide) := by
          simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
        have hR : ((pow zh (T + H + 1)).im - w2112.im) + w2112.im ≈ (pow zh (T + H + 1)).im := by
          simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
        exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq hadd hR)
      have h2 : zh.im ≤q qOfScaled 1 100000 (by decide) := (Q.abs_le_iff.mp hzh_im).2
      have h3 : t_half * (pow zh (T + H + 1) - zh).re ≤q qOfScaled 2 1000000 (by decide) := by
        have hre_le : (pow zh (T + H + 1) - zh).re ≤q Q.ofInt 2 := (Q.abs_le_iff.mp hDre_bd).2
        exact Q.le_trans (Q.mul_le_mul_of_nonneg_left ht_nn hre_le)
          (Q.le_trans (Q.mul_le_mul_of_nonneg_right (by decide) ht_small) (by decide))
      have hsub1 : qOfScaled 880 1000 (by decide) ≤q (pow zh (T + H + 1)).im :=
        Q.le_trans (by decide) (Q.le_trans (Q.sub_le_sub hw2112_im_lb (Q.le_refl _)) h1)
      have hsub2 : qOfScaled 87999 100000 (by decide) ≤q (pow zh (T + H + 1) - zh).im := by
        have : (pow zh (T + H + 1) - zh).im = (pow zh (T + H + 1)).im - zh.im := rfl
        rw [this]
        exact Q.le_trans (by decide) (Q.sub_le_sub hsub1 h2)
      exact Q.le_trans (by decide) (Q.sub_le_sub hsub2 h3)
    have hprod_lb : qOfScaled 879 1000 (by decide) ≤q (Q.ofInt 2 * t_half) * (sumPow zh (T + H)).re :=
      Q.le_of_le_of_eq hD_lb hgeom.symm
    have hmul_B : Q.ofNat B * qOfScaled 879 1000 (by decide) ≤q tw_sub * (Q.ofInt 2 * (sumPow zh (T + H)).re) := by
      have h1 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat B) hprod_lb
      have hR : Q.ofNat B * ((Q.ofInt 2 * t_half) * (sumPow zh (T + H)).re) ≈
          tw_sub * (Q.ofInt 2 * (sumPow zh (T + H)).re) := by
        dsimp only [t_half, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.ofInt, Q.mul, Q.eq]
        have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
        have hcast : ∀ (q1 q2 : Nat), ((1 * (1 * (q1 * (B : Int).toNat) * q2) : Nat) : Int) =
            (q1 : Int) * (B : Int) * (q2 : Int) := fun q1 q2 => by
          rw [Nat.one_mul, Nat.one_mul, Int.natCast_mul, Int.natCast_mul, hBn]
        rw [hcast]
        have hcast2 : ∀ (q1 q2 : Nat), ((q1 * (1 * q2) : Nat) : Int) = (q1 : Int) * (q2 : Int) := fun q1 q2 => by
          rw [Nat.one_mul, Int.natCast_mul]
        rw [hcast2]; grind
      exact Q.le_of_le_of_eq h1 hR
    have htw_nn : Q.zero ≤q tw_sub := by dsimp only [tw_sub, Q.zero, Q.ofInt, Q.le]; rw [certTab_twp_val]; omega
    have hS1_ge : Q.one + Q.ofInt 2 * (sumPow zh (T + H)).re - Q.ofNat n ≤q S1 := by
      have h := (Q.abs_le_iff.mp hS1_tail).1
      let X := Q.one + Q.ofInt 2 * (sumPow zh (T + H)).re
      have hadd := Q.add_le_add h (Q.le_refl X)
      have hL : -Q.ofNat n + X ≈ X - Q.ofNat n := by
        simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
      have hR : (S1 - X) + X ≈ S1 := by
        simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
      exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq hadd hR)
    have hgoal_tw : tw_sub * (Q.ofNat B_len * qOfScaled 425 1000 (by decide) + Q.ofNat n) ≤q
        Q.ofNat B * qOfScaled 879 1000 (by decide) := by
      have h2T_int : (n : Int) * (n : Int) + (n : Int) = 2 * (T : Int) := by
        have hnat : n * n + n = 2 * T := by
          have : n * (n + 1) = n * n + n := Nat.mul_succ n n
          omega
        have h := congrArg (fun k : Nat => (k : Int)) hnat
        simp only [Int.natCast_add, Int.natCast_mul] at h
        exact h
      have hn_le_2T : 100000 * (n : Int) ≤ 2 * (T : Int) := by
        have hnat : 100000 * n ≤ n * n := Nat.mul_le_mul_right n hn
        have : 100000 * (n : Int) ≤ (n : Int) * (n : Int) := by
          have h := Int.ofNat_le.mpr hnat
          simp only [Int.natCast_mul] at h
          exact h
        omega
      have hBlen_int : (B_len : Int) = 2 * (T : Int) + (n : Int) + 16384 * (B : Int) + 1 := by
        have hnat : B_len = n * n + 2 * n + 16384 * B + 1 := by dsimp [B_len, W, H]; omega
        have h := congrArg (fun k : Nat => (k : Int)) hnat
        simp only [Int.natCast_add, Int.natCast_mul] at h
        omega
      simp only [tw_sub, qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le]
      have htwp := certTab_twp_val
      have htwq := certTab_twq_val
      rw [htwp, htwq]; simp only [Int.natCast_mul]
      have h1 : (B_len : Int) * 425 + (n : Int) * 1000 ≤ 230300000 * (B : Int) := by omega
      omega
    have htw_S1 : tw_sub * (Q.ofNat B_len * qOfScaled 425 1000 (by decide)) ≤q tw_sub * S1 := by
      have h1 : tw_sub * (Q.ofNat B_len * qOfScaled 425 1000 (by decide)) ≤q
          tw_sub * (Q.ofInt 2 * (sumPow zh (T + H)).re - Q.ofNat n) := by
        have hstep := Q.le_trans hgoal_tw hmul_B
        have hsub := Q.sub_le_sub hstep (Q.le_refl (tw_sub * Q.ofNat n))
        have hL : tw_sub * (Q.ofNat B_len * qOfScaled 425 1000 (by decide) + Q.ofNat n) - tw_sub * Q.ofNat n ≈
            tw_sub * (Q.ofNat B_len * qOfScaled 425 1000 (by decide)) := by
          have hgen : ∀ a b c : Q, a * (b + c) - a * c ≈ a * b := fun a b c => by
            simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.add, Q.sub, Q.mul, Q.neg, Q.eq, Int.natCast_mul]; grind
          exact hgen _ _ _
        have hR : tw_sub * (Q.ofInt 2 * (sumPow zh (T + H)).re) - tw_sub * Q.ofNat n ≈
            tw_sub * (Q.ofInt 2 * (sumPow zh (T + H)).re - Q.ofNat n) := by
          have hgen : ∀ a b c : Q, a * b - a * c ≈ a * (b - c) := fun a b c => by
            simp only [Q.sub_def, Q.mul_def, Q.add, Q.sub, Q.mul, Q.neg, Q.eq, Int.natCast_mul]; grind
          exact hgen _ _ _
        exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq hsub hR)
      have h2 : Q.ofInt 2 * (sumPow zh (T + H)).re - Q.ofNat n ≤q S1 := by
        have h3 : Q.ofInt 2 * (sumPow zh (T + H)).re - Q.ofNat n ≤q Q.one + Q.ofInt 2 * (sumPow zh (T + H)).re - Q.ofNat n := by
          have h01 : Q.zero ≤q Q.one := by decide
          have hadd := Q.add_le_add h01 (Q.le_refl (Q.ofInt 2 * (sumPow zh (T + H)).re))
          exact Q.sub_le_sub (Q.le_of_eq_of_le (Q.zero_add _).symm hadd) (Q.le_refl _)
        exact Q.le_trans h3 hS1_ge
      exact Q.le_trans h1 (Q.mul_le_mul_of_nonneg_left htw_nn h2)
    exact q_mul_cancel_left (by dsimp only [tw_sub]; rw [certTab_twp_val]; omega : 0 < tw_sub.p) htw_S1
  -- Part 2: Upper bound on S2 ≤ 0.401 * B_len via geom_sum_psi_re on zh * zh ≈ psi u!
  have hsum2_ub : S2 ≤q Q.ofNat B_len * qOfScaled 401 1000 (by decide) := by
    have h2t : Q.ofNat 2 * t_half ≤q ⟨1, 10, by decide⟩ :=
      Q.le_trans (Q.mul_le_mul_of_nonneg_left (by decide) ht_small) (by decide)
    obtain ⟨u, hu_lo, hu_hi, hpow_u⟩ := psi_pow_root_exists t_half ht_nn 2 h2t
    have hzh2_eq : zh * zh ≈c psi u := by
      have hsq : zh * zh ≈c pow zh 2 := by
        show zh * zh ≈c (QC.one * zh) * zh
        exact mul_eq_mul (QC.eq_symm (one_mul _)) (eq_refl _)
      exact eq_trans hsq hpow_u
    have hsp2_eq : ∀ k, sumPow (zh * zh) k ≈c sumPow (psi u) k := fun k => by
      induction k with
      | zero => exact eq_refl QC.zero
      | succ k ih =>
        simp only [sumPow]
        have hp : ∀ r, pow (zh * zh) r ≈c pow (psi u) r := fun r => by
          induction r with
          | zero => exact eq_refl QC.one
          | succ r ihr => simp only [pow]; exact mul_eq_mul ihr hzh2_eq
        exact ⟨Q.add_eq_add ih.1 (hp (k + 1)).1, Q.add_eq_add ih.2 (hp (k + 1)).2⟩
    have hu_pos : 0 < u.p := by
      simp only [Q.mul_def, Q.ofNat, Q.mul, Q.le] at hu_lo
      have h1 : (0 : Int) < ((2 : Nat) : Int) * t_half.p * (u.q : Int) :=
        Int.mul_pos (Int.mul_pos (by decide) ht_pos) (Q.q_pos_int u)
      have h2 : (0 : Int) < u.p * ((1 * t_half.q : Nat) : Int) := by omega
      have hq : (0 : Int) < ((1 * t_half.q : Nat) : Int) := by rw [Nat.one_mul]; exact Q.q_pos_int t_half
      apply Classical.byContradiction; intro hle
      have hnp : u.p * ((1 * t_half.q : Nat) : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hq)
      omega
    have hu_nn : Q.zero ≤q u := by rw [Q.nonneg_iff]; omega
    have hu_ub : u ≤q qOfScaled 3 1000000 (by decide) := by
      have h1 : Q.ofNat 2 * t_half ≤q qOfScaled 2 1000000 (by decide) :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_left (by decide) ht_small) (by decide)
      have h2 : Q.ofNat 8 * (t_half * (t_half * t_half)) ≤q qOfScaled 1 1000000 (by decide) := by
        have ht2 := Q.mul_le_mul_of_nonneg_left ht_nn ht_small
        have ht2' := Q.le_trans ht2 (Q.mul_le_mul_of_nonneg_right (by decide) ht_small)
        have ht3 := Q.le_trans (Q.mul_le_mul_of_nonneg_left ht_nn ht2')
          (Q.mul_le_mul_of_nonneg_right (by decide) ht_small)
        exact Q.le_trans (Q.mul_le_mul_of_nonneg_left (by decide) ht3) (by decide)
      exact Q.le_trans hu_hi (Q.le_trans (Q.add_le_add h1 h2) (by decide))
    have hgeom2 := geom_sum_psi_re u hu_pos (T + H)
    have hpow2_eq : pow (psi u) (T + H + 1) ≈c pow zh (T + H + 1) * pow zh (T + H + 1) := by
      have hp1 : ∀ r, pow (psi u) r ≈c pow zh r * pow zh r := fun r => by
        induction r with
        | zero => exact QC.eq_symm (QC.mul_one QC.one)
        | succ r ih =>
          simp only [pow]
          have h1 := mul_eq_mul ih (QC.eq_symm hzh2_eq)
          have h2 : (pow zh r * pow zh r) * (zh * zh) ≈c (pow zh r * zh) * (pow zh r * zh) := by
            constructor <;> (simp only [QC.mul_def, QC.mul, Q.add_def, Q.sub_def, Q.mul_def,
              Q.add, Q.sub, Q.mul, Q.neg, Q.eq]; grind)
          exact eq_trans h1 h2
      exact hp1 (T + H + 1)
    let w4224 : QC := w2112 * w2112
    have h4224_diff : normSq (pow (psi u) (T + H + 1) - w4224) ≤q
        qOfScaled 4 1000 (by decide) * qOfScaled 4 1000 (by decide) := by
      let X := pow zh (T + H + 1)
      have hid : X * X - w2112 * w2112 ≈c (X - w2112) * X + w2112 * (X - w2112) := by
        constructor <;> (simp only [QC.sub_def, QC.add_def, QC.mul_def, QC.sub, QC.add, QC.mul,
          Q.sub_def, Q.add_def, Q.mul_def, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; grind)
      have h2xy := qc_normSq_add_le
      have hX1 : normSq ((X - w2112) * X) ≤q qOfScaled 1 1000 (by decide) * qOfScaled 1 1000 (by decide) := by
        have h1 := Q.eq_trans (normSq_mul (X - w2112) X) (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (normSq_pow zh hu_zh (T + H + 1))) (Q.mul_one _))
        exact Q.le_of_eq_of_le h1 happrox
      have hw2112_bd : normSq w2112 ≤q Q.ofInt 4 := by
        have h1 : normSq (qcOfInt w2048_int) ≤q Q.ofInt 2 := by
          simp only [normSq, qcOfInt, w2048_int, SC, Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.le]; omega
        have h2 : normSq (qcOfInt w64_int) ≤q Q.ofInt 2 := by
          simp only [normSq, qcOfInt, w64_int, SC, Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.le]; omega
        exact Q.le_of_eq_of_le (normSq_mul _ _)
          (Q.le_trans (Q.mul_le_mul_of_nonneg_left (normSq_nonneg _) h2)
            (Q.le_trans (Q.mul_le_mul_of_nonneg_right (by decide) h1) (by decide)))
      have hX2 : normSq (w2112 * (X - w2112)) ≤q Q.ofInt 4 * (qOfScaled 1 1000 (by decide) * qOfScaled 1 1000 (by decide)) :=
        Q.le_trans (Q.le_of_eq_of_le (normSq_mul _ _) (Q.mul_le_mul_of_nonneg_right (normSq_nonneg _) hw2112_bd))
          (Q.mul_le_mul_of_nonneg_left (by decide) happrox)
      have hsum := Q.le_trans (Q.le_of_eq_of_le (normSq_eq (eq_trans (qc_sub_eq hpow2_eq (eq_refl w4224)) hid))
        (h2xy _ _)) (Q.mul_le_mul_of_nonneg_left (by decide) (Q.add_le_add hX1 hX2))
      exact Q.le_trans hsum (by decide)
    have him2_err : Q.abs ((pow (psi u) (T + H + 1)).im - w4224.im) ≤q qOfScaled 4 1000 (by decide) :=
      qc_abs_im_le _ _ (by decide) h4224_diff
    have hw4224_im_ub : w4224.im ≤q qOfScaled (-833) 1000 (by decide) := by
      have hre_ub : w2112.re ≤q qOfScaled (-473) 1000 (by decide) := by
        simp only [w2112, qcOfInt, w2048_int, w64_int, qOfScaled, SC, QC.mul_def, QC.mul,
          Q.sub_def, Q.mul_def, Q.sub, Q.add, Q.mul, Q.neg, Q.le]; omega
      have him_lb : qOfScaled 881 1000 (by decide) ≤q w2112.im := by
        simp only [w2112, qcOfInt, w2048_int, w64_int, qOfScaled, SC, QC.mul_def, QC.mul,
          Q.add_def, Q.mul_def, Q.add, Q.mul, Q.le]; omega
      have hre_neg : w2112.re ≤q Q.zero := Q.le_trans hre_ub (by decide)
      have him_nn : Q.zero ≤q w2112.im := Q.le_trans (by decide) him_lb
      have hprod : w2112.re * w2112.im ≤q qOfScaled (-473) 1000 (by decide) * qOfScaled 881 1000 (by decide) :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_right him_nn hre_ub)
          (q_mul_le_of_nonpos_right him_lb (by decide : qOfScaled (-473) 1000 (by decide) ≤q Q.zero) |> fun h =>
            Q.le_of_eq_of_le (Q.mul_comm _ _) (Q.le_of_le_of_eq h (Q.mul_comm _ _)))
      have h2prod : w4224.im ≈ Q.ofInt 2 * (w2112.re * w2112.im) := by
        dsimp only [w4224]; simp only [QC.mul_def, QC.mul, Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.eq]; grind
      exact Q.le_of_eq_of_le h2prod (Q.le_trans (Q.mul_le_mul_of_nonneg_left (by decide) hprod) (by decide))
    have hpsiu_im : Q.abs (psi u).im ≤q qOfScaled 1 100000 (by decide) := by
      have hp := pow_psi_sub_one_normSq u 1
      have h1' : pow (psi u) 1 ≈c psi u := QC.one_mul _
      have him := qc_abs_im_le _ (Q.ofNat 2 * u) (by
        simp only [Q.zero, Q.ofInt, Q.ofNat, Q.mul_def, Q.mul, Q.le]; omega)
        (Q.le_of_eq_of_le (normSq_sub_eq_left _ (QC.eq_symm h1')) hp)
      have hz0 : (psi u - QC.one).im ≈ (psi u).im := by
        simp only [QC.sub_def, QC.one, QC.sub,
          Q.sub_def, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg, Q.eq]; grind
      exact Q.le_trans (Q.le_of_eq_of_le (Q.abs_eq_of_eq hz0).symm him)
        (Q.le_trans (Q.mul_le_mul_of_nonneg_left (by decide) hu_ub) (by decide))
    have hD2re_bd : Q.abs ((pow (psi u) (T + H + 1) - psi u).re) ≤q Q.ofInt 2 := by
      have h1 := q_abs_sub_le (pow (psi u) (T + H + 1)).re (psi u).re
      have h2 := unit_abs_re_le_one _ (normSq_pow (psi u) (normSq_psi u) (T + H + 1))
      have h3 := unit_abs_re_le_one _ (normSq_psi u)
      exact Q.le_trans h1 (Q.le_of_le_of_eq (Q.add_le_add h2 h3) (by decide))
    have hD2_ub : (pow (psi u) (T + H + 1) - psi u).im - u * (pow (psi u) (T + H + 1) - psi u).re ≤q
        qOfScaled (-828) 1000 (by decide) := by
      have h1 : (pow (psi u) (T + H + 1)).im ≤q w4224.im + qOfScaled 4 1000 (by decide) := by
        have h := (Q.abs_le_iff.mp him2_err).2
        have hadd := Q.add_le_add h (Q.le_refl w4224.im)
        have hL : ((pow (psi u) (T + H + 1)).im - w4224.im) + w4224.im ≈ (pow (psi u) (T + H + 1)).im := by
          simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
        have hR : qOfScaled 4 1000 (by decide) + w4224.im ≈ w4224.im + qOfScaled 4 1000 (by decide) := Q.add_comm _ _
        exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq hadd hR)
      have h2 : -qOfScaled 1 100000 (by decide) ≤q (psi u).im := (Q.abs_le_iff.mp hpsiu_im).1
      have h3 : -qOfScaled 6 1000000 (by decide) ≤q u * (pow (psi u) (T + H + 1) - psi u).re := by
        have hre_ge : -Q.ofInt 2 ≤q (pow (psi u) (T + H + 1) - psi u).re := (Q.abs_le_iff.mp hD2re_bd).1
        have h1' := Q.mul_le_mul_of_nonneg_left hu_nn hre_ge
        have h2' : -qOfScaled 6 1000000 (by decide) ≤q u * (-Q.ofInt 2) := by
          simp only [qOfScaled, Q.mul_def, Q.neg_def, Q.ofInt, Q.mul, Q.neg, Q.le] at hu_ub ⊢; omega
        exact Q.le_trans h2' h1'
      have hsub1 : (pow (psi u) (T + H + 1)).im ≤q qOfScaled (-829) 1000 (by decide) :=
        Q.le_trans h1 (Q.le_trans (Q.add_le_add hw4224_im_ub (Q.le_refl _)) (by decide))
      have hsub2 : (pow (psi u) (T + H + 1) - psi u).im ≤q qOfScaled (-82899) 100000 (by decide) := by
        have : (pow (psi u) (T + H + 1) - psi u).im = (pow (psi u) (T + H + 1)).im - (psi u).im := rfl
        rw [this]
        exact Q.le_trans (Q.sub_le_sub hsub1 h2) (by decide)
      exact Q.le_trans (Q.sub_le_sub hsub2 h3) (by decide)
    have hprod2_ub : (Q.ofInt 2 * u) * (sumPow (zh * zh) (T + H)).re ≤q qOfScaled (-828) 1000 (by decide) :=
      Q.le_of_eq_of_le (Q.mul_eq_mul (Q.eq_refl _) (hsp2_eq (T + H)).1) (Q.le_of_eq_of_le hgeom2 hD2_ub)
    have hsum2_neg : (sumPow (zh * zh) (T + H)).re ≤q Q.zero := by
      simp only [Q.mul_def, Q.ofInt, Q.zero, qOfScaled, Q.mul, Q.le] at hprod2_ub ⊢
      apply Classical.byContradiction; intro hpos
      have hp1 : 0 < (sumPow (zh * zh) (T + H)).re.p := by omega
      have hp2 : 0 < (2 * u.p) * (sumPow (zh * zh) (T + H)).re.p := Int.mul_pos (by omega) hp1
      have hp3 : 0 < ((2 * u.p) * (sumPow (zh * zh) (T + H)).re.p) * 1000 := Int.mul_pos hp2 (by decide)
      have hq1 := Q.q_pos_int u
      have hq2 := Q.q_pos_int (sumPow (zh * zh) (T + H)).re
      have hq3 : (0 : Int) < ((1 * u.q * (sumPow (zh * zh) (T + H)).re.q : Nat) : Int) := by
        push_cast; exact Int.mul_pos (by omega) hq2
      have hneg : (-828 : Int) * ((1 * u.q * (sumPow (zh * zh) (T + H)).re.q : Nat) : Int) < 0 := by omega
      omega
    have hu_le_2001 : u ≤q qOfScaled 2001 1000 (by decide) * t_half := by
      have h8t2 : Q.ofNat 8 * (t_half * t_half) ≤q qOfScaled 1 1000 (by decide) := by
        have ht2 := Q.le_trans (Q.mul_le_mul_of_nonneg_left ht_nn ht_small)
          (Q.mul_le_mul_of_nonneg_right (by decide) ht_small)
        exact Q.le_trans (Q.mul_le_mul_of_nonneg_left (by decide) ht2) (by decide)
      have hterm : Q.ofNat 8 * (t_half * (t_half * t_half)) ≤q qOfScaled 1 1000 (by decide) * t_half := by
        have h1 : Q.ofNat 8 * (t_half * (t_half * t_half)) ≈ (Q.ofNat 8 * (t_half * t_half)) * t_half := by
          simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq, Int.natCast_mul]; grind
        exact Q.le_of_eq_of_le h1 (Q.mul_le_mul_of_nonneg_right ht_nn h8t2)
      have hsum := Q.le_trans hu_hi (Q.add_le_add (Q.le_refl _) hterm)
      have hrhs : Q.ofNat 2 * t_half + qOfScaled 1 1000 (by decide) * t_half ≈
          qOfScaled 2001 1000 (by decide) * t_half := by
        simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.eq, Int.natCast_mul]; grind
      exact Q.le_of_le_of_eq hsum hrhs
    have hprod2_t : (qOfScaled 2001 1000 (by decide) * t_half) * (Q.ofInt 2 * (sumPow (zh * zh) (T + H)).re) ≤q
        qOfScaled (-828) 1000 (by decide) := by
      have hneg : Q.ofInt 2 * (sumPow (zh * zh) (T + H)).re ≤q Q.zero := by
        simp only [Q.mul_def, Q.ofInt, Q.zero, Q.mul, Q.le] at hsum2_neg ⊢; omega
      have h1 := q_mul_le_of_nonpos_right hu_le_2001 hneg
      have h2 : u * (Q.ofInt 2 * (sumPow (zh * zh) (T + H)).re) ≈ (Q.ofInt 2 * u) * (sumPow (zh * zh) (T + H)).re := by
        simp only [Q.mul_def, Q.ofInt, Q.mul, Q.eq]; grind
      exact Q.le_trans h1 (Q.le_of_eq_of_le h2 hprod2_ub)
    have htw2 : (qOfScaled 2001 1000 (by decide) * tw_sub) * (Q.ofInt 2 * (sumPow (zh * zh) (T + H)).re) ≤q
        Q.ofNat B * qOfScaled (-828) 1000 (by decide) := by
      have h1 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat B) hprod2_t
      have hL : Q.ofNat B * ((qOfScaled 2001 1000 (by decide) * t_half) * (Q.ofInt 2 * (sumPow (zh * zh) (T + H)).re)) ≈
          (qOfScaled 2001 1000 (by decide) * tw_sub) * (Q.ofInt 2 * (sumPow (zh * zh) (T + H)).re) := by
        dsimp only [t_half, qOfScaled, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.ofInt, Q.mul, Q.eq]
        have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
        have hcast : ∀ (q1 q2 : Nat), ((1 * (1000 * (q1 * (B : Int).toNat) * (1 * q2)) : Nat) : Int) =
            1000 * (q1 : Int) * (B : Int) * (q2 : Int) := fun q1 q2 => by
          rw [Nat.one_mul, Nat.one_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, hBn]
          grind
        have hcast2 : ∀ (q1 q2 : Nat), ((1000 * q1 * (1 * q2) : Nat) : Int) = 1000 * (q1 : Int) * (q2 : Int) := fun q1 q2 => by
          rw [Nat.one_mul, Int.natCast_mul, Int.natCast_mul]; grind
        rw [hcast, hcast2]; grind
      exact Q.le_of_eq_of_le hL.symm h1
    let c := qOfScaled 2001 1000 (by decide) * tw_sub
    have hc_pos : 0 < c.p := by
      dsimp only [c, tw_sub, qOfScaled, Q.mul_def, Q.mul]
      rw [certTab_twp_val]; decide
    have hc_nn : Q.zero ≤q c := by rw [Q.nonneg_iff]; omega
    have hstep1 : c * (Q.ofInt 2 * S2) ≤q c * Q.ofNat (2 * (T + H) + 2 + 2 * n) + Q.ofNat B * qOfScaled (-828) 1000 (by decide) := by
      have hm := Q.mul_le_mul_of_nonneg_left hc_nn hS2_tail
      have hdist : c * (Q.ofNat (2 * (T + H) + 2 + 2 * n) + Q.ofInt 2 * (sumPow (zh * zh) (T + H)).re) ≈
          c * Q.ofNat (2 * (T + H) + 2 + 2 * n) + c * (Q.ofInt 2 * (sumPow (zh * zh) (T + H)).re) := by
        have hgen : ∀ a b d : Q, a * (b + d) ≈ a * b + a * d := fun a b d => by
          simp only [Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq, Int.natCast_mul]; grind
        exact hgen _ _ _
      exact Q.le_trans (Q.le_of_le_of_eq hm hdist) (Q.add_le_add (Q.le_refl _) htw2)
    have hstep2 : c * Q.ofNat (2 * (T + H) + 2 + 2 * n) + Q.ofNat B * qOfScaled (-828) 1000 (by decide) ≤q
        c * (Q.ofInt 2 * (Q.ofNat B_len * qOfScaled 401 1000 (by decide))) := by
      simp only [c, tw_sub, qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.ofInt, Q.add, Q.mul, Q.le]
      have htwp := certTab_twp_val
      have htwq := certTab_twq_val
      rw [htwp, htwq]; simp only [Int.natCast_mul, Int.natCast_add]
      have hB_eq : (2 * (T + H) + 2 + 2 * n : Int) = (B_len : Int) + (n : Int) + 1 := by omega
      have h1 : (B_len : Int) * 198 + ((n : Int) + 1) * 1000 ≤ 108000000 * (B : Int) := by omega
      omega
    have hcomb := Q.le_trans hstep1 hstep2
    have h2S := q_mul_cancel_left hc_pos hcomb
    exact q_mul_cancel_left (by decide : 0 < (Q.ofInt 2).p) h2S
  exact ⟨hsum1_lb, hsum2_ub⟩

/-! ## Section 4D: Unconditional `CurvedMacroShape → S_odd ≤ 0.4994 n²` & Joint `#34 + ODD < 15/16` -/

private theorem q_mul_le_of_abs_le {x y a b : Q} (hx : Q.abs x ≤q a) (hy : Q.abs y ≤q b) :
    x * y ≤q a * b := by
  have hx' := Q.abs_le_iff.mp hx
  have hy' := Q.abs_le_iff.mp hy
  have ha : Q.zero ≤q a := Q.le_trans (Q.abs_nonneg x) hx
  have hb : Q.zero ≤q b := Q.le_trans (Q.abs_nonneg y) hy
  by_cases hxp : 0 ≤ x.p
  · have hxnn : Q.zero ≤q x := (Q.nonneg_iff x).mpr hxp
    exact Q.le_trans (Q.mul_le_mul_of_nonneg_left hxnn hy'.2) (Q.mul_le_mul_of_nonneg_right hb hx'.2)
  · have hxle : x ≤q Q.zero := by simp only [Q.zero, Q.ofInt, Q.le]; omega
    have h1 : x * y ≤q x * (-b) := by
      have hnb : -b ≤q y := hy'.1
      exact q_mul_le_of_nonpos_right (Q.le_of_le_of_eq hnb (Q.eq_refl _)) hxle |> fun h =>
        Q.le_of_eq_of_le (Q.mul_comm _ _) (Q.le_of_le_of_eq h (Q.mul_comm _ _))
    have h2 : x * (-b) ≈ (-x) * b := by
      simp only [Q.mul_def, Q.neg_def, Q.mul, Q.neg, Q.eq]; grind
    have hnx : -x ≤q a := by
      have h := hx'.1
      simp only [Q.neg_def, Q.neg, Q.le] at h ⊢
      have e1 : (-a.p) * (x.q : Int) = -(a.p * (x.q : Int)) := Int.neg_mul a.p (x.q : Int)
      have e2 : (-x.p) * (a.q : Int) = -(x.p * (a.q : Int)) := Int.neg_mul x.p (a.q : Int)
      omega
    exact Q.le_trans h1 (Q.le_of_eq_of_le h2 (Q.mul_le_mul_of_nonneg_right hb hnx))

private theorem q_sq_le_sq_of_nonneg {a b : Q} (ha : Q.zero ≤q a) (hab : a ≤q b) :
    a * a ≤q b * b :=
  Q.le_trans (Q.mul_le_mul_of_nonneg_left ha hab) (Q.mul_le_mul_of_nonneg_right (Q.le_trans ha hab) hab)

private theorem q_neg_sq_eq (a : Q) : (-a) * (-a) ≈ a * a := by
  simp only [Q.mul_def, Q.neg_def, Q.mul, Q.neg, Q.eq]; grind

/-- **Unconditional Curved-Shape Odd-Problem Ceiling (`S_odd ≤ 0.4994 n² + C n`):**
    For EVERY permutation `π ∈ S_n` inside `CurvedMacroShape n π`, its odd-problem distinct-sum
    count satisfies `10000 * affineDistinctCount 2 1 n π ≤ 4994 * n² + C * n`. -/
theorem curvedMacroShape_forces_odd_below_half :
    ∃ C : Nat, ∀ (n : Nat) (π : Nat → Nat),
      IsPerm n π → CurvedMacroShape n π →
      10000 * affineDistinctCount 2 1 n π ≤ 4994 * (n * n) + C * n := by
  let N0 := max 100000 (N0_tab E34AllUpper.certTab)
  -- For n < N0, 10000 * S_odd ≤ 10000 * n² ≤ (10000 * N0) * n!
  -- For n ≥ N0, prove 10000 * S_odd ≤ 4994 * n² + 5000000 * n!
  refine ⟨max (10000 * N0) 5000000, fun n π hp hcurved => ?_⟩
  have htriv : 2 * affineDistinctCount 2 1 n π ≤ n * n + n := by
    have hlen := allDiffs_length n (oddPrefix π)
    have hdist := distinctDiffCount_oddPrefix_eq n π
    unfold distinctDiffCount at hdist
    have hed_le : (allDiffs n (oddPrefix π)).eraseDups.length ≤ (allDiffs n (oddPrefix π)).length :=
      E34TwoAxis.nodup_length_le_of_subset _ _ (E34TwoAxis.eraseDups_nodup _)
        (fun x hx => (E34TwoAxis.mem_eraseDups_iff _ x).mp hx)
    have htri : n * (n + 1) = n * n + n := by grind
    omega
  by_cases hn : N0 ≤ n
  · have hn100k : 100000 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    let T : Nat := n * (n + 1) / 2
    have h2T : 2 * T = n * (n + 1) := by
      dsimp [T]
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · have hne : n = 2 * (n / 2) := by omega
        have : n * (n + 1) = 2 * ((n / 2) * (n + 1)) := by grind
        omega
      · have hne : n + 1 = 2 * ((n + 1) / 2) := by omega
        have : n * (n + 1) = 2 * (n * ((n + 1) / 2)) := by grind
        omega
    have hT_eq : rangeSum π 0 n = T := by
      have htot := perm_total_sum_exact n π hp; omega
    let B : Nat := T / 262144
    have hB : 5000 ≤ B := by
      dsimp [B, T]
      have : 100000 * 100001 ≤ n * (n + 1) := Nat.mul_le_mul hn100k (by omega)
      omega
    have hB_lo : 262144 * B ≤ T := Nat.mul_div_le T 262144
    have hB_hi : T < 262144 * (B + 1) := by
      dsimp [B]
      have := Nat.div_add_mod T 262144
      have := Nat.mod_lt T (by decide : 0 < 262144)
      omega
    let tw_sub : Q := ⟨(E34AllUpper.certTab.tw_p : Int), E34AllUpper.certTab.tw_q, certTab_twq_pos⟩
    let t_half : Q := Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)
    let zh : QC := psi t_half
    have hu_zh : normSq zh ≈ Q.one := normSq_psi t_half
    let H : Nat := 8192 * B
    let W : Nat := 2 * H + 1
    let N : Nat := n * n + 2 * n
    let B_len : Nat := N + W
    let S : Nat → Int := oddPrefix π
    let c : Nat → Int := binCount n S W
    let φ : Nat → Q := fun w => (zpow zh ((w : Int) - (H : Int) - (T : Int))).re
    -- 1. Uniform moments S1 ≥ 0.425 * B_len and S2 ≤ 0.401 * B_len
    have ⟨hS1_lb, hS2_ub⟩ := uniform_phi_moments n hn100k
    let S1 : Q := Q.sumRange φ B_len
    let S2 : Q := Q.sumRange (fun w => φ w * φ w) B_len
    let IP : Q := Q.sumRange (fun w => Q.ofInt (c w) * φ w) B_len
    -- 2. Exact total bin mass M = (n + 1) * W
    have hM_eq : sumI B_len c = ((n + 1 : Nat) : Int) * (W : Int) := by
      have h := sumI_binCount_weight n N W S (oddPrefix_bounds n π hp) (fun _ => (1 : Int))
      have hL : sumI (N + W) (fun w => binCount n S W w * 1) = sumI (N + W) (binCount n S W) :=
        sumI_congr (N + W) _ _ (fun w _ => Int.mul_one _)
      rw [hL] at h
      dsimp [B_len, c]; rw [h]
      rw [sumI_congr (n + 1) _ (fun _ => (W : Int)) (fun k _ => by rw [sumI_const]; omega), sumI_const]; push_cast; rfl
    -- 3. Exact window factorization IP ≈ D_H * G_odd
    let D_H : Q := Q.one + Q.ofInt 2 * (sumPow zh H).re
    let G_odd : Q := Q.sumRange (fun j => (zpow zh (S j - (T : Int))).re) (n + 1)
    have hIP_eq : IP ≈ D_H * G_odd := by
      have h1 := sumRange_binCount_phi n N W S (oddPrefix_bounds n π hp) φ
      have h2 : Q.sumRange (fun j => Q.sumRange (fun u => φ ((S j).toNat + u)) W) (n + 1) ≈
          Q.sumRange (fun j => D_H * (zpow zh (S j - (T : Int))).re) (n + 1) := by
        apply Q.sumRange_eq; intro j hj
        have hSj_nn : 0 ≤ S j := (oddPrefix_bounds n π hp j (by omega)).1
        have hSj_nat : ((S j).toNat : Int) = S j := Int.toNat_of_nonneg hSj_nn
        have hcongr : Q.sumRange (fun u => φ ((S j).toNat + u)) W ≈
            Q.sumRange (fun u => (zpow zh ((S j - (T : Int)) + ((u : Int) - (H : Int)))).re) (2 * H + 1) :=
          Q.sumRange_eq _ _ (2 * H + 1) (fun u _ => by
            dsimp [φ]
            have e : ((S j).toNat : Int) + (u : Int) - (H : Int) - (T : Int) =
                (S j - (T : Int)) + ((u : Int) - (H : Int)) := by rw [hSj_nat]; omega
            push_cast; rw [e]; exact Q.eq_refl _)
        exact Q.eq_trans hcongr (window_factor_zpow_re zh hu_zh H (S j - (T : Int)))
      exact Q.eq_trans h1 (Q.eq_trans h2 (Q.sumRange_mul_left D_H _ (n + 1)))
    -- 4. Compare G_odd with certGpRe E34AllUpper.certHeader E34AllUpper.h_header n π 1!
    have hcert_ph : certPhase E34AllUpper.certHeader E34AllUpper.h_header n π = zh := by
      unfold certPhase
      have hSN := certTab_SN_val
      have hBpos : 0 < rangeSum π 0 n / (E34AllUpper.certHeader.tab.S * E34AllUpper.certHeader.tab.N) := by
        change 0 < rangeSum π 0 n / (E34AllUpper.certTab.S * E34AllUpper.certTab.N)
        rw [hT_eq, hSN]; omega
      simp only [hBpos, ↓reduceDIte]
      change psi (Q.divPos ⟨(E34AllUpper.certTab.tw_p : Int), E34AllUpper.certTab.tw_q, _⟩
        (Q.ofNat (rangeSum π 0 n / (E34AllUpper.certTab.S * E34AllUpper.certTab.N))) _) = zh
      have hBeq : rangeSum π 0 n / (E34AllUpper.certTab.S * E34AllUpper.certTab.N) = B := by
        rw [hT_eq, hSN]
      congr 1; simp only [Q.divPos, Q.invPos, hBeq]; rfl
    have hG_diff : Q.abs (G_odd - certGpRe E34AllUpper.certHeader E34AllUpper.h_header n π 1) ≤q Q.ofNat 5 := by
      have hgp : certGpRe E34AllUpper.certHeader E34AllUpper.h_header n π 1 =
          Q.sumRange (fun j => (zetaPhase zh T 1 (rangeSum π 0 j)).re) (n + 1) := by
        unfold certGpRe; rw [hcert_ph, hT_eq]
      rw [hgp]
      have hsub := Q.sumRange_sub (fun j => (zpow zh (S j - (T : Int))).re)
        (fun j => (zetaPhase zh T 1 (rangeSum π 0 j)).re) (n + 1)
      have htri := Q.sumRange_abs_le (fun j => (zpow zh (S j - (T : Int))).re -
        (zetaPhase zh T 1 (rangeSum π 0 j)).re) (n + 1)
      have hpt : ∀ j, j < n + 1 →
          Q.abs ((zpow zh (S j - (T : Int))).re - (zetaPhase zh T 1 (rangeSum π 0 j)).re) ≤q
          Q.ofNat (2 * n) * t_half := by
        intro j hj
        have hSj_eq : S j - (T : Int) = (1 : Int) * (2 * ((rangeSum π 0 j : Nat) : Int) - (T : Int)) + (j : Int) := by
          dsimp [S]; rw [oddPrefix_eq]; omega
        have hzp : zpow zh (S j - (T : Int)) ≈c zetaPhase zh T 1 (rangeSum π 0 j) * pow zh j := by
          unfold zetaPhase; rw [hSj_eq]; exact zpow_add zh hu_zh _ (j : Int)
        have hdiff_c : zpow zh (S j - (T : Int)) - zetaPhase zh T 1 (rangeSum π 0 j) ≈c
            zetaPhase zh T 1 (rangeSum π 0 j) * (pow zh j - QC.one) := by
          have h1 := qc_sub_eq hzp (eq_refl (zetaPhase zh T 1 (rangeSum π 0 j)))
          have h2 : ∀ A B : QC, A * B - A ≈c A * (B - QC.one) := fun A B => by
            constructor <;> (simp only [QC.sub_def, QC.mul_def, QC.one, QC.sub, QC.mul,
              Q.sub_def, Q.add_def, Q.mul_def, Q.one, Q.zero, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; grind)
          exact eq_trans h1 (h2 _ _)
        have hnsq : normSq (zpow zh (S j - (T : Int)) - zetaPhase zh T 1 (rangeSum π 0 j)) ≤q
            (Q.ofNat (2 * j) * t_half) * (Q.ofNat (2 * j) * t_half) := by
          have h1 := Q.eq_trans (normSq_eq hdiff_c)
            (Q.eq_trans (normSq_mul _ _) (Q.eq_trans (Q.mul_eq_mul (normSq_zetaPhase zh hu_zh T 1 _) (Q.eq_refl _)) (Q.one_mul _)))
          exact Q.le_of_eq_of_le h1 (pow_psi_sub_one_normSq t_half j)
        have hre := qc_abs_re_le _ (Q.ofNat (2 * j) * t_half) (by
          dsimp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]
          rw [certTab_twp_val]; omega) hnsq
        have hmono : Q.ofNat (2 * j) * t_half ≤q Q.ofNat (2 * n) * t_half :=
          Q.mul_le_mul_of_nonneg_right (by
            dsimp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.zero, Q.ofInt, Q.mul, Q.le]
            rw [certTab_twp_val]; omega)
            (by simp only [Q.ofNat, Q.le]; omega)
        exact Q.le_trans hre hmono
      have hsum_bd : Q.sumRange (fun j => Q.abs ((zpow zh (S j - (T : Int))).re -
          (zetaPhase zh T 1 (rangeSum π 0 j)).re)) (n + 1) ≤q
          Q.ofNat (n + 1) * (Q.ofNat (2 * n) * t_half) :=
        Q.le_of_le_of_eq (Q.sumRange_add_le _ (fun _ => Q.ofNat (2 * n) * t_half) (n + 1) hpt)
          (Q.sumRange_const _ (n + 1))
      have h5 : Q.ofNat (n + 1) * (Q.ofNat (2 * n) * t_half) ≤q Q.ofNat 5 := by
        dsimp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.mul, Q.le]
        have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
        have htwp := certTab_twp_val
        have htwq := certTab_twq_val
        rw [htwp, htwq]
        have hcast : ((1 * (1 * (1000000000000000 * (B : Int).toNat)) : Nat) : Int) =
            1000000000000000 * (B : Int) := by
          rw [Nat.one_mul, Nat.one_mul, Int.natCast_mul, hBn]; rfl
        rw [hcast]
        have hprod : ((n + 1 : Nat) : Int) * ((2 * n : Nat) : Int) = 4 * (T : Int) := by
          have : (n + 1) * (2 * n) = 2 * (n * (n + 1)) := by grind
          omega
        have h1 : (((n + 1 : Nat) : Int) * (((2 * n : Nat) : Int) * ((3816632135 : Nat) : Int))) =
            (4 * (T : Int)) * 3816632135 := by rw [← Int.mul_assoc, hprod]; rfl
        simp only [show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one]
        rw [h1]
        have hT_ub : (T : Int) ≤ 262144 * ((B : Int) + 1) := by omega
        omega
      exact Q.le_trans (Q.le_of_eq_of_le (Q.abs_eq_of_eq hsub.symm) htri) (Q.le_trans hsum_bd h5)
    -- 5. From CurvedMacroShape: |G_odd| ≤ 0.295 * n + 5, and |D_H| ≤ W → IP ≤ W * (0.295 * n + 5)
    have hG_abs : Q.abs G_odd ≤q Q.ofNat n * qOfScaled 295 1000 (by decide) + Q.ofNat 5 := by
      have hgp_lo : Q.ofNat n * qOfScaled 145 1000 (by decide) ≤q
          certGpRe E34AllUpper.certHeader E34AllUpper.h_header n π 1 := hcurved.1
      have hgp_hi : certGpRe E34AllUpper.certHeader E34AllUpper.h_header n π 1 ≤q
          Q.ofNat n * qOfScaled 295 1000 (by decide) := hcurved.2.1
      have hgp_abs : Q.abs (certGpRe E34AllUpper.certHeader E34AllUpper.h_header n π 1) ≤q
          Q.ofNat n * qOfScaled 295 1000 (by decide) := by
        rw [Q.abs_le_iff]
        refine ⟨?_, hgp_hi⟩
        have h0 : Q.zero ≤q Q.ofNat n * qOfScaled 145 1000 (by decide) := by
          simp only [qOfScaled, Q.zero, Q.ofInt, Q.ofNat, Q.mul_def, Q.mul, Q.le]; omega
        have hneg : -(Q.ofNat n * qOfScaled 295 1000 (by decide)) ≤q Q.zero := by
          simp only [qOfScaled, Q.zero, Q.ofInt, Q.ofNat, Q.neg_def, Q.mul_def, Q.neg, Q.mul, Q.le]; omega
        exact Q.le_trans hneg (Q.le_trans h0 hgp_lo)
      have htri : Q.abs G_odd ≤q Q.abs (G_odd - certGpRe E34AllUpper.certHeader E34AllUpper.h_header n π 1) +
          Q.abs (certGpRe E34AllUpper.certHeader E34AllUpper.h_header n π 1) := by
        have hid : G_odd ≈ (G_odd - certGpRe E34AllUpper.certHeader E34AllUpper.h_header n π 1) +
            certGpRe E34AllUpper.certHeader E34AllUpper.h_header n π 1 := by
          have hgen : ∀ x y : Q, x ≈ (x - y) + y := fun x y => by
            simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
          exact hgen _ _
        exact Q.le_of_eq_of_le (Q.abs_eq_of_eq hid) (Q.abs_add_le _ _)
      exact Q.le_trans htri (Q.le_of_le_of_eq (Q.add_le_add hG_diff hgp_abs) (Q.add_comm _ _))
    have hDH_abs : Q.abs D_H ≤q Q.ofNat W := by
      have hsym := symm_zpow_sum_real zh hu_zh H
      exact Q.le_of_eq_of_le (Q.abs_eq_of_eq hsym.2.2.symm) hsym.2.1
    have hIP_ub : IP ≤q Q.ofNat W * (Q.ofNat n * qOfScaled 295 1000 (by decide) + Q.ofNat 5) :=
      Q.le_of_eq_of_le hIP_eq (q_mul_le_of_abs_le hDH_abs hG_abs)
    -- 6. Centered discrepancy lower bound: M * S1 - B_len * IP ≥ (129/1000) * n * B_len * W
    let M : Int := sumI B_len c
    let Vc : Int := sumI B_len (fun w => ((B_len : Int) * c w - M) ^ 2)
    let Δ : Q := Q.ofNat B_len * Q.ofNat W * (Q.ofNat n * qOfScaled 129 1000 (by decide))
    have hΔ_nn : Q.zero ≤q Δ := by
      dsimp only [Δ, qOfScaled, Q.zero, Q.ofInt, Q.ofNat, Q.mul_def, Q.mul, Q.le]
      have h1 : (0 : Int) ≤ (B_len : Int) * (W : Int) * ((n : Int) * 129) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by decide))
      omega
    have hΔ_le : Δ ≤q Q.ofInt M * S1 - Q.ofNat B_len * IP := by
      have hM_nn : Q.zero ≤q Q.ofInt M := by
        dsimp [M]; rw [hM_eq]; simp only [Q.zero, Q.ofInt, Q.le]
        have h1 : (0 : Int) ≤ ((n + 1 : Nat) : Int) * (W : Int) := Int.mul_nonneg (by omega) (by omega)
        omega
      have hMS1 : Q.ofInt M * (Q.ofNat B_len * qOfScaled 425 1000 (by decide)) ≤q Q.ofInt M * S1 :=
        Q.mul_le_mul_of_nonneg_left hM_nn hS1_lb
      have hBIP : Q.ofNat B_len * IP ≤q Q.ofNat B_len * (Q.ofNat W * (Q.ofNat n * qOfScaled 295 1000 (by decide) + Q.ofNat 5)) :=
        Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) hIP_ub
      have hsub := Q.sub_le_sub hMS1 hBIP
      have hnum : Δ ≤q Q.ofInt M * (Q.ofNat B_len * qOfScaled 425 1000 (by decide)) -
          Q.ofNat B_len * (Q.ofNat W * (Q.ofNat n * qOfScaled 295 1000 (by decide) + Q.ofNat 5)) := by
        dsimp only [Δ, M]; rw [hM_eq]
        have hgen : ∀ (b w m : Nat), 100000 ≤ m →
            Q.ofNat b * Q.ofNat w * (Q.ofNat m * qOfScaled 129 1000 (by decide)) ≤q
            Q.ofInt (((m + 1 : Nat) : Int) * (w : Int)) * (Q.ofNat b * qOfScaled 425 1000 (by decide)) -
            Q.ofNat b * (Q.ofNat w * (Q.ofNat m * qOfScaled 295 1000 (by decide) + Q.ofNat 5)) := fun b w m hm => by
          simp only [qOfScaled, Q.sub_def, Q.add_def, Q.mul_def, Q.ofNat, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.le,
            Int.natCast_mul, Int.natCast_add]
          have hbw : (0 : Int) ≤ (b : Int) * (w : Int) := Int.mul_nonneg (by omega) (by omega)
          have hlin : (129 : Int) * (m : Int) ≤ ((m : Int) + 1) * 425 - ((m : Int) * 295 + 5000) := by omega
          have hmul := Int.mul_le_mul_of_nonneg_left hlin hbw
          have hsc := Int.mul_le_mul_of_nonneg_right hmul (by decide : (0 : Int) ≤ 1000000)
          grind
        exact hgen B_len W n hn100k
      exact Q.le_trans hnum hsub
    -- 7. Variance factor upper bound: B_len * S2 - S1^2 ≤ (221/1000) * B_len^2
    have hvar_ub : Q.ofNat B_len * S2 - S1 * S1 ≤q Q.ofNat B_len * Q.ofNat B_len * qOfScaled 221 1000 (by decide) := by
      have h1 : Q.ofNat B_len * S2 ≤q Q.ofNat B_len * (Q.ofNat B_len * qOfScaled 401 1000 (by decide)) :=
        Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) hS2_ub
      have h2 : (Q.ofNat B_len * qOfScaled 425 1000 (by decide)) * (Q.ofNat B_len * qOfScaled 425 1000 (by decide)) ≤q S1 * S1 :=
        q_sq_le_sq_of_nonneg (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.ofNat, Q.mul_def, Q.mul, Q.le]; omega) hS1_lb
      have hsub := Q.sub_le_sub h1 h2
      have hnum : Q.ofNat B_len * (Q.ofNat B_len * qOfScaled 401 1000 (by decide)) -
          (Q.ofNat B_len * qOfScaled 425 1000 (by decide)) * (Q.ofNat B_len * qOfScaled 425 1000 (by decide)) ≤q
          Q.ofNat B_len * Q.ofNat B_len * qOfScaled 221 1000 (by decide) := by
        have hgen : ∀ b : Nat,
            Q.ofNat b * (Q.ofNat b * qOfScaled 401 1000 (by decide)) -
            (Q.ofNat b * qOfScaled 425 1000 (by decide)) * (Q.ofNat b * qOfScaled 425 1000 (by decide)) ≤q
            Q.ofNat b * Q.ofNat b * qOfScaled 221 1000 (by decide) := fun b => by
          simp only [qOfScaled, Q.sub_def, Q.mul_def, Q.ofNat, Q.sub, Q.add, Q.mul, Q.neg, Q.le, Int.natCast_mul]
          have hb2 : (0 : Int) ≤ (b : Int) * (b : Int) := Int.mul_nonneg (by omega) (by omega)
          have := Int.mul_le_mul_of_nonneg_left (by decide : (401000 : Int) - 180625 ≤ 221000) hb2
          grind
        exact hgen B_len
      exact Q.le_trans hsub hnum
    -- 8. Apply centered_cs_Q + fejer_multiscale_L2_variance (m = 1)!
    have hcs := centered_cs_Q B_len (by dsimp [B_len, W]; omega) c φ
    have hsq_lb : Δ * Δ ≤q (Q.ofNat B_len * IP - Q.ofInt M * S1) * (Q.ofNat B_len * IP - Q.ofInt M * S1) := by
      have h1 := q_sq_le_sq_of_nonneg hΔ_nn hΔ_le
      have h2 : (Q.ofInt M * S1 - Q.ofNat B_len * IP) * (Q.ofInt M * S1 - Q.ofNat B_len * IP) ≈
          (Q.ofNat B_len * IP - Q.ofInt M * S1) * (Q.ofNat B_len * IP - Q.ofInt M * S1) := by
        have hgen : ∀ x y : Q, (y - x) * (y - x) ≈ (x - y) * (x - y) := fun x y => by
          simp only [Q.sub_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]; grind
        exact hgen _ _
      exact Q.le_of_le_of_eq h1 h2
    have hVc_nn : Q.zero ≤q Q.ofInt Vc := by
      have hnn : 0 ≤ Vc := by
        dsimp [Vc]
        have hgen : ∀ k, 0 ≤ sumI k (fun w => ((B_len : Int) * c w - M) ^ 2) := fun k => by
          induction k with
          | zero => simp [sumI]
          | succ k ih =>
            simp only [sumI]
            have hsq := E34CompressedDrift.sq_nonneg ((B_len : Int) * c k - M)
            omega
        exact hgen B_len
      simp only [Q.zero, Q.ofInt, Q.le]; omega
    have hfejer := fejer_multiscale_L2_variance n W 1 (by dsimp [W]; omega) (by decide) S
      (oddPrefix_bounds n π hp) (fun i j hij _ => oddPrefix_strict_mono π i j hij)
    rw [collMod_one_eq_totalColl] at hfejer
    have hVc_ub : Q.ofInt Vc ≤q Q.ofNat B_len * Q.ofNat W *
        (Q.ofNat (W * W) + Q.ofNat B_len * Q.ofNat (n + 1 + 2 * totalColl n S)) := by
      have hM_f : M = ((n + 1 : Nat) : Int) * (W : Int) := hM_eq
      have hVc_le : Vc ≤ (B_len : Int) * (W : Int) * ((W : Int) * (W : Int) + (B_len : Int) * ((n + 1 + 2 * totalColl n S : Nat) : Int)) := by
        dsimp [Vc]
        rw [hM_f]
        have hgen : ∀ (b w m k : Nat),
            (b : Int) * ((w : Int) ^ 2 * ((w : Int) - 1) +
              (1 : Int) * (b : Int) * (w : Int) * (((m + 1 : Nat) : Int) + 2 * (k : Int))) ≤
            (b : Int) * (w : Int) * ((w : Int) * (w : Int) + (b : Int) * ((m + 1 + 2 * k : Nat) : Int)) := fun b w m k => by
          have hw2 : (0 : Int) ≤ (w : Int) * (w : Int) := Int.mul_nonneg (by omega) (by omega)
          have hb : (0 : Int) ≤ (b : Int) := by omega
          have h3 : (w : Int) ^ 2 * ((w : Int) - 1) +
              (1 : Int) * (b : Int) * (w : Int) * (((m + 1 : Nat) : Int) + 2 * (k : Int)) ≤
              (w : Int) * ((w : Int) * (w : Int) + (b : Int) * ((m + 1 + 2 * k : Nat) : Int)) := by
            simp only [Int.natCast_add, Int.natCast_mul]; grind
          have hm := Int.mul_le_mul_of_nonneg_left h3 hb
          grind
        exact Int.le_trans hfejer (hgen B_len W n (totalColl n S))
      simp only [Q.add_def, Q.mul_def, Q.ofNat, Q.ofInt, Q.add, Q.mul, Q.le,
        Int.natCast_mul, Int.natCast_add, show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one]
      simp only [Int.natCast_add, Int.natCast_mul] at hVc_le
      exact hVc_le
    have hmain_Q : Q.ofNat B_len * (Δ * Δ) ≤q
        (Q.ofNat B_len * Q.ofNat W * (Q.ofNat (W * W) + Q.ofNat B_len * Q.ofNat (n + 1 + 2 * totalColl n S))) *
        (Q.ofNat B_len * Q.ofNat B_len * qOfScaled 221 1000 (by decide)) :=
      Q.le_trans (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) hsq_lb)
        (Q.le_trans hcs
          (Q.le_trans (Q.mul_le_mul_of_nonneg_left hVc_nn hvar_ub)
            (Q.mul_le_mul_of_nonneg_right
              (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.ofNat, Q.mul_def, Q.mul, Q.le]
                  have : (0 : Int) ≤ (B_len : Int) * (B_len : Int) * 221 :=
                    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by decide)
                  omega)
              hVc_ub)))
    -- Cancel B_len^3 * W > 0!
    let K_fac : Q := Q.ofNat B_len * Q.ofNat B_len * Q.ofNat B_len * Q.ofNat W
    have hK_pos : 0 < K_fac.p := by
      dsimp only [K_fac, Q.mul_def, Q.ofNat, Q.mul]
      have hBpos : (0 : Int) < (B_len : Int) := by dsimp [B_len, W]; omega
      have hWpos : (0 : Int) < (W : Int) := by dsimp [W]; omega
      exact Int.mul_pos (Int.mul_pos (Int.mul_pos hBpos hBpos) hBpos) hWpos
    have hL_fac : K_fac * (Q.ofNat W * (Q.ofNat n * Q.ofNat n) * qOfScaled 16641 1000000 (by decide)) ≈
        Q.ofNat B_len * (Δ * Δ) := by
      dsimp only [K_fac, Δ]
      have hgen : ∀ (b w m : Nat),
          (Q.ofNat b * Q.ofNat b * Q.ofNat b * Q.ofNat w) *
            (Q.ofNat w * (Q.ofNat m * Q.ofNat m) * qOfScaled 16641 1000000 (by decide)) ≈
          Q.ofNat b * ((Q.ofNat b * Q.ofNat w * (Q.ofNat m * qOfScaled 129 1000 (by decide))) *
            (Q.ofNat b * Q.ofNat w * (Q.ofNat m * qOfScaled 129 1000 (by decide)))) := fun b w m => by
        simp only [qOfScaled, Q.mul_def, Q.ofNat, Q.mul, Q.eq, Int.natCast_mul]; grind
      exact hgen B_len W n
    have hR_fac : (Q.ofNat B_len * Q.ofNat W * (Q.ofNat (W * W) + Q.ofNat B_len * Q.ofNat (n + 1 + 2 * totalColl n S))) *
        (Q.ofNat B_len * Q.ofNat B_len * qOfScaled 221 1000 (by decide)) ≈
        K_fac * (qOfScaled 221 1000 (by decide) * (Q.ofNat (W * W) + Q.ofNat B_len * Q.ofNat (n + 1 + 2 * totalColl n S))) := by
      dsimp only [K_fac]
      have hgen : ∀ (b w x : Nat),
          (Q.ofNat b * Q.ofNat w * (Q.ofNat (w * w) + Q.ofNat b * Q.ofNat x)) *
            (Q.ofNat b * Q.ofNat b * qOfScaled 221 1000 (by decide)) ≈
          (Q.ofNat b * Q.ofNat b * Q.ofNat b * Q.ofNat w) *
            (qOfScaled 221 1000 (by decide) * (Q.ofNat (w * w) + Q.ofNat b * Q.ofNat x)) := fun b w x => by
        simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.eq, Int.natCast_mul]; grind
      exact hgen B_len W (n + 1 + 2 * totalColl n S)
    have hred := q_mul_cancel_left hK_pos (Q.le_of_eq_of_le hL_fac (Q.le_of_le_of_eq hmain_Q hR_fac))
    -- Pure Nat inequality: 16641 * W * n^2 ≤ 221000 * (W^2 + B_len * (n + 1 + 2 * C))!
    have hnat : 16641 * W * (n * n) ≤ 221000 * (W * W + B_len * (n + 1 + 2 * totalColl n S)) := by
      have hgen : ∀ (w m b x : Nat),
          Q.ofNat w * (Q.ofNat m * Q.ofNat m) * qOfScaled 16641 1000000 (by decide) ≤q
          qOfScaled 221 1000 (by decide) * (Q.ofNat (w * w) + Q.ofNat b * Q.ofNat x) →
          16641 * w * (m * m) ≤ 221000 * (w * w + b * x) := fun w m b x hr => by
        simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le, Int.natCast_mul] at hr
        have h1 : (w : Int) * ((m : Int) * (m : Int)) * 16641 ≤
            1000 * (221 * ((w : Int) * (w : Int) + (b : Int) * (x : Int))) := by omega
        have eL : ((16641 * w * (m * m) : Nat) : Int) = (w : Int) * ((m : Int) * (m : Int)) * 16641 := by
          simp only [Int.natCast_mul]; grind
        have eR : ((221000 * (w * w + b * x) : Nat) : Int) =
            1000 * (221 * ((w : Int) * (w : Int) + (b : Int) * (x : Int))) := by
          simp only [Int.natCast_mul, Int.natCast_add]; grind
        exact Int.ofNat_le.mp (by rw [eL, eR]; exact h1)
      exact hgen W n B_len (n + 1 + 2 * totalColl n S) hred
    -- 9. Convert to 6 * n^2 ≤ 10000 * totalColl n S + 4995000 * n!
    have h2T_nn : 2 * T = n * n + n := by
      have : n * (n + 1) = n * n + n := Nat.mul_succ n n
      omega
    have h32W_lo : n * n ≤ 32 * W + 524288 := by dsimp [W, H]; omega
    have h32W_hi : 32 * W ≤ n * n + n + 32 := by dsimp [W, H]; omega
    have h32B_hi : 32 * B_len ≤ 33 * (n * n) + 65 * n + 32 := by dsimp [B_len, N]; omega
    have hC_ub : 2 * totalColl n S ≤ n * n + n := by
      unfold totalColl
      have hlen := allDiffs_length n S
      have : n * (n + 1) = n * n + n := Nat.mul_succ n n
      omega
    -- Pure Nat reduction from (hnat, h32W_lo, h32W_hi, h32B_hi, hC_ub, hn100k) isolated from let-bindings!
    have h6C : 6 * (n * n) ≤ 10000 * totalColl n S + 20000 * n := by
      have hgen : ∀ (m w b c : Nat), 100000 ≤ m →
          16641 * w * (m * m) ≤ 221000 * (w * w + b * (m + 1 + 2 * c)) →
          m * m ≤ 32 * w + 524288 →
          32 * w ≤ m * m + m + 32 →
          32 * b ≤ 33 * (m * m) + 65 * m + 32 →
          2 * c ≤ m * m + m →
          6 * (m * m) ≤ 10000 * c + 20000 * m := fun m w b c hm hnt hwlo hwhi hbhi hcub => by
        have h1024 : 532512 * (32 * w) * (m * m) ≤
            221000 * (32 * w) * (32 * w) + 7072000 * (32 * b) * (m + 1 + 2 * c) := by
          have := Nat.mul_le_mul_left 1024 hnt; grind
        have hL1 : 532512 * (m * m) * (m * m) ≤ 532512 * (32 * w) * (m * m) + 532512 * 524288 * (m * m) := by
          have := Nat.mul_le_mul_right (m * m) (Nat.mul_le_mul_left 532512 hwlo); grind
        have hR1 : (32 * w) * (32 * w) ≤ (m * m) * (m * m) + 3 * (m * m) * m := by
          have h1 := Nat.mul_le_mul hwhi hwhi
          have hlin : m + 32 ≤ 2 * m := by omega
          have hexp : (m * m + m + 32) * (m * m + m + 32) = (m * m) * (m * m) + 2 * (m * m) * m + 64 * (m * m) + (m + 32) * (m + 32) := by grind
          have hB' : (m + 32) * (m + 32) ≤ 4 * (m * m) := by
            have := Nat.mul_le_mul hlin hlin; grind
          have hC' : 68 * (m * m) ≤ (m * m) * m := by
            have := Nat.mul_le_mul_left (m * m) (show 68 ≤ m by omega); grind
          have e2 : 2 * (m * m) * m + (m * m) * m = 3 * (m * m) * m := by grind
          omega
        have hR2 : (32 * b) * (m + 1 + 2 * c) ≤ 66 * (m * m) * c + 110 * (m * m) * m := by
          have h1 := Nat.mul_le_mul_right (m + 1 + 2 * c) hbhi
          have hmm : 100000 * m ≤ m * m := Nat.mul_le_mul_right m hm
          have h65 : (65 * m + 32) * (m + 1 + 2 * c) ≤ 67 * (m * m) * m := by
            have ha : m + 1 + 2 * c ≤ m * m + 2 * m + 1 := by omega
            have hb' := Nat.mul_le_mul_left (65 * m + 32) ha
            have h3' := Nat.mul_le_mul_right (m * m + 2 * m + 1) (show 65 * m + 32 ≤ 66 * m by omega)
            have h4' := Nat.mul_le_mul_right m (show 66 * (m * m + 2 * m + 1) ≤ 67 * (m * m) by omega)
            have e1 : 66 * m * (m * m + 2 * m + 1) = 66 * (m * m + 2 * m + 1) * m := by grind
            omega
          have h33 : 33 * (m * m) * (m + 1 + 2 * c) ≤ 66 * (m * m) * c + 34 * (m * m) * m := by
            have h2' := Nat.mul_le_mul_left (m * m) (show 33 * (m + 1) ≤ 34 * m by omega)
            have e1 : 33 * (m * m) * (m + 1 + 2 * c) = 66 * (m * m) * c + (m * m) * (33 * (m + 1)) := by grind
            have e2 : (m * m) * (34 * m) = 34 * (m * m) * m := by grind
            omega
          have hexp : (33 * (m * m) + 65 * m + 32) * (m + 1 + 2 * c) =
              33 * (m * m) * (m + 1 + 2 * c) + (65 * m + 32) * (m + 1 + 2 * c) := by grind
          have e3 : 67 * (m * m) * m + 34 * (m * m) * m ≤ 110 * (m * m) * m := by grind
          omega
        have hconst_n2 : 532512 * 524288 * (m * m) ≤ 2800000 * (m * m) * m := by
          have := Nat.mul_le_mul_right (m * m) (show 532512 * 524288 ≤ 2800000 * m by omega); grind
        have hR1' := Nat.mul_le_mul_left 221000 hR1
        have hR2' := Nat.mul_le_mul_left 7072000 hR2
        have hcomb : 311512 * (m * m) * (m * m) ≤ 466752000 * (m * m) * c + 782000000 * (m * m) * m := by
          have e1 : 221000 * ((m * m) * (m * m) + 3 * (m * m) * m) =
              221000 * (m * m) * (m * m) + 663000 * (m * m) * m := by grind
          have e2 : 7072000 * (66 * (m * m) * c + 110 * (m * m) * m) =
              466752000 * (m * m) * c + 777920000 * (m * m) * m := by grind
          have e3 : 221000 * ((32 * w) * (32 * w)) = 221000 * (32 * w) * (32 * w) := by grind
          have e4 : 7072000 * ((32 * b) * (m + 1 + 2 * c)) = 7072000 * (32 * b) * (m + 1 + 2 * c) := by grind
          have e5 : 311512 * (m * m) * (m * m) + 221000 * (m * m) * (m * m) = 532512 * (m * m) * (m * m) := by grind
          have e6 : 2800000 * (m * m) * m + 663000 * (m * m) * m + 777920000 * (m * m) * m ≤ 782000000 * (m * m) * m := by grind
          omega
        have hm2_pos : 0 < m * m := Nat.mul_pos (by omega) (by omega)
        have hrew : (m * m) * (311512 * (m * m)) ≤ (m * m) * (466752000 * c + 782000000 * m) := by
          have e1 : (m * m) * (311512 * (m * m)) = 311512 * (m * m) * (m * m) := by grind
          have e2 : (m * m) * (466752000 * c + 782000000 * m) = 466752000 * (m * m) * c + 782000000 * (m * m) * m := by grind
          omega
        have hC_lb := Nat.le_of_mul_le_mul_left hrew hm2_pos
        omega
      exact hgen n W B_len (totalColl n S) hn100k hnat h32W_lo h32W_hi h32B_hi hC_ub
    -- Link totalColl n S to affineDistinctCount 2 1 n π:
    have hlink : 2 * totalColl n S + 2 * affineDistinctCount 2 1 n π = n * n + n := by
      unfold totalColl
      have hlen := allDiffs_length n S
      have hdist := distinctDiffCount_oddPrefix_eq n π
      unfold distinctDiffCount at hdist
      have hed_le : (allDiffs n S).eraseDups.length ≤ (allDiffs n S).length :=
        E34TwoAxis.nodup_length_le_of_subset _ _ (E34TwoAxis.eraseDups_nodup _)
          (fun x hx => (E34TwoAxis.mem_eraseDups_iff _ x).mp hx)
      have : n * (n + 1) = n * n + n := Nat.mul_succ n n
      dsimp [S] at *; omega
    have hmax : 5000000 ≤ max (10000 * N0) 5000000 := Nat.le_max_right _ _
    have hmax_n : 5000000 * n ≤ max (10000 * N0) 5000000 * n := Nat.mul_le_mul_right n hmax
    omega
  · -- Small n < N0
    have hle_n2 : n * n ≤ N0 * n := Nat.mul_le_mul_right n (by omega)
    have hbn : n ≤ N0 * n := Nat.le_mul_of_pos_left n (by omega)
    have hmax : 10000 * N0 ≤ max (10000 * N0) 5000000 := Nat.le_max_left _ _
    have hmax_n : (10000 * N0) * n ≤ max (10000 * N0) 5000000 * n := Nat.mul_le_mul_right n hmax
    have hassoc : (10000 * N0) * n = 10000 * (N0 * n) := Nat.mul_assoc 10000 N0 n
    omega

/-- **UNCONDITIONAL JOINT `#34 + ODD` CEILING STRICTLY BELOW `15/16` (`0.93745 < 0.93750`):**
    There exists an explicit constant `C` such that for EVERY `n : Nat` and EVERY permutation
    `π ∈ S_n` (ZERO hypotheses, ZERO custom axioms):
      `10000000 * (distinctSumCount n π + affineDistinctCount 2 1 n π) ≤ 9374500 * n² + C * n`.
    (No permutation can simultaneously beat `7/16` in `#34` and reach `1/2` in `2v+1`.) -/
theorem erdos34_plus_odd_joint_lt_15_16 :
    ∃ C : Nat, ∀ (n : Nat) (π : Nat → Nat),
      IsPerm n π →
      10000000 * (distinctSumCount n π + affineDistinctCount 2 1 n π) ≤
        9374500 * (n * n) + C * n := by
  obtain ⟨C_all, hall⟩ := E34AllUpper.all_upper_bound
  obtain ⟨C_out, hout⟩ := E34CurvedReduction.outside_curved_shape_below_7_16
  obtain ⟨C_odd, hodd⟩ := curvedMacroShape_forces_odd_below_half
  refine ⟨max (C_all + 1000 * C_odd) (C_out + 5000000), fun n π hp => ?_⟩
  by_cases hc : CurvedMacroShape n π
  · have h1 := hall n π hp
    have h2 := hodd n π hp hc
    have h3 : (C_all + 1000 * C_odd) * n ≤ max (C_all + 1000 * C_odd) (C_out + 5000000) * n :=
      Nat.mul_le_mul_right n (Nat.le_max_left _ _)
    have h3' : C_all * n + 1000 * (C_odd * n) = (C_all + 1000 * C_odd) * n := by grind
    omega
  · have h1 := hout n π hp hc
    have htriv : 2 * affineDistinctCount 2 1 n π ≤ n * n + n := by
      have hlen := allDiffs_length n (oddPrefix π)
      have hdist := distinctDiffCount_oddPrefix_eq n π
      unfold distinctDiffCount at hdist
      have hed_le : (allDiffs n (oddPrefix π)).eraseDups.length ≤ (allDiffs n (oddPrefix π)).length :=
        E34TwoAxis.nodup_length_le_of_subset _ _ (E34TwoAxis.eraseDups_nodup _)
          (fun x hx => (E34TwoAxis.mem_eraseDups_iff _ x).mp hx)
      have htri : n * (n + 1) = n * n + n := by grind
      omega
    have h3 : (C_out + 5000000) * n ≤ max (C_all + 1000 * C_odd) (C_out + 5000000) * n :=
      Nat.mul_le_mul_right n (Nat.le_max_right _ _)
    have h3' : C_out * n + 5000000 * n = (C_out + 5000000) * n := by grind
    omega


/-! ## Section 5: Shifted-View Embeddings, `O,E,O,E` Mod-4 Collapse, `O_asc ‖ E_asc` Primality, & `B = 2A` Jacobian Zero -/

def padShiftPerm (B : Nat) (π : Nat → Nat) (i : Nat) : Nat :=
  if i < B then i + 1 else π (i - B) + B

theorem shift_embedding_le (B n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    IsPerm (n + B) (padShiftPerm B π) ∧
    affineDistinctCount 1 B n π ≤ distinctSumCount (n + B) (padShiftPerm B π) := by
  constructor
  · refine ⟨fun i hi => ?_, fun i j hi hj heq => ?_, fun y hy1 hy2 => ?_⟩
    · unfold padShiftPerm
      by_cases h : i < B
      · simp [h]; omega
      · simp only [h, ↓reduceIte]; have := hp.1 (i - B) (by omega); omega
    · unfold padShiftPerm at heq
      by_cases hiB : i < B <;> by_cases hjB : j < B
      · simp [hiB, hjB] at heq; omega
      · simp only [hiB, hjB, ↓reduceIte] at heq; have := hp.1 (j - B) (by omega); omega
      · simp only [hiB, hjB, ↓reduceIte] at heq; have := hp.1 (i - B) (by omega); omega
      · simp only [hiB, hjB, ↓reduceIte] at heq
        have := hp.2.1 (i - B) (j - B) (by omega) (by omega) (by omega); omega
    · by_cases hyB : y ≤ B
      · refine ⟨y - 1, by omega, ?_⟩; unfold padShiftPerm; simp [show y - 1 < B by omega]; omega
      · obtain ⟨k, hk, hpk⟩ := hp.2.2 (y - B) (by omega) (by omega)
        refine ⟨B + k, by omega, ?_⟩; unfold padShiftPerm
        simp only [show ¬ B + k < B by omega, ↓reduceIte, Nat.add_sub_cancel_left]; omega
  · unfold affineDistinctCount distinctSumCount
    apply E34OE.length_le_of_nodup_subset (E34OE.nodup_eraseDups _)
    intro s hs
    rw [List.mem_eraseDups] at hs ⊢
    obtain ⟨u, d, hu, hd, rfl⟩ := E34OE.mem_all n (affineSeq 1 B π) s hs
    simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨B + u, by omega, d, by omega, ?_⟩
    unfold segSum
    have e1 : B + u + d + 1 - (B + u) = d + 1 := by omega
    have e2 : u + d + 1 - u = d + 1 := by omega
    rw [e1, e2]
    have hgen : ∀ k, rangeSum (padShiftPerm B π) (B + u) k = rangeSum (affineSeq 1 B π) u k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        simp only [rangeSum, ih]
        unfold padShiftPerm affineSeq
        have hnot : ¬ B + u + k < B := by omega
        have e3 : B + u + k - B = u + k := by omega
        simp [hnot, e3]
    exact hgen (d + 1)

theorem alt_parity_mod4_collapse_all_views (A B : Nat) (hA : A % 4 = 2) (hB : B % 2 = 1) :
    (∀ (m : Nat) (π : Nat → Nat),
      (∀ j, j < m → (π (2 * j) + π (2 * j + 1)) % 2 = 1) →
      ∀ k, k ≤ m → rangeSum (affineSeq A B π) 0 (2 * k) % 4 = 0) ∧
    (∀ (n : Nat) (π : Nat → Nat),
      (∀ k, k + 1 < n → π k % 2 ≠ π (k + 1) % 2) →
      ∀ s ∈ allConsecSums n (affineSeq A B π), s % 4 ≠ 2) := by
  have hpair4 : ∀ x y, (x + y) % 2 = 1 → ((A * x + B) + (A * y + B)) % 4 = 0 := by
    intro x y hxy
    have h1 : A * x + B + (A * y + B) = A * (x + y) + 2 * B := by grind
    rw [h1]
    have h2 : (A * (x + y)) % 4 = 2 := by
      rw [Nat.mul_mod, hA]
      have : (x + y) % 4 = 1 ∨ (x + y) % 4 = 3 := by omega
      rcases this with h | h <;> rw [h]
    have h3 : (2 * B) % 4 = 2 := by omega
    omega
  have hpart1 : ∀ (m : Nat) (π : Nat → Nat),
      (∀ j, j < m → (π (2 * j) + π (2 * j + 1)) % 2 = 1) →
      ∀ k, k ≤ m → rangeSum (affineSeq A B π) 0 (2 * k) % 4 = 0 := by
    intro m π halt k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have e : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [e]; simp only [rangeSum, Nat.zero_add]
      have h0 := ih (by omega)
      have hp := hpair4 (π (2 * k)) (π (2 * k + 1)) (halt k (by omega))
      have ha1 : affineSeq A B π (2 * k) = A * π (2 * k) + B := rfl
      have ha2 : affineSeq A B π (2 * k + 1) = A * π (2 * k + 1) + B := rfl
      rw [ha1, ha2]; omega
  refine ⟨hpart1, fun n π halt s hs => ?_⟩
  obtain ⟨u, d, hu, hd, rfl⟩ := E34OE.mem_all n (affineSeq A B π) s hs
  have hseg := E34OE.seg_eq (affineSeq A B π) u d
  have hpar_eq : ∀ k, 2 * k < n → π (2 * k) % 2 = π 0 % 2 := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ihk =>
      intro hk
      have h1 := halt (2 * k) (by omega)
      have h2 := halt (2 * k + 1) (by omega)
      have h0 := ihk (by omega)
      have e : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [e]; omega
  have hQ_even : ∀ k, 2 * k ≤ n → rangeSum (affineSeq A B π) 0 (2 * k) % 4 = 0 := by
    intro k hk
    exact hpart1 k π (fun j hj => by have := halt (2 * j) (by omega); omega) k (Nat.le_refl k)
  have hQ_odd : ∀ k, 2 * k + 1 ≤ n → rangeSum (affineSeq A B π) 0 (2 * k + 1) % 4 = (A * π 0 + B) % 4 := by
    intro k hk
    simp only [rangeSum, Nat.zero_add]
    have h0 := hQ_even k (by omega)
    have hp := hpar_eq k (by omega)
    have ha : affineSeq A B π (2 * k) = A * π (2 * k) + B := rfl
    rw [ha]
    have hstep : (A * π (2 * k)) % 4 = (A * π 0) % 4 := by
      rw [Nat.mul_mod A (π (2 * k)) 4, Nat.mul_mod A (π 0) 4, hA]
      have h1 : (2 * (π (2 * k) % 4)) % 4 = 2 * (π (2 * k) % 2) := by omega
      have h2 : (2 * (π 0 % 4)) % 4 = 2 * (π 0 % 2) := by omega
      rw [h1, h2, hp]
    omega
  have hc_odd : (A * π 0 + B) % 2 = 1 := by
    have hA2 : A % 2 = 0 := by omega
    have h0 : (A * π 0) % 2 = 0 := by rw [Nat.mul_mod, hA2]; simp
    omega
  rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1 <;>
    rcases Nat.mod_two_eq_zero_or_one (u + (d + 1)) with hv0 | hv1
  · have h1 := hQ_even (u / 2) (by omega)
    have h2 := hQ_even ((u + (d + 1)) / 2) (by omega)
    rw [show 2 * (u / 2) = u by omega] at h1
    rw [show 2 * ((u + (d + 1)) / 2) = u + (d + 1) by omega] at h2
    omega
  · have h1 := hQ_even (u / 2) (by omega)
    have h2 := hQ_odd ((u + (d + 1)) / 2) (by omega)
    rw [show 2 * (u / 2) = u by omega] at h1
    rw [show 2 * ((u + (d + 1)) / 2) + 1 = u + (d + 1) by omega] at h2
    omega
  · have h1 := hQ_odd (u / 2) (by omega)
    have h2 := hQ_even ((u + (d + 1)) / 2) (by omega)
    rw [show 2 * (u / 2) + 1 = u by omega] at h1
    rw [show 2 * ((u + (d + 1)) / 2) = u + (d + 1) by omega] at h2
    omega
  · have h1 := hQ_odd (u / 2) (by omega)
    have h2 := hQ_odd ((u + (d + 1)) / 2) (by omega)
    rw [show 2 * (u / 2) + 1 = u by omega] at h1
    rw [show 2 * ((u + (d + 1)) / 2) + 1 = u + (d + 1) by omega] at h2
    omega

def oAscEAsc (m i : Nat) : Nat :=
  if i < m then 2 * i + 1 else 2 * (i - m) + 2

theorem oAscEAsc_isPerm (m : Nat) : IsPerm (2 * m) (oAscEAsc m) := by
  refine ⟨fun i hi => by unfold oAscEAsc; split <;> omega,
          fun i j hi hj heq => by unfold oAscEAsc at heq; split at heq <;> split at heq <;> omega,
          fun y hy1 hy2 => ?_⟩
  rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1'
  · refine ⟨m + (y / 2 - 1), by omega, ?_⟩
    unfold oAscEAsc; simp only [show ¬ m + (y / 2 - 1) < m by omega, ↓reduceIte]; omega
  · refine ⟨y / 2, by omega, ?_⟩
    unfold oAscEAsc; simp only [show y / 2 < m by omega, ↓reduceIte]; omega

private theorem oAscEAsc_prefix (m k : Nat) (hk : k ≤ 2 * m) :
    rangeSum (oAscEAsc m) 0 k =
      if k ≤ m then k * k else m * m + (k - m) * (k - m + 1) := by
  induction k with
  | zero => simp [rangeSum]
  | succ k ih =>
    simp only [rangeSum, Nat.zero_add, ih (by omega)]
    unfold oAscEAsc
    by_cases hkm : k < m
    · simp only [hkm, show k ≤ m by omega, show k + 1 ≤ m by omega, ↓reduceIte]; grind
    · by_cases hke : k = m
      · subst hke; simp only [show ¬ k < k by omega, Nat.le_refl, show ¬ k + 1 ≤ k by omega, ↓reduceIte]; grind
      · simp only [hkm, show ¬ k ≤ m by omega, show ¬ k + 1 ≤ m by omega, ↓reduceIte]
        have : k + 1 - m = (k - m) + 1 := by omega
        rw [this]; grind

theorem oAscEAsc_zero_sameLen_of_prime (m : Nat) (hm : 2 ≤ m) (hp : IsPrimeNat (2 * m - 1)) :
    sameLenCount (2 * m) (oAscEAsc m) = m * (2 * m + 1) := by
  have hinj : ∀ d u1 u2, d < 2 * m → u1 < 2 * m - d → u2 < 2 * m - d →
      segSum (oAscEAsc m) u1 (u1 + d) = segSum (oAscEAsc m) u2 (u2 + d) → u1 = u2 := by
    intro d u1 u2 hd hu1 hu2 heq
    let L := d + 1
    have hval : ∀ u, u + L ≤ 2 * m →
        segSum (oAscEAsc m) u (u + d) =
        if u + L ≤ m then L * (2 * u + L)
        else if m ≤ u then L * (2 * (u - m) + L + 1)
        else L * (L + 1) + (m - u) * (2 * m - 1) - 2 * L * (m - u) := by
      intro u hu
      have hseg := E34OE.seg_eq (oAscEAsc m) u d
      have hp1 := oAscEAsc_prefix m u (by omega)
      have hp2 := oAscEAsc_prefix m (u + L) (by omega)
      have h1 : rangeSum (oAscEAsc m) 0 (u + L) = rangeSum (oAscEAsc m) 0 u + segSum (oAscEAsc m) u (u + d) := hseg
      by_cases hO : u + L ≤ m
      · simp only [hO, ↓reduceIte] at hp2 ⊢
        simp only [show u ≤ m by omega, ↓reduceIte] at hp1
        have : (u + L) * (u + L) = u * u + L * (2 * u + L) := by grind
        omega
      · by_cases hE : m ≤ u
        · simp only [hO, hE, ↓reduceIte]
          by_cases hu_eq : u = m
          · rw [hu_eq] at h1 hp1 hp2 ⊢
            simp only [Nat.le_refl, show ¬ m + L ≤ m by omega, ↓reduceIte, Nat.add_sub_cancel_left] at hp1 hp2
            simp only [Nat.sub_self]; grind
          · simp only [show ¬ u ≤ m by omega, show ¬ u + L ≤ m by omega, ↓reduceIte] at hp1 hp2
            have e1 : u + L - m = (u - m) + L := by omega
            rw [e1] at hp2
            have : ((u - m) + L) * ((u - m) + L + 1) = (u - m) * (u - m + 1) + L * (2 * (u - m) + L + 1) := by grind
            omega
        · simp only [hO, hE, ↓reduceIte]
          simp only [show u ≤ m by omega, show ¬ u + L ≤ m by omega, ↓reduceIte] at hp1 hp2
          have hI : ((segSum (oAscEAsc m) u (u + d) : Nat) : Int) =
              ((L * (L + 1) + (m - u) * (2 * m - 1) : Nat) : Int) - ((2 * L * (m - u) : Nat) : Int) := by
            have e_u : (u : Int) = (m : Int) - ((m - u : Nat) : Int) := by omega
            have e_t : ((u + L - m : Nat) : Int) = (L : Int) - ((m - u : Nat) : Int) := by omega
            have hsegI : ((segSum (oAscEAsc m) u (u + d) : Nat) : Int) =
                ((rangeSum (oAscEAsc m) 0 (u + L) : Nat) : Int) - ((rangeSum (oAscEAsc m) 0 u : Nat) : Int) := by omega
            rw [hsegI, hp1, hp2]; push_cast; rw [e_u, e_t]; grind
          omega
    by_cases hL2m : L = 2 * m
    · omega
    · rw [hval u1 (by omega), hval u2 (by omega)] at heq
      have hnot_dvd : ∀ r, L < 2 * m - 1 → 1 ≤ r → r < L →
          ¬ (L ∣ (L * (L + 1) + r * (2 * m - 1) - 2 * L * r)) := by
        intro r hLlt hr1 hrL hdvd
        have hle : 2 * L * r ≤ L * (L + 1) + r * (2 * m - 1) := by
          have hm1 : r * (L + 1) ≤ r * (2 * m - 1) := Nat.mul_le_mul_left r (by omega)
          have hm2 : L * (r + 1) ≤ L * (L + 1) := Nat.mul_le_mul_left L (by omega)
          have : L * (r + 1) + r * (L + 1) = 2 * L * r + L + r := by grind
          omega
        have hdvd2 : L ∣ r * (2 * m - 1) := by
          obtain ⟨q, hq⟩ := hdvd
          have hadd : L * (L + 1) + r * (2 * m - 1) = L * q + 2 * L * r := by omega
          have hq2 : L + 1 ≤ q + 2 * r := by
            have : L * (L + 1) ≤ L * (q + 2 * r) := by
              have : L * (q + 2 * r) = L * q + 2 * L * r := by grind
              omega
            exact Nat.le_of_mul_le_mul_left this (by omega)
          refine ⟨q + 2 * r - (L + 1), ?_⟩
          have : L * (q + 2 * r - (L + 1)) + L * (L + 1) = L * (q + 2 * r) := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hq2]
          have : L * (q + 2 * r) = L * q + 2 * L * r := by grind
          omega
        have hcop : Nat.gcd L (2 * m - 1) = 1 := by
          have hg_dvd_p : Nat.gcd L (2 * m - 1) ∣ (2 * m - 1) := Nat.gcd_dvd_right _ _
          have hg_dvd_L : Nat.gcd L (2 * m - 1) ∣ L := Nat.gcd_dvd_left _ _
          have hg_le_L : Nat.gcd L (2 * m - 1) ≤ L := Nat.le_of_dvd (by omega) hg_dvd_L
          rcases hp.2 (Nat.gcd L (2 * m - 1)) hg_dvd_p with h1 | h2
          · exact h1
          · omega
        have hdvd_r : L ∣ r := by
          have hmul_dvd : L ∣ (2 * m - 1) * r := by rwa [Nat.mul_comm]
          exact Nat.Coprime.dvd_of_dvd_mul_left hcop hmul_dvd
        have := Nat.le_of_dvd (by omega) hdvd_r
        omega
      by_cases hO1 : u1 + L ≤ m
      · simp only [hO1, ↓reduceIte] at heq
        by_cases hO2 : u2 + L ≤ m
        · simp only [hO2, ↓reduceIte] at heq
          have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < L) heq; omega
        · by_cases hE2 : m ≤ u2
          · simp only [hO2, hE2, ↓reduceIte] at heq
            have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < L) heq; omega
          · simp only [hO2, hE2, ↓reduceIte] at heq
            exfalso; exact hnot_dvd (m - u2) (by omega) (by omega) (by omega) ⟨2 * u1 + L, heq.symm⟩
      · by_cases hE1 : m ≤ u1
        · simp only [hO1, hE1, ↓reduceIte] at heq
          by_cases hO2 : u2 + L ≤ m
          · simp only [hO2, ↓reduceIte] at heq
            have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < L) heq; omega
          · by_cases hE2 : m ≤ u2
            · simp only [hO2, hE2, ↓reduceIte] at heq
              have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < L) heq; omega
            · simp only [hO2, hE2, ↓reduceIte] at heq
              exfalso; exact hnot_dvd (m - u2) (by omega) (by omega) (by omega) ⟨2 * (u1 - m) + L + 1, heq.symm⟩
        · simp only [hO1, hE1, ↓reduceIte] at heq
          by_cases hO2 : u2 + L ≤ m
          · simp only [hO2, ↓reduceIte] at heq
            exfalso; exact hnot_dvd (m - u1) (by omega) (by omega) (by omega) ⟨2 * u2 + L, heq⟩
          · by_cases hE2 : m ≤ u2
            · simp only [hO2, hE2, ↓reduceIte] at heq
              exfalso; exact hnot_dvd (m - u1) (by omega) (by omega) (by omega) ⟨2 * (u2 - m) + L + 1, heq⟩
            · simp only [hO2, hE2, ↓reduceIte] at heq
              have hle_cr : ∀ u, u < m → m < u + L → u + L ≤ 2 * m →
                  2 * L * (m - u) ≤ L * (L + 1) + (m - u) * (2 * m - 1) := by
                intro u hu1' hu2' hu3'
                have h1 := E34OE.seg_eq (oAscEAsc m) u d
                have hp1' := oAscEAsc_prefix m u (by omega)
                have hp2' := oAscEAsc_prefix m (u + L) (by omega)
                simp only [show u ≤ m by omega, show ¬ u + L ≤ m by omega, ↓reduceIte] at hp1' hp2'
                have e_u : (u : Int) = (m : Int) - ((m - u : Nat) : Int) := by omega
                have e_t : ((u + L - m : Nat) : Int) = (L : Int) - ((m - u : Nat) : Int) := by omega
                have h2 : (u : Int) * (u : Int) + (segSum (oAscEAsc m) u (u + d) : Int) =
                    (m : Int) * (m : Int) + ((u + L - m : Nat) : Int) * (((u + L - m : Nat) : Int) + 1) := by
                  have hnat : u * u + segSum (oAscEAsc m) u (u + d) = m * m + (u + L - m) * (u + L - m + 1) := by
                    rw [← hp1', ← hp2']; exact h1.symm
                  exact_mod_cast hnat
                have hI : (segSum (oAscEAsc m) u (u + d) : Int) =
                    ((L * (L + 1) + (m - u) * (2 * m - 1) : Nat) : Int) - ((2 * L * (m - u) : Nat) : Int) := by
                  push_cast; rw [e_u, e_t] at h2; grind
                omega
              have hle1 := hle_cr u1 (by omega) (by omega) (by omega)
              have hle2 := hle_cr u2 (by omega) (by omega) (by omega)
              have hI : (((m - u1 : Nat) : Int) - ((m - u2 : Nat) : Int)) * (((2 * m - 1 : Nat) : Int) - 2 * (L : Int)) = 0 := by
                have heqI : ((L * (L + 1) + (m - u1) * (2 * m - 1) : Nat) : Int) - ((2 * L * (m - u1) : Nat) : Int) =
                    ((L * (L + 1) + (m - u2) * (2 * m - 1) : Nat) : Int) - ((2 * L * (m - u2) : Nat) : Int) := by omega
                push_cast at heqI; grind
              have hnz : (((2 * m - 1 : Nat) : Int) - 2 * (L : Int)) ≠ 0 := by omega
              rcases Int.mul_eq_zero.mp hI with hz | hz
              · omega
              · exact absurd hz hnz
  unfold sameLenCount allLenSums
  have hnd : ((List.range (2 * m)).flatMap fun u => (List.range (2 * m - u)).map fun d =>
      (d + 1, segSum (oAscEAsc m) u (u + d))).Nodup := by
    have happ : ∀ {α : Type} (l1 l2 : List α), l1.Nodup → l2.Nodup → (∀ x ∈ l1, x ∉ l2) → (l1 ++ l2).Nodup := by
      intro α l1 l2 hl1 hl2 hdj; induction l1 with
      | nil => exact hl2
      | cons a as iha =>
        rw [List.nodup_cons] at hl1; simp only [List.cons_append, List.nodup_cons]
        refine ⟨fun hm => ?_, iha hl1.2 (fun y hy => hdj y (List.mem_cons_of_mem a hy))⟩
        rcases List.mem_append.mp hm with h1 | h2
        · exact hl1.1 h1
        · exact hdj a (List.mem_cons_self ..) h2
    have hgen : ∀ (k : Nat), k ≤ 2 * m →
        ((List.range k).flatMap fun u => (List.range (2 * m - u)).map fun d =>
          (d + 1, segSum (oAscEAsc m) u (u + d))).Nodup := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.flatMap_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hnd1 := ih (by omega)
        have hnd2 : ((List.range (2 * m - k)).map fun d => (d + 1, segSum (oAscEAsc m) k (k + d))).Nodup :=
          E34TwoAxis.nodup_range_map _ _ (fun a b _ _ h => by have := (Prod.mk.inj h).1; omega)
        have hdisj : ∀ x ∈ ((List.range k).flatMap fun u => (List.range (2 * m - u)).map fun d =>
              (d + 1, segSum (oAscEAsc m) u (u + d))),
            x ∉ ((List.range (2 * m - k)).map fun d => (d + 1, segSum (oAscEAsc m) k (k + d))) := by
          intro x hx1 hx2
          simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx1 hx2
          obtain ⟨u, hu, d1, hd1, rfl⟩ := hx1
          obtain ⟨d2, hd2, heq⟩ := hx2
          have ⟨hd_eq, hs_eq⟩ := Prod.mk.inj heq
          have hd12 : d1 = d2 := by omega
          subst hd12
          have := hinj d1 k u (by omega) (by omega) (by omega) hs_eq
          omega
        exact happ _ _ hnd1 hnd2 hdisj
    exact hgen (2 * m) (Nat.le_refl _)
  have hed : ∀ {α : Type} [BEq α] [LawfulBEq α] (l : List α), l.Nodup → l.eraseDups.length = l.length := by
    intro α _ _ l hnd'
    have h1 := E34TwoAxis.nodup_length_le_of_subset l.eraseDups l (E34TwoAxis.eraseDups_nodup l) (fun x hx => List.mem_eraseDups.mp hx)
    have h2 := E34TwoAxis.nodup_length_le_of_subset l l.eraseDups hnd' (fun x hx => List.mem_eraseDups.mpr hx)
    omega
  rw [hed _ hnd]
  have hlen : ∀ (n : Nat) (f : Nat → Nat → Nat × Nat),
      2 * ((List.range n).flatMap fun u => (List.range (n - u)).map fun d => f u d).length = n * (n + 1) := by
    intro n f
    have hgen : ∀ k, k ≤ n →
        2 * ((List.range k).flatMap fun u => (List.range (n - u)).map fun d => f u d).length =
        k * (2 * n + 1 - k) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.flatMap_append, List.length_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map, List.length_range]
        have := ih (by omega)
        have e1 : 2 * n + 1 - k = (2 * n + 1 - (k + 1)) + 1 := by omega
        have e2 : (k + 1) * (2 * n + 1 - (k + 1)) = k * (2 * n + 1 - k) + 2 * (n - k) := by rw [e1]; grind
        omega
    have := hgen n (Nat.le_refl n)
    rwa [show 2 * n + 1 - n = n + 1 by omega] at this
  have hL := hlen (2 * m) (fun u d => (d + 1, segSum (oAscEAsc m) u (u + d)))
  have : 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) := Nat.mul_assoc 2 m (2 * m + 1)
  omega

theorem staircase_jacobian_zero_B_eq_2A (h A B : Nat) :
    (2 : Int) * ((A : Int) * (3 * (h : Int) + 2) + 2 * (B : Int)) -
    (3 : Int) * ((A : Int) * (2 * (h : Int)) + 2 * (B : Int)) =
    2 * (2 * (A : Int) - (B : Int)) := by
  grind


end E34OddEvenOverlap

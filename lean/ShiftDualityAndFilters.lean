import OEUpper
import Layouts
import FixedParity
import FiveThreeUpperEndToEnd
import TwoAxisAndAffineViews
import CurvedShapeReduction
import StaircaseJacobianCollapse

/-!
# Shift Duality (`v` vs `v + 1` vs `v + 2`), Dual-`5:3` Unconditional `< 7/16` Ceiling,
# `O‖E` Parity-Role Swap, Boundary-Swap Staircase Transfer, & `BreakHit` Odd-`A_eff` Filter

Pure Init-only Core Lean 4 (`v4.37.0`) formalization directly on `E34OE.distinctSumCount`,
`E34TwoAxis.affineDistinctCount`, `E34CurvedReduction.parityDefect`, and
`E34StairJac.IsDescE2OFlat` (ZERO Mathlib, ZERO `Real`, ZERO `AnalyticBridge`,
ZERO `FloorBridge`, ZERO `sorry`, ZERO `native_decide`, ZERO custom `axiom`).

## Main Theorems (`E34ShiftDuality`)

1. **Dual-`5:3` (`v + 1`) Unconditional Ceiling & Parity-Role Duality:**
   - `DualFiveThree`, `DualFiveThreeZero`, `DualFiveThreeOne`: `FixedParity` of the shifted
     `v + 1` walk (`(rangeSum π 0 k + k) % 2`), corresponding to the third non-trivial character
     of the Klein four-group `(P_v(k) mod 2, k mod 2)`.
   - `dual_five_three_vplus1_below_7_16`: for EVERY `DualFiveThree` permutation `π ∈ S_n`,
     `10^7 * affineDistinctCount 1 1 n π ≤ 4358500 * n² + C * n` (`< 7/16 n²`), proved by
     appending `1` to `π + 1` on `S_{n+1}` and invoking `E34FiveThreeUpper.five_three_upper_bound`.
   - `dual_five_three_exact_parity_involution`: exact Klein-4 parity involution between `v` and
     `v + 1`, showing that shifting `v ↦ v + 1` swaps the frozen-parity block (`E ↔ O`) on any
     `E ‖ O` or `O ‖ E` permutation and equates `DualFiveThree` with `FixedParity` of `v + 1`.
   - `eo_shift_parity_role_swap` & `pairSum_shift_inv_pure_overlap`: exact algebraic proof on
     flat-paired `O ‖ E` designs (such as `523` with pair sums `(n, n + 2)`) that pure `O`-only
     and `E`-only runs are invariant up to shift while even-sum cross-runs flip parity-controlling
     endpoint between `O` and `E` under `v ↔ v + 1`.
   - `dualBalancedPerm_isPerm`, `dualBalancedPerm_is_dualFiveThreeZero`,
     `dualBalancedPerm_evades_parityDefect`: explicit `(O,O,O,E,E,O,E,E)^m` family in
     `DualFiveThreeZero` whose `v`-walk is 50/50 balanced with maximal
     `parityDefect (8*m) c = 2*m = n/4` for BOTH `c = 0, 1` (confirming that
     `CurvedShapeReduction.parityDefect` in `v` misses pure `DualFiveThree`).

2. **Exact Deletion-Shift Decomposition, Boundary-Swap `v+1`/`v+2` Staircase Transfer,
   & `E_lo` Pair-Flip Resonance Break:**
   - `delete_one_run_decomposition`: deleting `1` at its unique position `p` from any
     `IsPerm (n + 1) π` produces `IsPerm n π'` whose `v + 1` runs split verbatim into:
     (a) left runs (`j ≤ p`) equal to `v`-runs of `π`,
     (b) right runs (`p ≤ i`) equal to `v`-runs of `π`,
     (c) crossing runs (`i < p < j`) shifted by exact `-1`.
   - `delete_one_endpoint_zero_loss` & `delete_two_endpoints_zero_loss`: zero crossing runs
     when `π(n) = 1` (or `π(0) = 2, π(n+1) = 1`), giving `O(n)`-loss transfer into `v + 1`/`v + 2`.
   - `descE2OFlat_vplus1_vplus2_transfer`: for EVERY `E34StairJac.IsDescE2OFlat h π` (including
     `best1`, `t4_g8`, `t4_g24` at `58845341/165888000 = 0.3547293…`), swapping at most two
     same-sum pairs to the boundaries and deleting `{1}` / `{1, 2}` yields:
     (a) an explicit `DualFiveThreeZero` (`O_2 ‖ E_flat`) permutation `π₁ ∈ S_{8h-1}` with
         `distinctSumCount (8*h) π ≤ affineDistinctCount 1 1 (8*h - 1) π₁ + 3 * (8*h)`, and
     (b) an explicit boundary-shifted permutation `π₂ ∈ S_{8h-2}` with
         `distinctSumCount (8*h) π ≤ affineDistinctCount 1 2 (8*h - 2) π₂ + 6 * (8*h)` —
     proving that `v`, `v + 1`, and `v + 2` share the same `≥ 0.3547293` staircase asymptotics!
   - `vplus2_ascending_eLo_breaks_GH_resonance`: flipping `E_lo` pairs in `E_2 ‖ O_flat` from
     descending `(4h-2-4r, 4+4r)` to ascending `(4+4r, 4h-2-4r)` shifts `E_lo_odd`'s slope by
     `+8A`, breaking `LO_oe` (`det = 16A`) and `LH_oe` (`det = 24A`) out of `G_H` at `B = 2A`,
     while leaving the `E_hi_even : O_flat_even` (`3H : 2H`) collapse intact.

3. **`BreakHit` Selective Odd-`A_eff` Filter Theorem:**
   - `breakHitId_isPerm`, `breakHitId_prefix_identity`, `breakHitId_evenLen_eq_shifted_id`,
     `breakHitId_oddLen_parity_split`, `breakHitId_selective_odd_A_filter`: exact closed-form
     analysis of `q2_ind_break-hit` on `idPerm` (`[1, 4, 3, 6, 5, ..., 2m-1, 2]`), proving
     off-tail even-length invariance to `A·v + (B + A)` and odd-length `±A` parity-dependent
     splitting (flipping mod-2 parity whenever `A` is odd, while `I = 0` identically whenever
     `A` is even and `B` is odd).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace E34ShiftDuality

open E34OE E34TwoAxis E34CurvedReduction E34FiveThreeUpper

/-! ## Section 0: Affine Prefix/Run Helpers & `E34StairJac` Interop -/

/-- Prefix sum of the affine reading `A * π(i) + B` on `[0, k)`. -/
def affinePrefixSum (A B : Nat) (π : Nat → Nat) (k : Nat) : Nat :=
  rangeSum (affineSeq A B π) 0 k

/-- Consecutive run sum of `A * π(t) + B` on `[i, j)` (`len = j - i`). -/
def affineRunSum (A B : Nat) (π : Nat → Nat) (i j : Nat) : Nat :=
  rangeSum (affineSeq A B π) i (j - i)

theorem affinePrefixSum_eq (A B : Nat) (π : Nat → Nat) (k : Nat) :
    affinePrefixSum A B π k = A * rangeSum π 0 k + B * k := by
  unfold affinePrefixSum
  exact affine_rangeSum A B π 0 k

theorem affinePrefixSum_vplus1 (π : Nat → Nat) (k : Nat) :
    affinePrefixSum 1 1 π k = rangeSum π 0 k + k := by
  rw [affinePrefixSum_eq]
  omega

theorem affineRunSum_eq_rangeSum (A B : Nat) (π : Nat → Nat) (i len : Nat) :
    affineRunSum A B π i (i + len) = rangeSum (affineSeq A B π) i len := by
  unfold affineRunSum
  rw [Nat.add_sub_cancel_left]

theorem affineRunSum_add_prefix (A B : Nat) (π : Nat → Nat) (i j : Nat) (hij : i ≤ j) :
    affinePrefixSum A B π j = affinePrefixSum A B π i + affineRunSum A B π i j := by
  unfold affinePrefixSum affineRunSum
  have h := rangeSum_add (affineSeq A B π) 0 i (j - i)
  have e1 : i + (j - i) = j := by omega
  have e2 : 0 + i = i := by omega
  rw [e1, e2] at h
  exact h

theorem rangeSum_congr (f g : Nat → Nat) (u : Nat) :
    ∀ k, (∀ t, t < k → f (u + t) = g (u + t)) → rangeSum f u k = rangeSum g u k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [rangeSum]
    rw [rangeSum_congr f g u k (fun t ht => h t (by omega)), h k (by omega)]

theorem rangeSum_shift (f g : Nat → Nat) (u v : Nat) :
    ∀ k, (∀ t, t < k → f (u + t) = g (v + t)) → rangeSum f u k = rangeSum g v k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [rangeSum]
    rw [rangeSum_shift f g u v k (fun t ht => h t (by omega)), h k (by omega)]

theorem rangeSum_sub_prefix (σ : Nat → Nat) (i j : Nat) (hij : i ≤ j) :
    rangeSum σ 0 j = rangeSum σ 0 i + rangeSum σ i (j - i) := by
  have h := rangeSum_add σ 0 i (j - i)
  have e1 : i + (j - i) = j := by omega
  have e2 : 0 + i = i := by omega
  rw [e1, e2] at h
  exact h

theorem oddPos_congr (f g : Nat → Nat) :
    ∀ k, (∀ i, i < k → f i % 2 = g i % 2) → oddPos f k = oddPos g k
  | 0, _ => rfl
  | k + 1, h => by
    rw [oddPos_succ, oddPos_succ, oddPos_congr f g k (fun i hi => h i (by omega)), h k (by omega)]

/-- Surjectivity follows automatically from bounds + injectivity on `0..n-1` (`E34StairJac.IsPerm → E34OE.IsPerm`). -/
theorem oe_isPerm_of_stairJac {n : Nat} {π : Nat → Nat} (hp : E34StairJac.IsPerm n π) :
    IsPerm n π := by
  refine ⟨hp.1, hp.2, fun y hy1 hy2 => ?_⟩
  have hnd_pi : ((List.range n).map π).Nodup :=
    nodup_map_on π (List.range n) List.nodup_range (fun a ha b hb hab =>
      hp.2 a b (List.mem_range.mp ha) (List.mem_range.mp hb) hab)
  have hsub : ∀ x ∈ (List.range n).map π, x ∈ (List.range n).map (· + 1) := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    have hb := hp.1 i (List.mem_range.mp hi)
    exact List.mem_map.mpr ⟨π i - 1, List.mem_range.mpr (by omega), by omega⟩
  have hy_mem : y ∈ (List.range n).map (· + 1) :=
    List.mem_map.mpr ⟨y - 1, List.mem_range.mpr (by omega), by omega⟩
  have hy_in_pi : y ∈ (List.range n).map π :=
    Classical.byContradiction fun hny => by
      have hsub_er : ∀ x ∈ (List.range n).map π, x ∈ ((List.range n).map (· + 1)).erase y := by
        intro x hx
        exact E34OE.mem_erase_of_ne (hsub x hx) (fun heq => hny (heq ▸ hx))
      have hle := E34OE.length_le_of_nodup_subset hnd_pi hsub_er
      have her := E34OE.length_erase_lt hy_mem
      simp only [List.length_map, List.length_range] at hle her
      omega
  rcases List.mem_map.mp hy_in_pi with ⟨i, hi, hpi⟩
  exact ⟨i, List.mem_range.mp hi, hpi⟩

/-- Generic `O(n)` transfer bound: if every run `(i, j)` of `σ₁` on `[0, n₁]` with neither endpoint
    in `bad` matches a shifted run `(i - off, j - off)` of `σ₂` on `[0, n₂]`, then
    `distinctSumCount n₁ σ₁ ≤ distinctSumCount n₂ σ₂ + bad.length * n₁`. -/
theorem distinctSumCount_le_of_agree_except_bad
    (n₁ n₂ off : Nat) (σ₁ σ₂ : Nat → Nat) (bad : List Nat)
    (hbad_le : ∀ b ∈ bad, b ≤ n₁)
    (hagree : ∀ i j, i < j → j ≤ n₁ → i ∉ bad → j ∉ bad →
      off ≤ i ∧ j - off ≤ n₂ ∧ rangeSum σ₁ i (j - i) = rangeSum σ₂ (i - off) (j - i)) :
    distinctSumCount n₁ σ₁ ≤ distinctSumCount n₂ σ₂ + bad.length * n₁ := by
  let badSumsFor (b : Nat) : List Nat :=
    ((List.range b).map fun i => rangeSum σ₁ i (b - i)) ++
    ((List.range (n₁ - b)).map fun t => rangeSum σ₁ b (t + 1))
  have hbad_len : ∀ b, b ≤ n₁ → (badSumsFor b).length = n₁ := by
    intro b hb
    dsimp [badSumsFor]
    rw [List.length_append, List.length_map, List.length_map, List.length_range, List.length_range]
    omega
  let badSums : List Nat := bad.flatMap badSumsFor
  have hbadSums_len : badSums.length ≤ bad.length * n₁ := by
    have hgen : ∀ (L : List Nat), (∀ b ∈ L, b ≤ n₁) → (L.flatMap badSumsFor).length = L.length * n₁ := by
      intro L hL
      induction L with
      | nil => simp
      | cons b bs ih =>
        rw [List.flatMap_cons, List.length_append, hbad_len b (hL b List.mem_cons_self),
          ih (fun x hx => hL x (List.mem_cons_of_mem b hx)), List.length_cons, Nat.succ_mul]
        omega
    rw [hgen bad hbad_le]
    exact Nat.le_refl _
  let cover : List Nat := (allConsecSums n₂ σ₂).eraseDups ++ badSums
  have hsub : ∀ s ∈ (allConsecSums n₁ σ₁).eraseDups, s ∈ cover := by
    intro s hs
    have hs' := List.mem_eraseDups.mp hs
    obtain ⟨u, d, hu, hd, rfl⟩ := E34OE.mem_all n₁ σ₁ s hs'
    let j := u + d + 1
    have hseg : segSum σ₁ u (u + d) = rangeSum σ₁ u (j - u) := rfl
    rw [hseg]
    by_cases hu_bad : u ∈ bad
    · refine List.mem_append.mpr (Or.inr ?_)
      refine List.mem_flatMap.mpr ⟨u, hu_bad, ?_⟩
      refine List.mem_append.mpr (Or.inr ?_)
      refine List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), ?_⟩
      congr 1; omega
    · by_cases hj_bad : j ∈ bad
      · refine List.mem_append.mpr (Or.inr ?_)
        refine List.mem_flatMap.mpr ⟨j, hj_bad, ?_⟩
        refine List.mem_append.mpr (Or.inl ?_)
        exact List.mem_map.mpr ⟨u, List.mem_range.mpr (by omega), rfl⟩
      · obtain ⟨hoff, hj2, heq⟩ := hagree u j (by omega) (by omega) hu_bad hj_bad
        refine List.mem_append.mpr (Or.inl ?_)
        rw [List.mem_eraseDups]
        simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]
        refine ⟨u - off, by omega, d, by omega, ?_⟩
        unfold segSum
        rw [heq]
        congr 1; omega
  have hle := E34OE.length_le_of_nodup_subset (E34OE.nodup_eraseDups _) hsub
  have hcov : cover.length = distinctSumCount n₂ σ₂ + badSums.length := by
    dsimp [cover, distinctSumCount]
    exact List.length_append
  unfold distinctSumCount at hcov ⊢
  omega

/-! ## Section 1: Dual-`5:3` (`v + 1`) Unconditional Ceiling & Parity-Role Duality -/

/-- Dual-`5:3` (`FixedParity` of the `v + 1` walk) for minor parity class `c < 2`:
    every odd entry `π(i)` sits where the `v + 1` prefix sum `P_v(i) + i` has parity `1 - c`. -/
def DualFiveThree (n c : Nat) (π : Nat → Nat) : Prop :=
  ∀ i, i < n → π i % 2 = 1 → (rangeSum π 0 i + i) % 2 = 1 - c

/-- Dual-`5:3` with fixed `P_{v+1}` parity `0` (minor class `c = 1`), e.g. `O ‖ E`, `E ‖ O` (`|E|` even), `(O|EE)*`. -/
def DualFiveThreeZero (n : Nat) (π : Nat → Nat) : Prop :=
  ∀ i, i < n → π i % 2 = 1 → (rangeSum π 0 i + i) % 2 = 0

/-- Dual-`5:3` with fixed `P_{v+1}` parity `1` (minor class `c = 0`), e.g. `E ‖ O` (`|E|` odd). -/
def DualFiveThreeOne (n : Nat) (π : Nat → Nat) : Prop :=
  ∀ i, i < n → π i % 2 = 1 → (rangeSum π 0 i + i) % 2 = 1

theorem dualFiveThreeZero_iff (n : Nat) (π : Nat → Nat) :
    DualFiveThreeZero n π ↔ DualFiveThree n 1 π := by
  rfl

theorem dualFiveThreeOne_iff (n : Nat) (π : Nat → Nat) :
    DualFiveThreeOne n π ↔ DualFiveThree n 0 π := by
  rfl

/-- Append `1` at index `n` after shifting `π(i) ↦ π(i) + 1`: maps `S_n` (in `v + 1`) into `S_{n+1}` (in `v`). -/
def appendOneShift (n : Nat) (π : Nat → Nat) (i : Nat) : Nat :=
  if i < n then π i + 1 else 1

theorem appendOneShift_isPerm (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    IsPerm (n + 1) (appendOneShift n π) := by
  refine ⟨fun i hi => ?_, fun i j hi hj heq => ?_, fun y hy1 hy2 => ?_⟩
  · unfold appendOneShift
    by_cases h : i < n
    · simp only [h, ↓reduceIte]; have := hp.1 i h; omega
    · simp only [h, ↓reduceIte]; omega
  · unfold appendOneShift at heq
    by_cases hi' : i < n <;> by_cases hj' : j < n
    · simp only [hi', hj', ↓reduceIte] at heq
      exact hp.2.1 i j hi' hj' (by omega)
    · simp only [hi', hj', ↓reduceIte] at heq
      have := hp.1 i hi'; omega
    · simp only [hi', hj', ↓reduceIte] at heq
      have := hp.1 j hj'; omega
    · omega
  · by_cases hy : y = 1
    · subst hy
      refine ⟨n, by omega, ?_⟩
      unfold appendOneShift; simp
    · obtain ⟨k, hk, hpk⟩ := hp.2.2 (y - 1) (by omega) (by omega)
      refine ⟨k, by omega, ?_⟩
      unfold appendOneShift
      simp only [hk, ↓reduceIte]; omega

theorem affineDistinctCount_vplus1_le_appendOneShift (n : Nat) (π : Nat → Nat) :
    affineDistinctCount 1 1 n π ≤ distinctSumCount (n + 1) (appendOneShift n π) := by
  unfold affineDistinctCount distinctSumCount
  apply E34OE.length_le_of_nodup_subset (E34OE.nodup_eraseDups _)
  intro s hs
  rw [List.mem_eraseDups] at hs ⊢
  obtain ⟨u, d, hu, hd, rfl⟩ := E34OE.mem_all n (affineSeq 1 1 π) s hs
  simp only [allConsecSums, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨u, by omega, d, by omega, ?_⟩
  unfold segSum
  have e : u + d + 1 - u = d + 1 := by omega
  rw [e]
  exact rangeSum_congr (appendOneShift n π) (affineSeq 1 1 π) u (d + 1) (fun t ht => by
    unfold appendOneShift affineSeq
    simp only [show u + t < n by omega, ↓reduceIte]
    omega)

theorem appendOneShift_fixedParity (n c : Nat) (π : Nat → Nat)
    (hdual : DualFiveThree n c π) :
    ∀ i, i < n + 1 → appendOneShift n π i % 2 = 0 → oddPos (appendOneShift n π) i % 2 = 1 - c := by
  intro i hi hev
  have hin : i < n := by
    by_cases h : i < n
    · exact h
    · unfold appendOneShift at hev
      simp only [h, ↓reduceIte] at hev
      omega
  have hpi_odd : π i % 2 = 1 := by
    unfold appendOneShift at hev
    simp only [hin, ↓reduceIte] at hev
    omega
  have hpar := pre_parity_gen (appendOneShift n π) i
  have hsum : rangeSum (appendOneShift n π) 0 i = rangeSum π 0 i + i := by
    have h1 : rangeSum (appendOneShift n π) 0 i = rangeSum (affineSeq 1 1 π) 0 i :=
      rangeSum_congr (appendOneShift n π) (affineSeq 1 1 π) 0 i (fun t ht => by
        unfold appendOneShift affineSeq
        simp only [show 0 + t < n by omega, ↓reduceIte]
        omega)
    rw [h1, affine_rangeSum]
    omega
  have hd := hdual i hin hpi_odd
  omega

/-- **Unconditional Dual-`5:3` (`v + 1`) Ceiling Strictly Below `7/16` (`0.43585 < 0.4375`):**
    There exists an explicit constant `C` such that for EVERY `n : Nat`, `c < 2`, and EVERY
    permutation `π ∈ S_n` satisfying `DualFiveThree n c π`,
      `10000000 * affineDistinctCount 1 1 n π ≤ 4358500 * n² + C * n`. -/
theorem dual_five_three_vplus1_below_7_16 :
    ∃ C : Nat, ∀ (n c : Nat) (π : Nat → Nat),
      IsPerm n π → c < 2 → DualFiveThree n c π →
      10000000 * affineDistinctCount 1 1 n π ≤ 4358500 * (n * n) + C * n := by
  obtain ⟨C0, h53⟩ := E34FiveThreeUpper.five_three_upper_bound
  refine ⟨3 * 4358500 + 2 * C0, fun n c π hp hc hdual => ?_⟩
  cases n with
  | zero =>
    have hz : affineDistinctCount 1 1 0 π = 0 := by
      simp [affineDistinctCount, distinctSumCount, allConsecSums]
    rw [hz]; simp
  | succ m =>
    have hle := affineDistinctCount_vplus1_le_appendOneShift (m + 1) π
    have hbd := h53 (m + 1 + 1) c (appendOneShift (m + 1) π)
      (appendOneShift_isPerm (m + 1) π hp) hc (appendOneShift_fixedParity (m + 1) c π hdual)
    have hsq : (m + 1 + 1) * (m + 1 + 1) ≤ (m + 1) * (m + 1) + 3 * (m + 1) := by
      have h1 : (m + 1 + 1) * (m + 1 + 1) = (m + 1) * (m + 1) + 2 * (m + 1) + 1 := by grind
      omega
    have hlin : C0 * (m + 1 + 1) ≤ (2 * C0) * (m + 1) := by
      have h1 : (2 * C0) * (m + 1) = C0 * (2 * m + 2) := by grind
      have h2 : m + 1 + 1 ≤ 2 * m + 2 := by omega
      have h3 := Nat.mul_le_mul_left C0 h2
      omega
    have hmul := Nat.mul_le_mul_left 4358500 hsq
    have hdist : 4358500 * ((m + 1) * (m + 1) + 3 * (m + 1)) =
        4358500 * ((m + 1) * (m + 1)) + (3 * 4358500) * (m + 1) := by grind
    have hdist2 : (3 * 4358500 + 2 * C0) * (m + 1) =
        (3 * 4358500) * (m + 1) + (2 * C0) * (m + 1) := by grind
    omega

theorem dual_five_three_zero_vplus1_below_7_16 :
    ∃ C : Nat, ∀ (n : Nat) (π : Nat → Nat),
      IsPerm n π → DualFiveThreeZero n π →
      10000000 * affineDistinctCount 1 1 n π ≤ 4358500 * (n * n) + C * n := by
  obtain ⟨C, hC⟩ := dual_five_three_vplus1_below_7_16
  exact ⟨C, fun n π hp h0 => hC n 1 π hp (by omega) h0⟩

theorem dual_five_three_one_vplus1_below_7_16 :
    ∃ C : Nat, ∀ (n : Nat) (π : Nat → Nat),
      IsPerm n π → DualFiveThreeOne n π →
      10000000 * affineDistinctCount 1 1 n π ≤ 4358500 * (n * n) + C * n := by
  obtain ⟨C, hC⟩ := dual_five_three_vplus1_below_7_16
  exact ⟨C, fun n π hp h1 => hC n 0 π hp (by omega) h1⟩

/-- **Exact Klein-4 Parity Involution Between `v` and `v + 1`:**
    1. `affinePrefixSum 1 1 π k = rangeSum π 0 k + k`.
    2. Shifting `v ↦ v + 1` twice is an exact mod-2 involution on prefix sums.
    3. `DualFiveThree n c π` holds iff `affineSeq 1 1 π` satisfies `FixedParity` for class `c`.
    4. On any `E ‖ O` permutation (`E` on `[0, k)`, `O` on `[k, n)`), shifting `v ↦ v + 1` swaps
       the frozen-parity block from `E` (primal `5:3`, `c = 1`) to `O` (`DualFiveThree`, `c = 1 - k%2`).
    5. On any `O ‖ E` permutation (`O` on `[0, k)`, `E` on `[k, n)`), shifting `v ↦ v + 1` swaps
       the frozen-parity block from `E` (primal `5:3`, `c = 1 - k%2`) to `O` (`DualFiveThreeZero`). -/
theorem dual_five_three_exact_parity_involution (n : Nat) (π : Nat → Nat) :
    (∀ k, affinePrefixSum 1 1 π k = rangeSum π 0 k + k) ∧
    (∀ k, affinePrefixSum 1 1 (affineSeq 1 1 π) k % 2 = rangeSum π 0 k % 2) ∧
    (∀ c, DualFiveThree n c π ↔
      (∀ i, i < n → affineSeq 1 1 π i % 2 = 0 → oddPos (affineSeq 1 1 π) i % 2 = 1 - c)) ∧
    (∀ k, k ≤ n → (∀ i, i < k → π i % 2 = 0) → (∀ i, k ≤ i → i < n → π i % 2 = 1) →
      (∀ i, i < n → π i % 2 = 0 → oddPos π i % 2 = 0) ∧ DualFiveThree n (1 - k % 2) π) ∧
    (∀ k, k ≤ n → (∀ i, i < k → π i % 2 = 1) → (∀ i, k ≤ i → i < n → π i % 2 = 0) →
      (∀ i, i < n → π i % 2 = 0 → oddPos π i % 2 = k % 2) ∧ DualFiveThreeZero n π) := by
  refine ⟨fun k => affinePrefixSum_vplus1 π k, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [affinePrefixSum_vplus1, affine_rangeSum]
    omega
  · intro c
    constructor
    · intro hdual i hi hev
      have hpar := pre_parity_gen (affineSeq 1 1 π) i
      have hsum : rangeSum (affineSeq 1 1 π) 0 i = rangeSum π 0 i + i := affinePrefixSum_vplus1 π i
      have hodd : π i % 2 = 1 := by unfold affineSeq at hev; omega
      have hd := hdual i hi hodd
      omega
    · intro hfix i hi hodd
      have hev : affineSeq 1 1 π i % 2 = 0 := by unfold affineSeq; omega
      have hf := hfix i hi hev
      have hpar := pre_parity_gen (affineSeq 1 1 π) i
      have hsum : rangeSum (affineSeq 1 1 π) 0 i = rangeSum π 0 i + i := affinePrefixSum_vplus1 π i
      omega
  · intro k hk hE hO
    have hpreE : ∀ j, j ≤ k → rangeSum π 0 j % 2 = 0 := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        simp only [rangeSum, Nat.zero_add]
        have h1 := ih (by omega)
        have h2 := hE j (by omega)
        omega
    have hpreEO : ∀ j, k ≤ j → j ≤ n → (rangeSum π 0 j + j) % 2 = k % 2 := by
      intro j hkj hjn
      have hsplit := rangeSum_sub_prefix π k j hkj
      have hstep : ∀ t, k + t ≤ n → rangeSum π k t % 2 = t % 2 := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro ht
          simp only [rangeSum]
          have h1 := iht (by omega)
          have h2 := hO (k + t) (by omega) (by omega)
          omega
      have hk0 := hpreE k (Nat.le_refl k)
      have ht := hstep (j - k) (by omega)
      omega
    refine ⟨fun i hi hev => ?_, fun i hi hodd => ?_⟩
    · have hik : i < k := by
        by_cases h : i < k
        · exact h
        · have := hO i (by omega) hi; omega
      have hpar := pre_parity_gen π i
      have h0 := hpreE i (by omega)
      omega
    · have hki : k ≤ i := by
        by_cases h : k ≤ i
        · exact h
        · have := hE i (by omega); omega
      have h1 := hpreEO i hki (by omega)
      omega
  · intro k hk hO hE
    have hpre := E34OE.pre_parity n k π hO hE
    refine ⟨fun i hi hev => ?_, fun i hi hodd => ?_⟩
    · have hki : k ≤ i := by
        by_cases h : k ≤ i
        · exact h
        · have := hO i (by omega); omega
      have hpar := pre_parity_gen π i
      have hp := hpre i (by omega)
      have hmin : min i k = k := Nat.min_eq_right hki
      rw [hmin] at hp; omega
    · have hik : i < k := by
        by_cases h : i < k
        · exact h
        · have := hE i (by omega) hi; omega
      have hp := hpre i (by omega)
      have hmin : min i k = i := Nat.min_eq_left (by omega)
      rw [hmin] at hp; omega

/-- **Exact `O ‖ E` Cross-Run Parity-Role Swap Under `v ↔ v + 1`:**
    On any `O ‖ E` permutation (`O` on `[0, k)`, `E` on `[k, n)`):
    - In `v`, prefix parity oscillates on `O` and freezes on `E`; every cross-run `(i, j)`
      (`i < k ≤ j`) has even sum iff `i % 2 = k % 2` (independent of `j ∈ E`!).
    - In `v + 1`, prefix parity freezes on `O` and oscillates on `E`; every cross-run `(i, j)`
      has even sum iff `(j - k) % 2 = 0` (independent of `i ∈ O`!). -/
theorem eo_shift_parity_role_swap (n k : Nat) (π : Nat → Nat)
    (hk : k ≤ n) (hO : ∀ i, i < k → π i % 2 = 1) (hE : ∀ i, k ≤ i → i < n → π i % 2 = 0) :
    (∀ j, j ≤ n → rangeSum π 0 j % 2 = (min j k) % 2) ∧
    (∀ j, j ≤ n → affinePrefixSum 1 1 π j % 2 = (j - min j k) % 2) ∧
    (∀ i j, i < k → k ≤ j → j ≤ n →
      (rangeSum π i (j - i) % 2 = 0 ↔ i % 2 = k % 2) ∧
      (affineRunSum 1 1 π i j % 2 = 0 ↔ (j - k) % 2 = 0)) := by
  have hpre := E34OE.pre_parity n k π hO hE
  have hpre1 : ∀ j, j ≤ n → affinePrefixSum 1 1 π j % 2 = (j - min j k) % 2 := by
    intro j hj
    rw [affinePrefixSum_vplus1]
    have hp := hpre j hj
    by_cases hjk : j ≤ k
    · have hm : min j k = j := Nat.min_eq_left hjk
      rw [hm] at hp ⊢; omega
    · have hm : min j k = k := Nat.min_eq_right (by omega)
      rw [hm] at hp ⊢; omega
  refine ⟨hpre, hpre1, fun i j hi hkj hjn => ?_⟩
  constructor
  · have hsub := rangeSum_sub_prefix π i j (by omega)
    have pi_par := hpre i (by omega)
    have pj_par := hpre j hjn
    have hmi : min i k = i := Nat.min_eq_left (by omega)
    have hmj : min j k = k := Nat.min_eq_right hkj
    rw [hmi] at pi_par; rw [hmj] at pj_par
    omega
  · have hsub := affineRunSum_add_prefix 1 1 π i j (by omega)
    have pi_par := hpre1 i (by omega)
    have pj_par := hpre1 j hjn
    have hmi : min i k = i := Nat.min_eq_left (by omega)
    have hmj : min j k = k := Nat.min_eq_right hkj
    rw [hmi] at pi_par; rw [hmj] at pj_par
    omega

/-- **Flat `O ‖ E` Pair-Sum Shift Invariance on Pure Blocks & Cross-Run Spine Flip (`523` vs `flat_alive_b`):**
    On any flat-paired `O ‖ E` design on `n = 4h` where `O` (`[0, 2h)`) has constant pair sum `cO`
    (e.g. `4h`) and `E` (`[2h, 4h)`) has constant pair sum `cE` (e.g. `4h + 2`):
    1. In ANY shift `v + B`, pure `O`-only and `E`-only even-to-even runs scale linearly to
       `(s - r) * (cO + 2B)` and `(s - r) * (cE + 2B)` (invariant up to slope rescaling), and every
       pure-block run shifts purely by `+B * (j - i)`.
    2. For even-sum cross-runs `(i, j)` (`i < 2h ≤ j ≤ 4h`):
       - in `v` (`B = 0`), `i` MUST be even (pinned to the 1D linear spine `P_v(2r) = r * cO`) while
         `j` ranges freely over both `2h + 2s` and `2h + 2s + 1` (exposing `E`'s odd-index lanes);
       - in `v + 1` (`B = 1`), `j` MUST be even (pinned to the 1D linear spine
         `P_{v+1}(2h + 2s) = h*(cO+2) + s*(cE+2)`) while `i` ranges freely over both `2r` and `2r+1`
         (exposing `O`'s odd-index lanes). -/
theorem pairSum_shift_inv_pure_overlap (h cO cE : Nat) (π : Nat → Nat)
    (hO : ∀ i, i < 2 * h → π i % 2 = 1)
    (hE : ∀ i, 2 * h ≤ i → i < 4 * h → π i % 2 = 0)
    (hpO : ∀ r, r < h → π (2 * r) + π (2 * r + 1) = cO)
    (hpE : ∀ s, s < h → π (2 * h + 2 * s) + π (2 * h + 2 * s + 1) = cE) :
    (∀ B r, r ≤ h → affinePrefixSum 1 B π (2 * r) = r * (cO + 2 * B)) ∧
    (∀ B s, s ≤ h → affinePrefixSum 1 B π (2 * h + 2 * s) = h * (cO + 2 * B) + s * (cE + 2 * B)) ∧
    (∀ B r s, r ≤ s → s ≤ h →
      affineRunSum 1 B π (2 * r) (2 * s) = (s - r) * (cO + 2 * B) ∧
      affineRunSum 1 B π (2 * h + 2 * r) (2 * h + 2 * s) = (s - r) * (cE + 2 * B)) ∧
    (∀ B i j, i ≤ j → affineRunSum 1 B π i j = rangeSum π i (j - i) + B * (j - i)) ∧
    (∀ i j, i < 2 * h → 2 * h ≤ j → j ≤ 4 * h →
      (rangeSum π i (j - i) % 2 = 0 → i % 2 = 0 ∧ rangeSum π 0 i = (i / 2) * cO) ∧
      (affineRunSum 1 1 π i j % 2 = 0 →
        j % 2 = 0 ∧ affinePrefixSum 1 1 π j = h * (cO + 2) + ((j - 2 * h) / 2) * (cE + 2))) := by
  have hPO : ∀ B r, r ≤ h → affinePrefixSum 1 B π (2 * r) = r * (cO + 2 * B) := by
    intro B r hr
    induction r with
    | zero => simp [affinePrefixSum, rangeSum]
    | succ r ih =>
      have e : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
      unfold affinePrefixSum at ih ⊢
      rw [e]; simp only [rangeSum, Nat.zero_add, affineSeq]
      have h1 := ih (by omega)
      have h2 := hpO r (by omega)
      grind
  have hPE : ∀ B s, s ≤ h →
      affinePrefixSum 1 B π (2 * h + 2 * s) = h * (cO + 2 * B) + s * (cE + 2 * B) := by
    intro B s hs
    induction s with
    | zero => simpa [Nat.mul_zero, Nat.add_zero] using hPO B h (Nat.le_refl h)
    | succ s ih =>
      have e : 2 * h + 2 * (s + 1) = (2 * h + 2 * s + 1) + 1 := by omega
      unfold affinePrefixSum at ih ⊢
      rw [e]; simp only [rangeSum, Nat.zero_add, affineSeq]
      have h1 := ih (by omega)
      have h2 := hpE s (by omega)
      grind
  have hswap := eo_shift_parity_role_swap (4 * h) (2 * h) π (by omega) hO hE
  refine ⟨hPO, hPE, ?_, ?_, ?_⟩
  · intro B r s hrs hsh
    constructor
    · have h1 := affineRunSum_add_prefix 1 B π (2 * r) (2 * s) (by omega)
      rw [hPO B r (by omega), hPO B s hsh] at h1
      have hd : s * (cO + 2 * B) = r * (cO + 2 * B) + (s - r) * (cO + 2 * B) := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' hrs]
      omega
    · have h1 := affineRunSum_add_prefix 1 B π (2 * h + 2 * r) (2 * h + 2 * s) (by omega)
      rw [hPE B r (by omega), hPE B s hsh] at h1
      have hd : s * (cE + 2 * B) = r * (cE + 2 * B) + (s - r) * (cE + 2 * B) := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' hrs]
      omega
  · intro B i j _
    unfold affineRunSum
    rw [affine_rangeSum]; omega
  · intro i j hi hj1 hj2
    have ⟨hv, hv1⟩ := hswap.2.2 i j hi hj1 hj2
    constructor
    · intro hev
      have hi0 : i % 2 = 0 := by have := hv.mp hev; omega
      refine ⟨hi0, ?_⟩
      have hp0 := hPO 0 (i / 2) (by omega)
      rw [show 2 * (i / 2) = i by omega, affinePrefixSum_eq] at hp0
      simp only [Nat.mul_zero, Nat.add_zero, Nat.one_mul, Nat.zero_mul] at hp0
      exact hp0
    · intro hev
      have hj0 : j % 2 = 0 := by have := hv1.mp hev; omega
      refine ⟨hj0, ?_⟩
      have hp1 := hPE 1 ((j - 2 * h) / 2) (by omega)
      rwa [show 2 * h + 2 * ((j - 2 * h) / 2) = j by omega] at hp1

/-! ### Explicit `DualFiveThreeZero` Witness Evading `CurvedShapeReduction.parityDefect` (Reviewer 1B) -/

/-- Explicit `(O, O, O, E, E, O, E, E)^m` permutation on `S_{8m}`:
    strictly `DualFiveThreeZero` (zero defect in `v + 1`) yet exactly 50/50 balanced in `v`
    with `parityDefect (8*m) 0 = parityDefect (8*m) 1 = 2*m = n/4`. -/
def dualBalancedPerm (_m i : Nat) : Nat :=
  let q := i / 8
  match i % 8 with
  | 0 => 8 * q + 1
  | 1 => 8 * q + 3
  | 2 => 8 * q + 5
  | 3 => 8 * q + 2
  | 4 => 8 * q + 4
  | 5 => 8 * q + 7
  | 6 => 8 * q + 6
  | _ => 8 * q + 8

theorem dualBalancedPerm_isPerm (m : Nat) : IsPerm (8 * m) (dualBalancedPerm m) := by
  refine ⟨fun i hi => ?_, fun i j hi hj heq => ?_, fun y hy1 hy2 => ?_⟩
  · unfold dualBalancedPerm
    have hq : i / 8 < m := by omega
    have hr : i % 8 < 8 := Nat.mod_lt i (by omega)
    rcases (by omega : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨
                        i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7) with
      h | h | h | h | h | h | h | h <;> simp [h] <;> omega
  · unfold dualBalancedPerm at heq
    rcases (by omega : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨
                        i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7) with
      hi0 | hi0 | hi0 | hi0 | hi0 | hi0 | hi0 | hi0 <;>
    rcases (by omega : j % 8 = 0 ∨ j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 3 ∨
                        j % 8 = 4 ∨ j % 8 = 5 ∨ j % 8 = 6 ∨ j % 8 = 7) with
      hj0 | hj0 | hj0 | hj0 | hj0 | hj0 | hj0 | hj0 <;>
    simp [hi0, hj0] at heq <;> omega
  · let q := (y - 1) / 8
    let r := (y - 1) % 8
    have hq : q < m := by dsimp [q]; omega
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7) with
      hr | hr | hr | hr | hr | hr | hr | hr
    · refine ⟨8 * q, by omega, ?_⟩; unfold dualBalancedPerm; simp; omega
    · refine ⟨8 * q + 3, by omega, ?_⟩; unfold dualBalancedPerm; simp [show (8 * q + 3) / 8 = q by omega, show (8 * q + 3) % 8 = 3 by omega]; omega
    · refine ⟨8 * q + 1, by omega, ?_⟩; unfold dualBalancedPerm; simp [show (8 * q + 1) / 8 = q by omega, show (8 * q + 1) % 8 = 1 by omega]; omega
    · refine ⟨8 * q + 4, by omega, ?_⟩; unfold dualBalancedPerm; simp [show (8 * q + 4) / 8 = q by omega, show (8 * q + 4) % 8 = 4 by omega]; omega
    · refine ⟨8 * q + 2, by omega, ?_⟩; unfold dualBalancedPerm; simp [show (8 * q + 2) / 8 = q by omega, show (8 * q + 2) % 8 = 2 by omega]; omega
    · refine ⟨8 * q + 6, by omega, ?_⟩; unfold dualBalancedPerm; simp [show (8 * q + 6) / 8 = q by omega, show (8 * q + 6) % 8 = 6 by omega]; omega
    · refine ⟨8 * q + 5, by omega, ?_⟩; unfold dualBalancedPerm; simp [show (8 * q + 5) / 8 = q by omega, show (8 * q + 5) % 8 = 5 by omega]; omega
    · refine ⟨8 * q + 7, by omega, ?_⟩; unfold dualBalancedPerm; simp [show (8 * q + 7) / 8 = q by omega, show (8 * q + 7) % 8 = 7 by omega]; omega

private theorem dualBalancedPerm_val_mod2 (m i : Nat) :
    dualBalancedPerm m i % 2 =
      if i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 5 then 1 else 0 := by
  unfold dualBalancedPerm
  rcases (by omega : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨
                      i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7) with
    h | h | h | h | h | h | h | h <;> simp [h] <;> omega

private theorem dualBalancedPerm_prefix_mod2 (m k : Nat) :
    rangeSum (dualBalancedPerm m) 0 k % 2 =
      if k % 8 = 1 ∨ k % 8 = 3 ∨ k % 8 = 4 ∨ k % 8 = 5 then 1 else 0 := by
  induction k with
  | zero => simp [rangeSum]
  | succ k ih =>
    simp only [rangeSum, Nat.zero_add]
    have hv := dualBalancedPerm_val_mod2 m k
    rcases (by omega : k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨
                        k % 8 = 4 ∨ k % 8 = 5 ∨ k % 8 = 6 ∨ k % 8 = 7) with
      h | h | h | h | h | h | h | h
    all_goals
      have hs : (k + 1) % 8 = (k % 8 + 1) % 8 := by omega
      simp [h] at ih hv
      simp [hs, h]
      omega

theorem dualBalancedPerm_is_dualFiveThreeZero (m : Nat) :
    DualFiveThreeZero (8 * m) (dualBalancedPerm m) := by
  intro i _ hodd
  have hv := dualBalancedPerm_val_mod2 m i
  have hp := dualBalancedPerm_prefix_mod2 m i
  rcases (by omega : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨
                      i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7) with
    h | h | h | h | h | h | h | h <;> simp [h] at hv hp <;> omega

/-- **Reviewer 1B Formal Witness:** `dualBalancedPerm m ∈ S_{8m}` satisfies `DualFiveThreeZero`
    yet has maximal `v`-parity defect `parityDefect (8*m) 0 = parityDefect (8*m) 1 = 2*m = n/4`
    (50/50 balanced in `v`), proving formally that `CurvedShapeReduction.parityDefect` in `v`
    is blind to pure `DualFiveThree` permutations. -/
theorem dualBalancedPerm_evades_parityDefect (m : Nat) :
    parityDefect (8 * m) 0 (dualBalancedPerm m) = 2 * m ∧
    parityDefect (8 * m) 1 (dualBalancedPerm m) = 2 * m := by
  have hpd_succ : ∀ k c, parityDefect (k + 1) c (dualBalancedPerm m) =
      parityDefect k c (dualBalancedPerm m) +
        (if dualBalancedPerm m k % 2 = 0 ∧ rangeSum (dualBalancedPerm m) 0 k % 2 = c then 1 else 0) :=
    fun _ _ => rfl
  have hstep : ∀ c, c < 2 → ∀ q,
      parityDefect (8 * (q + 1)) c (dualBalancedPerm m) =
        parityDefect (8 * q) c (dualBalancedPerm m) + 2 := by
    intro c hc q
    rw [show 8 * (q + 1) = (8 * q + 7) + 1 by omega, hpd_succ,
        show 8 * q + 7 = (8 * q + 6) + 1 by omega, hpd_succ,
        show 8 * q + 6 = (8 * q + 5) + 1 by omega, hpd_succ,
        show 8 * q + 5 = (8 * q + 4) + 1 by omega, hpd_succ,
        show 8 * q + 4 = (8 * q + 3) + 1 by omega, hpd_succ,
        show 8 * q + 3 = (8 * q + 2) + 1 by omega, hpd_succ,
        show 8 * q + 2 = (8 * q + 1) + 1 by omega, hpd_succ,
        hpd_succ]
    have h0v := dualBalancedPerm_val_mod2 m (8 * q)
    have h1v := dualBalancedPerm_val_mod2 m (8 * q + 1)
    have h2v := dualBalancedPerm_val_mod2 m (8 * q + 2)
    have h3v := dualBalancedPerm_val_mod2 m (8 * q + 3)
    have h4v := dualBalancedPerm_val_mod2 m (8 * q + 4)
    have h5v := dualBalancedPerm_val_mod2 m (8 * q + 5)
    have h6v := dualBalancedPerm_val_mod2 m (8 * q + 6)
    have h7v := dualBalancedPerm_val_mod2 m (8 * q + 7)
    have h0p := dualBalancedPerm_prefix_mod2 m (8 * q)
    have h1p := dualBalancedPerm_prefix_mod2 m (8 * q + 1)
    have h2p := dualBalancedPerm_prefix_mod2 m (8 * q + 2)
    have h3p := dualBalancedPerm_prefix_mod2 m (8 * q + 3)
    have h4p := dualBalancedPerm_prefix_mod2 m (8 * q + 4)
    have h5p := dualBalancedPerm_prefix_mod2 m (8 * q + 5)
    have h6p := dualBalancedPerm_prefix_mod2 m (8 * q + 6)
    have h7p := dualBalancedPerm_prefix_mod2 m (8 * q + 7)
    have m0 : (8 * q) % 8 = 0 := by omega
    have m1 : (8 * q + 1) % 8 = 1 := by omega
    have m2 : (8 * q + 2) % 8 = 2 := by omega
    have m3 : (8 * q + 3) % 8 = 3 := by omega
    have m4 : (8 * q + 4) % 8 = 4 := by omega
    have m5 : (8 * q + 5) % 8 = 5 := by omega
    have m6 : (8 * q + 6) % 8 = 6 := by omega
    have m7 : (8 * q + 7) % 8 = 7 := by omega
    simp only [m0, m1, m2, m3, m4, m5, m6, m7] at h0v h1v h2v h3v h4v h5v h6v h7v h0p h1p h2p h3p h4p h5p h6p h7p
    rw [h0v, h1v, h2v, h3v, h4v, h5v, h6v, h7v, h0p, h1p, h2p, h3p, h4p, h5p, h6p, h7p]
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp <;> omega
  have hgen : ∀ c, c < 2 → ∀ q, parityDefect (8 * q) c (dualBalancedPerm m) = 2 * q := by
    intro c hc q
    induction q with
    | zero => simp [parityDefect, sumTo]
    | succ q ih => rw [hstep c hc q, ih]; omega
  exact ⟨hgen 0 (by omega) m, hgen 1 (by omega) m⟩

/-! ## Section 2: Exact Deletion-Shift Decomposition, Boundary-Swap `v+1`/`v+2` Transfer,
    & `E_lo` Pair-Flip Breaking `G_H` Collapse -/

/-- Delete position `p` from `π` and subtract `1` from every surviving entry. -/
def deleteAtShift (p : Nat) (π : Nat → Nat) (i : Nat) : Nat :=
  (if i < p then π i else π (i + 1)) - 1

/-- **Exact Deletion-Shift Run Decomposition (Reviewers 1A & 2.2a):**
    Deleting the entry `1` from any `IsPerm (n + 1) π` at its unique position `p < n + 1`
    produces `π' = deleteAtShift p π` with `IsPerm n π'` whose `v + 1` runs split verbatim into:
    - Left runs (`i < j ≤ p`): equal verbatim to `v`-runs of `π`;
    - Right runs (`p ≤ i < j ≤ n`): equal verbatim to `v`-runs of `π` shifted by `+1` in index;
    - Crossing runs (`i < p < j ≤ n`): equal to `v`-runs of `π` shifted by exact `-1`. -/
theorem delete_one_run_decomposition (n : Nat) (π : Nat → Nat) (hp : IsPerm (n + 1) π) :
    ∃ p, p < n + 1 ∧ π p = 1 ∧ (∀ q, q < n + 1 → π q = 1 → q = p) ∧
      IsPerm n (deleteAtShift p π) ∧
      (∀ i j, i ≤ j → j ≤ p →
        affineRunSum 1 1 (deleteAtShift p π) i j = rangeSum π i (j - i)) ∧
      (∀ i j, p ≤ i → i ≤ j → j ≤ n →
        affineRunSum 1 1 (deleteAtShift p π) i j = rangeSum π (i + 1) (j - i)) ∧
      (∀ i j, i < p → p < j → j ≤ n →
        affineRunSum 1 1 (deleteAtShift p π) i j + 1 = rangeSum π i (j + 1 - i)) := by
  obtain ⟨p, hp_lt, hpp⟩ := hp.2.2 1 (by omega) (by omega)
  have huniq : ∀ q, q < n + 1 → π q = 1 → q = p := fun q hq hq1 =>
    hp.2.1 q p hq hp_lt (hq1.trans hpp.symm)
  have hge2 : ∀ k, k < n + 1 → k ≠ p → 2 ≤ π k := by
    intro k hk hne
    have hb := hp.1 k hk
    have hne1 : π k ≠ 1 := fun h1 => hne (huniq k hk h1)
    omega
  have hperm' : IsPerm n (deleteAtShift p π) := by
    refine ⟨fun i hi => ?_, fun i j hi hj heq => ?_, fun y hy1 hy2 => ?_⟩
    · unfold deleteAtShift
      by_cases h : i < p
      · simp only [h, ↓reduceIte]
        have hb := hp.1 i (by omega)
        have h2 := hge2 i (by omega) (by omega)
        omega
      · simp only [h, ↓reduceIte]
        have hb := hp.1 (i + 1) (by omega)
        have h2 := hge2 (i + 1) (by omega) (by omega)
        omega
    · unfold deleteAtShift at heq
      by_cases hi' : i < p <;> by_cases hj' : j < p
      · simp only [hi', hj', ↓reduceIte] at heq
        have h1 := hge2 i (by omega) (by omega)
        have h2 := hge2 j (by omega) (by omega)
        exact hp.2.1 i j (by omega) (by omega) (by omega)
      · simp only [hi', hj', ↓reduceIte] at heq
        have h1 := hge2 i (by omega) (by omega)
        have h2 := hge2 (j + 1) (by omega) (by omega)
        have := hp.2.1 i (j + 1) (by omega) (by omega) (by omega); omega
      · simp only [hi', hj', ↓reduceIte] at heq
        have h1 := hge2 (i + 1) (by omega) (by omega)
        have h2 := hge2 j (by omega) (by omega)
        have := hp.2.1 (i + 1) j (by omega) (by omega) (by omega); omega
      · simp only [hi', hj', ↓reduceIte] at heq
        have h1 := hge2 (i + 1) (by omega) (by omega)
        have h2 := hge2 (j + 1) (by omega) (by omega)
        have := hp.2.1 (i + 1) (j + 1) (by omega) (by omega) (by omega); omega
    · obtain ⟨k, hk, hpk⟩ := hp.2.2 (y + 1) (by omega) (by omega)
      have hkne : k ≠ p := fun heq => by rw [heq, hpp] at hpk; omega
      by_cases hkp : k < p
      · refine ⟨k, by omega, ?_⟩
        unfold deleteAtShift; simp only [hkp, ↓reduceIte]; omega
      · refine ⟨k - 1, by omega, ?_⟩
        unfold deleteAtShift
        simp only [show ¬ k - 1 < p by omega, ↓reduceIte, show k - 1 + 1 = k by omega]; omega
  have hleft : ∀ i j, i ≤ j → j ≤ p →
      affineRunSum 1 1 (deleteAtShift p π) i j = rangeSum π i (j - i) := by
    intro i j hij hjp
    unfold affineRunSum
    exact rangeSum_congr (affineSeq 1 1 (deleteAtShift p π)) π i (j - i) (fun t ht => by
      unfold affineSeq deleteAtShift
      simp only [show i + t < p by omega, ↓reduceIte]
      have h2 := hge2 (i + t) (by omega) (by omega)
      omega)
  have hright : ∀ i j, p ≤ i → i ≤ j → j ≤ n →
      affineRunSum 1 1 (deleteAtShift p π) i j = rangeSum π (i + 1) (j - i) := by
    intro i j hpi hij hjn
    unfold affineRunSum
    exact rangeSum_shift (affineSeq 1 1 (deleteAtShift p π)) π i (i + 1) (j - i) (fun t ht => by
      unfold affineSeq deleteAtShift
      simp only [show ¬ i + t < p by omega, ↓reduceIte]
      have h2 := hge2 (i + t + 1) (by omega) (by omega)
      have e : i + 1 + t = i + t + 1 := by omega
      rw [e]; omega)
  have hcross : ∀ i j, i < p → p < j → j ≤ n →
      affineRunSum 1 1 (deleteAtShift p π) i j + 1 = rangeSum π i (j + 1 - i) := by
    intro i j hip hpj hjn
    have hsplit1 : affineRunSum 1 1 (deleteAtShift p π) i j =
        affineRunSum 1 1 (deleteAtShift p π) i p + affineRunSum 1 1 (deleteAtShift p π) p j := by
      unfold affineRunSum
      have h := rangeSum_add (affineSeq 1 1 (deleteAtShift p π)) i (p - i) (j - p)
      rw [show p - i + (j - p) = j - i by omega, show i + (p - i) = p by omega] at h
      exact h
    have hsplit2 : rangeSum π i (j + 1 - i) =
        rangeSum π i (p - i) + π p + rangeSum π (p + 1) (j - p) := by
      have ha := rangeSum_add π i (p - i) (j + 1 - p)
      rw [show p - i + (j + 1 - p) = j + 1 - i by omega, show i + (p - i) = p by omega] at ha
      have hb := rangeSum_add π p 1 (j - p)
      rw [show 1 + (j - p) = j + 1 - p by omega] at hb
      simp only [rangeSum, Nat.add_zero] at hb
      omega
    rw [hsplit1, hleft i p (by omega) (Nat.le_refl p), hright p j (Nat.le_refl p) (by omega) hjn,
        hsplit2, hpp]
    omega
  exact ⟨p, hp_lt, hpp, huniq, hperm', hleft, hright, hcross⟩

/-- **Exact Endpoint Corollary (`v → v + 1` Zero Crossing Loss):**
    When `π(n) = 1`, deleting `1` produces `π' ∈ S_n` with `S_v(n+1, π) ≤ S_{1,1}(n, π') + (n + 1)`. -/
theorem delete_one_endpoint_zero_loss (n : Nat) (π : Nat → Nat) (hp : IsPerm (n + 1) π)
    (hlast : π n = 1) :
    IsPerm n (deleteAtShift n π) ∧
    distinctSumCount (n + 1) π ≤ affineDistinctCount 1 1 n (deleteAtShift n π) + (n + 1) := by
  obtain ⟨p, _, _, huniq, hperm', hleft, _, _⟩ := delete_one_run_decomposition n π hp
  have hp_eq : p = n := (huniq n (by omega) hlast).symm
  rw [hp_eq] at hperm' hleft
  refine ⟨hperm', ?_⟩
  have htr := distinctSumCount_le_of_agree_except_bad (n + 1) n 0 π (affineSeq 1 1 (deleteAtShift n π))
    [n + 1] (by intro b hb; simp at hb; omega) (by
      intro i j hij hj hi_not hj_not
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_not hj_not
      refine ⟨by omega, by omega, ?_⟩
      simpa [affineRunSum] using (hleft i j (by omega) (by omega)).symm)
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.one_mul] at htr
  exact htr

/-- **Exact Two-Endpoint Corollary (`v → v + 2` Zero Crossing Loss):**
    When `π ∈ S_{n+2}` has `π(0) = 2` and `π(n+1) = 1`, `π''(i) = π(i + 1) - 2` satisfies
    `IsPerm n π''` and `S_v(n+2, π) ≤ S_{1,2}(n, π'') + 2 * (n + 2)`. -/
theorem delete_two_endpoints_zero_loss (n : Nat) (π : Nat → Nat) (hp : IsPerm (n + 2) π)
    (hfirst : π 0 = 2) (hlast : π (n + 1) = 1) :
    let π'' := fun i => π (i + 1) - 2
    IsPerm n π'' ∧
    distinctSumCount (n + 2) π ≤ affineDistinctCount 1 2 n π'' + 2 * (n + 2) := by
  intro π''
  have hge3 : ∀ i, i < n → 3 ≤ π (i + 1) := by
    intro i hi
    have hb := hp.1 (i + 1) (by omega)
    have hne1 : π (i + 1) ≠ 1 := fun h1 => by
      have := hp.2.1 (i + 1) (n + 1) (by omega) (by omega) (h1.trans hlast.symm); omega
    have hne2 : π (i + 1) ≠ 2 := fun h2 => by
      have := hp.2.1 (i + 1) 0 (by omega) (by omega) (h2.trans hfirst.symm); omega
    omega
  have hperm'' : IsPerm n π'' := by
    refine ⟨fun i hi => ?_, fun i j hi hj heq => ?_, fun y hy1 hy2 => ?_⟩
    · dsimp [π'']
      have hb := hp.1 (i + 1) (by omega)
      have h3 := hge3 i hi; omega
    · dsimp [π''] at heq
      have h3i := hge3 i hi; have h3j := hge3 j hj
      have := hp.2.1 (i + 1) (j + 1) (by omega) (by omega) (by omega); omega
    · obtain ⟨k, hk, hpk⟩ := hp.2.2 (y + 2) (by omega) (by omega)
      have hne0 : k ≠ 0 := fun h => by rw [h, hfirst] at hpk; omega
      have hnel : k ≠ n + 1 := fun h => by rw [h, hlast] at hpk; omega
      refine ⟨k - 1, by omega, ?_⟩
      dsimp [π'']; rw [show k - 1 + 1 = k by omega]; omega
  refine ⟨hperm'', ?_⟩
  have htr := distinctSumCount_le_of_agree_except_bad (n + 2) n 1 π (affineSeq 1 2 π'')
    [0, n + 2] (by intro b hb; simp at hb; omega) (by
      intro i j hij hj hi_not hj_not
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_not hj_not
      refine ⟨by omega, by omega, ?_⟩
      exact rangeSum_shift π (affineSeq 1 2 π'') i (i - 1) (j - i) (fun t ht => by
        dsimp [affineSeq, π'']
        rw [show i - 1 + t + 1 = i + t by omega]
        have h3 := hge3 (i - 1 + t) (by omega)
        rw [show i - 1 + t + 1 = i + t by omega] at h3
        omega))
  simp only [List.length_cons, List.length_nil] at htr
  exact htr

/-! ### Universal `O(n)` Transfer of Every `IsDescE2OFlat` Staircase into `v + 1` (Dual-`5:3`) & `v + 2` -/

/-- Index bijection swapping pair `p` into slot `q` (with optional internal flip). -/
def swapPairIdx (p q : Nat) (flip : Bool) (i : Nat) : Nat :=
  if i = 2 * q then (if flip then 2 * p + 1 else 2 * p)
  else if i = 2 * q + 1 then (if flip then 2 * p else 2 * p + 1)
  else if i = 2 * p then 2 * q
  else if i = 2 * p + 1 then 2 * q + 1
  else i

private theorem swapPairIdx_lt (n p q : Nat) (flip : Bool)
    (hn : 2 * p + 1 < n) (hq : 2 * q + 1 < n) (i : Nat) (hi : i < n) :
    swapPairIdx p q flip i < n := by
  unfold swapPairIdx
  cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    split
    · omega
    · split
      · omega
      · split
        · omega
        · split <;> omega

private theorem swapPairIdx_left_inv (p q : Nat) (flip : Bool) (i : Nat) :
    swapPairIdx q p flip (swapPairIdx p q flip i) = i := by
  unfold swapPairIdx
  cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    repeat (first | omega | split)

private theorem swapPairIdx_inj (p q : Nat) (flip : Bool) (i j : Nat)
    (heq : swapPairIdx p q flip i = swapPairIdx p q flip j) : i = j := by
  have h := congrArg (swapPairIdx q p flip) heq
  rwa [swapPairIdx_left_inv, swapPairIdx_left_inv] at h

/-- Swap two pairs `(2*p, 2*p+1)` and `(2*q, 2*q+1)` of `π`, and orient the entry equal to `target`
    at the front (`putFirst = true`) or back (`putFirst = false`) of slot `q`. -/
def swapPairOrient (p q target : Nat) (putFirst : Bool) (π : Nat → Nat) (i : Nat) : Nat :=
  let a := π (2 * p)
  let b := π (2 * p + 1)
  let q0 := if putFirst then (if a = target then a else b) else (if a = target then b else a)
  let q1 := if putFirst then (if a = target then b else a) else (if a = target then a else b)
  if i = 2 * q then q0
  else if i = 2 * q + 1 then q1
  else if i = 2 * p then π (2 * q)
  else if i = 2 * p + 1 then π (2 * q + 1)
  else π i

private theorem swapPairOrient_eq_comp (p q target : Nat) (putFirst : Bool) (π : Nat → Nat) :
    ∃ flip : Bool, ∀ i, swapPairOrient p q target putFirst π i = π (swapPairIdx p q flip i) := by
  refine ⟨putFirst != decide (π (2 * p) = target), fun i => ?_⟩
  unfold swapPairOrient swapPairIdx
  by_cases h1 : i = 2 * q
  · simp only [h1, ↓reduceIte]
    cases putFirst <;> by_cases hta : π (2 * p) = target <;> simp [hta]
  · by_cases h2 : i = 2 * q + 1
    · have h2a : ¬ (2 * q + 1 = 2 * q) := by omega
      simp only [h2, h2a, ↓reduceIte]
      cases putFirst <;> by_cases hta : π (2 * p) = target <;> simp [hta]
    · by_cases h3 : i = 2 * p
      · have h3a : ¬ (2 * p = 2 * q) := by omega
        have h3b : ¬ (2 * p = 2 * q + 1) := by omega
        simp only [h3, h3a, h3b, ↓reduceIte]
      · by_cases h4 : i = 2 * p + 1
        · have h4a : ¬ (2 * p + 1 = 2 * q) := by omega
          have h4b : ¬ (2 * p + 1 = 2 * q + 1) := by omega
          have h4c : ¬ (2 * p + 1 = 2 * p) := by omega
          simp only [h4, h4a, h4b, h4c, ↓reduceIte]
        · simp only [h1, h2, h3, h4, ↓reduceIte]

private theorem swapPairOrient_isPerm (n p q target : Nat) (putFirst : Bool) (π : Nat → Nat)
    (hn : 2 * p + 1 < n) (hq : 2 * q + 1 < n) (hp : IsPerm n π) :
    IsPerm n (swapPairOrient p q target putFirst π) := by
  obtain ⟨flip, hcomp⟩ := swapPairOrient_eq_comp p q target putFirst π
  refine oe_isPerm_of_stairJac ⟨fun i hi => ?_, fun i j hi hj heq => ?_⟩
  · rw [hcomp i]
    exact hp.1 _ (swapPairIdx_lt n p q flip hn hq i hi)
  · rw [hcomp i, hcomp j] at heq
    have him := hp.2.1 _ _ (swapPairIdx_lt n p q flip hn hq i hi) (swapPairIdx_lt n p q flip hn hq j hj) heq
    exact swapPairIdx_inj p q flip i j him

private theorem swapPairOrient_prefix_eq (p q target : Nat) (putFirst : Bool) (π : Nat → Nat)
    (hsum : π (2 * p) + π (2 * p + 1) = π (2 * q) + π (2 * q + 1))
    (k : Nat) (hk1 : k ≠ 2 * p + 1) (hk2 : k ≠ 2 * q + 1) :
    rangeSum (swapPairOrient p q target putFirst π) 0 k = rangeSum π 0 k := by
  -- Induction in steps of 2 for even k, plus single step for odd k not equal to 2p+1, 2q+1
  have hpair_sum : ∀ r, swapPairOrient p q target putFirst π (2 * r) +
      swapPairOrient p q target putFirst π (2 * r + 1) = π (2 * r) + π (2 * r + 1) := by
    intro r
    unfold swapPairOrient
    by_cases hrq : r = q
    · subst hrq
      simp only [↓reduceIte, show ¬ (2 * r + 1 = 2 * r) by omega]
      cases putFirst <;> by_cases hta : π (2 * p) = target <;>
        simp only [hta, Bool.false_eq_true, ↓reduceIte] <;> omega
    · by_cases hrp : r = p
      · subst hrp
        simp only [show ¬ (2 * r = 2 * q) by omega, show ¬ (2 * r = 2 * q + 1) by omega,
                   show ¬ (2 * r + 1 = 2 * q) by omega, show ¬ (2 * r + 1 = 2 * q + 1) by omega,
                   show ¬ (2 * r + 1 = 2 * r) by omega, ↓reduceIte]
        omega
      · simp only [show ¬ (2 * r = 2 * q) by omega, show ¬ (2 * r = 2 * q + 1) by omega,
                   show ¬ (2 * r = 2 * p) by omega, show ¬ (2 * r = 2 * p + 1) by omega,
                   show ¬ (2 * r + 1 = 2 * q) by omega, show ¬ (2 * r + 1 = 2 * q + 1) by omega,
                   show ¬ (2 * r + 1 = 2 * p) by omega, show ¬ (2 * r + 1 = 2 * p + 1) by omega,
                   ↓reduceIte]
  have heven : ∀ r, rangeSum (swapPairOrient p q target putFirst π) 0 (2 * r) = rangeSum π 0 (2 * r) := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega]
      simp only [rangeSum, Nat.zero_add]
      have hp := hpair_sum r
      omega
  rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1'
  · rw [show k = 2 * (k / 2) by omega]; exact heven (k / 2)
  · rw [show k = 2 * (k / 2) + 1 by omega]
    simp only [rangeSum, Nat.zero_add, heven (k / 2)]
    have hneq : 2 * (k / 2) ≠ 2 * q ∧ 2 * (k / 2) ≠ 2 * q + 1 ∧
                2 * (k / 2) ≠ 2 * p ∧ 2 * (k / 2) ≠ 2 * p + 1 := by omega
    unfold swapPairOrient
    simp only [hneq.1, hneq.2.1, hneq.2.2.1, hneq.2.2.2, ↓reduceIte]

/-- **Universal `O(n)` Staircase Transfer from `v` to Dual-`5:3` `v + 1` and `v + 2` (Reviewers 1A & 1B):**
    For EVERY `h ≥ 1` and EVERY descending-pair `E_2 ‖ O_flat` staircase `H : E34StairJac.IsDescE2OFlat h π`
    (satisfied verbatim by `best1`, `t4_g8`, `t4_g24` [`0.3547293…`], and `t8_g12_pol` for every `m ≥ 1`):
    1. There exists `π₁ ∈ S_{8h-1}` satisfying `DualFiveThreeZero (8*h - 1) π₁` (`O_2 ‖ E_flat`) with
         `distinctSumCount (8*h) π ≤ affineDistinctCount 1 1 (8*h - 1) π₁ + 3 * (8*h)`.
    2. There exists `π₂ ∈ S_{8h-2}` (boundary-shifted `v + 2` staircase) with
         `distinctSumCount (8*h) π ≤ affineDistinctCount 1 2 (8*h - 2) π₂ + 6 * (8*h)`.
    Hence `v`, `v + 1`, and `v + 2` all attain the exact same `≥ 58845341/165888000 = 0.3547293…`
    asymptotic staircase lower bound (strictly above `49/144` and `75665/221184`). -/
theorem descE2OFlat_vplus1_vplus2_transfer {h : Nat} {π : Nat → Nat}
    (H : E34StairJac.IsDescE2OFlat h π) :
    (∃ π₁ : Nat → Nat, IsPerm (8 * h - 1) π₁ ∧ DualFiveThreeZero (8 * h - 1) π₁ ∧
      distinctSumCount (8 * h) π ≤ affineDistinctCount 1 1 (8 * h - 1) π₁ + 3 * (8 * h)) ∧
    (∃ π₂ : Nat → Nat, IsPerm (8 * h - 2) π₂ ∧
      distinctSumCount (8 * h) π ≤ affineDistinctCount 1 2 (8 * h - 2) π₂ + 6 * (8 * h)) := by
  have hh : 1 ≤ h := H.hpos
  have hperm : IsPerm (8 * h) π := oe_isPerm_of_stairJac H.perm
  have hE_even : ∀ i, i < 4 * h → π i % 2 = 0 := by
    intro i hi
    by_cases h1 : i < 2 * h
    · rcases Nat.mod_two_eq_zero_or_one i with h0 | h0
      · have := H.eLo_even (i / 2) (by omega); rw [show 2 * (i / 2) = i by omega] at this; omega
      · have := H.eLo_odd (i / 2) (by omega); rw [show 2 * (i / 2) + 1 = i by omega] at this; omega
    · rcases Nat.mod_two_eq_zero_or_one i with h0 | h0
      · have := H.eHi_even ((i - 2 * h) / 2) (by omega)
        rw [show 2 * h + 2 * ((i - 2 * h) / 2) = i by omega] at this; omega
      · have := H.eHi_odd ((i - 2 * h) / 2) (by omega)
        rw [show 2 * h + 2 * ((i - 2 * h) / 2) + 1 = i by omega] at this; omega
  have hO_odd : ∀ i, 4 * h ≤ i → i < 8 * h → π i % 2 = 1 :=
    E34StairJac.descE2OFlat_odd_block_is_odd H
  -- Locate entry 1 inside O_flat:
  obtain ⟨pos1, hpos1_lt, hpi_pos1⟩ := hperm.2.2 1 (by omega) (by omega)
  have hpos1_ge : 4 * h ≤ pos1 := by
    by_cases hlt : pos1 < 4 * h
    · have := hE_even pos1 hlt; omega
    · omega
  let p1 := pos1 / 2
  let qEnd := 4 * h - 1
  have hp1_pair : π (2 * p1) = 1 ∨ π (2 * p1 + 1) = 1 := by
    dsimp [p1]
    rcases Nat.mod_two_eq_zero_or_one pos1 with h0 | h0
    · left; rw [show 2 * (pos1 / 2) = pos1 by omega]; exact hpi_pos1
    · right; rw [show 2 * (pos1 / 2) + 1 = pos1 by omega]; exact hpi_pos1
  have hp1_sum : π (2 * p1) + π (2 * p1 + 1) = π (2 * qEnd) + π (2 * qEnd + 1) := by
    have h1 := H.oFlat_pair (p1 - 2 * h) (by dsimp [p1]; omega)
    have h2 := H.oFlat_pair (2 * h - 1) (by omega)
    rw [show 4 * h + 2 * (p1 - 2 * h) = 2 * p1 by dsimp [p1]; omega] at h1
    rw [show 4 * h + 2 * (2 * h - 1) = 2 * qEnd by dsimp [qEnd]; omega] at h2
    omega
  -- Step 1: swap pair p1 with last pair qEnd, putting 1 at index 8h - 1
  let τ1 := swapPairOrient p1 qEnd 1 false π
  have hτ1_perm : IsPerm (8 * h) τ1 :=
    swapPairOrient_isPerm (8 * h) p1 qEnd 1 false π (by dsimp [p1]; omega) (by dsimp [qEnd]; omega) hperm
  have hτ1_last : τ1 (8 * h - 1) = 1 := by
    dsimp [τ1]; unfold swapPairOrient
    simp only [show 8 * h - 1 = 2 * qEnd + 1 by dsimp [qEnd]; omega,
               show ¬ (2 * qEnd + 1 = 2 * qEnd) by omega, Bool.false_eq_true, ↓reduceIte]
    rcases hp1_pair with h | h
    · simp [h]
    · by_cases h' : π (2 * p1) = 1
      · simp [h']
      · simp [h', h]
  have hτ1_lo : ∀ i, i < 4 * h → τ1 i = π i := by
    intro i hi
    dsimp [τ1]; unfold swapPairOrient
    simp only [show ¬ (i = 2 * qEnd) by dsimp [qEnd]; omega,
               show ¬ (i = 2 * qEnd + 1) by dsimp [qEnd]; omega,
               show ¬ (i = 2 * p1) by dsimp [p1]; omega,
               show ¬ (i = 2 * p1 + 1) by dsimp [p1]; omega, ↓reduceIte]
  have hτ1_odd : ∀ i, 4 * h ≤ i → i < 8 * h → τ1 i % 2 = 1 := by
    intro i hi1 hi2
    obtain ⟨flip, hcomp⟩ := swapPairOrient_eq_comp p1 qEnd 1 false π
    change swapPairOrient p1 qEnd 1 false π i % 2 = 1
    rw [hcomp i]
    have hidx_ge : 4 * h ≤ swapPairIdx p1 qEnd flip i := by
      unfold swapPairIdx
      cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte]
      all_goals
        split
        · dsimp [p1]; omega
        · split
          · dsimp [p1]; omega
          · split
            · dsimp [qEnd]; omega
            · split
              · dsimp [qEnd]; omega
              · omega
    exact hO_odd _ hidx_ge (swapPairIdx_lt (8 * h) p1 qEnd flip (by dsimp [p1]; omega) (by dsimp [qEnd]; omega) i hi2)
  -- Build π₁ = deleteAtShift (8h - 1) τ1 on S_{8h - 1}:
  let π₁ := deleteAtShift (8 * h - 1) τ1
  have hdel1 := delete_one_endpoint_zero_loss (8 * h - 1) τ1
    (by rwa [show 8 * h - 1 + 1 = 8 * h by omega]) hτ1_last
  have hπ₁_perm : IsPerm (8 * h - 1) π₁ := hdel1.1
  have hπ₁_dual : DualFiveThreeZero (8 * h - 1) π₁ := by
    have hπ₁_O : ∀ i, i < 4 * h → π₁ i % 2 = 1 := by
      intro i hi
      dsimp [π₁, deleteAtShift]
      simp only [show i < 8 * h - 1 by omega, ↓reduceIte, hτ1_lo i hi]
      have hev := hE_even i hi
      have hpos := (hperm.1 i (by omega)).1
      omega
    have hπ₁_E : ∀ i, 4 * h ≤ i → i < 8 * h - 1 → π₁ i % 2 = 0 := by
      intro i hi1 hi2
      dsimp [π₁, deleteAtShift]
      simp only [show i < 8 * h - 1 by omega, ↓reduceIte]
      have ho := hτ1_odd i hi1 (by omega)
      have hpos := (hτ1_perm.1 i (by omega)).1
      omega
    exact ((dual_five_three_exact_parity_involution (8 * h - 1) π₁).2.2.2.2 (4 * h) (by omega)
      hπ₁_O hπ₁_E).2
  have hπ₁_bound : distinctSumCount (8 * h) π ≤ affineDistinctCount 1 1 (8 * h - 1) π₁ + 3 * (8 * h) := by
    have htr := distinctSumCount_le_of_agree_except_bad (8 * h) (8 * h - 1) 0 π (affineSeq 1 1 π₁)
      [2 * p1 + 1, 8 * h - 1, 8 * h] (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; dsimp [p1] at hb; omega) (by
        intro i j hij hj hi_not hj_not
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_not hj_not
        refine ⟨by omega, by omega, ?_⟩
        have hpi : rangeSum τ1 0 i = rangeSum π 0 i :=
          swapPairOrient_prefix_eq p1 qEnd 1 false π hp1_sum i (by omega) (by dsimp [qEnd]; omega)
        have hpj : rangeSum τ1 0 j = rangeSum π 0 j :=
          swapPairOrient_prefix_eq p1 qEnd 1 false π hp1_sum j (by omega) (by dsimp [qEnd]; omega)
        have hsub1 := rangeSum_sub_prefix π i j (by omega)
        have hsub2 := rangeSum_sub_prefix τ1 i j (by omega)
        have hτ1_eq : rangeSum π i (j - i) = rangeSum τ1 i (j - i) := by omega
        rw [hτ1_eq]
        exact rangeSum_congr τ1 (affineSeq 1 1 π₁) i (j - i) (fun t ht => by
          dsimp [affineSeq, π₁, deleteAtShift]
          simp only [show i + t < 8 * h - 1 by omega, ↓reduceIte]
          have hne : i + t ≠ 8 * h - 1 := by omega
          have hge2 : 2 ≤ τ1 (i + t) := by
            have hb := hτ1_perm.1 (i + t) (by omega)
            have hne1 : τ1 (i + t) ≠ 1 := fun h1 => hne (hτ1_perm.2.1 (i + t) (8 * h - 1) (by omega) (by omega) (h1.trans hτ1_last.symm))
            omega
          omega))
    simp only [List.length_cons, List.length_nil] at htr
    exact htr
  -- Step 2: swap pair (h - 1) = (2, 4h) with pair 0 in τ1, putting 2 at index 0 and keeping 1 at index 8h - 1!
  let p2 := h - 1
  have h2_at : τ1 (2 * p2) = 2 := by
    rw [hτ1_lo (2 * p2) (by dsimp [p2]; omega), H.eLo_even p2 (by dsimp [p2]; omega)]
    dsimp [p2]; omega
  have hp2_sum : τ1 (2 * p2) + τ1 (2 * p2 + 1) = τ1 (2 * 0) + τ1 (2 * 0 + 1) := by
    rw [hτ1_lo (2 * p2) (by dsimp [p2]; omega), hτ1_lo (2 * p2 + 1) (by dsimp [p2]; omega),
        hτ1_lo 0 (by omega), hτ1_lo 1 (by omega),
        H.eLo_even p2 (by dsimp [p2]; omega), H.eLo_odd p2 (by dsimp [p2]; omega),
        H.eLo_even 0 (by omega), H.eLo_odd 0 (by omega)]
    dsimp [p2]; omega
  let τ2 := swapPairOrient p2 0 2 true τ1
  have hτ2_perm : IsPerm (8 * h) τ2 :=
    swapPairOrient_isPerm (8 * h) p2 0 2 true τ1 (by dsimp [p2]; omega) (by omega) hτ1_perm
  have hτ2_first : τ2 0 = 2 := by
    dsimp [τ2]; unfold swapPairOrient
    simp [h2_at]
  have hτ2_last : τ2 (8 * h - 1) = 1 := by
    dsimp [τ2]; unfold swapPairOrient
    simp only [show ¬ (8 * h - 1 = 0) by omega, show ¬ (8 * h - 1 = 1) by omega,
               show ¬ (8 * h - 1 = 2 * p2) by dsimp [p2]; omega,
               show ¬ (8 * h - 1 = 2 * p2 + 1) by dsimp [p2]; omega, ↓reduceIte]
    exact hτ1_last
  let π₂ := fun i => τ2 (i + 1) - 2
  have hdel2 := delete_two_endpoints_zero_loss (8 * h - 2) τ2
    (by rwa [show 8 * h - 2 + 2 = 8 * h by omega]) hτ2_first
    (by rwa [show 8 * h - 2 + 1 = 8 * h - 1 by omega])
  have hπ₂_perm : IsPerm (8 * h - 2) π₂ := hdel2.1
  have hπ₂_bound : distinctSumCount (8 * h) π ≤ affineDistinctCount 1 2 (8 * h - 2) π₂ + 6 * (8 * h) := by
    have htr := distinctSumCount_le_of_agree_except_bad (8 * h) (8 * h - 2) 1 π (affineSeq 1 2 π₂)
      [0, 1, 2 * h - 1, 2 * p1 + 1, 8 * h - 1, 8 * h]
      (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; dsimp [p1] at hb; omega) (by
        intro i j hij hj hi_not hj_not
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_not hj_not
        refine ⟨by omega, by omega, ?_⟩
        have hpi1 : rangeSum τ1 0 i = rangeSum π 0 i :=
          swapPairOrient_prefix_eq p1 qEnd 1 false π hp1_sum i (by omega) (by dsimp [qEnd]; omega)
        have hpj1 : rangeSum τ1 0 j = rangeSum π 0 j :=
          swapPairOrient_prefix_eq p1 qEnd 1 false π hp1_sum j (by omega) (by dsimp [qEnd]; omega)
        have hpi2 : rangeSum τ2 0 i = rangeSum τ1 0 i :=
          swapPairOrient_prefix_eq p2 0 2 true τ1 hp2_sum i (by dsimp [p2]; omega) (by omega)
        have hpj2 : rangeSum τ2 0 j = rangeSum τ1 0 j :=
          swapPairOrient_prefix_eq p2 0 2 true τ1 hp2_sum j (by dsimp [p2]; omega) (by omega)
        have hsub0 := rangeSum_sub_prefix π i j (by omega)
        have hsub2 := rangeSum_sub_prefix τ2 i j (by omega)
        have hτ2_eq : rangeSum π i (j - i) = rangeSum τ2 i (j - i) := by omega
        rw [hτ2_eq]
        exact rangeSum_shift τ2 (affineSeq 1 2 π₂) i (i - 1) (j - i) (fun t ht => by
          dsimp [affineSeq, π₂]
          rw [show i - 1 + t + 1 = i + t by omega]
          have hge3 : 3 ≤ τ2 (i + t) := by
            have hb := hτ2_perm.1 (i + t) (by omega)
            have hne1 : τ2 (i + t) ≠ 1 := fun h1 => by
              have := hτ2_perm.2.1 (i + t) (8 * h - 1) (by omega) (by omega) (h1.trans hτ2_last.symm); omega
            have hne2 : τ2 (i + t) ≠ 2 := fun h2 => by
              have := hτ2_perm.2.1 (i + t) 0 (by omega) (by omega) (h2.trans hτ2_first.symm); omega
            omega
          omega))
    simp only [List.length_cons, List.length_nil] at htr
    exact htr
  exact ⟨⟨π₁, hπ₁_perm, hπ₁_dual, hπ₁_bound⟩, ⟨π₂, hπ₂_perm, hπ₂_bound⟩⟩

/-! ### Flipping `E_lo` Pair Orientation Breaks the `G_H` Collapse at `B = 2A` (`v + 2`) -/

/-- `E_2 ‖ O_flat` staircase with `E_lo` flipped to ascending-first `(4 + 4r, 4h - 2 - 4r)`. -/
structure IsAscLoE2OFlat (h : Nat) (π : Nat → Nat) : Prop where
  hpos : 1 ≤ h
  perm : IsPerm (8 * h) π
  eLo_even : ∀ r, r < h → π (2 * r) = 4 + 4 * r
  eLo_odd  : ∀ r, r < h → π (2 * r + 1) = 4 * h - 2 - 4 * r
  eHi_even : ∀ r, r < h → π (2 * h + 2 * r) = 8 * h - 2 - 4 * r
  eHi_odd  : ∀ r, r < h → π (2 * h + 2 * r + 1) = 4 * h + 4 + 4 * r
  oFlat_pair : ∀ r, r < 2 * h → π (4 * h + 2 * r) + π (4 * h + 2 * r + 1) = 8 * h

theorem ascLoE2OFlat_prefSum_eLo_even {h : Nat} {π : Nat → Nat} (H : IsAscLoE2OFlat h π)
    (A B : Nat) : ∀ r, r ≤ h → affinePrefixSum A B π (2 * r) = r * (A * (4 * h + 2) + 2 * B) := by
  intro r hr
  induction r with
  | zero => simp [affinePrefixSum, rangeSum]
  | succ r ih =>
    unfold affinePrefixSum at ih ⊢
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega]
    simp only [rangeSum, Nat.zero_add, affineSeq]
    rw [ih (by omega), H.eLo_even r (by omega), H.eLo_odd r (by omega)]
    have hh := H.hpos
    have hsum : 4 + 4 * r + (4 * h - 2 - 4 * r) = 4 * h + 2 := by omega
    grind

theorem ascLoE2OFlat_prefSum_eLo_odd {h : Nat} {π : Nat → Nat} (H : IsAscLoE2OFlat h π)
    (A B r : Nat) (hr : r < h) :
    affinePrefixSum A B π (2 * r + 1) = r * (A * (4 * h + 6) + 2 * B) + 4 * A + B := by
  unfold affinePrefixSum
  simp only [rangeSum, Nat.zero_add, affineSeq]
  have hev := ascLoE2OFlat_prefSum_eLo_even H A B r (by omega)
  unfold affinePrefixSum at hev
  rw [hev, H.eLo_even r hr]
  grind

theorem ascLoE2OFlat_prefSum_eHi_even {h : Nat} {π : Nat → Nat} (H : IsAscLoE2OFlat h π)
    (A B : Nat) : ∀ r, r ≤ h →
    affinePrefixSum A B π (2 * h + 2 * r) =
      h * (A * (4 * h + 2) + 2 * B) + r * (A * (12 * h + 2) + 2 * B) := by
  intro r hr
  induction r with
  | zero => simpa [Nat.mul_zero, Nat.add_zero] using ascLoE2OFlat_prefSum_eLo_even H A B h (Nat.le_refl h)
  | succ r ih =>
    unfold affinePrefixSum at ih ⊢
    rw [show 2 * h + 2 * (r + 1) = (2 * h + 2 * r) + 1 + 1 by omega]
    simp only [rangeSum, Nat.zero_add, affineSeq]
    rw [ih (by omega), H.eHi_even r (by omega), H.eHi_odd r (by omega)]
    have hh := H.hpos
    have hsum : 8 * h - 2 - 4 * r + (4 * h + 4 + 4 * r) = 12 * h + 2 := by omega
    grind

theorem ascLoE2OFlat_prefSum_oFlat_even {h : Nat} {π : Nat → Nat} (H : IsAscLoE2OFlat h π)
    (A B : Nat) : ∀ t, t ≤ 2 * h →
    affinePrefixSum A B π (4 * h + 2 * t) =
      h * (A * (4 * h + 2) + 2 * B) + h * (A * (12 * h + 2) + 2 * B) + t * (A * (8 * h) + 2 * B) := by
  intro t ht
  induction t with
  | zero =>
    simpa [Nat.mul_zero, Nat.add_zero, show 4 * h = 2 * h + 2 * h by omega] using
      ascLoE2OFlat_prefSum_eHi_even H A B h (Nat.le_refl h)
  | succ t ih =>
    unfold affinePrefixSum at ih ⊢
    rw [show 4 * h + 2 * (t + 1) = (4 * h + 2 * t) + 1 + 1 by omega]
    simp only [rangeSum, Nat.zero_add, affineSeq]
    rw [ih (by omega)]
    have hp := H.oFlat_pair t (by omega)
    grind

/-- **Flipping `E_lo` Pair Orientation Breaks the `G_H` Collapse at `B = 2A` (`v + 2`) while Leaving `HO_ee` Collapsed:**
    For every `IsAscLoE2OFlat h π` and every `A ≥ 1` at `B = 2 * A` (with `Hmod = A * (4 * h + 2)`):
    1. `E_lo_odd` takes step slope `m_{L,1} = A * (4 * h + 10) = Hmod + 8 * A` (instead of `Hmod`),
       so the `LO_oe` and `LH_oe` Jacobian determinants become strictly nonzero (`16 * A` and `24 * A`),
       freeing `LO_oe` and `LH_oe` from `G_H`.
    2. Meanwhile, `E_hi_even` (`3 * Hmod`) and `O_flat_even` (`2 * Hmod`) STILL satisfy the exact
       `3 : 2` resonance `2 * m_{H,0} = 3 * m_{O,0}` at `B = 2 * A`, keeping `HO_ee` collapsed
       (explaining why flipping `E_lo` alone raises `best1` in `v + 2` from `0.2682` to `0.2908`,
       still below `49/144`, whereas boundary-pair transfer `descE2OFlat_vplus1_vplus2_transfer`
       recovers the full `0.3547293`). -/
theorem vplus2_ascending_eLo_breaks_GH_resonance {h : Nat} {π : Nat → Nat}
    (H : IsAscLoE2OFlat h π) (A : Nat) (hA : 1 ≤ A) :
    let Hmod := A * (4 * h + 2)
    let mL1 := A * (4 * h + 10)
    let mH0 := A * (12 * h + 6)
    let mO0 := A * (8 * h + 4)
    (∀ r, r < h → affinePrefixSum A (2 * A) π (2 * r + 1) = r * mL1 + 6 * A) ∧
    (∀ r, r ≤ h → affinePrefixSum A (2 * A) π (2 * h + 2 * r) = (h + 3 * r) * Hmod + 4 * h * A) ∧
    (∀ t, t ≤ 2 * h → affinePrefixSum A (2 * A) π (4 * h + 2 * t) = (4 * h + 2 * t) * Hmod + 4 * h * A) ∧
    (mL1 = Hmod + 8 * A ∧ 2 * mL1 = mO0 + 16 * A ∧ 3 * mL1 = mH0 + 24 * A) ∧
    (mH0 = 3 * Hmod ∧ mO0 = 2 * Hmod ∧ 2 * mH0 = 3 * mO0) ∧
    (0 < 16 * A ∧ 0 < 24 * A) := by
  intro Hmod mL1 mH0 mO0
  refine ⟨?_, ?_, ?_, ?_, ?_, by omega⟩
  · intro r hr
    rw [ascLoE2OFlat_prefSum_eLo_odd H A (2 * A) r hr]
    dsimp [mL1]; grind
  · intro r hr
    rw [ascLoE2OFlat_prefSum_eHi_even H A (2 * A) r hr]
    dsimp [Hmod]; grind
  · intro t ht
    rw [ascLoE2OFlat_prefSum_oFlat_even H A (2 * A) t ht]
    dsimp [Hmod]; grind
  · dsimp [Hmod, mL1, mH0, mO0]; grind
  · dsimp [Hmod, mH0, mO0]; grind

/-! ## Section 3: `BreakHit` Selective Odd-`A_eff` Filter Theorem (Reviewer 3.4) -/

/-- Identity permutation `idPerm i = i + 1` on `{0, ..., n - 1}`. -/
def idPerm (i : Nat) : Nat := i + 1

/-- Exact output of `q2_ind_break-hit` (`transform.rs:991-1005`) on `idPerm` of length `2 * m`:
    `[1, 4, 3, 6, 5, ..., 2m - 1, 2]`. -/
def breakHitId (m i : Nat) : Nat :=
  if i + 1 = 2 * m then 2
  else if i % 2 = 0 then i + 1
  else i + 3

theorem breakHitId_isPerm (m : Nat) (hm : 1 ≤ m) : IsPerm (2 * m) (breakHitId m) := by
  refine ⟨fun i hi => ?_, fun i j hi hj heq => ?_, fun y hy1 hy2 => ?_⟩
  · unfold breakHitId
    by_cases h1 : i + 1 = 2 * m
    · simp only [h1, ↓reduceIte]; omega
    · by_cases h2 : i % 2 = 0
      · simp only [h1, h2, ↓reduceIte]; omega
      · simp only [h1, h2, ↓reduceIte]; omega
  · unfold breakHitId at heq
    by_cases hi1 : i + 1 = 2 * m <;> by_cases hj1 : j + 1 = 2 * m
    · omega
    · simp only [hi1, hj1, ↓reduceIte] at heq
      by_cases hj2 : j % 2 = 0 <;> simp only [hj2, ↓reduceIte] at heq <;> omega
    · simp only [hi1, hj1, ↓reduceIte] at heq
      by_cases hi2 : i % 2 = 0 <;> simp only [hi2, ↓reduceIte] at heq <;> omega
    · simp only [hi1, hj1, ↓reduceIte] at heq
      by_cases hi2 : i % 2 = 0 <;> by_cases hj2 : j % 2 = 0 <;>
        simp only [hi2, hj2, ↓reduceIte] at heq <;> omega
  · by_cases hy2' : y = 2
    · subst hy2'
      refine ⟨2 * m - 1, by omega, ?_⟩
      unfold breakHitId; simp [show 2 * m - 1 + 1 = 2 * m by omega]
    · rcases Nat.mod_two_eq_zero_or_one y with hev | hodd
      · refine ⟨y - 3, by omega, ?_⟩
        unfold breakHitId
        simp only [show ¬ (y - 3 + 1 = 2 * m) by omega,
                   show ¬ ((y - 3) % 2 = 0) by omega, ↓reduceIte]
        omega
      · refine ⟨y - 1, by omega, ?_⟩
        unfold breakHitId
        simp only [show ¬ (y - 1 + 1 = 2 * m) by omega,
                   show (y - 1) % 2 = 0 by omega, ↓reduceIte]
        omega

/-- **Exact Off-Tail Prefix Identity for `breakHitId`:**
    For every `k < 2 * m`,
      `rangeSum (breakHitId m) 0 k = rangeSum idPerm 0 k + k - (k % 2)`. -/
theorem breakHitId_prefix_identity (m k : Nat) (hk : k < 2 * m) :
    rangeSum (breakHitId m) 0 k = rangeSum idPerm 0 k + k - k % 2 := by
  induction k with
  | zero => simp [rangeSum]
  | succ k ih =>
    simp only [rangeSum, Nat.zero_add]
    have ih' := ih (by omega)
    have hid : idPerm k = k + 1 := rfl
    have hbh : breakHitId m k = if k % 2 = 0 then k + 1 else k + 3 := by
      unfold breakHitId
      simp only [show ¬ (k + 1 = 2 * m) by omega, ↓reduceIte]
    rw [ih', hid, hbh]
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · simp only [hk0, ↓reduceIte]
      have hm : (k + 1) % 2 = 1 := by omega
      rw [hm]; omega
    · simp only [show ¬ (k % 2 = 0) by omega, ↓reduceIte]
      rw [hk1]
      have hm : (k + 1) % 2 = 0 := by omega
      rw [hm]; omega

/-- Affine prefix identity for `breakHitId` off-tail (`k < 2 * m`). -/
theorem breakHitId_affinePrefix_identity (A B m k : Nat) (hk : k < 2 * m) :
    affinePrefixSum A B (breakHitId m) k + A * (k % 2) = affinePrefixSum A (B + A) idPerm k := by
  rw [affinePrefixSum_eq, affinePrefixSum_eq, breakHitId_prefix_identity m k hk]
  have hk_ge : k % 2 ≤ k := Nat.mod_le k 2
  have h1 : A * (rangeSum idPerm 0 k + k - k % 2) + A * (k % 2) =
      A * (rangeSum idPerm 0 k + k) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  grind

/-- **Exact Off-Tail Even-Length Invariance (`BreakHit` Freezes `R_even`):**
    For EVERY affine view `A·v + B` and EVERY off-tail even-length run `[i, i + 2*r)`
    (`i + 2*r < 2*m`),
      `affineRunSum A B (breakHitId m) i (i + 2 * r) = affineRunSum A (B + A) idPerm i (i + 2 * r)`. -/
theorem breakHitId_evenLen_eq_shifted_id (A B m i r : Nat) (h : i + 2 * r < 2 * m) :
    affineRunSum A B (breakHitId m) i (i + 2 * r) =
      affineRunSum A (B + A) idPerm i (i + 2 * r) := by
  have h1 := affineRunSum_add_prefix A B (breakHitId m) i (i + 2 * r) (by omega)
  have h2 := affineRunSum_add_prefix A (B + A) idPerm i (i + 2 * r) (by omega)
  have pi := breakHitId_affinePrefix_identity A B m i (by omega)
  have pj := breakHitId_affinePrefix_identity A B m (i + 2 * r) h
  have hmod : (i + 2 * r) % 2 = i % 2 := by omega
  rw [hmod] at pj
  omega

/-- **Exact Off-Tail Odd-Length `±A` Parity-Dependent Split (`BreakHit` Odd-Length Warping):**
    For EVERY affine view `A·v + B` and EVERY off-tail odd-length run `[i, i + (2*r + 1))`
    (`i + (2*r + 1) < 2*m`):
    - if `i % 2 = 0`: `affineRunSum A B (breakHitId m) i (i + 2*r + 1) + A = affineRunSum A (B + A) idPerm i (i + 2*r + 1)`;
    - if `i % 2 = 1`: `affineRunSum A B (breakHitId m) i (i + 2*r + 1) = affineRunSum A (B + A) idPerm i (i + 2*r + 1) + A`. -/
theorem breakHitId_oddLen_parity_split (A B m i r : Nat) (h : i + (2 * r + 1) < 2 * m) :
    (i % 2 = 0 →
      affineRunSum A B (breakHitId m) i (i + (2 * r + 1)) + A =
        affineRunSum A (B + A) idPerm i (i + (2 * r + 1))) ∧
    (i % 2 = 1 →
      affineRunSum A B (breakHitId m) i (i + (2 * r + 1)) =
        affineRunSum A (B + A) idPerm i (i + (2 * r + 1)) + A) := by
  have h1 := affineRunSum_add_prefix A B (breakHitId m) i (i + (2 * r + 1)) (by omega)
  have h2 := affineRunSum_add_prefix A (B + A) idPerm i (i + (2 * r + 1)) (by omega)
  have pi := breakHitId_affinePrefix_identity A B m i (by omega)
  have pj := breakHitId_affinePrefix_identity A B m (i + (2 * r + 1)) h
  constructor
  · intro hi0
    have hj1 : (i + (2 * r + 1)) % 2 = 1 := by omega
    rw [hi0] at pi; rw [hj1] at pj
    omega
  · intro hi1
    have hj0 : (i + (2 * r + 1)) % 2 = 0 := by omega
    rw [hi1] at pi; rw [hj0] at pj
    omega

/-- **Selective Odd-`A_eff` Parity Filter Corollary (Reviewer 3.4):**
    1. Whenever `A % 2 = 1` (odd-`A_eff` views `v`, `v+1`, `v+2`, `3v+1`, `3v+2`), `BreakHit`
       leaves every off-tail even-length run identical to `A·v + (B + A)` on `idPerm` while
       flipping the mod-2 parity of EVERY off-tail odd-length run relative to `A·v + (B + A)` on
       `idPerm` — breaking odd/even-length collisions `I`.
    2. Whenever `A % 2 = 0 ∧ B % 2 = 1` (even-`A_eff` all-odd views `2v+1`, `6v+1`), EVERY
       odd-length run has odd sum and EVERY even-length run has even sum in BOTH `idPerm` and
       `breakHitId m`, so odd/even overlap `I` is ALREADY identically `0` before and after `BreakHit`. -/
theorem breakHitId_selective_odd_A_filter (A B m : Nat) :
    (A % 2 = 1 → ∀ i r, i + (2 * r + 1) < 2 * m →
      affineRunSum A B (breakHitId m) i (i + (2 * r + 1)) % 2 ≠
        affineRunSum A (B + A) idPerm i (i + (2 * r + 1)) % 2) ∧
    (A % 2 = 0 → B % 2 = 1 → ∀ (π : Nat → Nat) (i len : Nat),
      affineRunSum A B π i (i + len) % 2 = len % 2) := by
  constructor
  · intro hA i r h
    have ⟨h0, h1⟩ := breakHitId_oddLen_parity_split A B m i r h
    rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
    · have := h0 hi0; omega
    · have := h1 hi1; omega
  · intro hA hB π i len
    rw [affineRunSum_eq_rangeSum, affine_rangeSum]
    have hmul : (A * rangeSum π i len) % 2 = 0 := by
      rw [Nat.mul_mod, hA]; simp
    have hBmul : (B * len) % 2 = len % 2 := by
      rw [Nat.mul_mod, hB]; simp
    omega

end E34ShiftDuality

#print axioms E34ShiftDuality.affinePrefixSum_eq
#print axioms E34ShiftDuality.affinePrefixSum_vplus1
#print axioms E34ShiftDuality.affineRunSum_eq_rangeSum
#print axioms E34ShiftDuality.affineRunSum_add_prefix
#print axioms E34ShiftDuality.rangeSum_congr
#print axioms E34ShiftDuality.rangeSum_shift
#print axioms E34ShiftDuality.rangeSum_sub_prefix
#print axioms E34ShiftDuality.oddPos_congr
#print axioms E34ShiftDuality.oe_isPerm_of_stairJac
#print axioms E34ShiftDuality.distinctSumCount_le_of_agree_except_bad
#print axioms E34ShiftDuality.dualFiveThreeZero_iff
#print axioms E34ShiftDuality.dualFiveThreeOne_iff
#print axioms E34ShiftDuality.appendOneShift_isPerm
#print axioms E34ShiftDuality.affineDistinctCount_vplus1_le_appendOneShift
#print axioms E34ShiftDuality.appendOneShift_fixedParity
#print axioms E34ShiftDuality.dual_five_three_vplus1_below_7_16
#print axioms E34ShiftDuality.dual_five_three_zero_vplus1_below_7_16
#print axioms E34ShiftDuality.dual_five_three_one_vplus1_below_7_16
#print axioms E34ShiftDuality.dual_five_three_exact_parity_involution
#print axioms E34ShiftDuality.eo_shift_parity_role_swap
#print axioms E34ShiftDuality.pairSum_shift_inv_pure_overlap
#print axioms E34ShiftDuality.dualBalancedPerm_isPerm
#print axioms E34ShiftDuality.dualBalancedPerm_is_dualFiveThreeZero
#print axioms E34ShiftDuality.dualBalancedPerm_evades_parityDefect
#print axioms E34ShiftDuality.delete_one_run_decomposition
#print axioms E34ShiftDuality.delete_one_endpoint_zero_loss
#print axioms E34ShiftDuality.delete_two_endpoints_zero_loss
#print axioms E34ShiftDuality.descE2OFlat_vplus1_vplus2_transfer
#print axioms E34ShiftDuality.ascLoE2OFlat_prefSum_eLo_even
#print axioms E34ShiftDuality.ascLoE2OFlat_prefSum_eLo_odd
#print axioms E34ShiftDuality.ascLoE2OFlat_prefSum_eHi_even
#print axioms E34ShiftDuality.ascLoE2OFlat_prefSum_oFlat_even
#print axioms E34ShiftDuality.vplus2_ascending_eLo_breaks_GH_resonance
#print axioms E34ShiftDuality.breakHitId_isPerm
#print axioms E34ShiftDuality.breakHitId_prefix_identity
#print axioms E34ShiftDuality.breakHitId_affinePrefix_identity
#print axioms E34ShiftDuality.breakHitId_evenLen_eq_shifted_id
#print axioms E34ShiftDuality.breakHitId_oddLen_parity_split
#print axioms E34ShiftDuality.breakHitId_selective_odd_A_filter

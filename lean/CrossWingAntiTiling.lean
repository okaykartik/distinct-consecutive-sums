import OEUpper
import QColourAtomicDefect
import CurvedShapeReduction

/-!
# Cross-Band Rational-Slope Anti-Tiling & Cross-Wing Modular Convolution (`#34`)

Pure Init-only Core Lean 4 (`v4.37.0`) formalization directly on `E34OE.distinctSumCount`,
`E34CurvedReduction.upperHalfExcessCollisions`, `E34CurvedReduction.parityDefect`, and
`E34QColourAtomicDefect.clsQ` (ZERO Mathlib, ZERO `Real`, ZERO `sorry`, ZERO `native_decide`,
ZERO custom `axiom`).

## Main Theorems (Repaired Book Theorems 3.1 & 3.2)

1. **Section 0 — Unconditional All-Permutation Upper-Half Collision `< 7/16` Bridge:**
   - `unconditional_upperHalf_excess_slack_bound`: Combines `CurvedShapeReduction.all_upper_with_slack_and_shape`
     and `CurvedShapeReduction.allUpper_upperHalf_excess_le_slack` with ZERO `CurvedMacroShape`
     and ZERO `5:3` assumptions:
       `200000000 · distinctSumCount n π + 190000000 · upperHalfExcessCollisions n π ≤ 87570000 · n² + C · n`.
   - `upperHalf_excess_implies_below_7_16`: ANY family `P n π` forcing
     `upperHalfExcessCollisions n π ≥ (u / v) n² - O(n)` with `u / v > 7 / 19000` (`7 v < 19000 u`)
     unconditionally satisfies `S_{34}(π) / n² < 7/16`.

2. **Section 1 — Repaired Book Theorem 3.1 (Exact Zero-Error Cross-Band Anti-Tiling):**
   - `tri_lag_sum_identity`: Exact zero-error discrete identity for ALL `G, Δ` (`1 ≤ Δ`):
       `Δ · (G + 2 ∑_{u = 1}^{⌊G/Δ⌋} (G - u Δ)) = G² + r(Δ - r) ≥ G²` (`r = G % Δ`).
   - `crossBand_anti_tiling_exact`: For ANY `IsPerm n π` with `m` left prefix indices `i_0 < … < i_{m-1}`
     and `m` right prefix indices `j_0 < … < j_{m-1}` (`i_{m-1} < j_0`, `j_{m-1} ≤ n`, upper-half
     minimum difference `2(P(j_0) - P(i_{m-1})) ≥ T`) lying in parallel rational-slope bands
     `q · P(i_k) ∈ [L₁ + a k, L₁ + a k + H₁]` and `q · P(j_k) ∈ [L₂ + a k, L₂ + a k + H₂]` (`a, q ≥ 1`):
     letting `W := (H₁ + H₂)/q + 1`, `Δ := (H₁ + H₂)/a + 1`, `G := m - W`, `r := G % Δ`:
       `Δ · upperHalfExcessCollisions n π ≥ G² + r(Δ - r) ≥ G²`!
   - `crossBand_sidon_corollary`: `upperHalfExcessCollisions n π = 0 ⇒ m ≤ (H₁ + H₂)/q + 1`.
   - `crossBand_erdos34_below_7_16`: Unconditional `< 7/16` ceiling for cross-band families with
     `G² / (Δ n²) > 7 / 19000`.
   - `contiguous_q1_wings_vacuous`: Formal proof that `q = 1` contiguous disjoint wings in ANY
     `IsPerm n π` ALWAYS satisfy `m ≤ H₁ + H₂ + 1` (hence `G = 0`, vacuous!).
   - `s40k_paired_wings_witness`: Explicit balanced-parity `S_{40k}` family (`parityDefect ≥ 9 k`
     for BOTH `c < 2`, hence outside `near_five_three_below_7_16`) with paired (`q = 2`) wings
     (`H₁ = H₂ = 0`, `Δ = 1`, `G = k`), forcing `upperHalfExcessCollisions ≥ k² = n²/1600 > (7/19000) n²`
     and proved unconditionally `< 7/16`!

3. **Section 2 — Repaired Book Theorem 3.2 (Cross-Wing Modular Convolution Pigeonhole):**
   - `crossWing_mod_conv_pigeonhole`: For ANY `IsPerm n π`, modulus `q ≥ 1`, left window `[0, L₁)`
     and right window `[R₂, n]` (`1 ≤ L₁ ≤ R₂ ≤ n`, `2(P(R₂) - P(L₁ - 1)) ≥ T`), letting
     `S₁₂ := P(L₁ - 1) + (T - P(R₂))`, `C₁(a) := #{i < L₁ : P(i) ≡ a (mod q)}`,
     `C₂(b) := #{R₂ ≤ j ≤ n : P(j) ≡ b (mod q)}`:
       `∑_{r < q} (∑_{a < q} C₁(a) C₂((a + r) mod q) - (S₁₂ / q + 1))_+ ≤ upperHalfExcessCollisions n π`.
   - `mod_conv_nonvacuous_iff_q_ge_6`: `(q + 1)² > 8 q ↔ 6 ≤ q` (`q ≥ 1`).
   - `crossWing_mod_conv_below_7_16`: Unconditional `< 7/16` ceiling whenever modular convolution
     excess exceeds `(7 / 19000) n²`.
   - `mod7_globally_uniform_witness`: Explicit `S_{70k}` family (`witnessMod7 k`) that is:
     (i) **100% globally uniform mod 7** (`clsQ 7 = 10 k + δ_{c,0}`, constant variance `colourVarQ 7 = 42`),
     (ii) **balanced mod 2** (`parityDefect ≥ 2 k > (70 k) / 500` for BOTH `c < 2`), yet
     (iii) has cross-wing mod-7 convolution excess `≥ 8 k² - 2 k - 1` at residue `r = 5`
     (`8/4900 > 4.4 × 7/19000`), proved unconditionally `< 7/16`!
-/

set_option autoImplicit false

namespace E34CrossWing

open E34OE
open E34QColourMoment
open E34QColourAtomicDefect
open E34CurvedReduction
open E34FK E34FK.QC E34Cert E34Phi
open E34EndToEnd hiding SA SB SA_pos SB_pos Q.le_total

/-! ## Section 0: Unconditional Upper-Half Collision `< 7/16` Bridge & List-Pigeonhole Primitives -/

private theorem allUpperLambda_eq_kernel (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (hn : N0_tab E34AllUpper.certTab ≤ n) :
    let H := E34AllUpper.certHeader
    let hq : 0 < H.tab.tw_q := checkHeaderCore_twq false H E34AllUpper.h_header
    let hden : 0 < H.a_den := checkHeaderCore_den false H E34AllUpper.h_header
    let tw_sub : Q := ⟨(H.tab.tw_p : Int), H.tab.tw_q, hq⟩
    let T := rangeSum π 0 n
    let B := T / (H.tab.S * H.tab.N)
    have hB : 0 < B := (N0_tab_props H.tab (checkHeaderCore_tab false H E34AllUpper.h_header) n T hn (perm_total_eq n π hp)).1
    let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
    allUpperLambda n π = parityKernel H.a_den hden H.ap_nums H.am_nums (zh * zh) := by
  intro H hq hden tw_sub T B hB zh
  have hph : certPhase H E34AllUpper.h_header n π = zh := by
    unfold certPhase
    exact dite_eq_left hB
  unfold allUpperLambda certLambda
  rw [hph]

/-- **Unconditional All-Permutation Upper-Half Collision Ceiling (`#34`):**
    Combines `all_upper_with_slack_and_shape` and `allUpper_upperHalf_excess_le_slack` with
    ZERO `CurvedMacroShape` and ZERO `5:3` assumptions:
      `200000000 · distinctSumCount n π + 190000000 · upperHalfExcessCollisions n π ≤ 87570000 · n² + C · n`. -/
theorem unconditional_upperHalf_excess_slack_bound :
    ∃ N_all C_all : Nat, N0_tab E34AllUpper.certTab ≤ N_all ∧
      ∀ (n : Nat) (π : Nat → Nat), IsPerm n π → N_all ≤ n →
        200000000 * distinctSumCount n π + 190000000 * upperHalfExcessCollisions n π ≤
          87570000 * (n * n) + C_all * n := by
  obtain ⟨N_all, C_all, hN0, hall⟩ := all_upper_with_slack_and_shape
  refine ⟨N_all, 200000000 * C_all, hN0, fun n π hp hn => ?_⟩
  have h1 := (hall n π hp hn).1
  have hn0 : N0_tab E34AllUpper.certTab ≤ n := Nat.le_trans hN0 hn
  have htail := allUpper_upperHalf_excess_le_slack n π hp hn0
  have hLeq := allUpperLambda_eq_kernel n π hp hn0
  dsimp only at htail hLeq
  rw [← hLeq] at htail
  have hcomb := Q.le_trans (Q.add_le_add (Q.le_refl (Q.ofNat (distinctSumCount n π))) htail) h1
  simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le] at hcomb
  have hSU : E34EndToEnd.SU = 10000000 := rfl
  rw [hSU] at hcomb
  have hca : (200000000 * C_all) * n = 200000000 * (C_all * n) := by grind
  omega

/-- **Unconditional Upper-Half Collision `< 7/16` Bridge (Zero Shape/Parity Assumptions):**
    For ANY predicate `P : Nat → (Nat → Nat) → Prop` forcing
    `u · n² ≤ v · upperHalfExcessCollisions n π + C_b · n` with `u / v > 7 / 19000`
    (`0 < v`, `7 * v < 19000 * u`), EVERY `π ∈ S_n` satisfying `P n π` is unconditionally
    capped strictly below `7/16`: `D · distinctSumCount n π ≤ U · n² + C · n` with `16 U < 7 D`. -/
theorem upperHalf_excess_implies_below_7_16
    (P : Nat → (Nat → Nat) → Prop) (u v : Nat) (hv : 0 < v) (hgt : 7 * v < 19000 * u)
    (hColl : ∃ N_b C_b : Nat, ∀ (n : Nat) (π : Nat → Nat),
      IsPerm n π → N_b ≤ n → P n π →
      u * (n * n) ≤ v * upperHalfExcessCollisions n π + C_b * n) :
    ∃ U D C : Nat, 0 < D ∧ 16 * U < 7 * D ∧ ∀ (n : Nat) (π : Nat → Nat),
      IsPerm n π → P n π →
      D * distinctSumCount n π ≤ U * (n * n) + C * n := by
  obtain ⟨N_all, C_all, _, hall⟩ := unconditional_upperHalf_excess_slack_bound
  obtain ⟨N_b, C_b, hB⟩ := hColl
  let N_th := max N_all N_b
  let D : Nat := 200000000 * v
  let sav : Nat := min (190000000 * u) (80000 * v)
  let U : Nat := 87570000 * v - sav
  let C_cor : Nat := v * C_all + 190000000 * C_b
  let C_big : Nat := max C_cor (D * (N_th + 1))
  have hD_pos : 0 < D := by dsimp [D]; omega
  have hsav_gt : 70000 * v < sav := by
    dsimp [sav]
    have h1 : 70000 * v < 190000000 * u := by omega
    have h2 : 70000 * v < 80000 * v := by omega
    omega
  have hsav_le : sav ≤ 80000 * v := Nat.min_le_right _ _
  have hU_lt : 16 * U < 7 * D := by dsimp [U, D]; omega
  refine ⟨U, D, C_big, hD_pos, hU_lt, fun n π hp hP => ?_⟩
  by_cases hn : N_th ≤ n
  · have hn_all : N_all ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hn_b : N_b ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have h1 := Nat.mul_le_mul_left v (hall n π hp hn_all)
    have h2 := Nat.mul_le_mul_left 190000000 (hB n π hp hn_b hP)
    have hsav1 : sav * (n * n) ≤ (190000000 * u) * (n * n) :=
      Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
    have hC1 : C_cor * n ≤ C_big * n := Nat.mul_le_mul_right n (Nat.le_max_left _ _)
    have e1 : v * (200000000 * distinctSumCount n π + 190000000 * upperHalfExcessCollisions n π) =
        D * distinctSumCount n π + 190000000 * (v * upperHalfExcessCollisions n π) := by dsimp [D]; grind
    have e2 : v * (87570000 * (n * n) + C_all * n) = (87570000 * v) * (n * n) + (v * C_all) * n := by grind
    have e3 : 190000000 * (u * (n * n)) = (190000000 * u) * (n * n) := by grind
    have e4 : 190000000 * (v * upperHalfExcessCollisions n π + C_b * n) =
        190000000 * (v * upperHalfExcessCollisions n π) + (190000000 * C_b) * n := by grind
    have e5 : (87570000 * v) * (n * n) = U * (n * n) + sav * (n * n) := by
      have : 87570000 * v = U + sav := by dsimp [U]; omega
      rw [this, Nat.add_mul]
    have e6 : (v * C_all) * n + (190000000 * C_b) * n = C_cor * n := by dsimp [C_cor]; rw [← Nat.add_mul]
    omega
  · have hT := distinctSumCount_le_total n π hp
    have h2T := perm_total_eq n π hp
    have hle : rangeSum π 0 n ≤ (N_th + 1) * n := by
      have h1 : n + 1 ≤ 2 * (N_th + 1) := by omega
      have h2 := Nat.mul_le_mul_left n h1
      have e : n * (2 * (N_th + 1)) = 2 * ((N_th + 1) * n) := by grind
      omega
    have hmul := Nat.mul_le_mul_left D (Nat.le_trans hT hle)
    have hC2 : (D * (N_th + 1)) * n ≤ C_big * n := Nat.mul_le_mul_right n (Nat.le_max_right _ _)
    have e : D * ((N_th + 1) * n) = (D * (N_th + 1)) * n := by grind
    omega

/-! ### Elementary List / Pair / Multiplicity Pigeonhole Primitives -/

private theorem nodup_append_disj {α : Type} (l1 l2 : List α) (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hdisj : ∀ x ∈ l1, x ∉ l2) : (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => exact h2
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.nodup_cons.mp h1
    simp only [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hxs (fun y hy => hdisj y (List.mem_cons_of_mem x hy))⟩
    intro hm
    rcases List.mem_append.mp hm with hA | hB
    · exact hx hA
    · exact hdisj x List.mem_cons_self hB

private theorem sumTo_zero (k : Nat) : sumTo (fun _ => 0) k = 0 := by
  induction k with
  | zero => rfl
  | succ m ihm => simp only [sumTo, ihm, Nat.add_zero]

private theorem sumTo_rev (f : Nat → Nat) (k : Nat) :
    sumTo (fun i => f (k - 1 - i)) k = sumTo f k := by
  induction k with
  | zero => rfl
  | succ m ihm =>
    have hsplit : ∀ (g : Nat → Nat) (a b : Nat),
        sumTo g (a + b) = sumTo g a + sumTo (fun t => g (a + t)) b := by
      intro g a b; induction b with
      | zero => simp [sumTo]
      | succ b ihb =>
        have e : a + (b + 1) = (a + b) + 1 := by omega
        rw [e]; simp only [sumTo, ihb]; omega
    have e1 : m + 1 = 1 + m := by omega
    have hsp := hsplit (fun i => f (m + 1 - 1 - i)) 1 m
    rw [← e1] at hsp
    have hfirst : sumTo (fun i => f (m + 1 - 1 - i)) 1 = f m := by
      simp [sumTo]
    have hrest : sumTo (fun t => f (m + 1 - 1 - (1 + t))) m = sumTo (fun t => f (m - 1 - t)) m := by
      apply sumTo_ext; intro t ht; congr 1; omega
    rw [hsp, hfirst, hrest, ihm]
    simp only [sumTo]; omega

/-- Exact pair-list representation of `allConsecSums n π`: every ordered pair `(i, j)` with
    `i < j ≤ n` appears ONCE in `allPairs n`, mapping to `rangeSum π 0 j - rangeSum π 0 i`. -/
def allPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i =>
    (List.range (n - i)).map fun d => (i, i + d + 1)

private theorem allPairs_nodup (n : Nat) : (allPairs n).Nodup := by
  unfold allPairs
  have hnd_fm : ∀ (l : List Nat), l.Nodup →
      (l.flatMap fun i => (List.range (n - i)).map fun d => (i, i + d + 1)).Nodup := by
    intro l hl
    induction l with
    | nil => simp
    | cons a as ih =>
      have ⟨ha, has⟩ := List.nodup_cons.mp hl
      simp only [List.flatMap_cons]
      have hnd1 : ((List.range (n - a)).map fun d => (a, a + d + 1)).Nodup := by
        have hmap : ∀ (L : List Nat), L.Nodup → (L.map fun d => (a, a + d + 1)).Nodup := by
          intro L hL; induction L with
          | nil => simp
          | cons b bs ihb =>
            have ⟨hb, hbs⟩ := List.nodup_cons.mp hL
            refine List.nodup_cons.mpr ⟨?_, ihb hbs⟩
            intro hm; rw [List.mem_map] at hm; obtain ⟨c, hc, heq⟩ := hm
            have : c = b := by injection heq with _ h2; omega
            exact hb (this ▸ hc)
        exact hmap _ List.nodup_range
      have hnd2 := ih has
      have hdisj : ∀ p ∈ (List.range (n - a)).map (fun d => (a, a + d + 1)),
          p ∉ as.flatMap (fun i => (List.range (n - i)).map fun d => (i, i + d + 1)) := by
        intro p hp1 hp2
        rw [List.mem_map] at hp1; obtain ⟨d1, _, rfl⟩ := hp1
        rw [List.mem_flatMap] at hp2; obtain ⟨i, hi, hm⟩ := hp2
        rw [List.mem_map] at hm; obtain ⟨d2, _, heq⟩ := hm
        have : i = a := by injection heq
        exact ha (this ▸ hi)
      exact nodup_append_disj _ _ hnd1 hnd2 hdisj
  exact hnd_fm (List.range n) List.nodup_range

private theorem mem_allPairs_iff (n i j : Nat) :
    (i, j) ∈ allPairs n ↔ i < j ∧ j ≤ n := by
  unfold allPairs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hm⟩
    have ha' := List.mem_range.mp ha
    rw [List.mem_map] at hm
    obtain ⟨d, hd, heq⟩ := hm
    have hd' := List.mem_range.mp hd
    injection heq with h1 h2
    omega
  · rintro ⟨hij, hjn⟩
    refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_map]
    refine ⟨j - i - 1, List.mem_range.mpr (by omega), ?_⟩
    congr 1; omega

private theorem allConsecSums_eq_map_allPairs (n : Nat) (π : Nat → Nat) :
    allConsecSums n π = (allPairs n).map (fun p => rangeSum π 0 p.2 - rangeSum π 0 p.1) := by
  unfold allConsecSums allPairs
  have hfm : ∀ (l : List Nat),
      (l.flatMap fun u => (List.range (n - u)).map fun d => segSum π u (u + d)) =
      ((l.flatMap fun i => (List.range (n - i)).map fun d => (i, i + d + 1)).map
        fun p => rangeSum π 0 p.2 - rangeSum π 0 p.1) := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.map_append, ih, List.map_map]
      congr 1
      apply List.map_congr_left
      intro d _
      simp only [Function.comp, segSum]
      have he : a + d + 1 - a = d + 1 := by omega
      have hadd := rangeSum_add π 0 a (d + 1)
      rw [Nat.zero_add] at hadd
      have harg : a + (d + 1) = a + d + 1 := by omega
      rw [he]; rw [harg] at hadd; omega
  exact hfm (List.range n)

private theorem countP_map_le_of_nodup_subset {α β : Type} [DecidableEq α]
    (l1 l2 : List α) (f : α → β) (p : β → Bool)
    (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) :
    (l1.map f).countP p ≤ (l2.map f).countP p := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a t ih =>
    have ⟨ha_not, hnd_t⟩ := List.nodup_cons.mp hnd
    have ha_in : a ∈ l2 := hsub a List.mem_cons_self
    have hperm := List.perm_cons_erase ha_in
    have hsub_t : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hx2 := hsub x (List.mem_cons_of_mem a hx)
      have hne : x ≠ a := fun h => ha_not (h ▸ hx)
      exact (List.mem_cons.mp (hperm.subset hx2)).resolve_left hne
    have hih := ih (l2.erase a) hnd_t hsub_t
    have hcp : (l2.map f).countP p = ((a :: l2.erase a).map f).countP p :=
      (hperm.map f).countP_eq p
    rw [hcp]
    simp only [List.map_cons, List.countP_cons]
    split <;> omega

/-- For ANY `Nodup` list `pairs` of valid index pairs `(i, j)` (`i < j ≤ n`), the multiplicity
    of any target `s` among `pairs` is at most `runMult n π s`. -/
theorem pairList_mult_le_runMult (n : Nat) (π : Nat → Nat)
    (pairs : List (Nat × Nat)) (hnd : pairs.Nodup)
    (hvalid : ∀ p ∈ pairs, p.1 < p.2 ∧ p.2 ≤ n) (s : Nat) :
    (pairs.map (fun p => rangeSum π 0 p.2 - rangeSum π 0 p.1)).countP (· == s) ≤ runMult n π s := by
  unfold runMult
  rw [allConsecSums_eq_map_allPairs]
  exact countP_map_le_of_nodup_subset pairs (allPairs n)
    (fun p => rangeSum π 0 p.2 - rangeSum π 0 p.1) (· == s) hnd
    (fun p hp => (mem_allPairs_iff n p.1 p.2).mpr (hvalid p hp))

private theorem sumTo_mono (f g : Nat → Nat) (k : Nat) (h : ∀ i < k, f i ≤ g i) :
    sumTo f k ≤ sumTo g k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumTo]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h k (by omega))

private theorem sumTo_filter_excess (f : Nat → Nat) (P : Nat → Bool) (T : Nat) :
    sumTo (fun s => if P (s + 1) then f (s + 1) else 0) T -
      sumTo (fun s => if P (s + 1) then 1 else 0) T ≤
    sumTo (fun s => if P (s + 1) then f (s + 1) - 1 else 0) T := by
  induction T with
  | zero => simp [sumTo]
  | succ k ih =>
    simp only [sumTo]
    cases P (k + 1) <;> simp <;> omega

private theorem countP_sum_eq_length_filter (vals : List Nat) (T : Nat) (P : Nat → Bool)
    (hb : ∀ v ∈ vals, 1 ≤ v ∧ v ≤ T) :
    sumTo (fun s => if P (s + 1) then vals.countP (· == s + 1) else 0) T =
      (vals.filter P).length := by
  induction vals with
  | nil =>
    simp only [List.filter_nil, List.length_nil, List.countP_nil]
    have h0 : sumTo (fun s => if P (s + 1) then 0 else 0) T = sumTo (fun _ => 0) T :=
      sumTo_ext _ _ T (fun s _ => by cases P (s + 1) <;> rfl)
    rw [h0, sumTo_zero]
  | cons x xs ih =>
    have hx := hb x List.mem_cons_self
    have hxs := ih (fun v hv => hb v (List.mem_cons_of_mem x hv))
    have hstep : sumTo (fun s => if P (s + 1) then (x :: xs).countP (· == s + 1) else 0) T =
        sumTo (fun s => (if P (s + 1) ∧ x = s + 1 then 1 else 0) +
          (if P (s + 1) then xs.countP (· == s + 1) else 0)) T := by
      apply sumTo_ext; intro s _
      simp only [List.countP_cons, beq_iff_eq]
      cases P (s + 1) <;> by_cases hx' : x = s + 1 <;> simp [hx'] <;> omega
    rw [hstep, sumTo_add, hxs]
    have hdelta : ∀ K, x ≤ K → sumTo (fun s => if P (s + 1) ∧ x = s + 1 then 1 else 0) K =
        if P x then 1 else 0 := by
      intro K
      induction K with
      | zero => omega
      | succ m ihm =>
        intro hxm
        simp only [sumTo]
        by_cases heq : x = m + 1
        · subst heq
          have hz : sumTo (fun s => if P (s + 1) ∧ m + 1 = s + 1 then 1 else 0) m = 0 := by
            have h0 : sumTo (fun s => if P (s + 1) ∧ m + 1 = s + 1 then 1 else 0) m =
                sumTo (fun _ => 0) m := sumTo_ext _ _ m (fun s hs => by
                  have hne : m ≠ s := by omega
                  simp [hne])
            rw [h0, sumTo_zero]
          rw [hz]; simp
        · have h1 := ihm (by omega)
          simp [heq, h1]
    rw [hdelta T hx.2]
    simp only [List.filter_cons]
    cases P x <;> simp <;> omega

/-- **Core Upper-Half Multi-Bucket Pigeonhole Lemma:**
    Given a `Nodup` list `pairs` of valid index pairs `(i, j)` (`i < j ≤ n`), and `K` pairwise
    disjoint boolean predicates `B 0, …, B (K - 1)` on `[1, T]`, each contained in the upper half
    `[T/2, T]` (i.e. `B u s = true ⇒ T ≤ 2 * s`), we have:
      `∑_{u < K} (|filter (B u) (diffs pairs)| - #{s ∈ [1, T] : B u s}) ≤ upperHalfExcessCollisions n π`. -/
theorem disjoint_buckets_excess_le_upperHalf (n K : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (pairs : List (Nat × Nat)) (hnd : pairs.Nodup)
    (hvalid : ∀ p ∈ pairs, p.1 < p.2 ∧ p.2 ≤ n)
    (B : Nat → Nat → Bool)
    (hup : ∀ u < K, ∀ s, 1 ≤ s → s ≤ rangeSum π 0 n → B u s = true → rangeSum π 0 n ≤ 2 * s)
    (hdisj : ∀ u1 u2, u1 < K → u2 < K → u1 ≠ u2 → ∀ s, B u1 s = true → B u2 s = false) :
    let T := rangeSum π 0 n
    let vals := pairs.map (fun p => rangeSum π 0 p.2 - rangeSum π 0 p.1)
    sumTo (fun u => (vals.filter (B u)).length - sumTo (fun s => if B u (s + 1) then 1 else 0) T) K ≤
      upperHalfExcessCollisions n π := by
  intro T vals
  have hpos : ∀ i, i < n → 1 ≤ π i := fun i hi => (hp.1 i hi).1
  have hvals_bnd : ∀ v ∈ vals, 1 ≤ v ∧ v ≤ T := by
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨p, hp_mem, rfl⟩ := hv
    have ⟨h1, h2⟩ := hvalid p hp_mem
    have hadd := rangeSum_add π 0 p.1 (p.2 - p.1)
    rw [Nat.zero_add, Nat.add_sub_cancel' (by omega)] at hadd
    have hge1 : 1 ≤ rangeSum π p.1 (p.2 - p.1) := by
      have hlen : 1 ≤ p.2 - p.1 := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hlen
      rw [hd]
      simp only [rangeSum]
      have := hpos (p.1 + d) (by omega)
      omega
    have hleT : rangeSum π 0 p.2 ≤ T := by
      have hrem := rangeSum_add π 0 p.2 (n - p.2)
      rw [Nat.zero_add, Nat.add_sub_cancel' h2] at hrem
      dsimp [T]; omega
    omega
  have hstep1 : sumTo (fun u => (vals.filter (B u)).length - sumTo (fun s => if B u (s + 1) then 1 else 0) T) K ≤
      sumTo (fun u => sumTo (fun s => if B u (s + 1) then vals.countP (· == s + 1) - 1 else 0) T) K := by
    apply sumTo_mono; intro u _
    rw [← countP_sum_eq_length_filter vals T (B u) hvals_bnd]
    exact sumTo_filter_excess (fun s => vals.countP (· == s)) (B u) T
  have hswap : ∀ (f : Nat → Nat → Nat) (A C : Nat),
      sumTo (fun u => sumTo (fun s => f u s) C) A = sumTo (fun s => sumTo (fun u => f u s) A) C := by
    intro f A C
    induction A with
    | zero =>
      simp only [sumTo]
      exact (sumTo_zero C).symm
    | succ a iha =>
      simp only [sumTo]
      rw [iha, ← sumTo_add]
  refine Nat.le_trans hstep1 ?_
  rw [hswap]
  unfold upperHalfExcessCollisions
  apply sumTo_mono; intro s hs
  -- At most one u < K has B u (s + 1) = true!
  have hdisj_sum : ∀ (m : Nat) (g : Nat → Nat), m ≤ K →
      (∀ u < m, B u (s + 1) = true → g u ≤ (if T ≤ 2 * (s + 1) then runMult n π (s + 1) - 1 else 0)) →
      sumTo (fun u => if B u (s + 1) then g u else 0) m ≤
        if T ≤ 2 * (s + 1) then runMult n π (s + 1) - 1 else 0 := by
    intro m g hm hg
    by_cases hex : ∃ u0 < m, B u0 (s + 1) = true
    · obtain ⟨u0, hu0, hBu0⟩ := hex
      have hzero_other : ∀ u < m, u ≠ u0 → B u (s + 1) = false :=
        fun u hum hne => hdisj u0 u (by omega) (by omega) (Ne.symm hne) (s + 1) hBu0
      have hpick : ∀ k, k ≤ m → sumTo (fun u => if B u (s + 1) then g u else 0) k =
          if u0 < k then g u0 else 0 := by
        intro k hk
        induction k with
        | zero => simp [sumTo]
        | succ r ihr =>
          simp only [sumTo, ihr (by omega)]
          by_cases hr : r = u0
          · subst hr; simp [hBu0]
          · have hbf := hzero_other r (by omega) hr
            by_cases hlt : u0 < r <;> simp [hbf, hlt] <;> omega
      rw [hpick m (Nat.le_refl m)]
      simp only [hu0, ↓reduceIte]
      exact hg u0 hu0 hBu0
    · have hall_f : ∀ u < m, B u (s + 1) = false := by
        intro u hum
        cases h : B u (s + 1)
        · rfl
        · exact False.elim (hex ⟨u, hum, h⟩)
      have hz : ∀ k, k ≤ m → sumTo (fun u => if B u (s + 1) then g u else 0) k = 0 := by
        intro k hk
        induction k with
        | zero => rfl
        | succ r ihr =>
          simp only [sumTo, ihr (by omega), hall_f r (by omega)]
          rfl
      rw [hz m (Nat.le_refl m)]
      exact Nat.zero_le _
  apply hdisj_sum K (fun _ => vals.countP (· == s + 1) - 1) (Nat.le_refl K)
  intro u hu hBu
  have hup_s := hup u hu (s + 1) (by omega) (by omega) hBu
  have hmult := pairList_mult_le_runMult n π pairs hnd hvalid (s + 1)
  dsimp only [T]
  simp only [hup_s, ↓reduceIte]
  dsimp [vals]; omega

/-- Counting integers in `[1, T]` satisfying `lo ≤ q * x ≤ hi` is at most `(hi - lo) / q + 1`. -/
theorem count_in_scaled_interval_le (T q lo hi : Nat) (hq : 1 ≤ q) :
    sumTo (fun s => if lo ≤ q * (s + 1) ∧ q * (s + 1) ≤ hi then 1 else 0) T ≤
      (hi - lo) / q + 1 := by
  -- Every such x = s + 1 satisfies lo/q ≤ x ≤ hi/q; wait even sharper:
  -- Let a0 = (lo + q - 1) / q, b0 = hi / q; then lo ≤ q * x ≤ hi ↔ a0 ≤ x ∧ x ≤ b0!
  -- And b0 - a0 ≤ (hi - lo) / q!
  by_cases hle : hi < lo
  · have hz : ∀ k, sumTo (fun s => if lo ≤ q * (s + 1) ∧ q * (s + 1) ≤ hi then 1 else 0) k = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ r ihr =>
        simp only [sumTo, ihr]
        have hnot : ¬ (lo ≤ q * (r + 1) ∧ q * (r + 1) ≤ hi) := by omega
        simp [hnot]
    rw [hz T]; exact Nat.zero_le _
  · have hlo_le : lo ≤ hi := by omega
    let a0 : Nat := (lo + q - 1) / q
    let b0 : Nat := hi / q
    have hiff : ∀ x : Nat, (lo ≤ q * x ∧ q * x ≤ hi) → a0 ≤ x ∧ x ≤ b0 := by
      intro x ⟨h1, h2⟩
      constructor
      · dsimp [a0]
        have hlt : (lo + q - 1) / q < x + 1 := Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_add, Nat.mul_one]; omega)
        omega
      · dsimp [b0]
        exact (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by rw [Nat.mul_comm]; exact h2)
    have hcnt : ∀ K, sumTo (fun s => if a0 ≤ s + 1 ∧ s + 1 ≤ b0 then 1 else 0) K ≤ b0 + 1 - a0 := by
      intro K
      have hgen : ∀ K, sumTo (fun s => if a0 ≤ s + 1 ∧ s + 1 ≤ b0 then 1 else 0) K ≤
          min K b0 + 1 - a0 := by
        intro K; induction K with
        | zero => simp [sumTo]
        | succ r ihr =>
          simp only [sumTo]
          by_cases hc : a0 ≤ r + 1 ∧ r + 1 ≤ b0
          · simp only [hc, and_self, ↓reduceIte]; omega
          · simp only [hc, ↓reduceIte]; omega
      have := hgen K; omega
    have hmono : sumTo (fun s => if lo ≤ q * (s + 1) ∧ q * (s + 1) ≤ hi then 1 else 0) T ≤
        sumTo (fun s => if a0 ≤ s + 1 ∧ s + 1 ≤ b0 then 1 else 0) T := by
      apply sumTo_mono; intro s _
      by_cases h1 : lo ≤ q * (s + 1) ∧ q * (s + 1) ≤ hi
      · have h2 := hiff (s + 1) h1
        simp [h1, h2]
      · simp [h1]
    have hspan : b0 + 1 - a0 ≤ (hi - lo) / q + 1 := by
      by_cases hba : b0 < a0
      · have hzero : b0 + 1 - a0 = 0 := Nat.sub_eq_zero_of_le (by omega)
        rw [hzero]; exact Nat.zero_le _
      · have hdiff : q * (b0 - a0) ≤ hi - lo := by
          have hb_mul : q * b0 ≤ hi := Nat.mul_div_le hi q
          have ha_mul : lo ≤ q * a0 := by
            dsimp [a0]
            have hdm := Nat.div_add_mod (lo + q - 1) q
            have hlt := Nat.mod_lt (lo + q - 1) (by omega : 0 < q)
            omega
          have hsub : q * (b0 - a0) + q * a0 = q * b0 := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          omega
        have hdiv : b0 - a0 ≤ (hi - lo) / q :=
          (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by rw [Nat.mul_comm]; exact hdiff)
        omega
    exact Nat.le_trans hmono (Nat.le_trans (hcnt T) hspan)

/-- Counting integers in `[lo, hi]` congruent to `r (mod q)` is at most `(hi - lo) / q + 1`. -/
theorem count_in_mod_interval_le (T q r lo hi : Nat) (hq : 1 ≤ q) :
    sumTo (fun s => if lo ≤ s + 1 ∧ s + 1 ≤ hi ∧ (s + 1) % q = r then 1 else 0) T ≤
      (hi - lo) / q + 1 := by
  by_cases hle : hi < lo
  · have hz : ∀ k, sumTo (fun s => if lo ≤ s + 1 ∧ s + 1 ≤ hi ∧ (s + 1) % q = r then 1 else 0) k = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        simp only [sumTo, ih]
        have hnot : ¬ (lo ≤ k + 1 ∧ k + 1 ≤ hi ∧ (k + 1) % q = r) := by omega
        simp [hnot]
    rw [hz T]; exact Nat.zero_le _
  · by_cases hrq : q ≤ r
    · have hz : ∀ k, sumTo (fun s => if lo ≤ s + 1 ∧ s + 1 ≤ hi ∧ (s + 1) % q = r then 1 else 0) k = 0 := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
          simp only [sumTo, ih]
          have hlt := Nat.mod_lt (k + 1) (by omega : 0 < q)
          have hnot : ¬ (lo ≤ k + 1 ∧ k + 1 ≤ hi ∧ (k + 1) % q = r) := by omega
          simp [hnot]
      rw [hz T]; exact Nat.zero_le _
    · -- Induction on the length `L = hi - lo`: every `q` consecutive integers have at most 1 hit!
      have hblock : ∀ (a L : Nat),
          sumTo (fun t => if (a + t) % q = r then 1 else 0) (L + 1) ≤ L / q + 1 := by
        intro a L
        induction L using Nat.strongRecOn generalizing a with
        | ind L ih =>
          by_cases hLq : L < q
          · -- At most 1 element in [a, a + L] has residue r mod q!
            have hatmost1 : ∀ m, m ≤ q → sumTo (fun t => if (a + t) % q = r then 1 else 0) m ≤ 1 := by
              intro m hm
              -- If t1 < t2 < q, then (a + t1) % q ≠ (a + t2) % q!
              have hne : ∀ t1 t2, t1 < t2 → t2 < q → (a + t1) % q ≠ (a + t2) % q := by
                intro t1 t2 h12 h2q heq
                have h1 : ((a % q) + t1) % q = ((a % q) + t2) % q := by
                  rw [Nat.add_mod a t1, Nat.mod_eq_of_lt (by omega : t1 < q)] at heq
                  rw [Nat.add_mod a t2, Nat.mod_eq_of_lt h2q] at heq
                  exact heq
                have haq : a % q < q := Nat.mod_lt a (by omega)
                by_cases c1 : a % q + t1 < q <;> by_cases c2 : a % q + t2 < q
                · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h1; omega
                · have e2 : a % q + t2 = (a % q + t2 - q) + q := by omega
                  have hm2 : a % q + t2 - q < q := by omega
                  rw [Nat.mod_eq_of_lt c1, e2, Nat.add_mod_right, Nat.mod_eq_of_lt hm2] at h1; omega
                · omega
                · have e1 : a % q + t1 = (a % q + t1 - q) + q := by omega
                  have e2 : a % q + t2 = (a % q + t2 - q) + q := by omega
                  have hm1 : a % q + t1 - q < q := by omega
                  have hm2 : a % q + t2 - q < q := by omega
                  rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt hm1,
                      e2, Nat.add_mod_right, Nat.mod_eq_of_lt hm2] at h1; omega
              by_cases hex : ∃ t0 < m, (a + t0) % q = r
              · obtain ⟨t0, ht0, hrt0⟩ := hex
                have hpick : ∀ k, k ≤ m → sumTo (fun t => if (a + t) % q = r then 1 else 0) k ≤ 1 := by
                  intro k hk
                  induction k with
                  | zero => simp [sumTo]
                  | succ s ihs =>
                    simp only [sumTo]
                    by_cases hs : s = t0
                    · subst s
                      have hz : ∀ j, j ≤ t0 → sumTo (fun t => if (a + t) % q = r then 1 else 0) j = 0 := by
                        intro j hj; induction j with
                        | zero => rfl
                        | succ u ihu =>
                          simp only [sumTo, ihu (by omega)]
                          have hne' := hne u t0 (by omega) (by omega)
                          have hnf : (a + u) % q ≠ r := fun h => hne' (by omega)
                          simp [hnf]
                      rw [hz t0 (Nat.le_refl t0)]; simp [hrt0]
                    · have hnf : (a + s) % q ≠ r := by
                        intro h
                        by_cases hlt : s < t0
                        · exact hne s t0 hlt (by omega) (by omega)
                        · exact hne t0 s (by omega) (by omega) (by omega)
                      simp [hnf, ihs (by omega)]
                exact hpick m (Nat.le_refl m)
              · have hz : ∀ k, k ≤ m → sumTo (fun t => if (a + t) % q = r then 1 else 0) k = 0 := by
                  intro k hk; induction k with
                  | zero => rfl
                  | succ s ihs =>
                    simp only [sumTo, ihs (by omega)]
                    have hnf : (a + s) % q ≠ r := fun h => hex ⟨s, by omega, h⟩
                    simp [hnf]
                rw [hz m (Nat.le_refl m)]; omega
            exact Nat.le_trans (hatmost1 (L + 1) (by omega)) (Nat.le_add_left 1 (L / q))
          · -- Split [0, L + 1) = [0, q) ++ [q, L + 1)
            have hsplit : ∀ (f : Nat → Nat) (u v : Nat),
                sumTo f (u + v) = sumTo f u + sumTo (fun t => f (u + t)) v := by
              intro f u v; induction v with
              | zero => simp [sumTo]
              | succ v ihv =>
                have e : u + (v + 1) = (u + v) + 1 := by omega
                rw [e]; simp only [sumTo, ihv]; omega
            have heq : L + 1 = q + ((L - q) + 1) := by omega
            rw [heq, hsplit]
            have h1 : sumTo (fun t => if (a + t) % q = r then 1 else 0) q ≤ 1 := by
              have hlt_q : q - 1 < q := by omega
              have := ih (q - 1) (by omega) a
              have eq1 : q - 1 + 1 = q := by omega
              have eq2 : (q - 1) / q = 0 := Nat.div_eq_of_lt hlt_q
              rw [eq1, eq2] at this; exact this
            have h2 := ih (L - q) (by omega) (a + q)
            have hcongr : sumTo (fun t => if (a + (q + t)) % q = r then 1 else 0) (L - q + 1) =
                sumTo (fun t => if (a + q + t) % q = r then 1 else 0) (L - q + 1) := by
              apply sumTo_ext; intro t _
              have he : a + (q + t) = a + q + t := by omega
              rw [he]
            rw [hcongr]
            have hdiv : (L - q) / q + 1 = L / q := by
              have hq_pos : 0 < q := by omega
              have e : L = (L - q) + q := by omega
              conv => rhs; rw [e]
              rw [Nat.add_div_right _ hq_pos]
            omega
      -- Relate sumTo over [1, T] to sumTo over [lo, hi] = [lo, lo + (hi - lo)]
      have hshift : sumTo (fun s => if lo ≤ s + 1 ∧ s + 1 ≤ hi ∧ (s + 1) % q = r then 1 else 0) T ≤
          sumTo (fun t => if (lo + t) % q = r then 1 else 0) ((hi - lo) + 1) := by
        have hstep : ∀ K, sumTo (fun s => if lo ≤ s + 1 ∧ s + 1 ≤ hi ∧ (s + 1) % q = r then 1 else 0) K ≤
            sumTo (fun t => if (lo + t) % q = r then 1 else 0) (min (K + 1 - lo) (hi - lo + 1)) := by
          intro K
          induction K with
          | zero => simp [sumTo]
          | succ m ihm =>
            simp only [sumTo]
            by_cases hc : lo ≤ m + 1 ∧ m + 1 ≤ hi
            · have hmin1 : min (m + 1 + 1 - lo) (hi - lo + 1) = (m + 1 - lo) + 1 := by omega
              have hmin2 : min (m + 1 - lo) (hi - lo + 1) = m + 1 - lo := by omega
              rw [hmin1]; rw [hmin2] at ihm
              simp only [sumTo]
              have he : lo + (m + 1 - lo) = m + 1 := by omega
              rw [he]
              by_cases hr : (m + 1) % q = r <;> simp [hc, hr] <;> omega
            · have hnot : ¬ (lo ≤ m + 1 ∧ m + 1 ≤ hi ∧ (m + 1) % q = r) := by omega
              simp only [hnot, ↓reduceIte, Nat.add_zero]
              have hmono_sum : ∀ (f : Nat → Nat) a b, a ≤ b → sumTo f a ≤ sumTo f b := by
                intro f a b hab; induction hab with
                | refl => exact Nat.le_refl _
                | step _ ih => simp only [sumTo]; omega
              exact Nat.le_trans ihm (hmono_sum _ _ _ (by omega))
        have hmono_sum : ∀ (f : Nat → Nat) a b, a ≤ b → sumTo f a ≤ sumTo f b := by
          intro f a b hab; induction hab with
          | refl => exact Nat.le_refl _
          | step _ ih => simp only [sumTo]; omega
        exact Nat.le_trans (hstep T) (hmono_sum _ _ _ (Nat.min_le_right _ _))
      exact Nat.le_trans hshift (hblock lo (hi - lo))

/-! ## Section 1: Repaired Book Theorem 3.1 — Exact Zero-Error Cross-Band Anti-Tiling -/

/-- **Exact Zero-Error Discrete Triangular Lag-Sum Identity:**
    For EVERY `G : Nat` and `Δ ≥ 1`, letting `q := G / Δ` and `r := G % Δ`:
      `Δ · (G + 2 ∑_{u = 0}^{q - 1} (G - (u + 1) Δ)) = G² + r (Δ - r) ≥ G²`! -/
theorem tri_lag_sum_identity (G Δ : Nat) (hΔ : 1 ≤ Δ) :
    let q := G / Δ
    let r := G % Δ
    Δ * (G + 2 * sumTo (fun u => G - (u + 1) * Δ) q) = G * G + r * (Δ - r) := by
  intro q r
  have hG : G = q * Δ + r := by
    have := Nat.div_add_mod G Δ; rw [Nat.mul_comm] at this; exact this.symm
  have hr_lt : r < Δ := Nat.mod_lt G (by omega)
  have hsum : 2 * sumTo (fun u => G - (u + 1) * Δ) q = q * (q - 1) * Δ + 2 * q * r := by
    have hgen : ∀ k, k ≤ q →
        2 * sumTo (fun u => G - (u + 1) * Δ) k =
          k * (2 * q - k - 1) * Δ + 2 * k * r := by
      intro k hk
      induction k with
      | zero => simp [sumTo]
      | succ m ihm =>
        simp only [sumTo]
        have hih := ihm (by omega)
        have hsub : G - (m + 1) * Δ = (q - m - 1) * Δ + r := by
          have e : q * Δ = (q - m - 1) * Δ + (m + 1) * Δ := by
            rw [← Nat.add_mul]; congr 1; omega
          omega
        rw [Nat.mul_add, hih, hsub]
        have h1 : (m + 1) * (2 * q - (m + 1) - 1) = m * (2 * q - m - 1) + 2 * (q - m - 1) := by
          have hqm : m + 1 ≤ q := hk
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hqm
          have e1 : 2 * q - (m + 1) - 1 = m + 2 * d := by omega
          have e2 : 2 * q - m - 1 = m + 2 * d + 1 := by omega
          have e3 : q - m - 1 = d := by omega
          rw [e1, e2, e3]; grind
        rw [h1]; grind
    have hq_eq := hgen q (Nat.le_refl q)
    have hsubq : 2 * q - q - 1 = q - 1 := by omega
    rw [hsubq] at hq_eq
    exact hq_eq
  rw [hsum]
  have hqr : G + (q * (q - 1) * Δ + 2 * q * r) = q * q * Δ + 2 * q * r + r := by
    rw [hG]
    cases q with
    | zero => simp
    | succ q' =>
      simp only [Nat.add_sub_cancel]
      grind
  rw [hqr, hG]
  have hrΔ : r * (Δ - r) + r * r = r * Δ := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  grind

/-- **Repaired Book Theorem 3.1 (`crossBand_anti_tiling_exact`, Exact Zero-Error Rational-Slope Anti-Tiling):**
    Let `π ∈ S_n` have `m ≥ 1` strictly increasing left prefix indices `i_0 < … < i_{m-1}` and
    `m` strictly increasing right prefix indices `j_0 < … < j_{m-1}` (`i_{m-1} < j_0`, `j_{m-1} ≤ n`)
    whose smallest cross-difference lies in `[T/2, T]` (`T ≤ 2 (P(j_0) - P(i_{m-1}))`), sitting in
    parallel rational-slope bands (`a, q ≥ 1`):
      `L₁ + a k ≤ q · P(i_k) ≤ L₁ + a k + H₁`  and  `L₂ + a k ≤ q · P(j_k) ≤ L₂ + a k + H₂`.
    Setting `W := (H₁ + H₂) / q + 1`, `Δ := (H₁ + H₂) / a + 1`, `G := m - W`, `r := G % Δ`:
      `Δ · upperHalfExcessCollisions n π ≥ G² + r (Δ - r) ≥ G²`! -/
theorem crossBand_anti_tiling_exact (n m a q L1 L2 H1 H2 : Nat)
    (hm : 1 ≤ m) (ha : 1 ≤ a) (hq : 1 ≤ q)
    (π : Nat → Nat) (hp : IsPerm n π)
    (i j : Nat → Nat)
    (hi_mono : ∀ u v, u < v → v < m → i u < i v)
    (hj_mono : ∀ u v, u < v → v < m → j u < j v)
    (hsep : i (m - 1) < j 0) (hj_le : j (m - 1) ≤ n)
    (hup_min : rangeSum π 0 n ≤ 2 * (rangeSum π 0 (j 0) - rangeSum π 0 (i (m - 1))))
    (hband1 : ∀ k < m, L1 + a * k ≤ q * rangeSum π 0 (i k) ∧ q * rangeSum π 0 (i k) ≤ L1 + a * k + H1)
    (hband2 : ∀ k < m, L2 + a * k ≤ q * rangeSum π 0 (j k) ∧ q * rangeSum π 0 (j k) ≤ L2 + a * k + H2) :
    let W := (H1 + H2) / q + 1
    let Δ := (H1 + H2) / a + 1
    let G := m - W
    let r := G % Δ
    G * G + r * (Δ - r) ≤ Δ * upperHalfExcessCollisions n π ∧
    G * G ≤ Δ * upperHalfExcessCollisions n π := by
  intro W Δ G r
  have hΔ_pos : 1 ≤ Δ := Nat.le_add_left 1 _
  have haΔ : H1 + H2 + 1 ≤ a * Δ := by
    dsimp [Δ]
    have hdm := Nat.div_add_mod (H1 + H2) a
    have hlt := Nat.mod_lt (H1 + H2) (by omega : 0 < a)
    rw [Nat.mul_add, Nat.mul_one]; omega
  -- If G = 0, trivial!
  by_cases hG0 : G = 0
  · have hr0 : r = 0 := by dsimp [r]; rw [hG0]; simp
    rw [hG0, hr0]; simp
  · have hG_pos : 1 ≤ G := by omega
    have hpos_π : ∀ t, t < n → 1 ≤ π t := fun t ht => (hp.1 t ht).1
    have hP_mono : ∀ x y, x ≤ y → rangeSum π 0 x ≤ rangeSum π 0 y := by
      intro x y hxy
      have hadd := rangeSum_add π 0 x (y - x)
      rw [Nat.zero_add, Nat.add_sub_cancel' hxy] at hadd; omega
    have hi_le : ∀ k < m, i k ≤ i (m - 1) := fun k hk => by
      by_cases heq : k = m - 1
      · rw [heq]; exact Nat.le_refl _
      · exact Nat.le_of_lt (hi_mono k (m - 1) (by omega) (by omega))
    have hj_ge : ∀ k < m, j 0 ≤ j k := fun k hk => by
      by_cases heq : k = 0
      · rw [heq]; exact Nat.le_refl _
      · exact Nat.le_of_lt (hj_mono 0 k (by omega) hk)
    have hj_ub : ∀ k < m, j k ≤ n := fun k hk => by
      by_cases heq : k = m - 1
      · rw [heq]; exact hj_le
      · exact Nat.le_trans (Nat.le_of_lt (hj_mono k (m - 1) (by omega) (by omega))) hj_le
    -- Build the Nodup list of ALL m^2 cross pairs (i u, j v) for u < m, v < m!
    let pairs : List (Nat × Nat) :=
      (List.range m).flatMap fun u => (List.range m).map fun v => (i u, j v)
    have hi_inj : ∀ u1 u2, u1 < m → u2 < m → i u1 = i u2 → u1 = u2 := by
      intro u1 u2 h1 h2 heq
      by_cases hlt : u1 < u2
      · have := hi_mono u1 u2 hlt h2; omega
      · by_cases hgt : u2 < u1
        · have := hi_mono u2 u1 hgt h1; omega
        · omega
    have hj_inj : ∀ v1 v2, v1 < m → v2 < m → j v1 = j v2 → v1 = v2 := by
      intro v1 v2 h1 h2 heq
      by_cases hlt : v1 < v2
      · have := hj_mono v1 v2 hlt h2; omega
      · by_cases hgt : v2 < v1
        · have := hj_mono v2 v1 hgt h1; omega
        · omega
    have hpairs_nd : pairs.Nodup := by
      unfold pairs
      have hfm : ∀ (l : List Nat), l.Nodup → (∀ u ∈ l, u < m) →
          (l.flatMap fun u => (List.range m).map fun v => (i u, j v)).Nodup := by
        intro l hl hlt
        induction l with
        | nil => simp
        | cons u us ih =>
          have ⟨hu_not, hus⟩ := List.nodup_cons.mp hl
          have hu_lt := hlt u List.mem_cons_self
          simp only [List.flatMap_cons]
          have h1 : ((List.range m).map fun v => (i u, j v)).Nodup := by
            have hm' : ∀ (L : List Nat), L.Nodup → (∀ v ∈ L, v < m) →
                (L.map fun v => (i u, j v)).Nodup := by
              intro L hL hLv; induction L with
              | nil => simp
              | cons v vs ihv =>
                have ⟨hv_not, hvs⟩ := List.nodup_cons.mp hL
                refine List.nodup_cons.mpr ⟨?_, ihv hvs (fun x hx => hLv x (List.mem_cons_of_mem v hx))⟩
                intro hmem; rw [List.mem_map] at hmem; obtain ⟨v', hv', heq⟩ := hmem
                have hjv : j v' = j v := by injection heq
                have := hj_inj v' v (hLv v' (List.mem_cons_of_mem v hv')) (hLv v List.mem_cons_self) hjv
                exact hv_not (this ▸ hv')
            exact hm' (List.range m) List.nodup_range (fun v hv => List.mem_range.mp hv)
          have h2 := ih hus (fun x hx => hlt x (List.mem_cons_of_mem u hx))
          have hdisj : ∀ p ∈ (List.range m).map (fun v => (i u, j v)),
              p ∉ us.flatMap (fun u' => (List.range m).map fun v => (i u', j v)) := by
            intro p hp1 hp2
            rw [List.mem_map] at hp1; obtain ⟨v1, _, rfl⟩ := hp1
            rw [List.mem_flatMap] at hp2; obtain ⟨u', hu', hmp⟩ := hp2
            rw [List.mem_map] at hmp; obtain ⟨v2, _, heq⟩ := hmp
            have hiu : i u' = i u := by injection heq
            have := hi_inj u' u (hlt u' (List.mem_cons_of_mem u hu')) hu_lt hiu
            exact hu_not (this ▸ hu')
          exact nodup_append_disj _ _ h1 h2 hdisj
      exact hfm (List.range m) List.nodup_range (fun u hu => List.mem_range.mp hu)
    have hpairs_valid : ∀ p ∈ pairs, p.1 < p.2 ∧ p.2 ≤ n := by
      intro p hp_mem
      rw [List.mem_flatMap] at hp_mem; obtain ⟨u, hu, hmp⟩ := hp_mem
      rw [List.mem_map] at hmp; obtain ⟨v, hv, rfl⟩ := hmp
      have hu' := List.mem_range.mp hu; have hv' := List.mem_range.mp hv
      exact ⟨Nat.lt_of_le_of_lt (hi_le u hu') (Nat.lt_of_lt_of_le hsep (hj_ge v hv')), hj_ub v hv'⟩
    let qG : Nat := G / Δ
    let K : Nat := 2 * qG + 1
    have hqGΔ_lt : qG * Δ < m := by
      have h1 : qG * Δ ≤ G := by dsimp [qG]; rw [Nat.mul_comm]; exact Nat.mul_div_le G Δ
      have hW_pos : 1 ≤ W := Nat.le_add_left 1 _
      dsimp [G] at h1 ⊢; omega
    let loI : Nat → Int := fun idx =>
      (L2 : Int) - (L1 : Int) + (a : Int) * ((idx : Int) - (qG : Int)) * (Δ : Int) - (H1 : Int)
    let hiI : Nat → Int := fun idx =>
      (L2 : Int) - (L1 : Int) + (a : Int) * ((idx : Int) - (qG : Int)) * (Δ : Int) + (H2 : Int)
    let T : Nat := rangeSum π 0 n
    let B : Nat → Nat → Bool := fun idx s =>
      decide (T ≤ 2 * s) && decide (loI idx ≤ (q : Int) * (s : Int) ∧ (q : Int) * (s : Int) ≤ hiI idx)
    have hB_up : ∀ idx < K, ∀ s, 1 ≤ s → s ≤ T → B idx s = true → T ≤ 2 * s := by
      intro idx _ s _ _ hBs
      dsimp [B] at hBs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hBs
      exact hBs.1
    have hB_disj : ∀ u1 u2, u1 < K → u2 < K → u1 ≠ u2 → ∀ s, B u1 s = true → B u2 s = false := by
      intro u1 u2 _ _ hne s h1
      dsimp [B] at h1 ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      have hnot : ¬ (loI u2 ≤ (q : Int) * (s : Int) ∧ (q : Int) * (s : Int) ≤ hiI u2) := by
        intro h2
        have haΔI : (H1 : Int) + (H2 : Int) + 1 ≤ (a : Int) * (Δ : Int) := by
          have := Int.ofNat_le.mpr haΔ; push_cast at this; grind
        by_cases hlt : u1 < u2
        · have hdiff : (1 : Int) ≤ (u2 : Int) - (u1 : Int) := by omega
          have hstep := Int.mul_le_mul_of_nonneg_left hdiff (show (0 : Int) ≤ (a : Int) * (Δ : Int) by
            exact Int.mul_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg Δ))
          have hgap : hiI u1 < loI u2 := by dsimp [loI, hiI]; grind
          omega
        · have hdiff : (1 : Int) ≤ (u1 : Int) - (u2 : Int) := by omega
          have hstep := Int.mul_le_mul_of_nonneg_left hdiff (show (0 : Int) ≤ (a : Int) * (Δ : Int) by
            exact Int.mul_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg Δ))
          have hgap : hiI u2 < loI u1 := by dsimp [loI, hiI]; grind
          omega
      have h2f : decide (loI u2 ≤ (q : Int) * (s : Int) ∧ (q : Int) * (s : Int) ≤ hiI u2) = false := by
        simp [hnot]
      rw [h2f, Bool.and_false]
    have hcore := disjoint_buckets_excess_le_upperHalf n K π hp pairs hpairs_nd hpairs_valid B hB_up hB_disj
    dsimp only at hcore
    let vals := pairs.map (fun p => rangeSum π 0 p.2 - rangeSum π 0 p.1)
    -- Upper bound each bucket's integer capacity by W = (H1 + H2) / q + 1!
    have hcap : ∀ idx < K, sumTo (fun s => if B idx (s + 1) then 1 else 0) T ≤ W := by
      intro idx _
      by_cases hhi_neg : hiI idx < 0
      · have hz : ∀ k, sumTo (fun s => if B idx (s + 1) then 1 else 0) k = 0 := by
          intro k; induction k with
          | zero => rfl
          | succ r ihr =>
            simp only [sumTo, ihr]
            have hnot : B idx (r + 1) = false := by
              dsimp [B]
              have hqpos : 0 ≤ (q : Int) * ((r : Int) + 1) :=
                Int.mul_nonneg (Int.natCast_nonneg q) (by omega)
              have hf : ¬ (loI idx ≤ (q : Int) * ((r : Int) + 1) ∧
                  (q : Int) * ((r : Int) + 1) ≤ hiI idx) := by omega
              have hdec : decide (loI idx ≤ (q : Int) * ((r : Int) + 1) ∧
                  (q : Int) * ((r : Int) + 1) ≤ hiI idx) = false := decide_eq_false hf
              rw [hdec, Bool.and_false]
            simp [hnot]
        rw [hz T]; exact Nat.zero_le W
      · have hhi_nn : 0 ≤ hiI idx := by omega
        let loN : Nat := (loI idx).toNat
        let hiN : Nat := (hiI idx).toNat
        have hdiff_le : hiN - loN ≤ H1 + H2 := by dsimp [loN, hiN, loI, hiI]; omega
        have hsub_cnt : sumTo (fun s => if B idx (s + 1) then 1 else 0) T ≤
            sumTo (fun s => if loN ≤ q * (s + 1) ∧ q * (s + 1) ≤ hiN then 1 else 0) T := by
          apply sumTo_mono; intro s _
          by_cases hB : B idx (s + 1) = true
          · have hB_orig := hB
            dsimp [B] at hB
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
            have h1 : loN ≤ q * (s + 1) ∧ q * (s + 1) ≤ hiN := by
              dsimp [loN, hiN]
              have hqs : ((q * (s + 1) : Nat) : Int) = (q : Int) * ((s : Int) + 1) := by
                rw [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
              omega
            simp only [hB_orig, h1, and_self, ↓reduceIte]; exact Nat.le_refl 1
          · simp [hB]
        have h1 := count_in_scaled_interval_le T q loN hiN hq
        have h2 : (hiN - loN) / q + 1 ≤ W := by
          dsimp [W]; exact Nat.add_le_add_right (Nat.div_le_div_right hdiff_le) 1
        exact Nat.le_trans hsub_cnt (Nat.le_trans h1 h2)
    -- Lower bound (vals.filter (B idx)).length by m - |idx - qG| * Δ!
    have hhit : ∀ idx < K,
        let dist := if qG ≤ idx then idx - qG else qG - idx
        m - dist * Δ ≤ (vals.filter (B idx)).length := by
      intro idx hidx dist
      let lagPairs : List (Nat × Nat) :=
        if qG ≤ idx then
          (List.range (m - (idx - qG) * Δ)).map fun u => (i u, j (u + (idx - qG) * Δ))
        else
          (List.range (m - (qG - idx) * Δ)).map fun v => (i (v + (qG - idx) * Δ), j v)
      have hlen_lp : lagPairs.length = m - dist * Δ := by
        dsimp [lagPairs, dist]
        by_cases h : qG ≤ idx <;> simp [h]
      have hlp_nd : lagPairs.Nodup := by
        dsimp [lagPairs]
        have hmap_nd : ∀ (k : Nat) (f : Nat → Nat × Nat),
            (∀ a b, a < k → b < k → f a = f b → a = b) → ((List.range k).map f).Nodup := by
          intro k f hf
          have hg : ∀ (L : List Nat), L.Nodup → (∀ x ∈ L, x < k) → (L.map f).Nodup := by
            intro L hL hLk; induction L with
            | nil => simp
            | cons a as iha =>
              have ⟨ha, has⟩ := List.nodup_cons.mp hL
              refine List.nodup_cons.mpr ⟨?_, iha has (fun x hx => hLk x (List.mem_cons_of_mem a hx))⟩
              intro hm; rw [List.mem_map] at hm; obtain ⟨b, hb, hfb⟩ := hm
              have := hf b a (hLk b (List.mem_cons_of_mem a hb)) (hLk a List.mem_cons_self) hfb
              exact ha (this ▸ hb)
          exact hg (List.range k) List.nodup_range (fun x hx => List.mem_range.mp hx)
        by_cases h : qG ≤ idx
        · simp only [h, ↓reduceIte]
          exact hmap_nd _ _ (fun a b ha hb heq => hi_inj a b (by omega) (by omega) (by injection heq))
        · simp only [h, ↓reduceIte]
          exact hmap_nd _ _ (fun a b ha hb heq => hj_inj a b (by omega) (by omega) (by injection heq))
      have hlp_sub : ∀ p ∈ lagPairs, p ∈ pairs ∧ B idx (rangeSum π 0 p.2 - rangeSum π 0 p.1) = true := by
        intro p hp_mem
        dsimp [lagPairs] at hp_mem
        by_cases h : qG ≤ idx
        · simp only [h, ↓reduceIte, List.mem_map, List.mem_range] at hp_mem
          obtain ⟨u, hu, rfl⟩ := hp_mem
          let v := u + (idx - qG) * Δ
          have hv : v < m := by dsimp [v]; omega
          have hmem_p : (i u, j v) ∈ pairs := by
            dsimp [pairs]; rw [List.mem_flatMap]
            exact ⟨u, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩⟩
          have hup_uv : T ≤ 2 * (rangeSum π 0 (j v) - rangeSum π 0 (i u)) := by
            have h1 := hP_mono (i u) (i (m - 1)) (hi_le u (by omega))
            have h2 := hP_mono (j 0) (j v) (hj_ge v hv)
            dsimp [T]; omega
          have hb1 := hband1 u (by omega)
          have hb2 := hband2 v hv
          have hP_lt : rangeSum π 0 (i u) ≤ rangeSum π 0 (j v) :=
            hP_mono _ _ (Nat.le_of_lt (Nat.lt_of_le_of_lt (hi_le u (by omega)) (Nat.lt_of_lt_of_le hsep (hj_ge v hv))))
          have hdiff_q : q * (rangeSum π 0 (j v) - rangeSum π 0 (i u)) + q * rangeSum π 0 (i u) =
              q * rangeSum π 0 (j v) := by rw [← Nat.mul_add, Nat.sub_add_cancel hP_lt]
          have hband_ok : loI idx ≤ (q : Int) * ((rangeSum π 0 (j v) - rangeSum π 0 (i u) : Nat) : Int) ∧
              (q : Int) * ((rangeSum π 0 (j v) - rangeSum π 0 (i u) : Nat) : Int) ≤ hiI idx := by
            have h1 := Int.ofNat_le.mpr hb1.1; have h2 := Int.ofNat_le.mpr hb1.2
            have h3 := Int.ofNat_le.mpr hb2.1; have h4 := Int.ofNat_le.mpr hb2.2
            have h5 : ((q * (rangeSum π 0 (j v) - rangeSum π 0 (i u)) + q * rangeSum π 0 (i u) : Nat) : Int) =
                ((q * rangeSum π 0 (j v) : Nat) : Int) := congrArg Int.ofNat hdiff_q
            simp only [Int.natCast_add, Int.natCast_mul] at h1 h2 h3 h4 h5
            have hsub_nat : ((idx - qG : Nat) : Int) = (idx : Int) - (qG : Int) := Int.natCast_sub h
            have hv_eq : (v : Int) - (u : Int) = ((idx : Int) - (qG : Int)) * (Δ : Int) := by
              change ((u + (idx - qG) * Δ : Nat) : Int) - (u : Int) = _
              rw [Int.natCast_add, Int.natCast_mul, hsub_nat]
              omega
            have hmul_a : (a : Int) * (v : Int) - (a : Int) * (u : Int) =
                (a : Int) * ((idx : Int) - (qG : Int)) * (Δ : Int) := by
              rw [← Int.mul_sub, hv_eq, Int.mul_assoc]
            dsimp [loI, hiI]; omega
          refine ⟨hmem_p, ?_⟩
          dsimp [B]; simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hup_uv, hband_ok⟩
        · simp only [h, ↓reduceIte, List.mem_map, List.mem_range] at hp_mem
          obtain ⟨v, hv, rfl⟩ := hp_mem
          let u := v + (qG - idx) * Δ
          have hu : u < m := by dsimp [u]; omega
          have hmem_p : (i u, j v) ∈ pairs := by
            dsimp [pairs]; rw [List.mem_flatMap]
            exact ⟨u, List.mem_range.mpr hu, List.mem_map.mpr ⟨v, List.mem_range.mpr (by omega), rfl⟩⟩
          have hup_uv : T ≤ 2 * (rangeSum π 0 (j v) - rangeSum π 0 (i u)) := by
            have h1 := hP_mono (i u) (i (m - 1)) (hi_le u hu)
            have h2 := hP_mono (j 0) (j v) (hj_ge v (by omega))
            dsimp [T]; omega
          have hb1 := hband1 u hu
          have hb2 := hband2 v (by omega)
          have hP_lt : rangeSum π 0 (i u) ≤ rangeSum π 0 (j v) :=
            hP_mono _ _ (Nat.le_of_lt (Nat.lt_of_le_of_lt (hi_le u hu) (Nat.lt_of_lt_of_le hsep (hj_ge v (by omega)))))
          have hdiff_q : q * (rangeSum π 0 (j v) - rangeSum π 0 (i u)) + q * rangeSum π 0 (i u) =
              q * rangeSum π 0 (j v) := by rw [← Nat.mul_add, Nat.sub_add_cancel hP_lt]
          have hband_ok : loI idx ≤ (q : Int) * ((rangeSum π 0 (j v) - rangeSum π 0 (i u) : Nat) : Int) ∧
              (q : Int) * ((rangeSum π 0 (j v) - rangeSum π 0 (i u) : Nat) : Int) ≤ hiI idx := by
            have h1 := Int.ofNat_le.mpr hb1.1; have h2 := Int.ofNat_le.mpr hb1.2
            have h3 := Int.ofNat_le.mpr hb2.1; have h4 := Int.ofNat_le.mpr hb2.2
            have h5 : ((q * (rangeSum π 0 (j v) - rangeSum π 0 (i u)) + q * rangeSum π 0 (i u) : Nat) : Int) =
                ((q * rangeSum π 0 (j v) : Nat) : Int) := congrArg Int.ofNat hdiff_q
            simp only [Int.natCast_add, Int.natCast_mul] at h1 h2 h3 h4 h5
            have hle_ig : idx ≤ qG := by omega
            have hsub_nat : ((qG - idx : Nat) : Int) = (qG : Int) - (idx : Int) := Int.natCast_sub hle_ig
            have hu_eq : (v : Int) - (u : Int) = ((idx : Int) - (qG : Int)) * (Δ : Int) := by
              change (v : Int) - ((v + (qG - idx) * Δ : Nat) : Int) = _
              rw [Int.natCast_add, Int.natCast_mul, hsub_nat]
              have hneg : -(((qG : Int) - (idx : Int)) * (Δ : Int)) = ((idx : Int) - (qG : Int)) * (Δ : Int) := by
                rw [← Int.neg_mul, Int.neg_sub]
              omega
            have hmul_a : (a : Int) * (v : Int) - (a : Int) * (u : Int) =
                (a : Int) * ((idx : Int) - (qG : Int)) * (Δ : Int) := by
              rw [← Int.mul_sub, hu_eq, Int.mul_assoc]
            dsimp [loI, hiI]; omega
          refine ⟨hmem_p, ?_⟩
          dsimp [B]; simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hup_uv, hband_ok⟩
      have hcp := countP_map_le_of_nodup_subset lagPairs pairs
        (fun p => rangeSum π 0 p.2 - rangeSum π 0 p.1) (B idx) hlp_nd (fun p hp => (hlp_sub p hp).1)
      have hall_true : (lagPairs.map (fun p => rangeSum π 0 p.2 - rangeSum π 0 p.1)).countP (B idx) = lagPairs.length := by
        have hgo : ∀ (L : List (Nat × Nat)),
            (∀ p ∈ L, B idx (rangeSum π 0 p.2 - rangeSum π 0 p.1) = true) →
            (L.map (fun p => rangeSum π 0 p.2 - rangeSum π 0 p.1)).countP (B idx) = L.length := by
          intro L hL; induction L with
          | nil => simp
          | cons x xs ihx =>
            simp only [List.map_cons, List.countP_cons, List.length_cons, hL x List.mem_cons_self, ↓reduceIte]
            rw [ihx (fun p hp => hL p (List.mem_cons_of_mem x hp))]
        exact hgo lagPairs (fun p hp => (hlp_sub p hp).2)
      rw [hall_true, hlen_lp, List.countP_eq_length_filter] at hcp
      exact hcp
    -- Combine hhit, hcap, and hcore!
    have hsum_lb : G + 2 * sumTo (fun u => G - (u + 1) * Δ) qG ≤
        sumTo (fun idx => (vals.filter (B idx)).length - sumTo (fun s => if B idx (s + 1) then 1 else 0) T) K := by
      have htri_eq : sumTo (fun idx =>
          G - (if qG ≤ idx then idx - qG else qG - idx) * Δ) K =
          G + 2 * sumTo (fun u => G - (u + 1) * Δ) qG := by
        have hsplit : ∀ (f : Nat → Nat) (a b : Nat),
            sumTo f (a + b) = sumTo f a + sumTo (fun t => f (a + t)) b := by
          intro f a b; induction b with
          | zero => simp [sumTo]
          | succ b ihb =>
            have e : a + (b + 1) = (a + b) + 1 := by omega
            rw [e]; simp only [sumTo, ihb]; omega
        have hKeq : K = qG + (1 + qG) := by dsimp [K]; omega
        rw [hKeq, hsplit, hsplit]
        have hmid : sumTo (fun t => G - (if qG ≤ qG + t then qG + t - qG else qG - (qG + t)) * Δ) 1 = G := by
          simp [sumTo]
        have hright : sumTo (fun t => G - (if qG ≤ qG + (1 + t) then qG + (1 + t) - qG else qG - (qG + (1 + t))) * Δ) qG =
            sumTo (fun u => G - (u + 1) * Δ) qG := by
          apply sumTo_ext; intro u _
          have h1 : qG ≤ qG + (1 + u) := by omega
          have h2 : qG + (1 + u) - qG = u + 1 := by omega
          simp [h1, h2]
        have hleft : sumTo (fun idx => G - (if qG ≤ idx then idx - qG else qG - idx) * Δ) qG =
            sumTo (fun u => G - (u + 1) * Δ) qG := by
          have hrev := sumTo_rev (fun u => G - (u + 1) * Δ) qG
          rw [← hrev]
          apply sumTo_ext; intro idx hidx
          have h1 : ¬ (qG ≤ idx) := by omega
          have h2 : qG - 1 - idx + 1 = qG - idx := by omega
          simp [h1, h2]
        rw [hmid, hright, hleft]; omega
      rw [← htri_eq]
      apply sumTo_mono; intro idx hidx
      have hh := hhit idx hidx
      have hc := hcap idx hidx
      dsimp only at hh
      dsimp [G]; omega
    have hcomb := Nat.le_trans hsum_lb hcore
    have hid := tri_lag_sum_identity G Δ hΔ_pos
    dsimp only at hid
    have hmul := Nat.mul_le_mul_left Δ hcomb
    rw [hid] at hmul
    exact ⟨hmul, by omega⟩

/-- **Sidon / Zero-Upper-Half-Collision Corollary of Book Theorem 3.1:**
    If `upperHalfExcessCollisions n π = 0`, then any cross-band pair has `m ≤ (H₁ + H₂)/q + 1`. -/
theorem crossBand_sidon_corollary (n m a q L1 L2 H1 H2 : Nat)
    (hm : 1 ≤ m) (ha : 1 ≤ a) (hq : 1 ≤ q)
    (π : Nat → Nat) (hp : IsPerm n π)
    (i j : Nat → Nat)
    (hi_mono : ∀ u v, u < v → v < m → i u < i v)
    (hj_mono : ∀ u v, u < v → v < m → j u < j v)
    (hsep : i (m - 1) < j 0) (hj_le : j (m - 1) ≤ n)
    (hup_min : rangeSum π 0 n ≤ 2 * (rangeSum π 0 (j 0) - rangeSum π 0 (i (m - 1))))
    (hband1 : ∀ k < m, L1 + a * k ≤ q * rangeSum π 0 (i k) ∧ q * rangeSum π 0 (i k) ≤ L1 + a * k + H1)
    (hband2 : ∀ k < m, L2 + a * k ≤ q * rangeSum π 0 (j k) ∧ q * rangeSum π 0 (j k) ≤ L2 + a * k + H2)
    (hzero : upperHalfExcessCollisions n π = 0) :
    m ≤ (H1 + H2) / q + 1 := by
  have h := (crossBand_anti_tiling_exact n m a q L1 L2 H1 H2 hm ha hq π hp i j
    hi_mono hj_mono hsep hj_le hup_min hband1 hband2).2
  rw [hzero, Nat.mul_zero] at h
  have hG0 : m - ((H1 + H2) / q + 1) = 0 := by
    by_cases hz : m - ((H1 + H2) / q + 1) = 0
    · exact hz
    · have hpos : 1 ≤ (m - ((H1 + H2) / q + 1)) * (m - ((H1 + H2) / q + 1)) :=
        Nat.mul_pos (by omega) (by omega)
      omega
  omega

/-- **Unconditional `< 7/16` Corollary for Cross-Band Families (Zero `5:3` / `CurvedMacroShape`):**
    Any family of permutations satisfying the rational-slope cross-band hypothesis with
    `G² / (Δ n²) ≥ u / v - O(1/n)` and `u / v > 7 / 19000` is unconditionally `< 7/16`! -/
theorem crossBand_erdos34_below_7_16 (P : Nat → (Nat → Nat) → Prop) (u v : Nat)
    (hv : 0 < v) (hgt : 7 * v < 19000 * u)
    (hFam : ∃ N_b C_b : Nat, ∀ (n : Nat) (π : Nat → Nat),
      IsPerm n π → N_b ≤ n → P n π →
      ∃ (m a q L1 L2 H1 H2 : Nat) (i j : Nat → Nat),
        1 ≤ m ∧ 1 ≤ a ∧ 1 ≤ q ∧
        (∀ x y, x < y → y < m → i x < i y) ∧
        (∀ x y, x < y → y < m → j x < j y) ∧
        i (m - 1) < j 0 ∧ j (m - 1) ≤ n ∧
        rangeSum π 0 n ≤ 2 * (rangeSum π 0 (j 0) - rangeSum π 0 (i (m - 1))) ∧
        (∀ k < m, L1 + a * k ≤ q * rangeSum π 0 (i k) ∧ q * rangeSum π 0 (i k) ≤ L1 + a * k + H1) ∧
        (∀ k < m, L2 + a * k ≤ q * rangeSum π 0 (j k) ∧ q * rangeSum π 0 (j k) ≤ L2 + a * k + H2) ∧
        let W := (H1 + H2) / q + 1
        let Δ := (H1 + H2) / a + 1
        let G := m - W
        u * Δ * (n * n) ≤ v * (G * G) + C_b * Δ * n) :
    ∃ U D C : Nat, 0 < D ∧ 16 * U < 7 * D ∧ ∀ (n : Nat) (π : Nat → Nat),
      IsPerm n π → P n π →
      D * distinctSumCount n π ≤ U * (n * n) + C * n := by
  apply upperHalf_excess_implies_below_7_16 P u v hv hgt
  obtain ⟨N_b, C_b, hF⟩ := hFam
  refine ⟨N_b, C_b, fun n π hp hn hP => ?_⟩
  obtain ⟨m, a, q, L1, L2, H1, H2, i, j, hm, ha, hq, hi, hj, hsep, hjle, hup, hb1, hb2, hrate⟩ :=
    hF n π hp hn hP
  have hcb := (crossBand_anti_tiling_exact n m a q L1 L2 H1 H2 hm ha hq π hp i j
    hi hj hsep hjle hup hb1 hb2).2
  let Δ := (H1 + H2) / a + 1
  have hΔ_pos : 0 < Δ := Nat.succ_pos _
  have hmul : Δ * (u * (n * n)) ≤ Δ * (v * upperHalfExcessCollisions n π + C_b * n) := by
    have hv_cb := Nat.mul_le_mul_left v hcb
    dsimp [Δ] at hrate hv_cb ⊢
    have e1 : ((H1 + H2) / a + 1) * (u * (n * n)) = u * ((H1 + H2) / a + 1) * (n * n) := by grind
    have e2 : ((H1 + H2) / a + 1) * (v * upperHalfExcessCollisions n π + C_b * n) =
        v * (((H1 + H2) / a + 1) * upperHalfExcessCollisions n π) + C_b * ((H1 + H2) / a + 1) * n := by grind
    omega
  exact Nat.le_of_mul_le_mul_left hmul hΔ_pos

/-- **Formal Proof that `q = 1` Contiguous Wings are Always Vacuous (`G = 0`):**
    If two disjoint contiguous wings `i_k = i_0 + k` and `j_k = j_0 + k` (`0 ≤ k < m`, `m ≥ 2`)
    in ANY permutation `π ∈ S_n` lie inside `q = 1` bands `[L₁ + a k, L₁ + a k + H₁]` and
    `[L₂ + a k, L₂ + a k + H₂]`, then all `2(m - 1)` distinct permutation entries
    `{π(i_0 + k), π(j_0 + k) : k < m - 1}` lie inside `[a - max H₁ H₂, a + max H₁ H₂]`
    (which has at most `2 max H₁ H₂ + 1` integers), forcing `m ≤ H₁ + H₂ + 1` and `G = 0`! -/
theorem contiguous_q1_wings_vacuous (n m a L1 L2 H1 H2 i0 j0 : Nat)
    (hm : 2 ≤ m) (hdisj : i0 + m ≤ j0) (hj_le : j0 + m ≤ n + 1)
    (π : Nat → Nat) (hp : IsPerm n π)
    (hband1 : ∀ k < m, L1 + a * k ≤ rangeSum π 0 (i0 + k) ∧ rangeSum π 0 (i0 + k) ≤ L1 + a * k + H1)
    (hband2 : ∀ k < m, L2 + a * k ≤ rangeSum π 0 (j0 + k) ∧ rangeSum π 0 (j0 + k) ≤ L2 + a * k + H2) :
    m ≤ H1 + H2 + 1 ∧ m - ((H1 + H2) / 1 + 1) = 0 := by
  let H := max H1 H2
  let lo := a - H
  let hi := a + H
  -- Every π(i0 + k) and π(j0 + k) for k < m - 1 lies in [lo, hi]!
  have hstep_in : ∀ k < m - 1, (lo ≤ π (i0 + k) ∧ π (i0 + k) ≤ hi) ∧
      (lo ≤ π (j0 + k) ∧ π (j0 + k) ≤ hi) := by
    intro k hk
    have h1a := hband1 k (by omega)
    have h1b := hband1 (k + 1) (by omega)
    have h2a := hband2 k (by omega)
    have h2b := hband2 (k + 1) (by omega)
    have hs1 : rangeSum π 0 (i0 + (k + 1)) = rangeSum π 0 (i0 + k) + π (i0 + k) := by
      have e : i0 + (k + 1) = (i0 + k) + 1 := by omega
      rw [e]; simp [rangeSum]
    have hs2 : rangeSum π 0 (j0 + (k + 1)) = rangeSum π 0 (j0 + k) + π (j0 + k) := by
      have e : j0 + (k + 1) = (j0 + k) + 1 := by omega
      rw [e]; simp [rangeSum]
    have ha1 : a * (k + 1) = a * k + a := by rw [Nat.mul_add, Nat.mul_one]
    rw [ha1] at h1b h2b
    dsimp [lo, hi, H]
    have hH1 : H1 ≤ max H1 H2 := Nat.le_max_left _ _
    have hH2 : H2 ≤ max H1 H2 := Nat.le_max_right _ _
    omega
  -- List of 2 * (m - 1) distinct entries inside List.range' lo (hi - lo + 1)
  let idxs : List Nat :=
    (List.range (m - 1)).map (fun k => i0 + k) ++ (List.range (m - 1)).map (fun k => j0 + k)
  let vals : List Nat := idxs.map π
  have hvals_len : vals.length = 2 * (m - 1) := by simp [vals, idxs]; omega
  have hidxs_nd : idxs.Nodup := by
    have hnd_shift : ∀ s : Nat, ((List.range (m - 1)).map (fun k => s + k)).Nodup := by
      intro s
      have hg : ∀ (L : List Nat), L.Nodup → (L.map (fun k => s + k)).Nodup := by
        intro L hL; induction L with
        | nil => simp
        | cons x xs ihx =>
          have ⟨hx, hxs⟩ := List.nodup_cons.mp hL
          refine List.nodup_cons.mpr ⟨?_, ihx hxs⟩
          intro hm; rw [List.mem_map] at hm; obtain ⟨y, hy, heq⟩ := hm
          dsimp at heq
          have : y = x := by omega
          exact hx (this ▸ hy)
      exact hg _ List.nodup_range
    have h1 := hnd_shift i0
    have h2 := hnd_shift j0
    have hdisj_l : ∀ x ∈ (List.range (m - 1)).map (fun k => i0 + k),
        x ∉ (List.range (m - 1)).map (fun k => j0 + k) := by
      intro x hx1 hx2
      rw [List.mem_map] at hx1 hx2
      obtain ⟨k1, hk1, rfl⟩ := hx1; obtain ⟨k2, hk2, heq⟩ := hx2
      have := List.mem_range.mp hk1; have := List.mem_range.mp hk2; omega
    dsimp [idxs]
    exact nodup_append_disj _ _ h1 h2 hdisj_l
  have hidxs_lt : ∀ x ∈ idxs, x < n := by
    intro x hx; dsimp [idxs] at hx
    rcases List.mem_append.mp hx with h1 | h2
    · rw [List.mem_map] at h1; obtain ⟨k, hk, rfl⟩ := h1; have := List.mem_range.mp hk; omega
    · rw [List.mem_map] at h2; obtain ⟨k, hk, rfl⟩ := h2; have := List.mem_range.mp hk; omega
  have hvals_nd : vals.Nodup := by
    have hg : ∀ (L : List Nat), L.Nodup → (∀ x ∈ L, x < n) → (L.map π).Nodup := by
      intro L hL hLn; induction L with
      | nil => simp
      | cons x xs ihx =>
        have ⟨hx, hxs⟩ := List.nodup_cons.mp hL
        refine List.nodup_cons.mpr ⟨?_, ihx hxs (fun y hy => hLn y (List.mem_cons_of_mem x hy))⟩
        intro hm; rw [List.mem_map] at hm; obtain ⟨y, hy, heq⟩ := hm
        have := hp.2.1 y x (hLn y (List.mem_cons_of_mem x hy)) (hLn x List.mem_cons_self) heq
        exact hx (this ▸ hy)
    exact hg idxs hidxs_nd hidxs_lt
  have hsub : ∀ v ∈ vals, v ∈ List.range' lo (hi - lo + 1) := by
    intro v hv
    rw [List.mem_map] at hv; obtain ⟨x, hx, rfl⟩ := hv
    have hbnd : lo ≤ π x ∧ π x ≤ hi := by
      dsimp [idxs] at hx
      rcases List.mem_append.mp hx with h1 | h2
      · rw [List.mem_map] at h1; obtain ⟨k, hk, rfl⟩ := h1
        exact (hstep_in k (List.mem_range.mp hk)).1
      · rw [List.mem_map] at h2; obtain ⟨k, hk, rfl⟩ := h2
        exact (hstep_in k (List.mem_range.mp hk)).2
    have hmem_r : ∀ s len y, s ≤ y → y < s + len → y ∈ List.range' s len := by
      intro s len; induction len generalizing s with
      | zero => intro y h1 h2; omega
      | succ d ihd =>
        intro y h1 h2; simp only [List.range', List.mem_cons]
        by_cases hy : y = s
        · exact Or.inl hy
        · exact Or.inr (ihd (s + 1) y (by omega) (by omega))
    exact hmem_r lo (hi - lo + 1) (π x) hbnd.1 (by omega)
  have hle := length_le_of_nodup_subset hvals_nd hsub
  rw [hvals_len, List.length_range'] at hle
  have hH_le : H ≤ H1 + H2 := by dsimp [H]; omega
  have hspan : hi - lo + 1 ≤ 2 * H + 1 := by dsimp [lo, hi]; omega
  have hm_le : m ≤ H1 + H2 + 1 := by omega
  exact ⟨hm_le, by omega⟩

/-! ### Explicit Balanced-Parity `S_{40k}` Paired-Wings Witness (Beating `7/16` via Theorem 3.1!) -/

/-- Explicit balanced-parity `S_{40k}` witness with paired (`q = 2`) wings of constant pair sum `4k + 1`:
    - Left wing `[0, 2k)`: pairs `(u + 1, 4k - u)` for `u = 0 .. k - 1` (sum `4k + 1`),
    - Middle `[2k, 38k)`: identity block `4k + 1, 4k + 2, …, 40k` (`9k` 4-blocks ⇒ `parityDefect ≥ 9k` for BOTH `c < 2`!),
    - Right wing `[38k, 40k)`: pairs `(k + u + 1, 3k - u)` for `u = 0 .. k - 1` (sum `4k + 1`). -/
def pairedWings40 (k : Nat) (idx : Nat) : Nat :=
  if idx < 2 * k then
    if idx % 2 = 0 then idx / 2 + 1 else 4 * k - idx / 2
  else if idx < 38 * k then
    idx + 2 * k + 1
  else
    let t := idx - 38 * k
    if t % 2 = 0 then k + t / 2 + 1 else 3 * k - t / 2

theorem pairedWings40_isPerm (k : Nat) : IsPerm (40 * k) (pairedWings40 k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro idx hidx
    unfold pairedWings40
    by_cases h1 : idx < 2 * k
    · simp only [h1, ↓reduceIte]
      by_cases hp : idx % 2 = 0 <;> simp only [hp, ↓reduceIte] <;> omega
    · by_cases h2 : idx < 38 * k
      · simp only [h1, h2, ↓reduceIte]; omega
      · simp only [h1, h2, ↓reduceIte]
        by_cases hp : (idx - 38 * k) % 2 = 0 <;> simp only [hp, ↓reduceIte] <;> omega
  · intro x y hx hy heq
    unfold pairedWings40 at heq
    by_cases hx1 : x < 2 * k <;> by_cases hy1 : y < 2 * k
    · simp only [hx1, hy1, ↓reduceIte] at heq
      by_cases px : x % 2 = 0 <;> by_cases py : y % 2 = 0 <;> simp only [px, py, ↓reduceIte] at heq <;> omega
    · by_cases hy2 : y < 38 * k
      · simp only [hx1, hy1, hy2, ↓reduceIte] at heq
        by_cases px : x % 2 = 0 <;> simp only [px, ↓reduceIte] at heq <;> omega
      · simp only [hx1, hy1, hy2, ↓reduceIte] at heq
        by_cases px : x % 2 = 0 <;> by_cases py : (y - 38 * k) % 2 = 0 <;> simp only [px, py, ↓reduceIte] at heq <;> omega
    · by_cases hx2 : x < 38 * k
      · simp only [hx1, hx2, hy1, ↓reduceIte] at heq
        by_cases py : y % 2 = 0 <;> simp only [py, ↓reduceIte] at heq <;> omega
      · simp only [hx1, hx2, hy1, ↓reduceIte] at heq
        by_cases px : (x - 38 * k) % 2 = 0 <;> by_cases py : y % 2 = 0 <;> simp only [px, py, ↓reduceIte] at heq <;> omega
    · by_cases hx2 : x < 38 * k <;> by_cases hy2 : y < 38 * k
      · simp only [hx1, hx2, hy1, hy2, ↓reduceIte] at heq; omega
      · simp only [hx1, hx2, hy1, hy2, ↓reduceIte] at heq
        by_cases py : (y - 38 * k) % 2 = 0 <;> simp only [py, ↓reduceIte] at heq <;> omega
      · simp only [hx1, hx2, hy1, hy2, ↓reduceIte] at heq
        by_cases px : (x - 38 * k) % 2 = 0 <;> simp only [px, ↓reduceIte] at heq <;> omega
      · simp only [hx1, hx2, hy1, hy2, ↓reduceIte] at heq
        by_cases px : (x - 38 * k) % 2 = 0 <;> by_cases py : (y - 38 * k) % 2 = 0 <;> simp only [px, py, ↓reduceIte] at heq <;> omega
  · intro v hv1 hv2
    by_cases h1 : v ≤ k
    · refine ⟨2 * (v - 1), by omega, ?_⟩
      unfold pairedWings40
      have ha : 2 * (v - 1) < 2 * k := by omega
      have hb : (2 * (v - 1)) % 2 = 0 := by omega
      simp only [ha, hb, ↓reduceIte]; omega
    · by_cases h2 : v ≤ 2 * k
      · refine ⟨38 * k + 2 * (v - k - 1), by omega, ?_⟩
        unfold pairedWings40
        have ha : ¬ (38 * k + 2 * (v - k - 1) < 2 * k) := by omega
        have hb : ¬ (38 * k + 2 * (v - k - 1) < 38 * k) := by omega
        have hc : (38 * k + 2 * (v - k - 1) - 38 * k) % 2 = 0 := by omega
        simp only [ha, hb, hc, ↓reduceIte]; omega
      · by_cases h3 : v ≤ 3 * k
        · refine ⟨38 * k + 2 * (3 * k - v) + 1, by omega, ?_⟩
          unfold pairedWings40
          have ha : ¬ (38 * k + 2 * (3 * k - v) + 1 < 2 * k) := by omega
          have hb : ¬ (38 * k + 2 * (3 * k - v) + 1 < 38 * k) := by omega
          have hc : ¬ ((38 * k + 2 * (3 * k - v) + 1 - 38 * k) % 2 = 0) := by omega
          simp only [ha, hb, hc, ↓reduceIte]; omega
        · by_cases h4 : v ≤ 4 * k
          · refine ⟨2 * (4 * k - v) + 1, by omega, ?_⟩
            unfold pairedWings40
            have ha : 2 * (4 * k - v) + 1 < 2 * k := by omega
            have hb : ¬ ((2 * (4 * k - v) + 1) % 2 = 0) := by omega
            simp only [ha, hb, ↓reduceIte]; omega
          · refine ⟨v - 2 * k - 1, by omega, ?_⟩
            unfold pairedWings40
            have ha : ¬ (v - 2 * k - 1 < 2 * k) := by omega
            have hb : v - 2 * k - 1 < 38 * k := by omega
            simp only [ha, hb, ↓reduceIte]; omega

private theorem pairedWings40_left_prefix (k : Nat) :
    ∀ u, u ≤ k → rangeSum (pairedWings40 k) 0 (2 * u) = u * (4 * k + 1) := by
  intro u hu
  induction u with
  | zero => simp [rangeSum]
  | succ t iht =>
    have e : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
    rw [e]; simp only [rangeSum, Nat.zero_add, iht (by omega)]
    have h0 : pairedWings40 k (2 * t) = t + 1 := by
      unfold pairedWings40
      have ha : 2 * t < 2 * k := by omega
      have hb : (2 * t) % 2 = 0 := by omega
      simp only [ha, hb, ↓reduceIte]; omega
    have h1 : pairedWings40 k (2 * t + 1) = 4 * k - t := by
      unfold pairedWings40
      have ha : 2 * t + 1 < 2 * k := by omega
      have hb : ¬ ((2 * t + 1) % 2 = 0) := by omega
      simp only [ha, hb, ↓reduceIte]; omega
    rw [h0, h1, Nat.add_mul, Nat.one_mul]; omega

private theorem pairedWings40_right_prefix (k : Nat) :
    ∀ u, u ≤ k → rangeSum (pairedWings40 k) 0 (38 * k + 2 * u) =
      rangeSum (pairedWings40 k) 0 (38 * k) + u * (4 * k + 1) := by
  intro u hu
  induction u with
  | zero => simp
  | succ t iht =>
    have e : 38 * k + 2 * (t + 1) = (38 * k + 2 * t + 1) + 1 := by omega
    rw [e]; simp only [rangeSum, Nat.zero_add, iht (by omega)]
    have h0 : pairedWings40 k (38 * k + 2 * t) = k + t + 1 := by
      unfold pairedWings40
      have ha : ¬ (38 * k + 2 * t < 2 * k) := by omega
      have hb : ¬ (38 * k + 2 * t < 38 * k) := by omega
      have hc : (38 * k + 2 * t - 38 * k) % 2 = 0 := by omega
      simp only [ha, hb, hc, ↓reduceIte]; omega
    have h1 : pairedWings40 k (38 * k + 2 * t + 1) = 3 * k - t := by
      unfold pairedWings40
      have ha : ¬ (38 * k + 2 * t + 1 < 2 * k) := by omega
      have hb : ¬ (38 * k + 2 * t + 1 < 38 * k) := by omega
      have hc : ¬ ((38 * k + 2 * t + 1 - 38 * k) % 2 = 0) := by omega
      simp only [ha, hb, hc, ↓reduceIte]; omega
    rw [h0, h1, Nat.add_mul, Nat.one_mul]; omega

/-- **Balanced-Parity `S_{40k}` Witness Theorem (Outside `near_five_three_below_7_16`, Proved `< 7/16`!):**
    For EVERY `k ≥ 1`, `pairedWings40 k ∈ S_{40k}` has:
    1. `9 k ≤ parityDefect (40 k) c (pairedWings40 k)` for BOTH `c < 2` (`40k < 500 · parityDefect`),
    2. `k² ≤ upperHalfExcessCollisions (40 k) (pairedWings40 k)` via Book Theorem 3.1 (`H₁ = H₂ = 0`, `Δ = 1`),
    3. Unconditional `< 7/16`: `∃ U D C, 0 < D ∧ 16 U < 7 D ∧ ∀ k, D · S_{34}(pairedWings40 k) ≤ U (40k)² + C (40k)`! -/
theorem s40k_paired_wings_witness :
    (∀ k c, c < 2 → 9 * k ≤ parityDefect (40 * k) c (pairedWings40 k)) ∧
    (∀ k, 1 ≤ k → k * k ≤ upperHalfExcessCollisions (40 * k) (pairedWings40 k)) ∧
    (∃ U D C : Nat, 0 < D ∧ 16 * U < 7 * D ∧ ∀ k : Nat,
      D * distinctSumCount (40 * k) (pairedWings40 k) ≤
        U * ((40 * k) * (40 * k)) + C * (40 * k)) := by
  have hpd : ∀ k c, c < 2 → 9 * k ≤ parityDefect (40 * k) c (pairedWings40 k) := by
    intro k c hc
    have hsplit : ∀ (f : Nat → Nat) (a b : Nat),
        sumTo f (a + b) = sumTo f a + sumTo (fun t => f (a + t)) b := by
      intro f a b; induction b with
      | zero => simp [sumTo]
      | succ b ihb =>
        have e : a + (b + 1) = (a + b) + 1 := by omega
        rw [e]; simp only [sumTo, ihb]; omega
    have hstep : ∀ x, rangeSum (pairedWings40 k) 0 (x + 1) =
        rangeSum (pairedWings40 k) 0 x + pairedWings40 k x := fun x => by simp [rangeSum]
    unfold parityDefect
    have h40 : 40 * k = (2 * k + 36 * k) + 2 * k := by omega
    rw [h40, hsplit, hsplit]
    have hmid : 9 * k ≤ sumTo (fun t =>
        if pairedWings40 k (2 * k + t) % 2 = 0 ∧ rangeSum (pairedWings40 k) 0 (2 * k + t) % 2 = c
        then 1 else 0) (36 * k) := by
      have hblk : ∀ m, m ≤ 9 * k → m ≤ sumTo (fun t =>
          if pairedWings40 k (2 * k + t) % 2 = 0 ∧ rangeSum (pairedWings40 k) 0 (2 * k + t) % 2 = c
          then 1 else 0) (4 * m) := by
        intro m hm
        induction m with
        | zero => simp [sumTo]
        | succ r ihr =>
          have e4 : 4 * (r + 1) = 4 * r + 4 := by omega
          rw [e4, hsplit]
          have hih := ihr (by omega)
          have hv : ∀ d < 4, pairedWings40 k (2 * k + (4 * r + d)) = 4 * k + 4 * r + d + 1 := by
            intro d hd
            unfold pairedWings40
            have ha : ¬ (2 * k + (4 * r + d) < 2 * k) := by omega
            have hb : 2 * k + (4 * r + d) < 38 * k := by omega
            simp only [ha, hb, ↓reduceIte]; omega
          have hp0 := hv 0 (by omega)
          have hp1 := hv 1 (by omega)
          have hp2 := hv 2 (by omega)
          have hp3 := hv 3 (by omega)
          let p0 := rangeSum (pairedWings40 k) 0 (2 * k + 4 * r)
          have hP1 : rangeSum (pairedWings40 k) 0 (2 * k + (4 * r + 1)) = p0 + (4 * k + 4 * r + 1) := by
            have e : 2 * k + (4 * r + 1) = (2 * k + (4 * r + 0)) + 1 := by omega
            rw [e, hstep, hp0]; dsimp [p0]
          have hP2 : rangeSum (pairedWings40 k) 0 (2 * k + (4 * r + 2)) = p0 + (4 * k + 4 * r + 1) + (4 * k + 4 * r + 2) := by
            have e : 2 * k + (4 * r + 2) = (2 * k + (4 * r + 1)) + 1 := by omega
            rw [e, hstep, hP1, hp1]
          have hP3 : rangeSum (pairedWings40 k) 0 (2 * k + (4 * r + 3)) =
              p0 + (4 * k + 4 * r + 1) + (4 * k + 4 * r + 2) + (4 * k + 4 * r + 3) := by
            have e : 2 * k + (4 * r + 3) = (2 * k + (4 * r + 2)) + 1 := by omega
            rw [e, hstep, hP2, hp2]
          simp only [sumTo]
          have he1 : pairedWings40 k (2 * k + (4 * r + 1)) % 2 = 0 := by rw [hp1]; omega
          have he3 : pairedWings40 k (2 * k + (4 * r + 3)) % 2 = 0 := by rw [hp3]; omega
          have hr1 : rangeSum (pairedWings40 k) 0 (2 * k + (4 * r + 1)) % 2 = (p0 + 1) % 2 := by rw [hP1]; omega
          have hr3 : rangeSum (pairedWings40 k) 0 (2 * k + (4 * r + 3)) % 2 = p0 % 2 := by rw [hP3]; omega
          by_cases hcp : p0 % 2 = c
          · simp only [he3, hr3, hcp, and_self, ↓reduceIte]; omega
          · have hcp1 : (p0 + 1) % 2 = c := by omega
            simp only [he1, hr1, hcp1, and_self, ↓reduceIte]; omega
      have h9 := hblk (9 * k) (Nat.le_refl _)
      have e36 : 4 * (9 * k) = 36 * k := by omega
      rw [e36] at h9; exact h9
    omega
  have hcoll : ∀ k, 1 ≤ k → k * k ≤ upperHalfExcessCollisions (40 * k) (pairedWings40 k) := by
    intro k hk
    have hperm := pairedWings40_isPerm k
    have hT := perm_total_eq (40 * k) (pairedWings40 k) hperm
    have hP2k := pairedWings40_left_prefix k k (Nat.le_refl k)
    have hP40k := pairedWings40_right_prefix k k (Nat.le_refl k)
    have e40 : 38 * k + 2 * k = 40 * k := by omega
    rw [e40] at hP40k
    have hup : rangeSum (pairedWings40 k) 0 (40 * k) ≤
        2 * (rangeSum (pairedWings40 k) 0 (38 * k + 2 * 0) - rangeSum (pairedWings40 k) 0 (2 * (k + 1 - 1))) := by
      simp only [Nat.mul_zero, Nat.add_zero, Nat.add_sub_cancel]
      have h2T : 2 * rangeSum (pairedWings40 k) 0 (40 * k) = 40 * k * (40 * k + 1) := hT
      grind
    have hcb := (crossBand_anti_tiling_exact (40 * k) (k + 1) (4 * k + 1) 1
      0 (rangeSum (pairedWings40 k) 0 (38 * k)) 0 0
      (by omega) (by omega) (by omega)
      (pairedWings40 k) hperm (fun u => 2 * u) (fun v => 38 * k + 2 * v)
      (fun u v huv _ => by omega) (fun u v huv _ => by omega)
      (by omega) (by omega) hup
      (fun u hu => by
        rw [Nat.one_mul, Nat.zero_add, Nat.add_zero, pairedWings40_left_prefix k u (by omega)]
        exact ⟨by grind, by grind⟩)
      (fun v hv => by
        rw [Nat.one_mul, Nat.add_zero, pairedWings40_right_prefix k v (by omega)]
        exact ⟨by grind, by grind⟩)).2
    have h1 : (0 + 0) / 1 + 1 = 1 := rfl
    have h2 : (0 + 0) / (4 * k + 1) + 1 = 1 := by simp
    rw [h1, h2, Nat.one_mul, Nat.add_sub_cancel] at hcb
    exact hcb
  refine ⟨hpd, hcoll, ?_⟩
  let P : Nat → (Nat → Nat) → Prop := fun n π => ∃ k : Nat, n = 40 * k ∧ π = pairedWings40 k
  have hbelow := upperHalf_excess_implies_below_7_16 P 1 1600 (by decide) (by decide) (by
    refine ⟨40, 0, ?_⟩
    rintro n π _ hn ⟨k, rfl, rfl⟩
    have hk : 1 ≤ k := by omega
    have hc := hcoll k hk
    have e : 1 * (40 * k * (40 * k)) = 1600 * (k * k) := by grind
    rw [e, Nat.zero_mul, Nat.add_zero]
    exact Nat.mul_le_mul_left 1600 hc)
  obtain ⟨U, D, C, hD, hlt, hbd⟩ := hbelow
  exact ⟨U, D, C, hD, hlt, fun k => hbd (40 * k) (pairedWings40 k) (pairedWings40_isPerm k) ⟨k, rfl, rfl⟩⟩

/-! ## Section 2: Repaired Book Theorem 3.2 — Cross-Wing Modular Convolution Pigeonhole -/

/-- Left-window prefix-sum residue count `#{i < L₁ : P(i) % q = a}`. -/
def leftResCount (q L1 a : Nat) (π : Nat → Nat) : Nat :=
  sumTo (fun i => if rangeSum π 0 i % q = a then 1 else 0) L1

/-- Right-window prefix-sum residue count `#{R₂ ≤ j ≤ n : P(j) % q = b}`. -/
def rightResCount (q n R2 b : Nat) (π : Nat → Nat) : Nat :=
  sumTo (fun t => if rangeSum π 0 (R2 + t) % q = b then 1 else 0) (n + 1 - R2)

/-- **Repaired Book Theorem 3.2 (`crossWing_mod_conv_pigeonhole`):**
    For EVERY `IsPerm n π`, modulus `q ≥ 1`, left block `[0, L₁)` (`1 ≤ L₁`) and right block
    `[R₂, n]` (`L₁ ≤ R₂ ≤ n`) with `T ≤ 2(P(R₂) - P(L₁ - 1))`, letting
    `S₁₂ := P(L₁ - 1) + (T - P(R₂))`, we have:
      `∑_{r < q} (∑_{a < q} C₁(a) C₂((a + r) mod q) - (S₁₂ / q + 1))_+ ≤ upperHalfExcessCollisions n π`. -/
theorem crossWing_mod_conv_pigeonhole (n q L1 R2 : Nat)
    (hq : 1 ≤ q) (hL1 : 1 ≤ L1) (hsep : L1 ≤ R2) (hR2 : R2 ≤ n)
    (π : Nat → Nat) (hp : IsPerm n π)
    (hup : rangeSum π 0 n ≤ 2 * (rangeSum π 0 R2 - rangeSum π 0 (L1 - 1))) :
    let T := rangeSum π 0 n
    let S12 := rangeSum π 0 (L1 - 1) + (T - rangeSum π 0 R2)
    sumTo (fun r =>
      sumTo (fun a => leftResCount q L1 a π * rightResCount q n R2 ((a + r) % q) π) q -
        (S12 / q + 1)) q ≤
      upperHalfExcessCollisions n π := by
  intro T S12
  have hP_mono : ∀ x y, x ≤ y → rangeSum π 0 x ≤ rangeSum π 0 y := by
    intro x y hxy
    have hadd := rangeSum_add π 0 x (y - x)
    rw [Nat.zero_add, Nat.add_sub_cancel' hxy] at hadd; omega
  let L2 := n + 1 - R2
  let pairs : List (Nat × Nat) :=
    (List.range L1).flatMap fun i => (List.range L2).map fun t => (i, R2 + t)
  have hpairs_nd : pairs.Nodup := by
    unfold pairs
    have hfm : ∀ (l : List Nat), l.Nodup →
        (l.flatMap fun i => (List.range L2).map fun t => (i, R2 + t)).Nodup := by
      intro l hl; induction l with
      | nil => simp
      | cons a as iha =>
        have ⟨ha, has⟩ := List.nodup_cons.mp hl
        simp only [List.flatMap_cons]
        have h1 : ((List.range L2).map fun t => (a, R2 + t)).Nodup := by
          have hg : ∀ (L : List Nat), L.Nodup → (L.map fun t => (a, R2 + t)).Nodup := by
            intro L hL; induction L with
            | nil => simp
            | cons x xs ihx =>
              have ⟨hx, hxs⟩ := List.nodup_cons.mp hL
              refine List.nodup_cons.mpr ⟨?_, ihx hxs⟩
              intro hm; rw [List.mem_map] at hm; obtain ⟨y, hy, heq⟩ := hm
              have : y = x := by injection heq with _ h2; omega
              exact hx (this ▸ hy)
          exact hg _ List.nodup_range
        have h2 := iha has
        have hdisj : ∀ p ∈ (List.range L2).map (fun t => (a, R2 + t)),
            p ∉ as.flatMap (fun i => (List.range L2).map fun t => (i, R2 + t)) := by
          intro p hp1 hp2
          rw [List.mem_map] at hp1; obtain ⟨t1, _, rfl⟩ := hp1
          rw [List.mem_flatMap] at hp2; obtain ⟨i, hi, hm⟩ := hp2
          rw [List.mem_map] at hm; obtain ⟨t2, _, heq⟩ := hm
          have : i = a := by injection heq
          exact ha (this ▸ hi)
        exact nodup_append_disj _ _ h1 h2 hdisj
    exact hfm (List.range L1) List.nodup_range
  have hpairs_valid : ∀ p ∈ pairs, p.1 < p.2 ∧ p.2 ≤ n := by
    intro p hp_mem
    rw [List.mem_flatMap] at hp_mem; obtain ⟨i, hi, hm⟩ := hp_mem
    rw [List.mem_map] at hm; obtain ⟨t, ht, rfl⟩ := hm
    have := List.mem_range.mp hi; have := List.mem_range.mp ht
    dsimp [L2] at *; omega
  let loS : Nat := rangeSum π 0 R2 - rangeSum π 0 (L1 - 1)
  have hS12_eq : T - loS = S12 := by
    have h1 := hP_mono (L1 - 1) R2 (by omega)
    have h2 := hP_mono R2 n hR2
    dsimp [T, loS, S12]; omega
  let B : Nat → Nat → Bool := fun r s =>
    decide (loS ≤ s ∧ s ≤ T ∧ s % q = r)
  have hB_up : ∀ r < q, ∀ s, 1 ≤ s → s ≤ T → B r s = true → T ≤ 2 * s := by
    intro r _ s _ _ hBs
    dsimp [B] at hBs; simp only [decide_eq_true_eq] at hBs
    dsimp [loS, T] at hBs ⊢; omega
  have hB_disj : ∀ r1 r2, r1 < q → r2 < q → r1 ≠ r2 → ∀ s, B r1 s = true → B r2 s = false := by
    intro r1 r2 _ _ hne s h1
    dsimp [B] at h1 ⊢; simp only [decide_eq_true_eq] at h1
    have hnot : ¬ (loS ≤ s ∧ s ≤ T ∧ s % q = r2) := by omega
    simp [hnot]
  have hcore := disjoint_buckets_excess_le_upperHalf n q π hp pairs hpairs_nd hpairs_valid B hB_up hB_disj
  dsimp only at hcore
  let vals := pairs.map (fun p => rangeSum π 0 p.2 - rangeSum π 0 p.1)
  -- For each r < q:
  -- (1) capacity sumTo (B r) T ≤ (T - loS) / q + 1 = S12 / q + 1
  have hcap : ∀ r < q, sumTo (fun s => if B r (s + 1) then 1 else 0) T ≤ S12 / q + 1 := by
    intro r _
    have h1 := count_in_mod_interval_le T q r loS T hq
    rw [hS12_eq] at h1
    have heq : sumTo (fun s => if B r (s + 1) then 1 else 0) T =
        sumTo (fun s => if loS ≤ s + 1 ∧ s + 1 ≤ T ∧ (s + 1) % q = r then 1 else 0) T := by
      apply sumTo_ext; intro s _; dsimp [B]; simp
    rw [heq]; exact h1
  -- (2) hits (vals.filter (B r)).length = ∑_{a < q} C1(a) * C2((a + r) % q)!
  have hhit : ∀ r < q,
      (vals.filter (B r)).length =
        sumTo (fun a => leftResCount q L1 a π * rightResCount q n R2 ((a + r) % q) π) q := by
    intro r hr
    -- Express (vals.filter (B r)).length as double sumTo over i < L1, t < L2!
    have hlen_dbl : ∀ (m : Nat), m ≤ L1 →
        (((List.range m).flatMap fun i => (List.range L2).map fun t =>
            rangeSum π 0 (R2 + t) - rangeSum π 0 i).filter (B r)).length =
        sumTo (fun i => sumTo (fun t => if (rangeSum π 0 (R2 + t) - rangeSum π 0 i) % q = r then 1 else 0) L2) m := by
      intro m hm
      induction m with
      | zero => simp [sumTo]
      | succ k ihk =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.filter_append, List.length_append, ihk (by omega)]
        simp only [sumTo]
        congr 1
        have hinner : ∀ u, u ≤ L2 →
            (((List.range u).map fun t => rangeSum π 0 (R2 + t) - rangeSum π 0 k).filter (B r)).length =
            sumTo (fun t => if (rangeSum π 0 (R2 + t) - rangeSum π 0 k) % q = r then 1 else 0) u := by
          intro u hu
          induction u with
          | zero => simp [sumTo]
          | succ w ihw =>
            rw [List.range_succ, List.map_append, List.map_singleton, List.filter_append,
                List.length_append, ihw (by omega)]
            simp only [sumTo, List.filter_cons, List.filter_nil]
            have hlo_ok : loS ≤ rangeSum π 0 (R2 + w) - rangeSum π 0 k := by
              have h1 := hP_mono k (L1 - 1) (by omega)
              have h2 := hP_mono R2 (R2 + w) (by omega)
              dsimp [loS]; omega
            have hhi_ok : rangeSum π 0 (R2 + w) - rangeSum π 0 k ≤ T := by
              have h2 := hP_mono (R2 + w) n (by dsimp [L2] at hu; omega)
              dsimp [T]; omega
            dsimp [B]
            by_cases hmod : (rangeSum π 0 (R2 + w) - rangeSum π 0 k) % q = r <;> simp [hlo_ok, hhi_ok, hmod]
        exact hinner L2 (Nat.le_refl L2)
    have hvals_eq : vals = (List.range L1).flatMap fun i => (List.range L2).map fun t =>
        rangeSum π 0 (R2 + t) - rangeSum π 0 i := by
      dsimp [vals, pairs]
      have hfm : ∀ (l : List Nat),
          ((l.flatMap fun i => (List.range L2).map fun t => (i, R2 + t)).map
            fun p => rangeSum π 0 p.2 - rangeSum π 0 p.1) =
          l.flatMap fun i => (List.range L2).map fun t => rangeSum π 0 (R2 + t) - rangeSum π 0 i := by
        intro l; induction l with
        | nil => simp
        | cons x xs ihx => simp [List.flatMap_cons, List.map_append, List.map_map, ihx]
      exact hfm (List.range L1)
    rw [hvals_eq, hlen_dbl L1 (Nat.le_refl L1)]
    -- For every i < L1 and t < L2: (P(R2 + t) - P(i)) % q = r ↔ P(R2 + t) % q = (P(i) % q + r) % q!
    have hmod_iff : ∀ i < L1, ∀ t < L2,
        (rangeSum π 0 (R2 + t) - rangeSum π 0 i) % q = r ↔
          rangeSum π 0 (R2 + t) % q = (rangeSum π 0 i % q + r) % q := by
      intro i hi t ht
      have hle := hP_mono i (R2 + t) (by omega)
      have heq : rangeSum π 0 (R2 + t) = rangeSum π 0 i + (rangeSum π 0 (R2 + t) - rangeSum π 0 i) := by omega
      constructor
      · intro h
        conv => lhs; rw [heq]
        rw [Nat.add_mod, h]
      · intro h
        conv at h => lhs; rw [heq]
        rw [Nat.add_mod] at h
        let a' := rangeSum π 0 i % q
        let d' := (rangeSum π 0 (R2 + t) - rangeSum π 0 i) % q
        have ha' : a' < q := Nat.mod_lt _ (by omega)
        have hd' : d' < q := Nat.mod_lt _ (by omega)
        have h' : (a' + d') % q = (a' + r) % q := h
        by_cases c1 : a' + d' < q <;> by_cases c2 : a' + r < q
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h'; omega
        · have e2 : a' + r = (a' + r - q) + q := by omega
          rw [Nat.mod_eq_of_lt c1, e2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h'; omega
        · have e1 : a' + d' = (a' + d' - q) + q := by omega
          rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt c2] at h'; omega
        · have e1 : a' + d' = (a' + d' - q) + q := by omega
          have e2 : a' + r = (a' + r - q) + q := by omega
          rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
              e2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h'; omega
    -- Rewrite inner sum by partitioning i according to a = P(i) % q < q!
    have hpart : ∀ (i : Nat), i < L1 →
        sumTo (fun t => if (rangeSum π 0 (R2 + t) - rangeSum π 0 i) % q = r then 1 else 0) L2 =
        sumTo (fun a => (if rangeSum π 0 i % q = a then 1 else 0) * rightResCount q n R2 ((a + r) % q) π) q := by
      intro i hi
      have hinner : sumTo (fun t => if (rangeSum π 0 (R2 + t) - rangeSum π 0 i) % q = r then 1 else 0) L2 =
          rightResCount q n R2 ((rangeSum π 0 i % q + r) % q) π := by
        unfold rightResCount
        apply sumTo_ext; intro t ht
        by_cases h1 : (rangeSum π 0 (R2 + t) - rangeSum π 0 i) % q = r
        · have h2 := (hmod_iff i hi t ht).mp h1
          simp only [h1, h2, ↓reduceIte]
        · have h2 : rangeSum π 0 (R2 + t) % q ≠ (rangeSum π 0 i % q + r) % q :=
            fun hc => h1 ((hmod_iff i hi t ht).mpr hc)
          simp only [h1, h2, ↓reduceIte]
      rw [hinner]
      let a0 := rangeSum π 0 i % q
      have ha0 : a0 < q := Nat.mod_lt _ (by omega)
      have hdelta : ∀ k, sumTo (fun a => (if a0 = a then 1 else 0) * rightResCount q n R2 ((a + r) % q) π) k =
          if a0 < k then rightResCount q n R2 ((a0 + r) % q) π else 0 := by
        intro k; induction k with
        | zero => simp [sumTo]
        | succ m ihm =>
          simp only [sumTo, ihm]
          by_cases hm : a0 = m
          · subst hm; simp
          · by_cases hlt : a0 < m <;> simp [hm, hlt] <;> omega
      rw [hdelta q]
      simp only [ha0, ↓reduceIte]
      rfl
    rw [sumTo_ext _ _ L1 hpart]
    have hswap : ∀ (f : Nat → Nat → Nat) (A C : Nat),
        sumTo (fun i => sumTo (fun a => f i a) C) A = sumTo (fun a => sumTo (fun i => f i a) A) C := by
      intro f A C
      induction A with
      | zero => simp only [sumTo]; exact (sumTo_zero C).symm
      | succ a iha => simp only [sumTo]; rw [iha, ← sumTo_add]
    rw [hswap]
    apply sumTo_ext; intro a _
    have hmul_r : ∀ (f : Nat → Nat) (c m : Nat), sumTo (fun i => f i * c) m = sumTo f m * c := by
      intro f c m; induction m with
      | zero => simp [sumTo]
      | succ k ihk => simp only [sumTo, ihk, Nat.add_mul]
    rw [hmul_r]; rfl
  refine Nat.le_trans ?_ hcore
  apply sumTo_mono; intro r hr
  rw [hhit r hr]
  have hc := hcap r hr
  dsimp [T] at hc
  omega

/-- **Exact Non-Vacuity Threshold for Book Theorem 3.2:**
    Atomic neutral-pair wings beat `S₁₂ / q` iff `(q + 1)² > 8 q`, i.e., **iff `q ≥ 6`**! -/
theorem mod_conv_nonvacuous_iff_q_ge_6 (q : Nat) (hq : 1 ≤ q) :
    8 * q < (q + 1) * (q + 1) ↔ 6 ≤ q := by
  constructor
  · intro h
    by_cases h6 : 6 ≤ q
    · exact h6
    · have : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp_all
  · intro h6
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h6
    grind

/-- **Unconditional `< 7/16` Corollary for Cross-Wing Modular Convolution Families:**
    Any family whose cross-wing mod-`q` convolution excess exceeds `(u / v) n² - O(n)`
    with `u / v > 7 / 19000` is unconditionally `< 7/16`! -/
theorem crossWing_mod_conv_below_7_16 (P : Nat → (Nat → Nat) → Prop) (u v : Nat)
    (hv : 0 < v) (hgt : 7 * v < 19000 * u)
    (hFam : ∃ N_b C_b : Nat, ∀ (n : Nat) (π : Nat → Nat),
      IsPerm n π → N_b ≤ n → P n π →
      ∃ q L1 R2, 1 ≤ q ∧ 1 ≤ L1 ∧ L1 ≤ R2 ∧ R2 ≤ n ∧
        rangeSum π 0 n ≤ 2 * (rangeSum π 0 R2 - rangeSum π 0 (L1 - 1)) ∧
        let T := rangeSum π 0 n
        let S12 := rangeSum π 0 (L1 - 1) + (T - rangeSum π 0 R2)
        u * (n * n) ≤ v * sumTo (fun r =>
          sumTo (fun a => leftResCount q L1 a π * rightResCount q n R2 ((a + r) % q) π) q -
            (S12 / q + 1)) q + C_b * n) :
    ∃ U D C : Nat, 0 < D ∧ 16 * U < 7 * D ∧ ∀ (n : Nat) (π : Nat → Nat),
      IsPerm n π → P n π →
      D * distinctSumCount n π ≤ U * (n * n) + C * n := by
  apply upperHalf_excess_implies_below_7_16 P u v hv hgt
  obtain ⟨N_b, C_b, hF⟩ := hFam
  refine ⟨N_b, C_b, fun n π hp hn hP => ?_⟩
  obtain ⟨q, L1, R2, hq, hL1, hsep, hR2, hup, hrate⟩ := hF n π hp hn hP
  have hconv := crossWing_mod_conv_pigeonhole n q L1 R2 hq hL1 hsep hR2 π hp hup
  have hmul := Nat.mul_le_mul_left v hconv
  dsimp only at hrate hmul
  omega

/-! ### Explicit Globally-Uniform Mod-7 + Balanced-Mod-2 Witness `S_{70k}` (Beating `7/16` via Theorem 3.2!) -/

/-- Five explicit permutations of `{1, 2, 3, 4, 5, 6, 7}` used in `witnessMod7 k`:
    - Seg 0 (Left wing, `2k` blocks):  `[4, 7, 1, 6, 2, 5, 3]` → visits `{0:1, 4:4, 5:1, 6:1}` (`C₁(4) = 8k`)
    - Seg 1 (Middle 1, `2k` blocks):   `[1, 2, 3, 4, 5, 7, 6]` → visits `{0:1, 1:3, 3:2, 6:1}`
    - Seg 2 (Middle 2, `2k` blocks):   `[1, 2, 3, 6, 7, 4, 5]` → visits `{0:1, 1:1, 2:1, 3:1, 5:2, 6:1}`
    - Seg 3 (Middle 3, `2k` blocks):   `[1, 3, 2, 7, 6, 5, 4]` → visits `{0:1, 1:1, 3:1, 4:1, 5:1, 6:2}`
    - Seg 4 (Right wing, `2k` blocks): `[2, 7, 1, 6, 3, 4, 5]` → visits `{0:1, 2:4, 3:1, 5:1}` (`C₂(2) = 8k`)
    Notice every block sums to `≡ 0 (mod 7)` AND the total counts across all `10k` blocks are
    EXACTLY `(10k + 1, 10k, 10k, 10k, 10k, 10k, 10k)` (ZERO quadratic mod-7 variance)! -/
def segOrder7 (seg r : Nat) : Nat :=
  match seg with
  | 0 => match r with | 0 => 4 | 1 => 7 | 2 => 1 | 3 => 6 | 4 => 2 | 5 => 5 | _ => 3
  | 1 => match r with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 7 | _ => 6
  | 2 => match r with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 6 | 4 => 7 | 5 => 4 | _ => 5
  | 3 => match r with | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 7 | 4 => 6 | 5 => 5 | _ => 4
  | _ => match r with | 0 => 2 | 1 => 7 | 2 => 1 | 3 => 6 | 4 => 3 | 5 => 4 | _ => 5

def segValBase (k seg : Nat) : Nat :=
  match seg with
  | 0 => 0
  | 1 => 4 * k
  | 2 => 6 * k
  | 3 => 8 * k
  | _ => 2 * k

/-- Explicit `S_{70k}` witness for Book Theorem 3.2: 100% globally uniform mod 7, balanced mod 2,
    yet crushed `< 7/16` by cross-wing mod-7 convolution at `r = 5` (`C₁(4) · C₂(2) = 64 k²`). -/
def witnessMod7 (k : Nat) (idx : Nat) : Nat :=
  let blk := idx / 7
  let r := idx % 7
  let seg := blk / (2 * k)
  let j := blk % (2 * k)
  7 * (segValBase k seg + j) + segOrder7 seg r

private theorem segOrder7_props :
    (∀ seg < 5, ∀ r < 7, 1 ≤ segOrder7 seg r ∧ segOrder7 seg r ≤ 7) ∧
    (∀ seg < 5, ∀ r1 < 7, ∀ r2 < 7, segOrder7 seg r1 = segOrder7 seg r2 → r1 = r2) ∧
    (∀ seg < 5, ∀ v < 8, 1 ≤ v → ∃ r < 7, segOrder7 seg r = v) ∧
    (∀ seg < 5, sumTo (fun r => segOrder7 seg r) 7 = 28) := by
  decide

theorem witnessMod7_isPerm (k : Nat) (hk : 1 ≤ k) : IsPerm (70 * k) (witnessMod7 k) := by
  have h2k : 0 < 2 * k := by omega
  have hord := segOrder7_props
  have hvb_bnd : ∀ seg < 5, ∀ j < 2 * k, segValBase k seg + j < 10 * k := by
    intro seg hseg j hj
    match seg with
    | 0 => simp only [segValBase]; omega
    | 1 => simp only [segValBase]; omega
    | 2 => simp only [segValBase]; omega
    | 3 => simp only [segValBase]; omega
    | 4 => simp only [segValBase]; omega
    | seg + 5 => omega
  have hvb_inj : ∀ s1 < 5, ∀ s2 < 5, ∀ j1 < 2 * k, ∀ j2 < 2 * k,
      segValBase k s1 + j1 = segValBase k s2 + j2 → s1 = s2 ∧ j1 = j2 := by
    intro s1 hs1 s2 hs2 j1 hj1 j2 hj2 heq
    match s1, s2 with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => simp only [segValBase] at heq; exact ⟨rfl, by omega⟩
    | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 2 | 1, 3 | 1, 4
    | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 3, 0 | 3, 1 | 3, 2 | 3, 4
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 => simp only [segValBase] at heq; omega
    | _ + 5, _ | _, _ + 5 => omega
  refine ⟨?_, ?_, ?_⟩
  · intro idx hidx
    unfold witnessMod7; dsimp only
    have hblk : idx / 7 < 10 * k := by omega
    have hseg : (idx / 7) / (2 * k) < 5 := Nat.div_lt_of_lt_mul (by omega)
    have hj : (idx / 7) % (2 * k) < 2 * k := Nat.mod_lt _ h2k
    have hr : idx % 7 < 7 := Nat.mod_lt _ (by omega)
    have h1 := hvb_bnd _ hseg _ hj
    have h2 := hord.1 _ hseg _ hr
    omega
  · intro x y hx hy heq
    unfold witnessMod7 at heq; dsimp only at heq
    have hx_seg : (x / 7) / (2 * k) < 5 := Nat.div_lt_of_lt_mul (by omega)
    have hy_seg : (y / 7) / (2 * k) < 5 := Nat.div_lt_of_lt_mul (by omega)
    have hx_j : (x / 7) % (2 * k) < 2 * k := Nat.mod_lt _ h2k
    have hy_j : (y / 7) % (2 * k) < 2 * k := Nat.mod_lt _ h2k
    have hx_r : x % 7 < 7 := Nat.mod_lt _ (by omega)
    have hy_r : y % 7 < 7 := Nat.mod_lt _ (by omega)
    have ho1 := hord.1 _ hx_seg _ hx_r
    have ho2 := hord.1 _ hy_seg _ hy_r
    have hvb_eq : segValBase k ((x / 7) / (2 * k)) + (x / 7) % (2 * k) =
        segValBase k ((y / 7) / (2 * k)) + (y / 7) % (2 * k) := by omega
    have ⟨hseg_eq, hj_eq⟩ := hvb_inj _ hx_seg _ hy_seg _ hx_j _ hy_j hvb_eq
    have hblk_eq : x / 7 = y / 7 := by
      have dx := Nat.div_add_mod (x / 7) (2 * k)
      have dy := Nat.div_add_mod (y / 7) (2 * k)
      rw [hseg_eq, hj_eq] at dx; omega
    have hord_eq : segOrder7 ((x / 7) / (2 * k)) (x % 7) = segOrder7 ((x / 7) / (2 * k)) (y % 7) := by
      rw [hseg_eq] at heq ⊢; omega
    have hr_eq := hord.2.1 _ hx_seg _ hx_r _ hy_r hord_eq
    omega
  · intro v hv1 hv2
    let vb := (v - 1) / 7
    let rem := (v - 1) % 7 + 1
    have hvb : vb < 10 * k := by dsimp [vb]; omega
    have hrem : 1 ≤ rem ∧ rem ≤ 7 := by dsimp [rem]; omega
    have hv_eq : v = 7 * vb + rem := by dsimp [vb, rem]; omega
    have hinv : ∃ seg < 5, ∃ j < 2 * k, segValBase k seg + j = vb := by
      by_cases c0 : vb < 2 * k
      · exact ⟨0, by omega, vb, c0, by simp [segValBase]⟩
      · by_cases c1 : vb < 4 * k
        · exact ⟨4, by omega, vb - 2 * k, by omega, by simp only [segValBase]; omega⟩
        · by_cases c2 : vb < 6 * k
          · exact ⟨1, by omega, vb - 4 * k, by omega, by simp only [segValBase]; omega⟩
          · by_cases c3 : vb < 8 * k
            · exact ⟨2, by omega, vb - 6 * k, by omega, by simp only [segValBase]; omega⟩
            · exact ⟨3, by omega, vb - 8 * k, by omega, by simp only [segValBase]; omega⟩
    obtain ⟨seg, hseg, j, hj, hvb_eq⟩ := hinv
    obtain ⟨r, hr, hro⟩ := hord.2.2.1 seg hseg rem (by omega) hrem.1
    let idx := 7 * (seg * (2 * k) + j) + r
    have hseg_mul : seg * (2 * k) ≤ 4 * (2 * k) := Nat.mul_le_mul_right (2 * k) (by omega)
    refine ⟨idx, by dsimp [idx]; omega, ?_⟩
    unfold witnessMod7; dsimp only
    have hdiv7 : idx / 7 = seg * (2 * k) + j := by
      dsimp [idx]; rw [Nat.mul_add_div (by omega : 0 < 7), Nat.div_eq_of_lt hr, Nat.add_zero]
    have hmod7 : idx % 7 = r := by
      dsimp [idx]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hdiv2k : (seg * (2 * k) + j) / (2 * k) = seg := by
      rw [Nat.mul_comm, Nat.mul_add_div h2k, Nat.div_eq_of_lt hj, Nat.add_zero]
    have hmod2k : (seg * (2 * k) + j) % (2 * k) = j := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    rw [hdiv7, hmod7, hdiv2k, hmod2k, hvb_eq, hro, ← hv_eq]

private theorem witnessMod7_block_sum (k blk : Nat) (hk : 1 ≤ k) (hblk : blk < 10 * k) :
    let seg := blk / (2 * k)
    let j := blk % (2 * k)
    rangeSum (witnessMod7 k) (7 * blk) 7 = 49 * (segValBase k seg + j) + 28 := by
  intro seg j
  have h2k : 0 < 2 * k := by omega
  have hseg : seg < 5 := Nat.div_lt_of_lt_mul (by omega)
  have hsum_ord := segOrder7_props.2.2.2 seg hseg
  have hval : ∀ r < 7, witnessMod7 k (7 * blk + r) = 7 * (segValBase k seg + j) + segOrder7 seg r := by
    intro r hr
    unfold witnessMod7; dsimp only
    have hd : (7 * blk + r) / 7 = blk := by
      rw [Nat.mul_add_div (by omega : 0 < 7), Nat.div_eq_of_lt hr, Nat.add_zero]
    have hm : (7 * blk + r) % 7 = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    rw [hd, hm]
  simp only [rangeSum, sumTo] at hsum_ord ⊢
  rw [hval 0 (by omega), hval 1 (by omega), hval 2 (by omega), hval 3 (by omega),
      hval 4 (by omega), hval 5 (by omega), hval 6 (by omega)]
  omega

private theorem witnessMod7_prefix_block_mod7 (k : Nat) (hk : 1 ≤ k) :
    ∀ blk ≤ 10 * k, rangeSum (witnessMod7 k) 0 (7 * blk) % 7 = 0 := by
  intro blk hblk
  induction blk with
  | zero => simp [rangeSum]
  | succ b ihb =>
    have hadd := rangeSum_add (witnessMod7 k) 0 (7 * b) 7
    rw [Nat.zero_add] at hadd
    have e : 7 * (b + 1) = 7 * b + 7 := by omega
    rw [e, hadd, witnessMod7_block_sum k b hk (by omega)]
    have h0 := ihb (by omega)
    omega

/-- Exact per-block mod-7 residue count for segment `seg < 5` and colour `c < 7`. -/
private def segMod7Cnt (seg c : Nat) : Nat :=
  sumTo (fun r => if sumTo (fun t => segOrder7 seg t) r % 7 = c then 1 else 0) 7

private theorem segMod7Cnt_totals :
    (∀ c < 7, segMod7Cnt 0 c + segMod7Cnt 1 c + segMod7Cnt 2 c + segMod7Cnt 3 c + segMod7Cnt 4 c = 5) ∧
    segMod7Cnt 0 4 = 4 ∧ segMod7Cnt 4 2 = 4 := by
  decide

private theorem witnessMod7_block_res_count (k blk c : Nat) (hk : 1 ≤ k) (hblk : blk < 10 * k) :
    sumTo (fun r => if rangeSum (witnessMod7 k) 0 (7 * blk + r) % 7 = c then 1 else 0) 7 =
      segMod7Cnt (blk / (2 * k)) c := by
  have h0 := witnessMod7_prefix_block_mod7 k hk blk (by omega)
  have hstep : ∀ r ≤ 7,
      rangeSum (witnessMod7 k) 0 (7 * blk + r) % 7 =
        sumTo (fun t => segOrder7 (blk / (2 * k)) t) r % 7 := by
    intro r hr
    induction r with
    | zero => simp [sumTo, h0]
    | succ t iht =>
      have e : 7 * blk + (t + 1) = (7 * blk + t) + 1 := by omega
      rw [e]; simp only [rangeSum, Nat.zero_add, sumTo]
      have hval : witnessMod7 k (7 * blk + t) % 7 = segOrder7 (blk / (2 * k)) t % 7 := by
        unfold witnessMod7; dsimp only
        have hd : (7 * blk + t) / 7 = blk := by
          rw [Nat.mul_add_div (by omega : 0 < 7), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hm : (7 * blk + t) % 7 = t := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hd, hm, Nat.mul_add_mod]
      rw [Nat.add_mod, iht (by omega), hval, ← Nat.add_mod]
  unfold segMod7Cnt
  apply sumTo_ext; intro r hr
  rw [hstep r (by omega)]

private theorem witnessMod7_seg_res_count (k seg c : Nat) (hk : 1 ≤ k) (hseg : seg < 5) :
    sumTo (fun t => if rangeSum (witnessMod7 k) 0 (14 * k * seg + t) % 7 = c then 1 else 0) (14 * k) =
      2 * k * segMod7Cnt seg c := by
  have h2k : 0 < 2 * k := by omega
  have hsplit : ∀ (f : Nat → Nat) (a b : Nat),
      sumTo f (a + b) = sumTo f a + sumTo (fun t => f (a + t)) b := by
    intro f a b; induction b with
    | zero => simp [sumTo]
    | succ b ihb =>
      have e : a + (b + 1) = (a + b) + 1 := by omega
      rw [e]; simp only [sumTo, ihb]; omega
  have hgo : ∀ m, m ≤ 2 * k →
      sumTo (fun t => if rangeSum (witnessMod7 k) 0 (14 * k * seg + t) % 7 = c then 1 else 0) (7 * m) =
        m * segMod7Cnt seg c := by
    intro m hm
    induction m with
    | zero => simp [sumTo]
    | succ r ihr =>
      have e7 : 7 * (r + 1) = 7 * r + 7 := by omega
      rw [e7, hsplit, ihr (by omega)]
      have hblk : 7 * (2 * k * seg + r) = 14 * k * seg + 7 * r := by grind
      have hcongr : sumTo (fun t => if rangeSum (witnessMod7 k) 0 (14 * k * seg + (7 * r + t)) % 7 = c then 1 else 0) 7 =
          sumTo (fun t => if rangeSum (witnessMod7 k) 0 (7 * (2 * k * seg + r) + t) % 7 = c then 1 else 0) 7 := by
        apply sumTo_ext; intro t _
        have harg : 14 * k * seg + (7 * r + t) = 7 * (2 * k * seg + r) + t := by omega
        rw [harg]
      have hseg_mul : 2 * k * seg ≤ 2 * k * 4 := Nat.mul_le_mul_left (2 * k) (by omega)
      rw [hcongr, witnessMod7_block_res_count k (2 * k * seg + r) c hk (by omega)]
      have hdiv : (2 * k * seg + r) / (2 * k) = seg := by
        rw [Nat.mul_add_div h2k, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      rw [hdiv, Nat.add_mul, Nat.one_mul]
  have hres := hgo (2 * k) (Nat.le_refl _)
  have e14 : 7 * (2 * k) = 14 * k := by omega
  rw [e14] at hres; exact hres

private theorem witnessMod7_left_sum (k : Nat) (hk : 1 ≤ k) :
    rangeSum (witnessMod7 k) 0 (14 * k) = 98 * (k * k) + 7 * k := by
  have h2k : 0 < 2 * k := by omega
  have hgo : ∀ m, m ≤ 2 * k →
      2 * rangeSum (witnessMod7 k) 0 (7 * m) = 49 * m * (m - 1) + 56 * m := by
    intro m hm
    induction m with
    | zero => simp [rangeSum]
    | succ r ihr =>
      have hadd := rangeSum_add (witnessMod7 k) 0 (7 * r) 7
      rw [Nat.zero_add] at hadd
      have e : 7 * (r + 1) = 7 * r + 7 := by omega
      rw [e, hadd, witnessMod7_block_sum k r hk (by omega)]
      have hdiv : r / (2 * k) = 0 := Nat.div_eq_of_lt (by omega)
      have hmod : r % (2 * k) = r := Nat.mod_eq_of_lt (by omega)
      rw [hdiv, hmod]
      simp only [segValBase]
      have hih := ihr (by omega)
      cases r with
      | zero => simp [rangeSum] at hih ⊢
      | succ r' =>
        simp only [Nat.add_sub_cancel] at hih ⊢
        grind
  have h2 := hgo (2 * k) (Nat.le_refl _)
  have e14 : 7 * (2 * k) = 14 * k := by omega
  rw [e14] at h2
  have hcalc : 49 * (2 * k) * (2 * k - 1) + 56 * (2 * k) = 2 * (98 * (k * k) + 7 * k) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
    rw [hm]; grind
  omega

private theorem witnessMod7_right_tail_sum (k : Nat) (hk : 1 ≤ k) :
    rangeSum (witnessMod7 k) (56 * k) (14 * k) = 294 * (k * k) + 7 * k := by
  have h2k : 0 < 2 * k := by omega
  have hgo : ∀ m, m ≤ 2 * k →
      2 * rangeSum (witnessMod7 k) (56 * k) (7 * m) =
        49 * m * (4 * k + m - 1) + 56 * m := by
    intro m hm
    induction m with
    | zero => simp [rangeSum]
    | succ r ihr =>
      have hadd := rangeSum_add (witnessMod7 k) (56 * k) (7 * r) 7
      have e : 7 * (r + 1) = 7 * r + 7 := by omega
      rw [e, hadd]
      have hidx : 56 * k + 7 * r = 7 * (8 * k + r) := by omega
      rw [hidx, witnessMod7_block_sum k (8 * k + r) hk (by omega)]
      have hdiv : (8 * k + r) / (2 * k) = 4 := by
        have e8 : 8 * k + r = 2 * k * 4 + r := by omega
        rw [e8, Nat.mul_add_div h2k, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod : (8 * k + r) % (2 * k) = r := by
        have e8 : 8 * k + r = 2 * k * 4 + r := by omega
        rw [e8, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv, hmod]
      simp only [segValBase]
      have hih := ihr (by omega)
      have hsub1 : 4 * k + (r + 1) - 1 = 4 * k + r := by omega
      rw [hsub1]
      obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ 4 * k + r by omega)
      have hsub2 : 4 * k + r - 1 = m' := by omega
      rw [hsub2] at hih; grind
  have h2 := hgo (2 * k) (Nat.le_refl _)
  have e14 : 7 * (2 * k) = 14 * k := by omega
  rw [e14] at h2
  have hcalc : 49 * (2 * k) * (4 * k + 2 * k - 1) + 56 * (2 * k) = 2 * (294 * (k * k) + 7 * k) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
    rw [hm]; grind
  omega

/-- **Globally-Uniform Mod-7 + Balanced-Mod-2 Witness Theorem (`S_{70k}`, Proved `< 7/16` via Theorem 3.2!):**
    For EVERY `k ≥ 1`, `witnessMod7 k ∈ S_{70k}` simultaneously satisfies:
    1. **100% Global Mod-7 Uniformity:** `∀ c < 7, clsQ 7 (witnessMod7 k) c (70k + 1) = 10k + (if c = 0 then 1 else 0)`
       (`colourVarQ 7 = 42 = O(1)` — `QColourAtomicDefect` is 100% blind to it!),
    2. **Global Mod-2 Balance:** `∀ c < 2, 2k ≤ parityDefect (70k) c (witnessMod7 k)` (`70k < 500 · parityDefect`
       for BOTH `c < 2` — `near_five_three_below_7_16` is 100% blind to it!),
    3. **Cross-Wing Mod-7 Convolution Excess:** `8 k² ≤ upperHalfExcessCollisions (70k) (witnessMod7 k) + 2k + 1`
       (`8 / 4900 > 4.4 × 7 / 19000` at residue `r = 5`),
    4. **Unconditional `< 7/16`:** `∃ U D C, 0 < D ∧ 16 U < 7 D ∧ ∀ k ≥ 1, D · S_{34}(witnessMod7 k) ≤ U (70k)² + C (70k)`! -/
theorem mod7_globally_uniform_witness :
    (∀ k, 1 ≤ k → IsPerm (70 * k) (witnessMod7 k)) ∧
    (∀ k, 1 ≤ k → ∀ c < 7, clsQ 7 (witnessMod7 k) c (70 * k + 1) = 10 * k + (if c = 0 then 1 else 0)) ∧
    (∀ k, 1 ≤ k → ∀ c < 2, 2 * k ≤ parityDefect (70 * k) c (witnessMod7 k)) ∧
    (∀ k, 1 ≤ k → 8 * (k * k) ≤ upperHalfExcessCollisions (70 * k) (witnessMod7 k) + 2 * k + 1) ∧
    (∃ U D C : Nat, 0 < D ∧ 16 * U < 7 * D ∧ ∀ k, 1 ≤ k →
      D * distinctSumCount (70 * k) (witnessMod7 k) ≤
        U * ((70 * k) * (70 * k)) + C * (70 * k)) := by
  have hsplit : ∀ (f : Nat → Nat) (a b : Nat),
      sumTo f (a + b) = sumTo f a + sumTo (fun t => f (a + t)) b := by
    intro f a b; induction b with
    | zero => simp [sumTo]
    | succ b ihb =>
      have e : a + (b + 1) = (a + b) + 1 := by omega
      rw [e]; simp only [sumTo, ihb]; omega
  -- 1. Global mod-7 uniformity
  have hunif : ∀ k, 1 ≤ k → ∀ c < 7,
      clsQ 7 (witnessMod7 k) c (70 * k + 1) = 10 * k + (if c = 0 then 1 else 0) := by
    intro k hk c hc
    unfold clsQ
    simp only [sumTo]
    have h70_mod : rangeSum (witnessMod7 k) 0 (70 * k) % 7 = 0 := by
      have e70 : 70 * k = 7 * (10 * k) := by omega
      rw [e70]; exact witnessMod7_prefix_block_mod7 k hk (10 * k) (Nat.le_refl _)
    have hsum70 : sumTo (fun i => if rangeSum (witnessMod7 k) 0 i % 7 = c then 1 else 0) (70 * k) =
        10 * k := by
      have e70 : 70 * k = (((14 * k + 14 * k) + 14 * k) + 14 * k) + 14 * k := by omega
      rw [e70, hsplit, hsplit, hsplit, hsplit]
      have h0 := witnessMod7_seg_res_count k 0 c hk (by omega)
      have h1 := witnessMod7_seg_res_count k 1 c hk (by omega)
      have h2 := witnessMod7_seg_res_count k 2 c hk (by omega)
      have h3 := witnessMod7_seg_res_count k 3 c hk (by omega)
      have h4 := witnessMod7_seg_res_count k 4 c hk (by omega)
      simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one] at h0 h1
      have e2 : 14 * k + 14 * k = 14 * k * 2 := by omega
      have e3 : 14 * k + 14 * k + 14 * k = 14 * k * 3 := by omega
      have e4 : 14 * k + 14 * k + 14 * k + 14 * k = 14 * k * 4 := by omega
      rw [e4, e3, e2, h0, h1, h2, h3, h4]
      have htot := segMod7Cnt_totals.1 c hc
      grind
    rw [hsum70, h70_mod]
    by_cases hc0 : c = 0
    · subst hc0; simp
    · have h0c : 0 ≠ c := Ne.symm hc0
      simp [hc0, h0c]
  -- 2. Balanced mod 2 (from Seg 1's 2k blocks of [1,2,3,4,5,7,6]!)
  have hpd : ∀ k, 1 ≤ k → ∀ c < 2, 2 * k ≤ parityDefect (70 * k) c (witnessMod7 k) := by
    intro k hk c hc
    have h2k : 0 < 2 * k := by omega
    have hstep : ∀ x, rangeSum (witnessMod7 k) 0 (x + 1) =
        rangeSum (witnessMod7 k) 0 x + witnessMod7 k x := fun x => by simp [rangeSum]
    unfold parityDefect
    have e70 : 70 * k = (14 * k + 14 * k) + 42 * k := by omega
    rw [e70, hsplit, hsplit]
    have hseg1 : 2 * k ≤ sumTo (fun t =>
        if witnessMod7 k (14 * k + t) % 2 = 0 ∧ rangeSum (witnessMod7 k) 0 (14 * k + t) % 2 = c
        then 1 else 0) (14 * k) := by
      have hblk : ∀ m, m ≤ 2 * k → m ≤ sumTo (fun t =>
          if witnessMod7 k (14 * k + t) % 2 = 0 ∧ rangeSum (witnessMod7 k) 0 (14 * k + t) % 2 = c
          then 1 else 0) (7 * m) := by
        intro m hm
        induction m with
        | zero => simp [sumTo]
        | succ r ihr =>
          have e7 : 7 * (r + 1) = 7 * r + 7 := by omega
          rw [e7, hsplit]
          have hih := ihr (by omega)
          let base := 4 * k + r
          have hv : ∀ d < 7, witnessMod7 k (14 * k + (7 * r + d)) = 7 * base + segOrder7 1 d := by
            intro d hd
            unfold witnessMod7; dsimp only
            have he : 14 * k + (7 * r + d) = 7 * (2 * k + r) + d := by omega
            rw [he]
            have hd7 : (7 * (2 * k + r) + d) / 7 = 2 * k + r := by
              rw [Nat.mul_add_div (by omega : 0 < 7), Nat.div_eq_of_lt hd, Nat.add_zero]
            have hm7 : (7 * (2 * k + r) + d) % 7 = d := by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
            have hdiv : (2 * k + r) / (2 * k) = 1 := by
              have e : 2 * k + r = 2 * k * 1 + r := by omega
              rw [e, Nat.mul_add_div h2k, Nat.div_eq_of_lt (by omega), Nat.add_zero]
            have hmod : (2 * k + r) % (2 * k) = r := by
              have e : 2 * k + r = 2 * k * 1 + r := by omega
              rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            rw [hd7, hm7, hdiv, hmod]; rfl
          let p0 := rangeSum (witnessMod7 k) 0 (14 * k + 7 * r)
          have hv0 := hv 0 (by omega); have hv1 := hv 1 (by omega)
          have hv2 := hv 2 (by omega); have hv3 := hv 3 (by omega)
          simp only [segOrder7] at hv0 hv1 hv2 hv3
          have hP1 : rangeSum (witnessMod7 k) 0 (14 * k + (7 * r + 1)) = p0 + (7 * base + 1) := by
            have e : 14 * k + (7 * r + 1) = (14 * k + (7 * r + 0)) + 1 := by omega
            rw [e, hstep, hv0]; dsimp [p0]
          have hP2 : rangeSum (witnessMod7 k) 0 (14 * k + (7 * r + 2)) = p0 + (7 * base + 1) + (7 * base + 2) := by
            have e : 14 * k + (7 * r + 2) = (14 * k + (7 * r + 1)) + 1 := by omega
            rw [e, hstep, hP1, hv1]
          have hP3 : rangeSum (witnessMod7 k) 0 (14 * k + (7 * r + 3)) =
              p0 + (7 * base + 1) + (7 * base + 2) + (7 * base + 3) := by
            have e : 14 * k + (7 * r + 3) = (14 * k + (7 * r + 2)) + 1 := by omega
            rw [e, hstep, hP2, hv2]
          simp only [sumTo]
          by_cases hbase : base % 2 = 0
          · have he1 : witnessMod7 k (14 * k + (7 * r + 1)) % 2 = 0 := by rw [hv1]; omega
            have he3 : witnessMod7 k (14 * k + (7 * r + 3)) % 2 = 0 := by rw [hv3]; omega
            have hr1 : rangeSum (witnessMod7 k) 0 (14 * k + (7 * r + 1)) % 2 = (p0 + 1) % 2 := by rw [hP1]; omega
            have hr3 : rangeSum (witnessMod7 k) 0 (14 * k + (7 * r + 3)) % 2 = p0 % 2 := by rw [hP3]; omega
            by_cases hcp : p0 % 2 = c
            · simp only [he3, hr3, hcp, and_self, ↓reduceIte]; omega
            · have hcp1 : (p0 + 1) % 2 = c := by omega
              simp only [he1, hr1, hcp1, and_self, ↓reduceIte]; omega
          · have he0 : witnessMod7 k (14 * k + (7 * r + 0)) % 2 = 0 := by rw [hv0]; omega
            have he2 : witnessMod7 k (14 * k + (7 * r + 2)) % 2 = 0 := by rw [hv2]; omega
            have hr0 : rangeSum (witnessMod7 k) 0 (14 * k + (7 * r + 0)) % 2 = p0 % 2 := by simp [p0]
            have hr2 : rangeSum (witnessMod7 k) 0 (14 * k + (7 * r + 2)) % 2 = (p0 + 1) % 2 := by rw [hP2]; omega
            by_cases hcp : p0 % 2 = c
            · simp only [he0, hr0, hcp, and_self, ↓reduceIte]; omega
            · have hcp1 : (p0 + 1) % 2 = c := by omega
              simp only [he2, hr2, hcp1, and_self, ↓reduceIte]; omega
      have hres := hblk (2 * k) (Nat.le_refl _)
      have e14 : 7 * (2 * k) = 14 * k := by omega
      rw [e14] at hres; exact hres
    omega
  -- 3. Cross-wing mod-7 convolution excess ≥ 8 k² - 2k - 1!
  have hcoll : ∀ k, 1 ≤ k → 8 * (k * k) ≤ upperHalfExcessCollisions (70 * k) (witnessMod7 k) + 2 * k + 1 := by
    intro k hk
    have hperm := witnessMod7_isPerm k hk
    have hT := perm_total_eq (70 * k) (witnessMod7 k) hperm
    have hLsum := witnessMod7_left_sum k hk
    have hRtail := witnessMod7_right_tail_sum k hk
    have hT_split : rangeSum (witnessMod7 k) 0 (56 * k) + rangeSum (witnessMod7 k) (56 * k) (14 * k) =
        rangeSum (witnessMod7 k) 0 (70 * k) := by
      have h := rangeSum_add (witnessMod7 k) 0 (56 * k) (14 * k)
      rw [Nat.zero_add] at h
      have e : 56 * k + 14 * k = 70 * k := by omega
      rw [e] at h; exact h.symm
    have hPL_le : rangeSum (witnessMod7 k) 0 (14 * k - 1) ≤ rangeSum (witnessMod7 k) 0 (14 * k) := by
      have h := rangeSum_add (witnessMod7 k) 0 (14 * k - 1) 1
      rw [Nat.zero_add, Nat.sub_add_cancel (by omega)] at h; omega
    have hS12_le : rangeSum (witnessMod7 k) 0 (14 * k - 1) +
        (rangeSum (witnessMod7 k) 0 (70 * k) - rangeSum (witnessMod7 k) 0 (56 * k)) ≤
        392 * (k * k) + 14 * k := by
      omega
    have hup : rangeSum (witnessMod7 k) 0 (70 * k) ≤
        2 * (rangeSum (witnessMod7 k) 0 (56 * k) - rangeSum (witnessMod7 k) 0 (14 * k - 1)) := by
      grind
    have hconv := crossWing_mod_conv_pigeonhole (70 * k) 7 (14 * k) (56 * k)
      (by omega) (by omega) (by omega) (by omega) (witnessMod7 k) hperm hup
    dsimp only at hconv
    have hterm_le : ∀ (f : Nat → Nat) (m idx : Nat), idx < m → f idx ≤ sumTo f m := by
      intro f m idx hidx
      induction m with
      | zero => omega
      | succ r ihr =>
        simp only [sumTo]
        by_cases heq : idx = r
        · subst heq; omega
        · have := ihr (by omega); omega
    have hr5 := Nat.le_trans (hterm_le _ 7 5 (by decide)) hconv
    have ha4 := hterm_le (fun a => leftResCount 7 (14 * k) a (witnessMod7 k) *
        rightResCount 7 (70 * k) (56 * k) ((a + 5) % 7) (witnessMod7 k)) 7 4 (by decide)
    have hC1 : leftResCount 7 (14 * k) 4 (witnessMod7 k) = 8 * k := by
      unfold leftResCount
      have h0 := witnessMod7_seg_res_count k 0 4 hk (by omega)
      simp only [Nat.mul_zero, Nat.zero_add] at h0
      rw [h0, segMod7Cnt_totals.2.1]; omega
    have hC2 : 8 * k ≤ rightResCount 7 (70 * k) (56 * k) 2 (witnessMod7 k) := by
      unfold rightResCount
      have e : 70 * k + 1 - 56 * k = 14 * k + 1 := by omega
      rw [e]; simp only [sumTo]
      have h4 := witnessMod7_seg_res_count k 4 2 hk (by omega)
      have e56 : 14 * k * 4 = 56 * k := by omega
      rw [e56] at h4
      rw [h4, segMod7Cnt_totals.2.2]; omega
    have hprod : 64 * (k * k) ≤ leftResCount 7 (14 * k) 4 (witnessMod7 k) *
        rightResCount 7 (70 * k) (56 * k) ((4 + 5) % 7) (witnessMod7 k) := by
      have hmod9 : (4 + 5) % 7 = 2 := rfl
      rw [hmod9, hC1]
      have := Nat.mul_le_mul_left (8 * k) hC2
      grind
    have hdiv7 : (rangeSum (witnessMod7 k) 0 (14 * k - 1) +
        (rangeSum (witnessMod7 k) 0 (70 * k) - rangeSum (witnessMod7 k) 0 (56 * k))) / 7 ≤
        56 * (k * k) + 2 * k := by
      have h1 := Nat.div_le_div_right (c := 7) hS12_le
      have h2 : 392 * (k * k) + 14 * k = 7 * (56 * (k * k) + 2 * k) := by grind
      rw [h2, Nat.mul_div_cancel_left _ (by omega : 0 < 7)] at h1
      exact h1
    omega
  refine ⟨witnessMod7_isPerm, hunif, hpd, hcoll, ?_⟩
  let P : Nat → (Nat → Nat) → Prop := fun n π => ∃ k : Nat, 1 ≤ k ∧ n = 70 * k ∧ π = witnessMod7 k
  have hbelow := upperHalf_excess_implies_below_7_16 P 8 4900 (by decide) (by decide) (by
    refine ⟨70, 210, ?_⟩
    rintro n π _ _ ⟨k, hk, rfl, rfl⟩
    have hc := hcoll k hk
    have eL : 8 * (70 * k * (70 * k)) = 4900 * (8 * (k * k)) := by grind
    have eR : 4900 * (2 * k + 1) ≤ 210 * (70 * k) := by omega
    have hm := Nat.mul_le_mul_left 4900 hc
    omega)
  obtain ⟨U, D, C, hD, hlt, hbd⟩ := hbelow
  exact ⟨U, D, C, hD, hlt, fun k hk =>
    hbd (70 * k) (witnessMod7 k) (witnessMod7_isPerm k hk) ⟨k, hk, rfl, rfl⟩⟩

/-! ## Section 3: Book Theorem 3.3 — Multi-Colour Variance `< 7/16` & Sharp Mod-3 Threshold (`ALL`) -/

/-- Exact `q`-colour variance functional `∑_{c < q} (q z_c - (n + 1))²`. -/
def colourVarQ (q n : Nat) (π : Nat → Nat) : Nat :=
  sumTo (fun c => natSqDiff (q * clsQ q π c (n + 1)) (n + 1)) q

private theorem sumTo_mul_left_local (k : Nat) (f : Nat → Nat) (m : Nat) :
    sumTo (fun i => k * f i) m = k * sumTo f m := by
  induction m with
  | zero => simp [sumTo]
  | succ r ih => simp only [sumTo, ih, Nat.mul_add]

private theorem sumTo_const_local (c m : Nat) :
    sumTo (fun _ => c) m = m * c := by
  induction m with
  | zero => simp [sumTo]
  | succ r ih => simp only [sumTo, ih, Nat.add_mul, Nat.one_mul]

/-- Exact variance identity:
    `colourVarQ q n π + q (n + 1)² = q² ∑_{c < q} z_c²`. -/
theorem colourVarQ_add_eq (q : Nat) (hq : 1 ≤ q) (n : Nat) (π : Nat → Nat) :
    colourVarQ q n π + q * ((n + 1) * (n + 1)) =
      q * q * sumTo (fun c => clsQ q π c (n + 1) * clsQ q π c (n + 1)) q := by
  have hsum : sumTo (fun c => clsQ q π c (n + 1)) q = n + 1 := clsQ_sum q hq π (n + 1)
  have h1 : sumTo (fun c => natSqDiff (q * clsQ q π c (n + 1)) (n + 1) +
        2 * (q * clsQ q π c (n + 1) * (n + 1))) q =
      sumTo (fun c => (q * clsQ q π c (n + 1)) * (q * clsQ q π c (n + 1)) +
        (n + 1) * (n + 1)) q :=
    sumTo_ext _ _ q (fun c _ => natSqDiff_add_two_mul (q * clsQ q π c (n + 1)) (n + 1))
  rw [sumTo_add, sumTo_add] at h1
  have hcross : sumTo (fun c => 2 * (q * clsQ q π c (n + 1) * (n + 1))) q =
      2 * (q * ((n + 1) * (n + 1))) := by
    have he : sumTo (fun c => 2 * (q * clsQ q π c (n + 1) * (n + 1))) q =
        sumTo (fun c => (2 * q * (n + 1)) * clsQ q π c (n + 1)) q :=
      sumTo_ext _ _ q (fun c _ => by grind)
    rw [he, sumTo_mul_left_local, hsum]; grind
  have hsq : sumTo (fun c => (q * clsQ q π c (n + 1)) * (q * clsQ q π c (n + 1))) q =
      q * q * sumTo (fun c => clsQ q π c (n + 1) * clsQ q π c (n + 1)) q := by
    have he : sumTo (fun c => (q * clsQ q π c (n + 1)) * (q * clsQ q π c (n + 1))) q =
        sumTo (fun c => (q * q) * (clsQ q π c (n + 1) * clsQ q π c (n + 1))) q :=
      sumTo_ext _ _ q (fun c _ => by grind)
    rw [he, sumTo_mul_left_local]
  have hconst : sumTo (fun _ => (n + 1) * (n + 1)) q = q * ((n + 1) * (n + 1)) :=
    sumTo_const_local _ q
  rw [hcross, hsq, hconst] at h1
  unfold colourVarQ
  omega

/-- **Exact Multi-Colour Variance Master Ceiling (`ALL`, Book Theorem 3.3a):**
    For EVERY `q ≥ 1` and EVERY permutation `IsPerm n π`:
      `2 q² · S(π) + ∑_{c < q} (q z_c - (n + 1))² ≤ q² n² + q(2q - 1) n + q(q - 1)`. -/
theorem multi_colour_variance_exact (q : Nat) (hq : 1 ≤ q) (n : Nat) (π : Nat → Nat)
    (hp : IsPerm n π) :
    2 * (q * q) * distinctSumCount n π + colourVarQ q n π ≤
      q * q * (n * n) + q * (2 * q - 1) * n + q * (q - 1) := by
  have hpos : ∀ i, i < n → 1 ≤ π i := fun i hi => (hp.1 i hi).1
  have hall := Nat.mul_le_mul_left q (all_colours_variance_bound q hq n π hpos)
  have hT := total_le n π hp
  have hvar := colourVarQ_add_eq q hq n π
  have hqT : q * (2 * rangeSum π 0 n) ≤ q * (n * (n + 1)) := Nat.mul_le_mul_left q hT
  have h1 : q * (2 * q * distinctSumCount n π +
      q * sumTo (fun c => clsQ q π c (n + 1) * clsQ q π c (n + 1)) q) =
      2 * (q * q) * distinctSumCount n π +
      q * q * sumTo (fun c => clsQ q π c (n + 1) * clsQ q π c (n + 1)) q := by grind
  have h2 : q * (2 * rangeSum π 0 n + q * ((n + 1) * (n + 1))) =
      q * (2 * rangeSum π 0 n) + q * q * ((n + 1) * (n + 1)) := by grind
  have h3 : q * (n * (n + 1)) + q * q * ((n + 1) * (n + 1)) =
      q * q * (n * n) + q * (2 * q - 1) * n + q * (q - 1) + q * ((n + 1) * (n + 1)) := by
    have hq1 : q = (q - 1) + 1 := by omega
    have h2q1 : 2 * q - 1 = 2 * (q - 1) + 1 := by omega
    rw [h2q1]; generalize q - 1 = r at hq1 ⊢; subst hq1; grind
  omega

/-- **Multi-Colour Variance `< 7/16` Criterion (`ALL`, Book Theorem 3.3b):**
    Whenever ANY modulus `q ≥ 1` has total colour variance exceeding `q²/8 · n²`, i.e.,
    `a q² n² ≤ b · colourVarQ q n π` with `b < 8 a` (`a ≤ b`), `π` is unconditionally
    capped strictly below `7/16`:
      `2 b q² · S(π) ≤ (b - a) q² n² + b q (2q - 1) n + b q (q - 1)`
    with `(b - a) / (2 b) < 7 / 16`. -/
theorem multi_colour_variance_below_7_16 (q a b : Nat) (hq : 1 ≤ q) (_hb : 1 ≤ b)
    (hgt : b < 8 * a) (hle : a ≤ b) (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (hvar : a * (q * q) * (n * n) ≤ b * colourVarQ q n π) :
    16 * (b - a) < 7 * (2 * b) ∧
    2 * b * (q * q) * distinctSumCount n π ≤
      (b - a) * (q * q) * (n * n) + b * q * (2 * q - 1) * n + b * q * (q - 1) := by
  refine ⟨by omega, ?_⟩
  have hm := Nat.mul_le_mul_left b (multi_colour_variance_exact q hq n π hp)
  have hsub : (b - a) * (q * q) * (n * n) + a * (q * q) * (n * n) = b * (q * q) * (n * n) := by
    have : (b - a) + a = b := Nat.sub_add_cancel hle
    grind
  have e1 : b * (2 * (q * q) * distinctSumCount n π + colourVarQ q n π) =
      2 * b * (q * q) * distinctSumCount n π + b * colourVarQ q n π := by grind
  have e2 : b * (q * q * (n * n) + q * (2 * q - 1) * n + q * (q - 1)) =
      b * (q * q) * (n * n) + b * q * (2 * q - 1) * n + b * q * (q - 1) := by grind
  omega

/-- **Sharp Mod-3 Near-Missing Colour `< 7/16` Theorem (`ALL`, Book Theorem 3.3c):**
    If ANY colour `c < 3` occurs at most `n / 23` times (`23 * z_c ≤ n` — the EXACT sharpest
    integer-reciprocal threshold for `major_colour_variance_bound 3`, since `1/22` gives `0.43784 > 7/16`),
    then `π` unconditionally beats `7/16`:
      `6348 · S(π) ≤ 2774 n² + 5290 n + 2116` (`2774 / 6348 = 0.436988 < 7/16`). -/
theorem mod3_near_missing_below_7_16 (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (c : Nat) (hc : c < 3) (hnear : 23 * clsQ 3 π c (n + 1) ≤ n) :
    16 * 2774 < 7 * 6348 ∧
    6348 * distinctSumCount n π ≤ 2774 * (n * n) + 5290 * n + 2116 := by
  refine ⟨by decide, ?_⟩
  have hpos : ∀ i, i < n → 1 ≤ π i := fun i hi => (hp.1 i hi).1
  have hm := major_colour_variance_bound 3 (by omega) c hc n π hpos
  have hT := total_le n π hp
  have hle : 3 * clsQ 3 π c (n + 1) ≤ n + 1 := by omega
  rw [natSqDiff_of_le _ _ hle] at hm
  have hlin : 20 * n ≤ 23 * (n + 1 - 3 * clsQ 3 π c (n + 1)) := by omega
  have hsq : (20 * n) * (20 * n) ≤
      (23 * (n + 1 - 3 * clsQ 3 π c (n + 1))) * (23 * (n + 1 - 3 * clsQ 3 π c (n + 1))) :=
    Nat.mul_le_mul hlin hlin
  have hm529 := Nat.mul_le_mul_left 529 hm
  have e_sq : 529 * ((n + 1 - 3 * clsQ 3 π c (n + 1)) * (n + 1 - 3 * clsQ 3 π c (n + 1))) =
      (23 * (n + 1 - 3 * clsQ 3 π c (n + 1))) * (23 * (n + 1 - 3 * clsQ 3 π c (n + 1))) := by grind
  have e_20 : (20 * n) * (20 * n) = 400 * (n * n) := by grind
  have e_nn : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by grind
  have e_n1 : n * (n + 1) = n * n + n := by grind
  rw [e_nn] at hm529
  rw [e_n1] at hT
  have e_L : 529 * (2 * 3 * (3 - 1) * distinctSumCount n π +
      (n + 1 - 3 * clsQ 3 π c (n + 1)) * (n + 1 - 3 * clsQ 3 π c (n + 1))) =
      6348 * distinctSumCount n π +
      529 * ((n + 1 - 3 * clsQ 3 π c (n + 1)) * (n + 1 - 3 * clsQ 3 π c (n + 1))) := by grind
  have e_R : 529 * (2 * (3 - 1) * rangeSum π 0 n + (3 - 1) * (3 - 1) * (n * n + 2 * n + 1)) =
      1058 * (2 * rangeSum π 0 n) + 2116 * (n * n) + 4232 * n + 2116 := by grind
  omega

/-- **Multi-Colour Strictly Beats Single-Colour Witness (`q = 4, 5`):**
    1. At `q = 4`, `(7, 7, 1, 1)/16` passes multi-colour (`55/128 < 7/16`) while every single colour fails (`61/128 > 7/16`).
    2. At `q = 5`, `(1, 1, 1, 0, 0)/3` passes multi-colour (`13/30 < 7/16`) while every single colour fails (`19/40 > 7/16`). -/
theorem multi_colour_beats_single_colour_q4_q5 :
    (8 * (12 * 12 + 12 * 12 + 12 * 12 + 12 * 12) > 4 * 4 * (16 * 16) ∧
     8 * (12 * 12) < 4 * 3 * (16 * 16)) ∧
    (8 * (2 * 2 + 2 * 2 + 2 * 2 + 3 * 3 + 3 * 3) > 5 * 5 * (3 * 3) ∧
     8 * (3 * 3) < 5 * 4 * (3 * 3)) := by
  decide

/-! ## Axiom Audit -/

#print axioms unconditional_upperHalf_excess_slack_bound
#print axioms upperHalf_excess_implies_below_7_16
#print axioms tri_lag_sum_identity
#print axioms crossBand_anti_tiling_exact
#print axioms crossBand_sidon_corollary
#print axioms crossBand_erdos34_below_7_16
#print axioms contiguous_q1_wings_vacuous
#print axioms s40k_paired_wings_witness
#print axioms crossWing_mod_conv_pigeonhole
#print axioms mod_conv_nonvacuous_iff_q_ge_6
#print axioms crossWing_mod_conv_below_7_16
#print axioms mod7_globally_uniform_witness
#print axioms colourVarQ_add_eq
#print axioms multi_colour_variance_exact
#print axioms multi_colour_variance_below_7_16
#print axioms mod3_near_missing_below_7_16
#print axioms multi_colour_beats_single_colour_q4_q5

end E34CrossWing

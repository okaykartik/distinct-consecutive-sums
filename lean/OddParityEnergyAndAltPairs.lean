import OEUpper
import TwoAxisAndAffineViews
import CompressedDriftAntiSidon
import OddFlatShapeReduction
import OddLiftAndModObstruction
import LocalSlidingFejer
import OddDesignAndJointCeilings
import BundleA

/-!
# Odd-Side Parity-Split Energy, Alternating-Parity `79/160`, 2×2 Shift-Chain Theorem, & Prime-Gap Audit

Pure Init-only Core Lean 4 (`v4.37.0`) formalization (ZERO Mathlib, ZERO `Real`, ZERO `sorry`,
ZERO `native_decide`, ZERO custom `axiom`, standard axioms `[propext, Classical.choice, Quot.sound]`).

## Contents

1. **Section 1 — Book Theorem 2.2A (Parity-Split Energy / Sum-Overlap Duality, `ODD-ALL`):**
   - `listEnergy_eq_eraseDups_sq` & `listEnergy_eq_len_add_excess`: For ANY finite list `L`,
     `∑_{x ∈ L} r_L(x) = ∑_{d ∈ L.eraseDups} r_L(d)² = |L| + ∑_{d ∈ L.eraseDups} r_L(d)(r_L(d) - 1)`.
   - `diffQuadCount_eq_sumQuadCount` & `pairDiffs_energy_eq_pairSums_energy`: Exact duality
     `E(A, B) := #{(a₁, b₁, a₂, b₂) : b₁ - a₁ = b₂ - a₂} = #{(a₁, b₁, a₂, b₂) : a₁ + b₂ = a₂ + b₁}`.
   - `zero_odd_coll_double_disjoint`: For ANY `π : Nat → Nat` whose odd-length run sums in `2v + 1`
     are collision-free (`(allOddDiffs n (oddPrefix π)).Nodup`), the even-index prefixes `A` and
     odd-index prefixes `B` simultaneously satisfy:
     (i) `(pairSums A B).Nodup` (all `|A| · |B|` cross-parity sums `P(2k) + P(2r+1)` are distinct), AND
     (ii) no cross-ordered `a₁ < b₁, b₂ < a₂` satisfies `a₁ + a₂ = b₁ + b₂`!

2. **Section 2 — Book Theorems 2.2B–C (Alternating-Parity Pairs `79/160` Ceiling & Perfect `ODD-ALL`):**
   - `alt_parity_pairs_mod4_counts`: For EVERY `m` and `π` with `(π(2j) + π(2j+1)) % 2 = 1` (`j < m`),
     `resCount (2m) (oddPrefix π) 4 0 = m + 1`, `resCount 4 2 = 0`, and
     `(2m + 1)² ≤ 2 · modResVar (2m) 4 (oddPrefix π)`.
   - `alt_parity_pairs_79_160_ceiling`: For EVERY `m : Nat` (ZERO `n₀`!) and EVERY `IsPerm (2m) π`
     with opposite-parity pairs `(π(2j) + π(2j+1)) % 2 = 1` (all `(m!)² · 2^m` such permutations):
       `160 · affineDistinctCount 2 1 (2m) π ≤ 79 · (2m)² + 158 · (2m) + 84`.
   - `primeAP_perfect_odd_all_witnesses`: Kernel-certified zero-collision `ODD-ALL` witnesses
     `primeAP 5 3` (`15/15`), `primeAP 7 4` (`28/28`), and `primeAP 13 8` (`91/91`, `collMod 1 = 0`).

3. **Section 3 — The 2×2 Shift-Chain Collision Theorem & Sharp `n^{4/3}` Real-Set `L²` Law:**
   - `shift_chain_coll_floor`: Abstract 2×2 shift-chain lemma (`W = (U \ V) ⊔ V`, downward `-(s, s)`
     orbit terminating in `U \ V`).
   - `two_by_two_single_bucket_coll_floor`: For EVERY strictly increasing `P(0..n)` and EVERY `s > 0`
     with multiplicity `m = (allDiffs n P).countP (· == s)`:
       `m * (m - 1) ≤ 2 * collMod 1 n P`!
   - `two_by_two_odd_bucket_forces_even_coll`: For EVERY odd `s > 0`, splitting `A = A_E ⊔ A_O`
     forces ALL 2×2 differences onto the EVEN side:
       `m * (m - 2) ≤ 4 * collMod 2 n P`!
     (Explains why `open_chain`'s 4 deep odd sums of depth `p/4` force `Ω(p²)` even-side collisions!)
   - `two_by_two_L2_energy_collision_law`: Exact zero-error universal law (`E := diffL2Excess`, `C := collMod 1`):
       `E * (E - C) ≤ 2 * C³`!
     Forces `C = Ω(n^{4/3})` whenever `E = Θ(n²)`, refuting `CurvedShapeReduction.uncapped_L2_energy_insufficient`'s
     abstract `O(n)` single-bucket witness on ALL real difference sets!
   - `real_set_L2_energy_sharp_n43_obstruction`: Explicit strictly increasing lacunary-block set
     `lacunaryBlock m k` (`k` for `k < m`, `m · 3^{k - m + 1}` for `k ≥ m`) achieving EXACT closed forms
       `2 · collMod 1 n (lacunaryBlock m) = (m - 1)(m - 2)` and
       `3 · diffL2Excess (allDiffs n (lacunaryBlock m)) = m(m - 1)(m - 2)`!
     At `m ≈ (3n²)^{1/3}`, `E = Θ(n²)` with ONLY `C = Θ(n^{4/3}) = o(n²)`, proving `4/3` is SHARP!

4. **Section 4 — Forensic Audit of All 5 Reviewer Prime-Gap / RH Claims:**
   - `welch_pairs_prime_gap_all_n` (**TRUE**): For `p ≥ 3`, `E34BundleA.IsPrimRoot p g`, `2(p - 1) ≤ n`,
     `Δ := n - 2(p - 1)`: `∃ π, IsPerm n π ∧ 3 n² ≤ 8 · S_odd(π) + 6 Δ n` (`O(n^{3/2} log n)` under RH).
   - `ruzsa_sidon_prime_gap_all_N` & `erdos_turan_span_2p2_witness` (**TRUE for Ruzsa, MISNAMED for Erdős–Turán**):
     Ruzsa gives `p - 1` Sidon points in `[0, p(p-1) - 1] ⊆ [0, N]` (`√N - O(N^{1/4} log N)` under RH),
     whereas Erdős–Turán `{2pk + (k² mod p)}` has max `2p(p-1) + 1`, only reaching `∼ √(N/2)`.
   - `identity_exact_sameLen_and_large_shift_all_n` (**REFUTATION of reviewer's `primeAP p 1` RH claim!**)
     + `primeAP_padded_all_n`: `idPerm i := i + 1` has `sameLenCount n idPerm = n(n+1)/2` and
     `affineDistinctCount A B n idPerm = n(n+1)/2` (`B > A · n(n+1)/2`) for EVERY `n ≥ 1` with ZERO error
     and ZERO RH! Prime-gap padding (`primeAP_padded_all_n`) is only nontrivial for flat `primeAP p d`.
   - `quadMod_not_bijective` + `quadMod_padded_all_n` + `welch_costas_zero_sameLen` + `welch_costas_padded_all_n`
     (**MISNAMED / NON-BIJECTIVE `quadMod p` vs GENUINE Welch Costas**): `quadMod p 1 = quadMod p (p - 1)`
     for `p ≥ 3` (2-to-1, NOT a permutation/Costas array), whereas `welchCostas p g k := (g^k % p) - 1`
     IS a bijection on `0 .. p - 2` with ZERO same-length collisions and pads to a genuine almost-Costas
     permutation of EVERY `n ≥ p - 1` with `≤ (n - (p - 1)) · n` same-length collisions!
-/

set_option autoImplicit false

namespace E34OddParity2x2

open E34OE
open E34TwoAxis
open E34CompressedDrift
open E34OddFlat
open E34OddLift
open E34LocalFejer
open E34JointDesign

/-! ## Section 0: Shared List, Energy, & Subset-Collision Helpers -/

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

private theorem nodup_filter {α : Type} (p : α → Bool) : ∀ (L : List α), L.Nodup → (L.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    have ⟨hx, hxs⟩ := List.nodup_cons.mp h
    simp only [List.filter_cons]
    cases p x
    · exact nodup_filter p xs hxs
    · refine List.nodup_cons.mpr ⟨?_, nodup_filter p xs hxs⟩
      intro hm; exact hx (List.mem_filter.mp hm).1

private theorem list_sum_map_add {α : Type} (f g : α → Nat) : ∀ (L : List α),
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, list_sum_map_add f g xs]
    omega

private theorem list_sum_map_le {α : Type} (f g : α → Nat) : ∀ (L : List α),
    (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (list_sum_map_le f g xs (fun y hy => h y (List.mem_cons_of_mem x hy)))

private theorem list_sum_map_mul_left {α : Type} (c : Nat) (f : α → Nat) : ∀ (L : List α),
    (L.map fun x => c * f x).sum = c * (L.map f).sum
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, list_sum_map_mul_left c f xs, Nat.mul_add]

private theorem list_sum_map_const {α : Type} (c : Nat) : ∀ (L : List α),
    (L.map fun _ => c).sum = L.length * c
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, list_sum_map_const c xs, Nat.add_mul, Nat.one_mul]
    omega

private theorem countP_eq_zero_of_not_mem {α : Type} [BEq α] [LawfulBEq α] (L : List α) (a : α)
    (h : a ∉ L) : L.countP (· == a) = 0 := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons]
    have hne : (x == a) = false := by
      cases hc : (x == a)
      · rfl
      · exact False.elim (h ((beq_iff_eq.mp hc) ▸ List.mem_cons_self))
    rw [hne]; exact ih (fun hm => h (List.mem_cons_of_mem x hm))

private theorem sum_countP_over_nodup {α : Type} [BEq α] [LawfulBEq α]
    (D L : List α) (hnd : D.Nodup) (hcov : ∀ x ∈ L, x ∈ D) :
    (D.map fun d => L.countP (· == d)).sum = L.length := by
  induction L with
  | nil =>
    have h0 : (D.map fun d => ([] : List α).countP (· == d)).sum = (D.map fun _ => 0).sum := by
      congr 1
    rw [h0, list_sum_map_const]; simp
  | cons x xs ih =>
    have hx : x ∈ D := hcov x List.mem_cons_self
    have hstep : (D.map fun d => (x :: xs).countP (· == d)).sum =
        (D.map fun d => (if x == d then 1 else 0) + xs.countP (· == d)).sum := by
      congr 1; apply List.map_congr_left; intro d _
      simp only [List.countP_cons]; cases (x == d) <;> omega
    rw [hstep, list_sum_map_add, ih (fun y hy => hcov y (List.mem_cons_of_mem x hy))]
    have hdelta : ∀ (K : List α), K.Nodup →
        (K.map fun d => if x == d then 1 else 0).sum = if x ∈ K then 1 else 0 := by
      intro K hK; induction K with
      | nil => simp
      | cons a as iha =>
        have ⟨ha, has⟩ := List.nodup_cons.mp hK
        simp only [List.map_cons, List.sum_cons, iha has]
        by_cases hxa : x = a
        · subst hxa
          have hnot : x ∉ as := ha
          simp [hnot]
        · have hbf : (x == a) = false := by
            cases hc : (x == a)
            · rfl
            · exact False.elim (hxa (beq_iff_eq.mp hc))
          have hmem : (x ∈ a :: as) ↔ x ∈ as := by simp [hxa]
          rw [hbf]; simp [hmem]
    rw [hdelta D hnd]; simp [hx]; omega

private theorem sum_f_over_list_eq_nodup {α : Type} [BEq α] [LawfulBEq α]
    (D L : List α) (f : α → Nat) (hnd : D.Nodup) (hcov : ∀ x ∈ L, x ∈ D) :
    (L.map f).sum = (D.map fun d => L.countP (· == d) * f d).sum := by
  induction L with
  | nil =>
    have h0 : (D.map fun d => ([] : List α).countP (· == d) * f d).sum = (D.map fun _ => 0).sum := by
      congr 1; apply List.map_congr_left; intro d _; simp
    rw [h0, list_sum_map_const]; simp
  | cons x xs ih =>
    have hx : x ∈ D := hcov x List.mem_cons_self
    have hstep : (D.map fun d => (x :: xs).countP (· == d) * f d).sum =
        (D.map fun d => (if x == d then f d else 0) + xs.countP (· == d) * f d).sum := by
      congr 1; apply List.map_congr_left; intro d _
      simp only [List.countP_cons]
      cases (x == d)
      · simp
      · simp [Nat.add_mul, Nat.one_mul]; omega
    rw [hstep, list_sum_map_add, ← ih (fun y hy => hcov y (List.mem_cons_of_mem x hy))]
    have hdelta : ∀ (K : List α), K.Nodup →
        (K.map fun d => if x == d then f d else 0).sum = if x ∈ K then f x else 0 := by
      intro K hK; induction K with
      | nil => simp
      | cons a as iha =>
        have ⟨ha, has⟩ := List.nodup_cons.mp hK
        simp only [List.map_cons, List.sum_cons, iha has]
        by_cases hxa : x = a
        · subst hxa; simp [ha]
        · have hbf : (x == a) = false := by
            cases hc : (x == a)
            · rfl
            · exact False.elim (hxa (beq_iff_eq.mp hc))
          have hmem : (x ∈ a :: as) ↔ x ∈ as := by simp [hxa]
          rw [hbf]; simp [hmem]
    rw [hdelta D hnd]; simp [hx]

/-- `L²` additive energy of any finite list `L`: `∑_{x ∈ L} r_L(x) = ∑_{d ∈ L.eraseDups} r_L(d)²`. -/
def listEnergy {α : Type} [BEq α] (L : List α) : Nat :=
  (L.map fun x => L.countP (· == x)).sum

/-- `L²` collision excess of any finite list `L`: `∑_{d ∈ L.eraseDups} r_L(d) · (r_L(d) - 1)`. -/
def diffL2Excess {α : Type} [BEq α] (L : List α) : Nat :=
  (L.eraseDups.map fun d => L.countP (· == d) * (L.countP (· == d) - 1)).sum

theorem listEnergy_eq_eraseDups_sq {α : Type} [BEq α] [LawfulBEq α] (L : List α) :
    listEnergy L = (L.eraseDups.map fun d => L.countP (· == d) * L.countP (· == d)).sum := by
  unfold listEnergy
  exact sum_f_over_list_eq_nodup L.eraseDups L (fun x => L.countP (· == x))
    (E34TwoAxis.eraseDups_nodup L) (fun x hx => (E34TwoAxis.mem_eraseDups_iff L x).mpr hx)

theorem listEnergy_eq_len_add_excess {α : Type} [BEq α] [LawfulBEq α] (L : List α) :
    listEnergy L = L.length + diffL2Excess L := by
  rw [listEnergy_eq_eraseDups_sq]
  unfold diffL2Excess
  have hlen := sum_countP_over_nodup L.eraseDups L (E34TwoAxis.eraseDups_nodup L)
    (fun x hx => (E34TwoAxis.mem_eraseDups_iff L x).mpr hx)
  rw [← hlen, ← list_sum_map_add]
  congr 1; apply List.map_congr_left; intro d hd
  have hpos : 1 ≤ L.countP (· == d) := by
    have hmem := (E34TwoAxis.mem_eraseDups_iff L d).mp hd
    have hgo : ∀ (K : List α), d ∈ K → 1 ≤ K.countP (· == d) := by
      intro K hm; induction K with
      | nil => exact absurd hm List.not_mem_nil
      | cons a as iha =>
        simp only [List.countP_cons]
        rcases List.mem_cons.mp hm with rfl | hmem'
        · simp
        · have := iha hmem'; cases (a == d) <;> simp <;> omega
    exact hgo L hmem
  cases hc : L.countP (· == d) with
  | zero => omega
  | succ r => simp only [Nat.add_sub_cancel]; grind

theorem listEnergy_eq_len_iff_nodup {α : Type} [BEq α] [LawfulBEq α] (L : List α) :
    listEnergy L = L.length ↔ L.Nodup := by
  constructor
  · intro heq
    rw [listEnergy_eq_len_add_excess] at heq
    have hex0 : diffL2Excess L = 0 := by omega
    have hcnt1 : ∀ d ∈ L, L.countP (· == d) = 1 := by
      intro d hd
      have hdin : d ∈ L.eraseDups := (E34TwoAxis.mem_eraseDups_iff L d).mpr hd
      have hterm0 : L.countP (· == d) * (L.countP (· == d) - 1) = 0 := by
        have hle : ∀ (K : List α) (f : α → Nat), d ∈ K → f d ≤ (K.map f).sum := by
          intro K f hm; induction K with
          | nil => exact absurd hm List.not_mem_nil
          | cons a as iha =>
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hm with rfl | hm'
            · omega
            · have := iha hm'; omega
        have := hle L.eraseDups (fun x => L.countP (· == x) * (L.countP (· == x) - 1)) hdin
        unfold diffL2Excess at hex0; omega
      have hpos : 1 ≤ L.countP (· == d) := by
        have hgo : ∀ (K : List α), d ∈ K → 1 ≤ K.countP (· == d) := by
          intro K hm; induction K with
          | nil => exact absurd hm List.not_mem_nil
          | cons a as iha =>
            simp only [List.countP_cons]
            rcases List.mem_cons.mp hm with rfl | hm'
            · simp
            · have := iha hm'; cases (a == d) <;> simp <;> omega
        exact hgo L hd
      cases hc : L.countP (· == d) with
      | zero => omega
      | succ r =>
        rw [hc] at hterm0
        simp only [Nat.add_sub_cancel] at hterm0
        have : r = 0 := by
          cases r with
          | zero => rfl
          | succ r' =>
            have hpos' : 1 ≤ (r' + 1 + 1) * (r' + 1) := Nat.mul_pos (by omega) (by omega)
            omega
        omega
    have hnd_of_cnt1 : ∀ (K : List α), (∀ d ∈ K, K.countP (· == d) = 1) → K.Nodup := by
      intro K hK; induction K with
      | nil => exact List.nodup_nil
      | cons a as iha =>
        have ha1 := hK a List.mem_cons_self
        simp only [List.countP_cons, beq_self_eq_true, ↓reduceIte] at ha1
        have ha_not : a ∉ as := by
          intro hmem
          have hpos : 1 ≤ as.countP (· == a) := by
            have hgo : ∀ (M : List α), a ∈ M → 1 ≤ M.countP (· == a) := by
              intro M hm; induction M with
              | nil => exact absurd hm List.not_mem_nil
              | cons b bs ihb =>
                simp only [List.countP_cons]
                rcases List.mem_cons.mp hm with rfl | hm'
                · simp
                · have := ihb hm'; cases (b == a) <;> simp <;> omega
            exact hgo as hmem
          omega
        refine List.nodup_cons.mpr ⟨ha_not, iha (fun d hd => ?_)⟩
        have hd1 := hK d (List.mem_cons_of_mem a hd)
        simp only [List.countP_cons] at hd1
        have hne : (a == d) = false := by
          cases hc : (a == d)
          · rfl
          · exact False.elim (ha_not ((beq_iff_eq.mp hc) ▸ hd))
        rw [hne] at hd1; exact hd1
    exact hnd_of_cnt1 L hcnt1
  · intro hnd
    rw [listEnergy_eq_len_add_excess]
    have hcnt1 : ∀ d ∈ L, L.countP (· == d) = 1 := by
      intro d hd; induction L with
      | nil => exact absurd hd List.not_mem_nil
      | cons a as iha =>
        have ⟨ha, has⟩ := List.nodup_cons.mp hnd
        simp only [List.countP_cons]
        rcases List.mem_cons.mp hd with rfl | hd'
        · rw [beq_self_eq_true, countP_eq_zero_of_not_mem as d ha]; rfl
        · have hne : (a == d) = false := by
            cases hc : (a == d)
            · rfl
            · exact False.elim (ha ((beq_iff_eq.mp hc) ▸ hd'))
          rw [hne]; exact iha has hd'
    have hex0 : diffL2Excess L = 0 := by
      unfold diffL2Excess
      have h0 : (L.eraseDups.map fun d => L.countP (· == d) * (L.countP (· == d) - 1)).sum =
          (L.eraseDups.map fun _ => 0).sum := by
        congr 1; apply List.map_congr_left; intro d hd
        rw [hcnt1 d ((E34TwoAxis.mem_eraseDups_iff L d).mp hd)]
      rw [h0, list_sum_map_const]; simp
    omega

private theorem perm_sum_eq {l1 l2 : List Nat} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih1 ih2 => omega

/-- Monotonicity of list collisions under `Nodup` subset embedding:
    if `sub` and `all` are `Nodup` with `sub ⊆ all`, then for ANY function `f`:
      `sub.length - (sub.map f).eraseDups.length ≤ all.length - (all.map f).eraseDups.length`. -/
theorem coll_mono_of_nodup_subset {α β : Type} [DecidableEq α] [BEq β] [LawfulBEq β]
    (sub all : List α) (f : α → β) (hsub_nd : sub.Nodup) (hall_nd : all.Nodup)
    (hsub : ∀ x ∈ sub, x ∈ all) :
    sub.length - (sub.map f).eraseDups.length ≤ all.length - (all.map f).eraseDups.length := by
  have hcoll_eq : ∀ (M : List β), M.length - M.eraseDups.length =
      (M.eraseDups.map fun d => M.countP (· == d) - 1).sum := by
    intro M
    have hsum := sum_countP_over_nodup M.eraseDups M (E34TwoAxis.eraseDups_nodup M)
      (fun x hx => (E34TwoAxis.mem_eraseDups_iff M x).mpr hx)
    have h1 : (M.eraseDups.map fun d => M.countP (· == d)).sum =
        (M.eraseDups.map fun d => (M.countP (· == d) - 1) + 1).sum := by
      congr 1; apply List.map_congr_left; intro d hd
      have hm := (E34TwoAxis.mem_eraseDups_iff M d).mp hd
      have hpos : 1 ≤ M.countP (· == d) := by
        have hgo : ∀ (K : List β), d ∈ K → 1 ≤ K.countP (· == d) := by
          intro K hk; induction K with
          | nil => exact absurd hk List.not_mem_nil
          | cons a as iha =>
            simp only [List.countP_cons]
            rcases List.mem_cons.mp hk with rfl | hk'
            · simp
            · have := iha hk'; cases (a == d) <;> simp <;> omega
        exact hgo M hm
      omega
    rw [← hsum, h1, list_sum_map_add, list_sum_map_const, Nat.mul_one]
    omega
  rw [← List.length_map (f := f) (as := sub), ← List.length_map (f := f) (as := all),
      hcoll_eq (sub.map f), hcoll_eq (all.map f)]
  have hcp_le : ∀ d : β, (sub.map f).countP (· == d) ≤ (all.map f).countP (· == d) := by
    intro d
    induction sub generalizing all with
    | nil => simp
    | cons a t ih =>
      have ⟨ha, ht⟩ := List.nodup_cons.mp hsub_nd
      have ha_in : a ∈ all := hsub a List.mem_cons_self
      have hperm := List.perm_cons_erase ha_in
      have hnd_er : (all.erase a).Nodup := (List.nodup_cons.mp (hperm.nodup_iff.mp hall_nd)).2
      have hsub_t : ∀ x ∈ t, x ∈ all.erase a := by
        intro x hx
        have hx2 := hsub x (List.mem_cons_of_mem a hx)
        have hne : x ≠ a := fun h => ha (h ▸ hx)
        exact (List.mem_cons.mp (hperm.subset hx2)).resolve_left hne
      have hih := ih (all.erase a) ht hnd_er hsub_t
      have hcp := (hperm.map f).countP_eq (· == d)
      rw [hcp]; simp only [List.map_cons, List.countP_cons]
      cases (f a == d) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hsum_sub_le : ∀ (L1 L2 : List β) (g : β → Nat), L1.Nodup → (∀ x ∈ L1, x ∈ L2) →
      (L1.map g).sum ≤ (L2.map g).sum := by
    intro L1 L2 g h1 h12
    induction L1 generalizing L2 with
    | nil => simp
    | cons a t ih =>
      have ⟨ha, ht⟩ := List.nodup_cons.mp h1
      have ha_in : a ∈ L2 := h12 a List.mem_cons_self
      have hperm := List.perm_cons_erase ha_in
      have hsub_t : ∀ x ∈ t, x ∈ L2.erase a := by
        intro x hx
        have hx2 := h12 x (List.mem_cons_of_mem a hx)
        have hne : x ≠ a := fun h => ha (h ▸ hx)
        exact (List.mem_cons.mp (hperm.subset hx2)).resolve_left hne
      have hih := ih (L2.erase a) ht hsub_t
      have hs := perm_sum_eq (hperm.map g)
      rw [hs]; simp only [List.map_cons, List.sum_cons]; omega
  have hstep1 : ((sub.map f).eraseDups.map fun d => (sub.map f).countP (· == d) - 1).sum ≤
      ((sub.map f).eraseDups.map fun d => (all.map f).countP (· == d) - 1).sum :=
    list_sum_map_le _ _ _ (fun d _ => Nat.sub_le_sub_right (hcp_le d) 1)
  have hstep2 : ((sub.map f).eraseDups.map fun d => (all.map f).countP (· == d) - 1).sum ≤
      ((all.map f).eraseDups.map fun d => (all.map f).countP (· == d) - 1).sum := by
    apply hsum_sub_le _ _ _ (E34TwoAxis.eraseDups_nodup _)
    intro d hd
    have hmem := (E34TwoAxis.mem_eraseDups_iff _ d).mp hd
    rw [List.mem_map] at hmem
    obtain ⟨x, hx, rfl⟩ := hmem
    exact (E34TwoAxis.mem_eraseDups_iff _ _).mpr (List.mem_map.mpr ⟨x, hsub x hx, rfl⟩)
  exact Nat.le_trans hstep1 hstep2

/-! ## Section 1: Book Theorem 2.2A — Parity-Split Energy & Sum-Overlap Duality (`ODD-ALL`) -/

/-- All pairwise differences `b - a` for `a ∈ A`, `b ∈ B`. -/
def pairDiffs (A B : List Int) : List Int :=
  A.flatMap fun a => B.map fun b => b - a

/-- All pairwise sums `a + b` for `a ∈ A`, `b ∈ B`. -/
def pairSums (A B : List Int) : List Int :=
  A.flatMap fun a => B.map fun b => a + b

/-- Quadruple difference-energy count `#{(a₁, b₁, a₂, b₂) ∈ A × B × A × B : b₁ - a₁ = b₂ - a₂}`. -/
def diffQuadCount (A B : List Int) : Nat :=
  (A.flatMap fun a1 => B.flatMap fun b1 =>
    A.flatMap fun a2 => B.filter fun b2 => decide (b1 - a1 = b2 - a2)).length

/-- Quadruple sum-energy count `#{(a₁, b₁, a₂, b₂) ∈ A × B × A × B : a₁ + b₂ = a₂ + b₁}`. -/
def sumQuadCount (A B : List Int) : Nat :=
  (A.flatMap fun a1 => B.flatMap fun b1 =>
    A.flatMap fun a2 => B.filter fun b2 => decide (a1 + b2 = a2 + b1)).length

private theorem flatMap_length_eq_sum_map {α β : Type} (L : List α) (f : α → List β) :
    (L.flatMap f).length = (L.map fun x => (f x).length).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]

private theorem countP_flatMap {α β : Type} (L : List α) (f : α → List β) (p : β → Bool) :
    (L.flatMap f).countP p = (L.map fun x => (f x).countP p).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons, ih]

private theorem flatMap_congr_local {α β : Type} (L : List α) (f g : α → List β)
    (h : ∀ x ∈ L, f x = g x) : L.flatMap f = L.flatMap g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

/-- **Exact Quadruple Duality (`diffQuadCount_eq_sumQuadCount`):**
    `b₁ - a₁ = b₂ - a₂ ↔ a₁ + b₂ = a₂ + b₁` identically across ALL lists `A, B : List Int`. -/
theorem diffQuadCount_eq_sumQuadCount (A B : List Int) :
    diffQuadCount A B = sumQuadCount A B := by
  unfold diffQuadCount sumQuadCount
  congr 1; apply flatMap_congr_local; intro a1 _
  apply flatMap_congr_local; intro b1 _
  apply flatMap_congr_local; intro a2 _
  apply List.filter_congr; intro b2 _
  by_cases h : b1 - a1 = b2 - a2
  · have h2 : a1 + b2 = a2 + b1 := by omega
    simp [h, h2]
  · have h2 : a1 + b2 ≠ a2 + b1 := by omega
    simp [h, h2]

private theorem pairDiffs_energy_eq_diffQuad (A B : List Int) :
    listEnergy (pairDiffs A B) = diffQuadCount A B := by
  unfold listEnergy diffQuadCount pairDiffs
  rw [flatMap_length_eq_sum_map]
  have hmap_fm : ∀ (L : List Int) (g : Int → List Int) (h : Int → Nat),
      ((L.flatMap g).map h).sum = (L.map fun x => ((g x).map h).sum).sum := by
    intro L g h; induction L with
    | nil => rfl
    | cons x xs ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
  rw [hmap_fm]
  congr 1; apply List.map_congr_left; intro a1 _
  rw [flatMap_length_eq_sum_map, List.map_map]
  congr 1; apply List.map_congr_left; intro b1 _
  simp only [Function.comp]
  rw [flatMap_length_eq_sum_map, countP_flatMap]
  congr 1; apply List.map_congr_left; intro a2 _
  rw [List.countP_map, ← List.countP_eq_length_filter]
  apply List.countP_congr; intro b2 _
  simp only [Function.comp, beq_iff_eq, decide_eq_true_eq]
  omega

private theorem pairSums_energy_eq_sumQuad (A B : List Int) :
    listEnergy (pairSums A B) = sumQuadCount A B := by
  unfold sumQuadCount
  have hswap_sum : ∀ (L1 L2 : List Int) (F : Int → Int → Nat),
      (L1.map fun x => (L2.map fun y => F x y).sum).sum =
      (L2.map fun y => (L1.map fun x => F x y).sum).sum := by
    intro L1 L2 F; induction L1 with
    | nil => simp [list_sum_map_const]
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, ← list_sum_map_add]
  have h1 : listEnergy (pairSums A B) =
      (A.map fun a1 => (B.map fun b2 =>
        (A.map fun a2 => (B.filter fun b1 => decide (a1 + b2 = a2 + b1)).length).sum).sum).sum := by
    unfold listEnergy pairSums
    have hmap_fm : ∀ (L : List Int) (g : Int → List Int) (h : Int → Nat),
        ((L.flatMap g).map h).sum = (L.map fun x => ((g x).map h).sum).sum := by
      intro L g h; induction L with
      | nil => rfl
      | cons x xs ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
    rw [hmap_fm]
    congr 1; apply List.map_congr_left; intro a1 _
    rw [List.map_map]
    congr 1; apply List.map_congr_left; intro b2 _
    simp only [Function.comp]
    rw [countP_flatMap]
    congr 1; apply List.map_congr_left; intro a2 _
    rw [List.countP_map, ← List.countP_eq_length_filter]
    apply List.countP_congr; intro b1 _
    simp only [Function.comp, beq_iff_eq, decide_eq_true_eq]
    omega
  rw [h1, flatMap_length_eq_sum_map]
  congr 1; apply List.map_congr_left; intro a1 _
  rw [flatMap_length_eq_sum_map]
  have h2 : (B.map fun b1 => (A.flatMap fun a2 => B.filter fun b2 => decide (a1 + b2 = a2 + b1)).length).sum =
      (B.map fun b1 => (A.map fun a2 => (B.map fun b2 => if a1 + b2 = a2 + b1 then 1 else 0).sum).sum).sum := by
    congr 1; apply List.map_congr_left; intro b1 _
    rw [flatMap_length_eq_sum_map]
    congr 1; apply List.map_congr_left; intro a2 _
    have hf : ∀ (L : List Int) (p : Int → Prop) [DecidablePred p],
        (L.filter fun x => decide (p x)).length = (L.map fun x => if p x then 1 else 0).sum := by
      intro L p _; induction L with
      | nil => rfl
      | cons z zs ihz =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases hz : p z <;> simp [hz, ihz] <;> omega
    exact hf B (fun b2 => a1 + b2 = a2 + b1)
  have h3 : (B.map fun b2 => (A.map fun a2 => (B.filter fun b1 => decide (a1 + b2 = a2 + b1)).length).sum).sum =
      (B.map fun b2 => (A.map fun a2 => (B.map fun b1 => if a1 + b2 = a2 + b1 then 1 else 0).sum).sum).sum := by
    congr 1; apply List.map_congr_left; intro b2 _
    congr 1; apply List.map_congr_left; intro a2 _
    have hf : ∀ (L : List Int) (p : Int → Prop) [DecidablePred p],
        (L.filter fun x => decide (p x)).length = (L.map fun x => if p x then 1 else 0).sum := by
      intro L p _; induction L with
      | nil => rfl
      | cons z zs ihz =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases hz : p z <;> simp [hz, ihz] <;> omega
    exact hf B (fun b1 => a1 + b2 = a2 + b1)
  rw [h2, h3]
  -- Swap outer B (b2) with inner A (a2), then swap B (b2) with B (b1), then swap back!
  rw [hswap_sum B A, hswap_sum B A]
  congr 1; apply List.map_congr_left; intro a2 _
  exact hswap_sum B B (fun b2 b1 => if a1 + b2 = a2 + b1 then 1 else 0)

/-- **Book Theorem 2.2A (Exact `L²` Difference–Sum Duality):**
    For EVERY two finite integer lists `A, B : List Int`:
      `listEnergy (pairDiffs A B) = listEnergy (pairSums A B)`! -/
theorem pairDiffs_energy_eq_pairSums_energy (A B : List Int) :
    listEnergy (pairDiffs A B) = listEnergy (pairSums A B) := by
  rw [pairDiffs_energy_eq_diffQuad, diffQuadCount_eq_sumQuadCount, ← pairSums_energy_eq_sumQuad]

/-- Odd differences of `S` (`allDiffs` filtered to odd values `d % 2 ≠ 0`). -/
def allOddDiffs (n : Nat) (S : Nat → Int) : List Int :=
  (allDiffs n S).filter fun d => decide (d % 2 = 1)

/-- Even-indexed prefix values `{P(2k) : 2k ≤ n}` and odd-indexed prefix values `{P(2r + 1) : 2r + 1 ≤ n}`. -/
def evenOddPrefixes (n : Nat) (π : Nat → Nat) : List Int × List Int :=
  let idxs := List.range (n + 1)
  ((idxs.filter fun k => k % 2 == 0).map (oddPrefix π),
   (idxs.filter fun k => k % 2 == 1).map (oddPrefix π))

private theorem oddPrefix_mod2_eq_idx (π : Nat → Nat) (k : Nat) :
    oddPrefix π k % 2 = ((k % 2 : Nat) : Int) := by
  rw [oddPrefix_eq]
  omega

/-- **Book Theorem 2.2A Corollary (`zero_odd_coll_double_disjoint`):**
    If a permutation `π` has ZERO odd-difference collisions in `2v + 1` (`(allOddDiffs n (oddPrefix π)).Nodup`),
    then its even-indexed prefixes `A` and odd-indexed prefixes `B` simultaneously satisfy:
    1. `(pairDiffs A B).Nodup` AND `(pairSums A B).Nodup` (all `|A| · |B|` cross-parity sums `P(2k) + P(2r+1)`
       are pairwise distinct!), AND
    2. For ALL `a₁, a₂ ∈ A` and `b₁, b₂ ∈ B` with `a₁ < b₁` and `b₂ < a₂`, `a₁ + a₂ ≠ b₁ + b₂`! -/
theorem zero_odd_coll_double_disjoint (n : Nat) (π : Nat → Nat)
    (hodd_nd : (allOddDiffs n (oddPrefix π)).Nodup) :
    let AB := evenOddPrefixes n π
    (pairDiffs AB.1 AB.2).Nodup ∧
    (pairSums AB.1 AB.2).Nodup ∧
    (∀ a1 ∈ AB.1, ∀ a2 ∈ AB.1, ∀ b1 ∈ AB.2, ∀ b2 ∈ AB.2,
      a1 < b1 → b2 < a2 → a1 + a2 ≠ b1 + b2) := by
  intro AB
  -- Helper: allDiffs n (oddPrefix π) is mapped from all ordered pairs (i, j) with i < j ≤ n.
  -- If (i1, j1) ≠ (i2, j2) both have odd difference P(j) - P(i), then P(j1) - P(i1) ≠ P(j2) - P(i2)!
  have hodd_inj : ∀ i1 j1 i2 j2, i1 < j1 → j1 ≤ n → i2 < j2 → j2 ≤ n →
      (oddPrefix π j1 - oddPrefix π i1) % 2 = 1 →
      oddPrefix π j1 - oddPrefix π i1 = oddPrefix π j2 - oddPrefix π i2 →
      i1 = i2 ∧ j1 = j2 := by
    intro i1 j1 i2 j2 h1 hj1 h2 hj2 hodd1 heq
    apply Classical.byContradiction
    intro hne
    -- Build the 2-element Nodup list [(i1, j1), (i2, j2)] ⊆ allPairs n, both with odd diff = d!
    let pairs := (List.range n).flatMap fun i => (List.range (n - i)).map fun d => (i, i + d + 1)
    let oddPairs := pairs.filter fun p => decide ((oddPrefix π p.2 - oddPrefix π p.1) % 2 = 1)
    have hmap_eq : oddPairs.map (fun p => oddPrefix π p.2 - oddPrefix π p.1) = allOddDiffs n (oddPrefix π) := by
      unfold oddPairs allOddDiffs allDiffs pairs
      have hfm : ∀ (l : List Nat),
          ((l.flatMap fun i => (List.range (n - i)).map fun d => (i, i + d + 1)).filter
            fun p => decide ((oddPrefix π p.2 - oddPrefix π p.1) % 2 = 1)).map
            (fun p => oddPrefix π p.2 - oddPrefix π p.1) =
          ((l.flatMap fun i => (List.range (n - i)).map fun d => oddPrefix π (i + d + 1) - oddPrefix π i).filter
            fun d => decide (d % 2 = 1)) := by
        intro l; induction l with
        | nil => rfl
        | cons a as iha =>
          simp only [List.flatMap_cons, List.filter_append, List.map_append, iha]
          congr 1
          have hm : ∀ (K : List Nat),
              ((K.map fun d => (a, a + d + 1)).filter
                fun p => decide ((oddPrefix π p.2 - oddPrefix π p.1) % 2 = 1)).map
                (fun p => oddPrefix π p.2 - oddPrefix π p.1) =
              ((K.map fun d => oddPrefix π (a + d + 1) - oddPrefix π a).filter
                fun d => decide (d % 2 = 1)) := by
            intro K; induction K with
            | nil => rfl
            | cons d ds ihd =>
              simp only [List.map_cons, List.filter_cons]
              by_cases hc : (oddPrefix π (a + d + 1) - oddPrefix π a) % 2 = 1 <;>
                simp [hc, ihd]
          exact hm (List.range (n - a))
      exact hfm (List.range n)
    have hp_mem : ∀ i j, i < j → j ≤ n → (oddPrefix π j - oddPrefix π i) % 2 = 1 → (i, j) ∈ oddPairs := by
      intro i j hij hjn ho
      apply List.mem_filter.mpr
      refine ⟨?_, by simp [ho]⟩
      rw [List.mem_flatMap]
      exact ⟨i, List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨j - i - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩⟩
    have hm1 : (i1, j1) ∈ oddPairs := hp_mem i1 j1 h1 hj1 hodd1
    have hm2 : (i2, j2) ∈ oddPairs := hp_mem i2 j2 h2 hj2 (by omega)
    have hp_neq : (i1, j1) ≠ (i2, j2) := fun h => hne ⟨by injection h, by injection h⟩
    have hsub2 : ∀ p ∈ [(i1, j1), (i2, j2)], p ∈ oddPairs := by
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl; exact hm1; exact hm2
    have hnd2 : ([(i1, j1), (i2, j2)] : List (Nat × Nat)).Nodup := by simp [hp_neq]
    have hnd_op : oddPairs.Nodup := by
      apply nodup_filter
      have hfm_nd : ∀ (l : List Nat), l.Nodup →
          (l.flatMap fun i => (List.range (n - i)).map fun d => (i, i + d + 1)).Nodup := by
        intro l hl; induction l with
        | nil => simp
        | cons a as iha =>
          have ⟨ha, has⟩ := List.nodup_cons.mp hl
          simp only [List.flatMap_cons]
          have h1' : ((List.range (n - a)).map fun d => (a, a + d + 1)).Nodup :=
            E34TwoAxis.nodup_map_of_inj_on _ _ List.nodup_range (fun x _ y _ h => by injection h with _ h'; omega)
          exact nodup_append_disj _ _ h1' (iha has) (fun p hp1 hp2 => by
            obtain ⟨d1, _, rfl⟩ := List.mem_map.mp hp1
            obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hp2
            obtain ⟨d2, _, heq'⟩ := List.mem_map.mp hm
            have : i = a := by injection heq'
            exact ha (this ▸ hi))
      exact hfm_nd (List.range n) List.nodup_range
    have hcoll := coll_mono_of_nodup_subset [(i1, j1), (i2, j2)] oddPairs
      (fun p => oddPrefix π p.2 - oddPrefix π p.1) hnd2 hnd_op hsub2
    rw [hmap_eq, eraseDups_eq_of_nodup _ hodd_nd] at hcoll
    have h2coll : ([(i1, j1), (i2, j2)].map fun p => oddPrefix π p.2 - oddPrefix π p.1).eraseDups.length = 1 := by
      simp only [List.map_cons, List.map_nil, heq]
      let x := oddPrefix π j2 - oddPrefix π i2
      have hle1 : [x, x].eraseDups.length ≤ [x].length := by
        apply E34TwoAxis.nodup_length_le_of_subset _ _ (E34TwoAxis.eraseDups_nodup _)
        intro y hy
        have hm := (E34TwoAxis.mem_eraseDups_iff [x, x] y).mp hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl <;> exact rfl
      have hmemx : x ∈ [x, x].eraseDups :=
        (E34TwoAxis.mem_eraseDups_iff [x, x] x).mpr List.mem_cons_self
      have hpos : 1 ≤ [x, x].eraseDups.length := by
        cases h : [x, x].eraseDups with
        | nil => rw [h] at hmemx; exact absurd hmemx List.not_mem_nil
        | cons _ _ => simp
      simp only [List.length_singleton] at hle1
      exact Nat.le_antisymm hle1 hpos
    have hlen_op : oddPairs.length = (allOddDiffs n (oddPrefix π)).length := by
      rw [← hmap_eq, List.length_map]
    simp only [List.length_cons, List.length_nil] at hcoll
    rw [h2coll, hlen_op] at hcoll
    omega
  -- Helper: elements of AB.1 come from even indices ≤ n, elements of AB.2 from odd indices ≤ n!
  have hmemA : ∀ a ∈ AB.1, ∃ i, i ≤ n ∧ i % 2 = 0 ∧ oddPrefix π i = a := by
    intro a ha; dsimp [AB, evenOddPrefixes] at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have ⟨hir, hip⟩ := List.mem_filter.mp hi
    exact ⟨i, by have := List.mem_range.mp hir; omega, by simp at hip; exact hip, rfl⟩
  have hmemB : ∀ b ∈ AB.2, ∃ j, j ≤ n ∧ j % 2 = 1 ∧ oddPrefix π j = b := by
    intro b hb; dsimp [AB, evenOddPrefixes] at hb
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    have ⟨hjr, hjp⟩ := List.mem_filter.mp hj
    exact ⟨j, by have := List.mem_range.mp hjr; omega, by simp at hjp; exact hjp, rfl⟩
  have hP_inj : ∀ i j, oddPrefix π i = oddPrefix π j → i = j := by
    intro i j heq
    by_cases hlt : i < j
    · have := oddPrefix_strict_mono π i j hlt; omega
    · by_cases hgt : j < i
      · have := oddPrefix_strict_mono π j i hgt; omega
      · omega
  -- 1. Prove (pairDiffs AB.1 AB.2).Nodup!
  have hAB1_nd : AB.1.Nodup := by
    dsimp [AB, evenOddPrefixes]
    exact E34TwoAxis.nodup_map_of_inj_on _ _ (nodup_filter _ _ List.nodup_range) (fun x _ y _ h => hP_inj x y h)
  have hAB2_nd : AB.2.Nodup := by
    dsimp [AB, evenOddPrefixes]
    exact E34TwoAxis.nodup_map_of_inj_on _ _ (nodup_filter _ _ List.nodup_range) (fun x _ y _ h => hP_inj x y h)
  have hdiff_inj : ∀ a1 ∈ AB.1, ∀ b1 ∈ AB.2, ∀ a2 ∈ AB.1, ∀ b2 ∈ AB.2,
      b1 - a1 = b2 - a2 → a1 = a2 ∧ b1 = b2 := by
    intro a1 ha1 b1 hb1 a2 ha2 b2 hb2 heq
    obtain ⟨i1, hi1, hev1, rfl⟩ := hmemA a1 ha1
    obtain ⟨j1, hj1, hod1, rfl⟩ := hmemB b1 hb1
    obtain ⟨i2, hi2, hev2, rfl⟩ := hmemA a2 ha2
    obtain ⟨j2, hj2, hod2, rfl⟩ := hmemB b2 hb2
    have hpar_i1 := oddPrefix_mod2_eq_idx π i1
    have hpar_j1 := oddPrefix_mod2_eq_idx π j1
    by_cases hlt1 : i1 < j1
    · have hpos1 : oddPrefix π i1 < oddPrefix π j1 := oddPrefix_strict_mono π i1 j1 hlt1
      have hpos2 : oddPrefix π i2 < oddPrefix π j2 := by omega
      have hlt2 : i2 < j2 := by
        by_cases hc : j2 ≤ i2
        · by_cases he : j2 = i2
          · subst he; omega
          · have := oddPrefix_strict_mono π j2 i2 (by omega); omega
        · omega
      have hodd1 : (oddPrefix π j1 - oddPrefix π i1) % 2 = 1 := by omega
      have ⟨ei, ej⟩ := hodd_inj i1 j1 i2 j2 hlt1 hj1 hlt2 hj2 hodd1 heq
      rw [ei, ej]; exact ⟨rfl, rfl⟩
    · have hgt1 : j1 < i1 := by omega
      have hpos1 : oddPrefix π j1 < oddPrefix π i1 := oddPrefix_strict_mono π j1 i1 hgt1
      have hpos2 : oddPrefix π j2 < oddPrefix π i2 := by omega
      have hgt2 : j2 < i2 := by
        by_cases hc : i2 ≤ j2
        · by_cases he : i2 = j2
          · subst he; omega
          · have := oddPrefix_strict_mono π i2 j2 (by omega); omega
        · omega
      have hodd1 : (oddPrefix π i1 - oddPrefix π j1) % 2 = 1 := by omega
      have ⟨ej, ei⟩ := hodd_inj j1 i1 j2 i2 hgt1 hi1 hgt2 hi2 hodd1 (by omega)
      rw [ei, ej]; exact ⟨rfl, rfl⟩
  have hpd_nd : (pairDiffs AB.1 AB.2).Nodup := by
    unfold pairDiffs
    have hfm : ∀ (L : List Int), L.Nodup → (∀ a ∈ L, a ∈ AB.1) →
        (L.flatMap fun a => AB.2.map fun b => b - a).Nodup := by
      intro L hL hLA; induction L with
      | nil => simp
      | cons a as iha =>
        have ⟨ha, has⟩ := List.nodup_cons.mp hL
        simp only [List.flatMap_cons]
        have h1 := E34TwoAxis.nodup_map_of_inj_on (fun b => b - a) AB.2 hAB2_nd (fun x _ y _ h => by omega)
        have h2 := iha has (fun x hx => hLA x (List.mem_cons_of_mem a hx))
        exact nodup_append_disj _ _ h1 h2 (fun d hd1 hd2 => by
          obtain ⟨b1, hb1, rfl⟩ := List.mem_map.mp hd1
          obtain ⟨a2, ha2, hm⟩ := List.mem_flatMap.mp hd2
          obtain ⟨b2, hb2, heq⟩ := List.mem_map.mp hm
          have ⟨ea, _⟩ := hdiff_inj a2 (hLA a2 (List.mem_cons_of_mem a ha2)) b2 hb2
            a (hLA a List.mem_cons_self) b1 hb1 heq
          exact ha (ea ▸ ha2))
    exact hfm AB.1 hAB1_nd (fun _ h => h)
  -- 2. By exact L² duality: (pairDiffs AB.1 AB.2).Nodup ⇒ (pairSums AB.1 AB.2).Nodup!
  have hps_nd : (pairSums AB.1 AB.2).Nodup := by
    have hlen_eq : (pairDiffs AB.1 AB.2).length = (pairSums AB.1 AB.2).length := by
      unfold pairDiffs pairSums
      rw [flatMap_length_eq_sum_map, flatMap_length_eq_sum_map]
      congr 1; apply List.map_congr_left; intro a _; simp
    have he1 := (listEnergy_eq_len_iff_nodup (pairDiffs AB.1 AB.2)).mpr hpd_nd
    rw [pairDiffs_energy_eq_pairSums_energy, hlen_eq] at he1
    exact (listEnergy_eq_len_iff_nodup (pairSums AB.1 AB.2)).mp he1
  -- 3. No cross-ordered a1 < b1, b2 < a2 with a1 + a2 = b1 + b2!
  have hno_cross : ∀ a1 ∈ AB.1, ∀ a2 ∈ AB.1, ∀ b1 ∈ AB.2, ∀ b2 ∈ AB.2,
      a1 < b1 → b2 < a2 → a1 + a2 ≠ b1 + b2 := by
    intro a1 ha1 a2 ha2 b1 hb1 b2 hb2 hlt1 hlt2 heq
    obtain ⟨i1, hi1, hev1, rfl⟩ := hmemA a1 ha1
    obtain ⟨i2, hi2, hev2, rfl⟩ := hmemA a2 ha2
    obtain ⟨j1, hj1, hod1, rfl⟩ := hmemB b1 hb1
    obtain ⟨j2, hj2, hod2, rfl⟩ := hmemB b2 hb2
    have hidx1 : i1 < j1 := by
      by_cases hc : j1 ≤ i1
      · by_cases he : j1 = i1
        · subst he; omega
        · have := oddPrefix_strict_mono π j1 i1 (by omega); omega
      · omega
    have hidx2 : j2 < i2 := by
      by_cases hc : i2 ≤ j2
      · by_cases he : i2 = j2
        · subst he; omega
        · have := oddPrefix_strict_mono π i2 j2 (by omega); omega
      · omega
    have hpar_i1 := oddPrefix_mod2_eq_idx π i1
    have hpar_j1 := oddPrefix_mod2_eq_idx π j1
    have hodd1 : (oddPrefix π j1 - oddPrefix π i1) % 2 = 1 := by omega
    have ⟨e1, _⟩ := hodd_inj i1 j1 j2 i2 hidx1 hj1 hidx2 hi2 hodd1 (by omega)
    omega
  exact ⟨hpd_nd, hps_nd, hno_cross⟩

/-! ## Section 2: Book Theorems 2.2B–C — Alternating-Parity Pairs `79/160` & Perfect `ODD-ALL` -/

/-- **Book Theorem 2.2B (Mod-4 Residue Counts for Opposite-Parity-Pair Permutations):**
    If every adjacent pair `(π(2j), π(2j+1))` (`j < m`) has opposite parity (`(π(2j) + π(2j+1)) % 2 = 1`),
    then EVERY even prefix `oddPrefix π (2j)` is `≡ 0 (mod 4)`, EVERY odd prefix is `≡ 1` or `3 (mod 4)`,
    `resCount 4 0 = m + 1`, `resCount 4 2 = 0`, and `2 · modResVar (2m) 4 (oddPrefix π) ≥ (2m + 1)²`! -/
theorem alt_parity_pairs_mod4_counts (m : Nat) (π : Nat → Nat)
    (halt : ∀ j < m, (π (2 * j) + π (2 * j + 1)) % 2 = 1) :
    (∀ j ≤ m, oddPrefix π (2 * j) % 4 = 0) ∧
    resCount (2 * m) (oddPrefix π) 4 0 = ((m + 1 : Nat) : Int) ∧
    resCount (2 * m) (oddPrefix π) 4 2 = 0 ∧
    ((2 * m + 1 : Nat) : Int) ^ 2 ≤ 2 * modResVar (2 * m) 4 (oddPrefix π) := by
  have heven : ∀ j ≤ m, oddPrefix π (2 * j) % 4 = 0 := by
    intro j hj
    induction j with
    | zero => rw [Nat.mul_zero, oddPrefix_zero]; decide
    | succ r ihr =>
      have hih := ihr (by omega)
      have hpair := halt r (by omega)
      have hstep : oddPrefix π (2 * (r + 1)) = oddPrefix π (2 * r) +
          (2 * (π (2 * r) : Int) + 1) + (2 * (π (2 * r + 1) : Int) + 1) := by
        rw [oddPrefix_eq, oddPrefix_eq]
        have e : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
        rw [e]; simp only [rangeSum, Nat.zero_add]; push_cast; omega
      rw [hstep]
      have h4 : ((2 * (π (2 * r) : Int) + 1) + (2 * (π (2 * r + 1) : Int) + 1)) % 4 = 0 := by omega
      omega
  have hodd_par : ∀ j < m, oddPrefix π (2 * j + 1) % 4 = 1 ∨ oddPrefix π (2 * j + 1) % 4 = 3 := by
    intro j hj
    have h2 := oddPrefix_mod2_eq_idx π (2 * j + 1)
    omega
  -- Compute resCount for r = 0, 2 and sum for r = 1, 3 by induction on k ≤ m!
  have hrc_step : ∀ (k : Nat), k ≤ m →
      sumI (2 * k + 1) (fun i => if oddPrefix π i % 4 = 0 then (1 : Int) else 0) = ((k + 1 : Nat) : Int) ∧
      sumI (2 * k + 1) (fun i => if oddPrefix π i % 4 = 2 then (1 : Int) else 0) = 0 ∧
      sumI (2 * k + 1) (fun i => if oddPrefix π i % 4 = 1 then (1 : Int) else 0) +
        sumI (2 * k + 1) (fun i => if oddPrefix π i % 4 = 3 then (1 : Int) else 0) = (k : Int) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.zero_add, sumI, oddPrefix_zero]
      exact ⟨by decide, by decide, by decide⟩
    | succ r ihr =>
      have ⟨h0, h2, h13⟩ := ihr (by omega)
      have e : 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 := by omega
      rw [e]
      have he_r := heven (r + 1) hk
      have he_idx : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
      have hstep : ∀ f : Nat → Int,
          sumI ((2 * r + 1) + 1 + 1) f = sumI (2 * r + 1) f + f (2 * r + 1) + f (2 * (r + 1)) := by
        intro f; rw [sumI, sumI, he_idx]
      have ho_r := hodd_par r (by omega)
      have hn0 : oddPrefix π (2 * r + 1) % 4 ≠ 0 := by omega
      have hn2 : oddPrefix π (2 * r + 1) % 4 ≠ 2 := by omega
      have he_n1 : oddPrefix π (2 * (r + 1)) % 4 ≠ 1 := by omega
      have he_n2 : oddPrefix π (2 * (r + 1)) % 4 ≠ 2 := by omega
      have he_n3 : oddPrefix π (2 * (r + 1)) % 4 ≠ 3 := by omega
      refine ⟨?_, ?_, ?_⟩
      · rw [hstep]; simp only [hn0, he_r, ↓reduceIte]; omega
      · rw [hstep]; simp only [hn2, he_n2, ↓reduceIte]; omega
      · rw [hstep, hstep]; simp only [he_n1, he_n3, ↓reduceIte]
        rcases ho_r with h1 | h3
        · simp only [h1, ↓reduceIte]; omega
        · simp only [h3, ↓reduceIte]; omega
  have ⟨hc0, hc2, hc13⟩ := hrc_step m (Nat.le_refl m)
  have hrc0 : resCount (2 * m) (oddPrefix π) 4 0 = ((m + 1 : Nat) : Int) := by
    unfold resCount; exact hc0
  have hrc2 : resCount (2 * m) (oddPrefix π) 4 2 = 0 := by
    unfold resCount; exact hc2
  have hrc13 : resCount (2 * m) (oddPrefix π) 4 1 + resCount (2 * m) (oddPrefix π) 4 3 = (m : Int) := by
    unfold resCount; exact hc13
  have hvar : ((2 * m + 1 : Nat) : Int) ^ 2 ≤ 2 * modResVar (2 * m) 4 (oddPrefix π) := by
    unfold modResVar
    simp only [sumI]
    rw [hrc0, hrc2]
    let a1 := resCount (2 * m) (oddPrefix π) 4 1
    let a3 := resCount (2 * m) (oddPrefix π) 4 3
    have hsq : 0 ≤ (a1 - a3) * (a1 - a3) := by
      by_cases h : 0 ≤ a1 - a3
      · exact Int.mul_nonneg h h
      · have hneg : 0 ≤ -(a1 - a3) := by omega
        have hpos := Int.mul_nonneg hneg hneg
        have hmul_neg : ∀ u : Int, (-u) * (-u) = u * u := fun u => by grind
        rw [hmul_neg] at hpos
        exact hpos
    have h13 : a1 + a3 = (m : Int) := hrc13
    have halg : ∀ (M x y : Int), 0 ≤ M → x + y = M → 0 ≤ (x - y) * (x - y) →
        (2 * M + 1) ^ 2 ≤ 2 * (4 * (0 + (M + 1) ^ 2 + x ^ 2 + 0 ^ 2 + y ^ 2) - (2 * M + 1) ^ 2) := by
      intro M x y hM hxy hxy2
      have hid : 2 * (4 * (0 + (M + 1) ^ 2 + x ^ 2 + 0 ^ 2 + y ^ 2) - (2 * M + 1) ^ 2) - (2 * M + 1) ^ 2 =
          4 * ((x - y) * (x - y)) + 4 * M + 5 := by grind
      omega
    have hres := halg (m : Int) a1 a3 (Int.natCast_nonneg m) h13 hsq
    change ((2 * m + 1 : Nat) : Int) ^ 2 ≤
      2 * ((4 : Int) * (0 + ((m + 1 : Nat) : Int) ^ 2 + a1 ^ 2 + (0 : Int) ^ 2 + a3 ^ 2) -
        ((2 * m + 1 : Nat) : Int) ^ 2)
    push_cast
    exact hres
  exact ⟨heven, hrc0, hrc2, hvar⟩

/-- **Book Theorem 2.2B (`alt_parity_pairs_79_160_ceiling`, ZERO `n₀`!):**
    For EVERY `m : Nat` and EVERY `IsPerm (2 * m) π` whose adjacent pairs `(π(2j), π(2j+1))`
    have opposite parity (`∀ j < m, (π(2j) + π(2j+1)) % 2 = 1`) — covering ALL `(m!)² · 2^m`
    such permutations (including every pair-balanced, pair-sum-constant, snake, and Welch-pair design):
      `160 · affineDistinctCount 2 1 (2m) π ≤ 79 · (2m)² + 158 · (2m) + 84`! -/
theorem alt_parity_pairs_79_160_ceiling (m : Nat) (π : Nat → Nat)
    (hperm : IsPerm (2 * m) π)
    (halt : ∀ j < m, (π (2 * j) + π (2 * j + 1)) % 2 = 1) :
    160 * affineDistinctCount 2 1 (2 * m) π ≤
      79 * ((2 * m) * (2 * m)) + 158 * (2 * m) + 84 := by
  have hvar := (alt_parity_pairs_mod4_counts m π halt).2.2.2
  have hvar1 : (1 : Int) * ((2 * m + 1 : Nat) : Int) ^ 2 ≤
      (2 : Int) * modResVar (2 * m) 4 (oddPrefix π) := by
    rw [Int.one_mul]; exact hvar
  have hfloor := mod_variance_sharp_coll_floor (2 * m) 4 1 2 (by omega) (by omega) (by omega)
    (oddPrefix π) (oddPrefix_bounds (2 * m) π hperm)
    (fun i j hij _ => oddPrefix_strict_mono π i j hij) hvar1
  have hcoll : (1 : Int) * (((2 * m) * (2 * m) + 2 * (2 * m) : Nat) : Int) ≤
      (4 : Int) + (80 : Int) * ((2 * m + 1 : Nat) : Int) +
      ((160 : Nat) : Int) * (collMod 4 (2 * m) (oddPrefix π) : Int) := by
    have h1 : ((1 : Nat) : Int) ^ 2 = 1 := rfl
    have h2 : 2 * ((1 : Nat) : Int) * ((2 : Nat) : Int) = 4 := rfl
    have h3 : 2 * ((2 : Nat) : Int) * ((4 : Nat) : Int) * (2 * ((2 : Nat) : Int) + ((1 : Nat) : Int)) = 80 := rfl
    have h4 : 4 * ((2 : Nat) : Int) * ((4 : Nat) : Int) * (2 * ((2 : Nat) : Int) + ((1 : Nat) : Int)) = ((160 : Nat) : Int) := rfl
    rw [h1, h2, h3, h4] at hfloor
    exact hfloor
  have hodd := odd_distinct_from_collMod (2 * m) 4 160 π 1 80 4 (by omega) hcoll
  have hfin : ∀ (S N : Int),
      2 * (160 : Int) * S ≤ ((160 : Int) - 2 * 1) * N ^ 2 + ((160 : Int) + 2 * 80 - 4 * 1) * N + (2 * 4 + 2 * 80) →
      160 * S ≤ 79 * (N * N) + 158 * N + 84 := by
    intro S N h
    have e : N ^ 2 = N * N := by grind
    rw [e] at h; omega
  have hInt := hfin (affineDistinctCount 2 1 (2 * m) π : Int) ((2 * m : Nat) : Int) hodd
  have hNat : ((160 * affineDistinctCount 2 1 (2 * m) π : Nat) : Int) ≤
      ((79 * ((2 * m) * (2 * m)) + 158 * (2 * m) + 84 : Nat) : Int) := by
    push_cast; exact hInt
  exact Int.ofNat_le.mp hNat

private theorem collMod_one_oddPrefix_eq_zero_of_full (n : Nat) (π : Nat → Nat)
    (hfull : 2 * affineDistinctCount 2 1 n π = n * (n + 1)) :
    collMod 1 n (oddPrefix π) = 0 := by
  rw [collMod_one_eq_totalColl]
  unfold totalColl
  have hlen := allDiffs_length n (oddPrefix π)
  have hdist := distinctDiffCount_oddPrefix_eq n π
  unfold distinctDiffCount at hdist
  omega

/-- **Book Theorem 2.2C (`primeAP_perfect_odd_all_witnesses`, Kernel-Certified Zero-Collision `ODD-ALL`):**
    Concrete kernel-certified `primeAP` permutations achieving the FULL triangular run-sum count
    `n(n + 1)/2` (`collMod 1 = 0`) in the odd problem `2v + 1`:
    - `primeAP 5 3`: `15 / 15` (`collMod 1 = 0`)
    - `primeAP 7 4`: `28 / 28` (`collMod 1 = 0`)
    - `primeAP 13 8`: `91 / 91` (`collMod 1 = 0`). -/
theorem primeAP_perfect_odd_all_witnesses :
    (IsPerm 5 (primeAP 5 3) ∧ affineDistinctCount 2 1 5 (primeAP 5 3) = 15 ∧
      collMod 1 5 (oddPrefix (primeAP 5 3)) = 0) ∧
    (IsPerm 7 (primeAP 7 4) ∧ affineDistinctCount 2 1 7 (primeAP 7 4) = 28 ∧
      collMod 1 7 (oddPrefix (primeAP 7 4)) = 0) ∧
    (IsPerm 13 (primeAP 13 8) ∧ affineDistinctCount 2 1 13 (primeAP 13 8) = 91 ∧
      collMod 1 13 (oddPrefix (primeAP 13 8)) = 0) := by
  have hp5 : IsPrimeNat 5 := ⟨by decide, fun d hd => by
    have hle : d ≤ 5 := Nat.le_of_dvd (by decide) hd
    have hnz : d ≠ 0 := by rintro rfl; rcases hd with ⟨k, hk⟩; simp at hk
    have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso; exact (by decide : ¬ 2 ∣ 5) hd
    · exfalso; exact (by decide : ¬ 3 ∣ 5) hd
    · exfalso; exact (by decide : ¬ 4 ∣ 5) hd
    · exact Or.inr rfl⟩
  have hp7 : IsPrimeNat 7 := ⟨by decide, fun d hd => by
    have hle : d ≤ 7 := Nat.le_of_dvd (by decide) hd
    have hnz : d ≠ 0 := by rintro rfl; rcases hd with ⟨k, hk⟩; simp at hk
    have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso; exact (by decide : ¬ 2 ∣ 7) hd
    · exfalso; exact (by decide : ¬ 3 ∣ 7) hd
    · exfalso; exact (by decide : ¬ 4 ∣ 7) hd
    · exfalso; exact (by decide : ¬ 5 ∣ 7) hd
    · exfalso; exact (by decide : ¬ 6 ∣ 7) hd
    · exact Or.inr rfl⟩
  have hp13 : IsPrimeNat 13 := ⟨by decide, fun d hd => by
    have hle : d ≤ 13 := Nat.le_of_dvd (by decide) hd
    have hnz : d ≠ 0 := by rintro rfl; rcases hd with ⟨k, hk⟩; simp at hk
    have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso; exact (by decide : ¬ 2 ∣ 13) hd
    · exfalso; exact (by decide : ¬ 3 ∣ 13) hd
    · exfalso; exact (by decide : ¬ 4 ∣ 13) hd
    · exfalso; exact (by decide : ¬ 5 ∣ 13) hd
    · exfalso; exact (by decide : ¬ 6 ∣ 13) hd
    · exfalso; exact (by decide : ¬ 7 ∣ 13) hd
    · exfalso; exact (by decide : ¬ 8 ∣ 13) hd
    · exfalso; exact (by decide : ¬ 9 ∣ 13) hd
    · exfalso; exact (by decide : ¬ 10 ∣ 13) hd
    · exfalso; exact (by decide : ¬ 11 ∣ 13) hd
    · exfalso; exact (by decide : ¬ 12 ∣ 13) hd
    · exact Or.inr rfl⟩
  have h5 : affineDistinctCount 2 1 5 (primeAP 5 3) = 15 := by decide
  have h7 : affineDistinctCount 2 1 7 (primeAP 7 4) = 28 := by decide
  have h13 : affineDistinctCount 2 1 13 (primeAP 13 8) = 91 := by decide
  refine ⟨⟨primeAP_isPerm 5 3 hp5 (by decide) (by decide), h5,
            collMod_one_oddPrefix_eq_zero_of_full 5 (primeAP 5 3) (by omega)⟩,
          ⟨primeAP_isPerm 7 4 hp7 (by decide) (by decide), h7,
            collMod_one_oddPrefix_eq_zero_of_full 7 (primeAP 7 4) (by omega)⟩,
          ⟨primeAP_isPerm 13 8 hp13 (by decide) (by decide), h13,
            collMod_one_oddPrefix_eq_zero_of_full 13 (primeAP 13 8) (by omega)⟩⟩

/-! ## Section 3: The 2×2 Shift-Chain Collision Theorem & Sharp `n^{4/3}` Real-Set `L²` Energy Law -/

/-- All strictly ordered pairs `(x, y)` from a list `L` (preserving list order: `x` before `y`). -/
def upperPairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => (xs.map fun y => (x, y)) ++ upperPairs xs

private theorem upperPairs_length {α : Type} : ∀ (L : List α),
    2 * (upperPairs L).length = L.length * (L.length - 1)
  | [] => rfl
  | x :: xs => by
    simp only [upperPairs, List.length_append, List.length_map, List.length_cons, Nat.add_sub_cancel]
    have ih := upperPairs_length xs
    cases hxs : xs.length with
    | zero => simp [hxs] at ih ⊢; omega
    | succ r =>
      rw [hxs] at ih
      simp only [Nat.add_sub_cancel] at ih
      grind

private theorem mem_upperPairs_lt : ∀ (L : List Int), L.Pairwise (· < ·) →
    ∀ p ∈ upperPairs L, p.1 ∈ L ∧ p.2 ∈ L ∧ p.1 < p.2
  | [], _, _, h => absurd h List.not_mem_nil
  | x :: xs, hp, p, hm => by
    have ⟨hx, hxs⟩ := List.pairwise_cons.mp hp
    simp only [upperPairs, List.mem_append, List.mem_map] at hm
    rcases hm with ⟨y, hy, rfl⟩ | hm2
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem x hy, hx y hy⟩
    · have ⟨h1, h2, hlt⟩ := mem_upperPairs_lt xs hxs p hm2
      exact ⟨List.mem_cons_of_mem x h1, List.mem_cons_of_mem x h2, hlt⟩

private theorem upperPairs_nodup : ∀ (L : List Int), L.Pairwise (· < ·) → (upperPairs L).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hp => by
    have ⟨hx, hxs⟩ := List.pairwise_cons.mp hp
    have hxs_nd : xs.Nodup := by
      have hnd_of_pw : ∀ (K : List Int), K.Pairwise (· < ·) → K.Nodup := by
        intro K hK; induction K with
        | nil => exact List.nodup_nil
        | cons a as iha =>
          have ⟨ha, has⟩ := List.pairwise_cons.mp hK
          refine List.nodup_cons.mpr ⟨fun hm => by have := ha a hm; omega, iha has⟩
      exact hnd_of_pw xs hxs
    have h1 : (xs.map fun y => (x, y)).Nodup :=
      E34TwoAxis.nodup_map_of_inj_on _ _ hxs_nd (fun a _ b _ h => by injection h)
    have h2 := upperPairs_nodup xs hxs
    exact nodup_append_disj _ _ h1 h2 (fun p hp1 hp2 => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp1
      have ⟨h1_in, _, _⟩ := mem_upperPairs_lt xs hxs (x, y) hp2
      have := hx x h1_in; omega)

private theorem pairwise_filter {α : Type} {R : α → α → Prop} (p : α → Bool) :
    ∀ (L : List α), L.Pairwise R → (L.filter p).Pairwise R
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    have ⟨hx, hxs⟩ := List.pairwise_cons.mp h
    simp only [List.filter_cons]
    cases p x
    · exact pairwise_filter p xs hxs
    · exact List.pairwise_cons.mpr ⟨fun y hy => hx y (List.mem_filter.mp hy).1, pairwise_filter p xs hxs⟩

/-- **Abstract 2×2 Shift-Chain Collision Lemma (`shift_chain_coll_floor`):**
    Let `U : List (Int × Int)` be `Nodup` with `∀ p ∈ U, lo ≤ p.1`, let `s > 0`, and let
    `V := U.map fun (x, y) => (x + s, y + s)`. Setting `W := (U.filter (!V.contains ·)) ++ V`:
    1. `W.Nodup`, `W.length = (U.filter (!V.contains ·)).length + U.length`,
    2. Every difference `p.2 - p.1` of `p ∈ W` already occurs in `(U.filter (!V.contains ·)).map diff`,
    3. Hence **`U.length ≤ W.length - (W.map fun p => p.2 - p.1).eraseDups.length`**! -/
theorem shift_chain_coll_floor (U : List (Int × Int)) (s lo : Int) (hs : 0 < s)
    (hU_nd : U.Nodup) (hlo : ∀ p ∈ U, lo ≤ p.1) :
    let V := U.map fun p => (p.1 + s, p.2 + s)
    let UminusV := U.filter fun p => !V.contains p
    let W := UminusV ++ V
    W.Nodup ∧
    (∀ p ∈ W, p ∈ U ∨ p ∈ V) ∧
    U.length ≤ W.length - (W.map fun p => p.2 - p.1).eraseDups.length := by
  intro V UminusV W
  have hV_nd : V.Nodup :=
    E34TwoAxis.nodup_map_of_inj_on _ _ hU_nd (fun p1 _ p2 _ h => by
      injection h with h1 h2; exact Prod.ext (by omega) (by omega))
  have hUmV_nd : UminusV.Nodup := nodup_filter _ U hU_nd
  have hdisj : ∀ p ∈ UminusV, p ∉ V := by
    intro p hp hpV
    have hnot := (List.mem_filter.mp hp).2
    have hcon : V.contains p = true := List.contains_iff_mem.mpr hpV
    rw [hcon] at hnot; contradiction
  have hW_nd : W.Nodup := nodup_append_disj UminusV V hUmV_nd hV_nd hdisj
  have hW_mem : ∀ p ∈ W, p ∈ U ∨ p ∈ V := by
    intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact Or.inl (List.mem_filter.mp h1).1
    · exact Or.inr h2
  -- Key downward shift-chain induction on `bound := (p.1 - lo).toNat`!
  have hchain : ∀ (k : Nat) (p : Int × Int), p ∈ U ∨ p ∈ V → (p.1 - lo).toNat ≤ k →
      ∃ q ∈ UminusV, q.2 - q.1 = p.2 - p.1 := by
    intro k
    induction k with
    | zero =>
      intro p hp hle
      rcases hp with hpU | hpV
      · by_cases hmemV : p ∈ V
        · obtain ⟨q, hqU, hqeq⟩ := List.mem_map.mp hmemV
          have hqlo := hlo q hqU
          have : p.1 = q.1 + s := (congrArg Prod.fst hqeq).symm
          omega
        · refine ⟨p, List.mem_filter.mpr ⟨hpU, ?_⟩, rfl⟩
          cases hc : V.contains p
          · rfl
          · exact False.elim (hmemV (List.contains_iff_mem.mp hc))
      · obtain ⟨q, hqU, hqeq⟩ := List.mem_map.mp hpV
        have hqlo := hlo q hqU
        have : p.1 = q.1 + s := (congrArg Prod.fst hqeq).symm
        omega
    | succ r ihr =>
      intro p hp hle
      by_cases hmemV : p ∈ V
      · obtain ⟨q, hqU, hqeq⟩ := List.mem_map.mp hmemV
        have hqlo := hlo q hqU
        have h1 : p.1 = q.1 + s := (congrArg Prod.fst hqeq).symm
        have h2 : p.2 = q.2 + s := (congrArg Prod.snd hqeq).symm
        obtain ⟨q0, hq0, hdiff⟩ := ihr q (Or.inl hqU) (by omega)
        exact ⟨q0, hq0, by omega⟩
      · rcases hp with hpU | hpV
        · refine ⟨p, List.mem_filter.mpr ⟨hpU, ?_⟩, rfl⟩
          cases hc : V.contains p
          · rfl
          · exact False.elim (hmemV (List.contains_iff_mem.mp hc))
        · exact False.elim (hmemV hpV)
  have hsub_diff : ∀ d ∈ (W.map fun p => p.2 - p.1).eraseDups,
      d ∈ UminusV.map (fun p => p.2 - p.1) := by
    intro d hd
    have hmem := (E34TwoAxis.mem_eraseDups_iff _ d).mp hd
    obtain ⟨p, hpW, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨q, hq, heq⟩ := hchain (p.1 - lo).toNat p (hW_mem p hpW) (Nat.le_refl _)
    exact List.mem_map.mpr ⟨q, hq, heq⟩
  have hle_ed : (W.map fun p => p.2 - p.1).eraseDups.length ≤ UminusV.length := by
    have h1 := E34TwoAxis.nodup_length_le_of_subset _ _ (E34TwoAxis.eraseDups_nodup _) hsub_diff
    rw [List.length_map] at h1; exact h1
  have hW_len : W.length = UminusV.length + U.length := by
    dsimp [W, V]; rw [List.length_append, List.length_map]
  exact ⟨hW_nd, hW_mem, by omega⟩

/-- Helper: embedding strictly ordered pairs `(x, y)` from `P(0..n)` into `allDiffs` / `allDiffsMod m`. -/
private theorem embed_valPairs_to_collMod (m n : Nat) (P : Nat → Int)
    (hmono : ∀ i j, i < j → j ≤ n → P i < P j)
    (W : List (Int × Int)) (hW_nd : W.Nodup)
    (hW_in : ∀ p ∈ W, p.1 ∈ (List.range (n + 1)).map P ∧ p.2 ∈ (List.range (n + 1)).map P ∧ p.1 < p.2)
    (hW_mod : ∀ p ∈ W, (p.2 - p.1) % (m : Int) = 0) :
    W.length - (W.map fun p => p.2 - p.1).eraseDups.length ≤ collMod m n P := by
  let allPairsN := (List.range n).flatMap fun i => (List.range (n - i)).map fun d => (i, i + d + 1)
  let modPairs := allPairsN.filter fun q => (P q.2 - P q.1) % (m : Int) == 0
  let valPairs := modPairs.map fun q => (P q.1, P q.2)
  have hP_inj : ∀ i j, i ≤ n → j ≤ n → P i = P j → i = j := by
    intro i j hi hj heq
    by_cases hlt : i < j
    · have := hmono i j hlt hj; omega
    · by_cases hgt : j < i
      · have := hmono j i hgt hi; omega
      · omega
  have hall_nd : allPairsN.Nodup := by
    have hfm : ∀ (l : List Nat), l.Nodup →
        (l.flatMap fun i => (List.range (n - i)).map fun d => (i, i + d + 1)).Nodup := by
      intro l hl; induction l with
      | nil => simp
      | cons a as iha =>
        have ⟨ha, has⟩ := List.nodup_cons.mp hl
        simp only [List.flatMap_cons]
        have h1 := E34TwoAxis.nodup_map_of_inj_on (fun d => (a, a + d + 1)) (List.range (n - a))
          List.nodup_range (fun x _ y _ h => by injection h with _ h'; omega)
        exact nodup_append_disj _ _ h1 (iha has) (fun p hp1 hp2 => by
          obtain ⟨d1, _, rfl⟩ := List.mem_map.mp hp1
          obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hp2
          obtain ⟨d2, _, heq⟩ := List.mem_map.mp hm
          have : i = a := by injection heq
          exact ha (this ▸ hi))
    exact hfm (List.range n) List.nodup_range
  have hmod_nd : modPairs.Nodup := nodup_filter _ allPairsN hall_nd
  have hmod_bnd : ∀ q ∈ modPairs, q.1 < q.2 ∧ q.2 ≤ n := by
    intro q hq
    have hm := (List.mem_filter.mp hq).1
    obtain ⟨i, hi, hmp⟩ := List.mem_flatMap.mp hm
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hmp
    have := List.mem_range.mp hi; have := List.mem_range.mp hd
    exact ⟨by omega, by omega⟩
  have hvp_nd : valPairs.Nodup :=
    E34TwoAxis.nodup_map_of_inj_on _ _ hmod_nd (fun q1 hq1 q2 hq2 heq => by
      have ⟨h1a, h1b⟩ := hmod_bnd q1 hq1
      have ⟨h2a, h2b⟩ := hmod_bnd q2 hq2
      injection heq with e1 e2
      exact Prod.ext (hP_inj q1.1 q2.1 (by omega) (by omega) e1) (hP_inj q1.2 q2.2 h1b h2b e2))
  have hW_sub : ∀ p ∈ W, p ∈ valPairs := by
    intro p hpW
    have ⟨h1, h2, hlt⟩ := hW_in p hpW
    obtain ⟨i, hi, hi_eq⟩ := List.mem_map.mp h1
    obtain ⟨j, hj, hj_eq⟩ := List.mem_map.mp h2
    have hi' : i ≤ n := by have := List.mem_range.mp hi; omega
    have hj' : j ≤ n := by have := List.mem_range.mp hj; omega
    have hij : i < j := by
      by_cases hc : j ≤ i
      · by_cases he : j = i
        · subst he; omega
        · have := hmono j i (by omega) hi'; omega
      · omega
    have hq_in : (i, j) ∈ allPairsN := by
      rw [List.mem_flatMap]
      exact ⟨i, List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨j - i - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩⟩
    have hq_mod : (i, j) ∈ modPairs := by
      apply List.mem_filter.mpr
      refine ⟨hq_in, ?_⟩
      have hm := hW_mod p hpW
      rw [hi_eq, hj_eq]; simp [hm]
    exact List.mem_map.mpr ⟨(i, j), hq_mod, Prod.ext hi_eq hj_eq⟩
  have hcoll := coll_mono_of_nodup_subset W valPairs (fun p => p.2 - p.1) hW_nd hvp_nd hW_sub
  -- Identify `valPairs.map (fun p => p.2 - p.1) = allDiffsMod m n P`!
  have hmap_eq : valPairs.map (fun p => p.2 - p.1) = allDiffsMod m n P := by
    unfold valPairs modPairs allPairsN allDiffsMod allDiffs
    rw [List.map_map]
    have hfm : ∀ (l : List Nat),
        ((l.flatMap fun i => (List.range (n - i)).map fun d => (i, i + d + 1)).filter
          fun q => (P q.2 - P q.1) % (m : Int) == 0).map
          ((fun p : Int × Int => p.2 - p.1) ∘ fun q => (P q.1, P q.2)) =
        ((l.flatMap fun i => (List.range (n - i)).map fun d => P (i + d + 1) - P i).filter
          fun d => d % (m : Int) == 0) := by
      intro l; induction l with
      | nil => rfl
      | cons a as iha =>
        simp only [List.flatMap_cons, List.filter_append, List.map_append, iha]
        congr 1
        have hm : ∀ (K : List Nat),
            ((K.map fun d => (a, a + d + 1)).filter
              fun q => (P q.2 - P q.1) % (m : Int) == 0).map
              ((fun p : Int × Int => p.2 - p.1) ∘ fun q => (P q.1, P q.2)) =
            ((K.map fun d => P (a + d + 1) - P a).filter fun d => d % (m : Int) == 0) := by
          intro K; induction K with
          | nil => rfl
          | cons d ds ihd =>
            simp only [List.map_cons, List.filter_cons]
            cases ((P (a + d + 1) - P a) % (m : Int) == 0) <;> simp [ihd]
        exact hm (List.range (n - a))
    exact hfm (List.range n)
  have hlen_vp : valPairs.length = (allDiffsMod m n P).length := by
    rw [← hmap_eq]
    exact (List.length_map (f := fun p : Int × Int => p.2 - p.1)).symm
  rw [hmap_eq, hlen_vp] at hcoll
  exact hcoll

private theorem shift_bucket_list (n : Nat) (P : Nat → Int) (s : Int) (_hs : 0 < s)
    (hmono : ∀ i j, i < j → j ≤ n → P i < P j) :
    let Pvals := (List.range (n + 1)).map P
    let A := Pvals.filter fun x => Pvals.contains (x + s)
    A.Pairwise (· < ·) ∧
    (∀ x ∈ A, x ∈ Pvals ∧ x + s ∈ Pvals ∧ P 0 ≤ x) ∧
    (allDiffs n P).countP (· == s) ≤ A.length := by
  intro Pvals A
  have hP_pw : Pvals.Pairwise (· < ·) := by
    have hgo : ∀ k, k ≤ n + 1 → ((List.range k).map P).Pairwise (· < ·) := by
      intro k hk; induction k with
      | zero => simp
      | succ r ihr =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.pairwise_append]
        refine ⟨ihr (by omega), List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        simp only [List.mem_singleton] at hy; subst hy
        exact hmono i r (List.mem_range.mp hi) (by omega)
    exact hgo (n + 1) (Nat.le_refl _)
  have hA_pw : A.Pairwise (· < ·) := pairwise_filter _ Pvals hP_pw
  have hA_prop : ∀ x ∈ A, x ∈ Pvals ∧ x + s ∈ Pvals ∧ P 0 ≤ x := by
    intro x hx
    have ⟨hxP, hxc⟩ := List.mem_filter.mp hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hxP
    have hi' : i ≤ n := by have := List.mem_range.mp hi; omega
    have hP0 : P 0 ≤ P i := by
      by_cases h0 : i = 0
      · subst h0; exact Int.le_refl _
      · exact Int.le_of_lt (hmono 0 i (by omega) hi')
    exact ⟨hxP, List.contains_iff_mem.mp hxc, hP0⟩
  -- Prove (allDiffs n P).countP (· == s) ≤ A.length by injecting matching pairs into A!
  let allPairsN := (List.range n).flatMap fun i => (List.range (n - i)).map fun d => (i, i + d + 1)
  let hitPairs := allPairsN.filter fun p => P p.2 - P p.1 == s
  have hmap_all : allPairsN.map (fun p => P p.2 - P p.1) = allDiffs n P := by
    unfold allPairsN allDiffs
    have hfm : ∀ (l : List Nat),
        ((l.flatMap fun i => (List.range (n - i)).map fun d => (i, i + d + 1)).map
          fun p => P p.2 - P p.1) =
        (l.flatMap fun i => (List.range (n - i)).map fun d => P (i + d + 1) - P i) := by
      intro l; induction l with
      | nil => rfl
      | cons a as iha => simp [List.flatMap_cons, List.map_append, List.map_map, iha]
    exact hfm (List.range n)
  have hcnt_eq : (allDiffs n P).countP (· == s) = hitPairs.length := by
    rw [← hmap_all, List.countP_map, List.countP_eq_length_filter]
    rfl
  have hall_nd : allPairsN.Nodup := by
    have hfm : ∀ (l : List Nat), l.Nodup →
        (l.flatMap fun i => (List.range (n - i)).map fun d => (i, i + d + 1)).Nodup := by
      intro l hl; induction l with
      | nil => simp
      | cons a as iha =>
        have ⟨ha, has⟩ := List.nodup_cons.mp hl
        simp only [List.flatMap_cons]
        have h1 := E34TwoAxis.nodup_map_of_inj_on (fun d => (a, a + d + 1)) (List.range (n - a))
          List.nodup_range (fun x _ y _ h => by injection h with _ h'; omega)
        exact nodup_append_disj _ _ h1 (iha has) (fun p hp1 hp2 => by
          obtain ⟨d1, _, rfl⟩ := List.mem_map.mp hp1
          obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hp2
          obtain ⟨d2, _, heq⟩ := List.mem_map.mp hm
          have : i = a := by injection heq
          exact ha (this ▸ hi))
    exact hfm (List.range n) List.nodup_range
  have hhit_nd : hitPairs.Nodup := nodup_filter _ allPairsN hall_nd
  have hhit_bnd : ∀ p ∈ hitPairs, p.1 < p.2 ∧ p.2 ≤ n ∧ P p.2 - P p.1 = s := by
    intro p hp
    have ⟨hm, he⟩ := List.mem_filter.mp hp
    obtain ⟨i, hi, hmp⟩ := List.mem_flatMap.mp hm
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hmp
    have := List.mem_range.mp hi; have := List.mem_range.mp hd
    exact ⟨by omega, by omega, beq_iff_eq.mp he⟩
  have hP_inj : ∀ i j, i ≤ n → j ≤ n → P i = P j → i = j := by
    intro i j hi hj heq
    by_cases hlt : i < j
    · have := hmono i j hlt hj; omega
    · by_cases hgt : j < i
      · have := hmono j i hgt hi; omega
      · omega
  have hmap_nd : (hitPairs.map fun p => P p.1).Nodup :=
    E34TwoAxis.nodup_map_of_inj_on _ _ hhit_nd (fun p1 hp1 p2 hp2 heq => by
      have ⟨h1a, h1b, h1s⟩ := hhit_bnd p1 hp1
      have ⟨h2a, h2b, h2s⟩ := hhit_bnd p2 hp2
      have e1 := hP_inj p1.1 p2.1 (by omega) (by omega) heq
      have e2 := hP_inj p1.2 p2.2 h1b h2b (by omega)
      exact Prod.ext e1 e2)
  have hmap_sub : ∀ x ∈ hitPairs.map (fun p => P p.1), x ∈ A := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have ⟨h1a, h1b, h1s⟩ := hhit_bnd p hp
    have hp1 : P p.1 ∈ Pvals := List.mem_map.mpr ⟨p.1, List.mem_range.mpr (by omega), rfl⟩
    have hp2 : P p.1 + s ∈ Pvals := by
      have heq : P p.1 + s = P p.2 := by omega
      rw [heq]; exact List.mem_map.mpr ⟨p.2, List.mem_range.mpr (by omega), rfl⟩
    exact List.mem_filter.mpr ⟨hp1, List.contains_iff_mem.mpr hp2⟩
  have hle := E34TwoAxis.nodup_length_le_of_subset _ _ hmap_nd hmap_sub
  rw [List.length_map, ← hcnt_eq] at hle
  exact ⟨hA_pw, hA_prop, hle⟩

/-- **The 2×2 Shift-Chain Single-Bucket Collision Floor (`two_by_two_single_bucket_coll_floor`):**
    For EVERY `n`, EVERY strictly increasing `P(0..n)`, and EVERY difference `s > 0` occurring
    `m := (allDiffs n P).countP (· == s)` times in `P - P`:
      **`m * (m - 1) ≤ 2 * collMod 1 n P`**!
    (Zero error terms, zero `n₀`: a single bucket of height `m` forces `m(m - 1)/2` collisions!) -/
theorem two_by_two_single_bucket_coll_floor (n : Nat) (P : Nat → Int) (s : Int)
    (hs : 0 < s) (hmono : ∀ i j, i < j → j ≤ n → P i < P j) :
    let m := (allDiffs n P).countP (· == s)
    m * (m - 1) ≤ 2 * collMod 1 n P := by
  intro m
  let Pvals := (List.range (n + 1)).map P
  let A := Pvals.filter fun x => Pvals.contains (x + s)
  have ⟨hA_pw, hA_prop, hm_le⟩ := shift_bucket_list n P s hs hmono
  let U := upperPairs A
  have hU_nd : U.Nodup := upperPairs_nodup A hA_pw
  have hU_lo : ∀ p ∈ U, P 0 ≤ p.1 := fun p hp => (hA_prop p.1 (mem_upperPairs_lt A hA_pw p hp).1).2.2
  have ⟨hW_nd, hW_mem, hU_le⟩ := shift_chain_coll_floor U s (P 0) hs hU_nd hU_lo
  let V := U.map fun p => (p.1 + s, p.2 + s)
  let W := (U.filter fun p => !V.contains p) ++ V
  have hW_in : ∀ p ∈ W, p.1 ∈ Pvals ∧ p.2 ∈ Pvals ∧ p.1 < p.2 := by
    intro p hp
    rcases hW_mem p hp with hpU | hpV
    · have ⟨h1, h2, hlt⟩ := mem_upperPairs_lt A hA_pw p hpU
      exact ⟨(hA_prop p.1 h1).1, (hA_prop p.2 h2).1, hlt⟩
    · obtain ⟨q, hqU, rfl⟩ := List.mem_map.mp hpV
      have ⟨h1, h2, hlt⟩ := mem_upperPairs_lt A hA_pw q hqU
      exact ⟨(hA_prop q.1 h1).2.1, (hA_prop q.2 h2).2.1, by omega⟩
  have hcoll := embed_valPairs_to_collMod 1 n P hmono W hW_nd hW_in (fun _ _ => by simp)
  have hU_len := upperPairs_length A
  have hcomb : U.length ≤ collMod 1 n P := Nat.le_trans hU_le hcoll
  have hm_sq : m * (m - 1) ≤ A.length * (A.length - 1) :=
    Nat.mul_le_mul hm_le (Nat.sub_le_sub_right hm_le 1)
  dsimp only [U] at hcomb
  omega

/-- **Parity-Resolved 2×2 Shift-Chain Theorem (`two_by_two_odd_bucket_forces_even_coll`):**
    For EVERY `n`, EVERY strictly increasing `P(0..n)`, and EVERY **ODD** difference `s > 0`
    (`s % 2 = 1`) occurring `m := (allDiffs n P).countP (· == s)` times in `P - P`:
      **`m * (m - 2) ≤ 4 * collMod 2 n P`**!
    (All `|A_E|(|A_E| - 1)/2 + |A_O|(|A_O| - 1)/2 ≥ m(m - 2)/4` shift-chain collisions land on
    the **EVEN** side! Explains why `open_chain`'s 4 deep odd sums of depth `p/4` force `Ω(p²)`
    collisions across even sums!) -/
theorem two_by_two_odd_bucket_forces_even_coll (n : Nat) (P : Nat → Int) (s : Int)
    (hs : 0 < s) (hs_odd : s % 2 = 1) (hmono : ∀ i j, i < j → j ≤ n → P i < P j) :
    let m := (allDiffs n P).countP (· == s)
    m * (m - 2) ≤ 4 * collMod 2 n P := by
  let _ := hs_odd
  intro m
  let Pvals := (List.range (n + 1)).map P
  let A := Pvals.filter fun x => Pvals.contains (x + s)
  have ⟨hA_pw, hA_prop, hm_le⟩ := shift_bucket_list n P s hs hmono
  let AE := A.filter fun x => decide (x % 2 = 0)
  let AO := A.filter fun x => decide (x % 2 = 1)
  have hAE_pw : AE.Pairwise (· < ·) := pairwise_filter _ A hA_pw
  have hAO_pw : AO.Pairwise (· < ·) := pairwise_filter _ A hA_pw
  have hlen_split : AE.length + AO.length = A.length := by
    have hgo : ∀ (L : List Int),
        (L.filter fun x => decide (x % 2 = 0)).length +
        (L.filter fun x => decide (x % 2 = 1)).length = L.length := by
      intro L; induction L with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filter_cons, List.length_cons]
        by_cases h0 : x % 2 = 0
        · simp [h0]; omega
        · have h1 : x % 2 = 1 := by omega
          simp [h1]; omega
    exact hgo A
  let UE := upperPairs AE
  let UO := upperPairs AO
  let U := UE ++ UO
  have hU_nd : U.Nodup := by
    refine nodup_append_disj UE UO (upperPairs_nodup AE hAE_pw) (upperPairs_nodup AO hAO_pw) ?_
    intro p hpE hpO
    have h1 := (List.mem_filter.mp (mem_upperPairs_lt AE hAE_pw p hpE).1).2
    have h2 := (List.mem_filter.mp (mem_upperPairs_lt AO hAO_pw p hpO).1).2
    simp only [decide_eq_true_eq] at h1 h2; omega
  have hU_lo : ∀ p ∈ U, P 0 ≤ p.1 := by
    intro p hp
    rcases List.mem_append.mp hp with hpE | hpO
    · exact (hA_prop p.1 (List.mem_filter.mp (mem_upperPairs_lt AE hAE_pw p hpE).1).1).2.2
    · exact (hA_prop p.1 (List.mem_filter.mp (mem_upperPairs_lt AO hAO_pw p hpO).1).1).2.2
  have ⟨hW_nd, hW_mem, hU_le⟩ := shift_chain_coll_floor U s (P 0) hs hU_nd hU_lo
  let V := U.map fun p => (p.1 + s, p.2 + s)
  let W := (U.filter fun p => !V.contains p) ++ V
  have hU_info : ∀ p ∈ U, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ (p.2 - p.1) % 2 = 0 := by
    intro p hp
    rcases List.mem_append.mp hp with hpE | hpO
    · have ⟨h1, h2, hlt⟩ := mem_upperPairs_lt AE hAE_pw p hpE
      have ⟨h1A, h1p⟩ := List.mem_filter.mp h1
      have ⟨h2A, h2p⟩ := List.mem_filter.mp h2
      simp only [decide_eq_true_eq] at h1p h2p
      exact ⟨h1A, h2A, hlt, by omega⟩
    · have ⟨h1, h2, hlt⟩ := mem_upperPairs_lt AO hAO_pw p hpO
      have ⟨h1A, h1p⟩ := List.mem_filter.mp h1
      have ⟨h2A, h2p⟩ := List.mem_filter.mp h2
      simp only [decide_eq_true_eq] at h1p h2p
      exact ⟨h1A, h2A, hlt, by omega⟩
  have hW_in : ∀ p ∈ W, p.1 ∈ Pvals ∧ p.2 ∈ Pvals ∧ p.1 < p.2 := by
    intro p hp
    rcases hW_mem p hp with hpU | hpV
    · have ⟨h1, h2, hlt, _⟩ := hU_info p hpU
      exact ⟨(hA_prop p.1 h1).1, (hA_prop p.2 h2).1, hlt⟩
    · obtain ⟨q, hqU, rfl⟩ := List.mem_map.mp hpV
      have ⟨h1, h2, hlt, _⟩ := hU_info q hqU
      exact ⟨(hA_prop q.1 h1).2.1, (hA_prop q.2 h2).2.1, by omega⟩
  have hW_even : ∀ p ∈ W, (p.2 - p.1) % ((2 : Nat) : Int) = 0 := by
    intro p hp
    rcases hW_mem p hp with hpU | hpV
    · exact (hU_info p hpU).2.2.2
    · obtain ⟨q, hqU, rfl⟩ := List.mem_map.mp hpV
      have := (hU_info q hqU).2.2.2; omega
  have hcoll := embed_valPairs_to_collMod 2 n P hmono W hW_nd hW_in hW_even
  have hU_len : 2 * U.length = AE.length * (AE.length - 1) + AO.length * (AO.length - 1) := by
    dsimp [U]; rw [List.length_append, Nat.mul_add, upperPairs_length AE, upperPairs_length AO]
  have hcomb : U.length ≤ collMod 2 n P := Nat.le_trans hU_le hcoll
  -- Arithmetic identity: (a + b)(a + b - 2) ≤ 2 a(a - 1) + 2 b(b - 1) for ALL a, b : Nat!
  have halg : ∀ a b : Nat, (a + b) * (a + b - 2) ≤ 2 * (a * (a - 1) + b * (b - 1)) := by
    intro a b
    have h1 : (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by
      have : (a : Int) * (a : Int) + (b : Int) * (b : Int) - 2 * (a : Int) * (b : Int) =
          ((a : Int) - (b : Int)) * ((a : Int) - (b : Int)) := by grind
      have hnn : 0 ≤ ((a : Int) - (b : Int)) * ((a : Int) - (b : Int)) := by
        by_cases h : 0 ≤ (a : Int) - (b : Int)
        · exact Int.mul_nonneg h h
        · have hneg : 0 ≤ -((a : Int) - (b : Int)) := by omega
          have := Int.mul_nonneg hneg hneg; grind
      have hI : ((a + b : Nat) : Int) * ((a + b : Nat) : Int) ≤
          2 * ((a : Int) * (a : Int) + (b : Int) * (b : Int)) := by push_cast; grind
      omega
    cases ha : a with
    | zero =>
      cases hb : b with
      | zero => simp
      | succ b' =>
        cases b' with
        | zero => simp
        | succ b'' => simp only [Nat.zero_add, Nat.add_sub_cancel]; grind
    | succ a' =>
      cases hb : b with
      | zero =>
        cases a' with
        | zero => simp
        | succ a'' => simp only [Nat.add_zero, Nat.add_sub_cancel]; grind
      | succ b' =>
        have e1 : a' + 1 + (b' + 1) - 2 = a' + b' := by omega
        rw [e1]; simp only [Nat.add_sub_cancel]
        have h1' : (a' + 1 + (b' + 1)) * (a' + 1 + (b' + 1)) ≤
            2 * ((a' + 1) * (a' + 1) + (b' + 1) * (b' + 1)) := by rw [← ha, ← hb]; exact h1
        grind
  have hm_ineq : m * (m - 2) ≤ A.length * (A.length - 2) :=
    Nat.mul_le_mul hm_le (Nat.sub_le_sub_right hm_le 2)
  have hsplit_ineq := halg AE.length AO.length
  rw [hlen_split] at hsplit_ineq
  omega

/-- **Exact Zero-Error Universal `L²`-Energy–Collision Law (`two_by_two_L2_energy_collision_law`):**
    For EVERY `n : Nat` and EVERY strictly increasing `P(0..n)`:
      **`E * (E - C) ≤ 2 * C³`**,
    where `E := diffL2Excess (allDiffs n P) = ∑_d r(d)(r(d) - 1)` and `C := collMod 1 n P = ∑_d (r(d) - 1)`.
    In particular, `E = Θ(n²)` ALWAYS forces `C = Ω(n^{4/3})`, refuting the abstract `O(n)`
    single-bucket energy witness (`CurvedShapeReduction.uncapped_L2_energy_insufficient`) on ALL
    genuine real difference sets `P - P`! -/
theorem two_by_two_L2_energy_collision_law (n : Nat) (P : Nat → Int)
    (hmono : ∀ i j, i < j → j ≤ n → P i < P j) :
    let E := diffL2Excess (allDiffs n P)
    let C := collMod 1 n P
    E * (E - C) ≤ 2 * (C * C * C) := by
  intro E C
  let L := allDiffs n P
  -- Express C = ∑_{d ∈ L.eraseDups} (L.countP (· == d) - 1)
  have hC_eq : C = (L.eraseDups.map fun d => L.countP (· == d) - 1).sum := by
    dsimp [C, L]; unfold collMod; rw [allDiffsMod_one]
    have hsum := sum_countP_over_nodup (allDiffs n P).eraseDups (allDiffs n P)
      (E34TwoAxis.eraseDups_nodup _) (fun x hx => (E34TwoAxis.mem_eraseDups_iff _ x).mpr hx)
    have h1 : ((allDiffs n P).eraseDups.map fun d => (allDiffs n P).countP (· == d)).sum =
        ((allDiffs n P).eraseDups.map fun d => ((allDiffs n P).countP (· == d) - 1) + 1).sum := by
      congr 1; apply List.map_congr_left; intro d hd
      have hm := (E34TwoAxis.mem_eraseDups_iff _ d).mp hd
      have hpos : 1 ≤ (allDiffs n P).countP (· == d) := by
        have hgo : ∀ (K : List Int), d ∈ K → 1 ≤ K.countP (· == d) := by
          intro K hk; induction K with
          | nil => exact absurd hk List.not_mem_nil
          | cons a as iha =>
            simp only [List.countP_cons]
            rcases List.mem_cons.mp hk with rfl | hk'
            · simp
            · have := iha hk'; cases (a == d) <;> simp <;> omega
        exact hgo _ hm
      omega
    rw [← hsum, h1, list_sum_map_add, list_sum_map_const, Nat.mul_one]; omega
  -- Find maximum multiplicity M over L.eraseDups!
  have hex_max : ∃ M : Nat, (∀ d ∈ L.eraseDups, L.countP (· == d) ≤ M) ∧
      (M = 0 ∨ ∃ s ∈ L, L.countP (· == s) = M) := by
    have hgo : ∀ (K : List Int), (∀ x ∈ K, x ∈ L) →
        ∃ M : Nat, (∀ d ∈ K, L.countP (· == d) ≤ M) ∧ (M = 0 ∨ ∃ s ∈ L, L.countP (· == s) = M) := by
      intro K hKL; induction K with
      | nil => exact ⟨0, fun _ h => absurd h List.not_mem_nil, Or.inl rfl⟩
      | cons a as iha =>
        obtain ⟨M', hle', hM'⟩ := iha (fun x hx => hKL x (List.mem_cons_of_mem a hx))
        by_cases hcmp : L.countP (· == a) ≤ M'
        · refine ⟨M', fun d hd => ?_, hM'⟩
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact hcmp
          · exact hle' d hd'
        · refine ⟨L.countP (· == a), fun d hd => ?_, Or.inr ⟨a, hKL a List.mem_cons_self, rfl⟩⟩
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact Nat.le_refl _
          · have := hle' d hd'; omega
    exact hgo L.eraseDups (fun x hx => (E34TwoAxis.mem_eraseDups_iff L x).mp hx)
  obtain ⟨M, hM_ge, hM_att⟩ := hex_max
  -- Step 1: E ≤ M * C!
  have hE_le : E ≤ M * C := by
    dsimp [E]; unfold diffL2Excess
    rw [hC_eq, ← list_sum_map_mul_left]
    exact list_sum_map_le _ _ L.eraseDups (fun d hd =>
      Nat.mul_le_mul_right (L.countP (· == d) - 1) (hM_ge d hd))
  -- Step 2: M * (M - 1) ≤ 2 * C by two_by_two_single_bucket_coll_floor!
  have hM_sq : M * (M - 1) ≤ 2 * C := by
    rcases hM_att with rfl | ⟨s, hs_in, hs_eq⟩
    · simp
    · have hs_pos : 0 < s := by
        dsimp [L] at hs_in; unfold allDiffs at hs_in
        obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hs_in
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
        have := List.mem_range.mp hi; have := List.mem_range.mp hd
        have := hmono i (i + d + 1) (by omega) (by omega); omega
      have h22 := two_by_two_single_bucket_coll_floor n P s hs_pos hmono
      dsimp only at h22
      rw [hs_eq] at h22; exact h22
  -- Step 3: E * (E - C) ≤ (M * C) * ((M - 1) * C) = M(M - 1) * C² ≤ 2 * C³!
  by_cases hEC : E ≤ C
  · have : E - C = 0 := Nat.sub_eq_zero_of_le hEC
    rw [this, Nat.mul_zero]; exact Nat.zero_le _
  · have hM_pos : 1 ≤ M := by
      cases M with
      | zero => simp at hE_le; omega
      | succ r => omega
    have hEC_le : E - C ≤ (M - 1) * C := by
      have : M * C = (M - 1) * C + C := by
        cases M with
        | zero => omega
        | succ r => simp only [Nat.add_sub_cancel]; rw [Nat.add_mul, Nat.one_mul]
      omega
    have h1 := Nat.mul_le_mul hE_le hEC_le
    have h2 : (M * C) * ((M - 1) * C) = (M * (M - 1)) * (C * C) := by grind
    have h3 : (M * (M - 1)) * (C * C) ≤ (2 * C) * (C * C) := Nat.mul_le_mul_right (C * C) hM_sq
    have h4 : (2 * C) * (C * C) = 2 * (C * C * C) := by grind
    omega

/-- Lacunary-block real sequence proving exact `n^{4/3}` sharpness of `two_by_two_L2_energy_collision_law`:
    `P(k) = k` for `k < m`, and `P(m + t) = m · 3^{t + 1}` for `t ≥ 0`. -/
def lacunaryBlock (m k : Nat) : Int :=
  if k < m then (k : Int) else (m : Int) * ((3 : Int) ^ (k - m + 1))

private theorem int_pow3_pos (e : Nat) : (1 : Int) ≤ (3 : Int) ^ e := by
  induction e with
  | zero => simp
  | succ r ih => rw [Int.pow_succ]; omega

private theorem int_pow3_mono {a b : Nat} (h : a ≤ b) : (3 : Int) ^ a ≤ (3 : Int) ^ b := by
  induction h with
  | refl => exact Int.le_refl _
  | @step k _ ih => rw [Int.pow_succ]; have := int_pow3_pos k; omega

theorem lacunaryBlock_strict_mono (m : Nat) (hm : 1 ≤ m) :
    ∀ i j, i < j → lacunaryBlock m i < lacunaryBlock m j := by
  intro i j hij
  unfold lacunaryBlock
  by_cases hi : i < m <;> by_cases hj : j < m
  · simp only [hi, hj, ↓reduceIte]; omega
  · simp only [hi, hj, ↓reduceIte]
    have h3 : (3 : Int) ≤ (3 : Int) ^ (j - m + 1) := by
      have := int_pow3_mono (show 1 ≤ j - m + 1 by omega); simpa using this
    have := Int.mul_le_mul_of_nonneg_left h3 (by omega : (0 : Int) ≤ (m : Int))
    omega
  · omega
  · simp only [hi, hj, ↓reduceIte]
    have hlt : (3 : Int) ^ (i - m + 1) < (3 : Int) ^ (j - m + 1) := by
      have hle := int_pow3_mono (show (i - m + 1) + 1 ≤ j - m + 1 by omega)
      rw [Int.pow_succ] at hle
      have := int_pow3_pos (i - m + 1)
      omega
    exact Int.mul_lt_mul_of_pos_left hlt (by omega : (0 : Int) < (m : Int))

/-- **Exact Sharpness of the `4/3` Exponent (`real_set_L2_energy_sharp_n43_obstruction`):**
    For EVERY `m ≥ 1` and `n : Nat` with `m ≤ n + 1`, the strictly increasing sequence `lacunaryBlock m`
    on `0 .. n` satisfies the EXACT closed-form identities:
    1. `2 · collMod 1 n (lacunaryBlock m) = (m - 1) * (m - 2)` (`= Θ(m²)`),
    2. `3 · diffL2Excess (allDiffs n (lacunaryBlock m)) = m * (m - 1) * (m - 2)` (`= Θ(m³)`).
    Choosing `m ≈ (3 n²)^{1/3}` yields `L²` energy excess `E = Θ(n²)` with ONLY `C = Θ(n^{4/3}) = o(n²)`
    collisions, proving that (a) the `4/3` exponent in `two_by_two_L2_energy_collision_law` is SHARP, and
    (b) uncapped global `L²` energy STILL does NOT force `Ω(n²)` collisions on real sets! -/
theorem real_set_L2_energy_sharp_n43_obstruction (m n : Nat) (hm : 1 ≤ m) (hmn : m ≤ n + 1) :
    (∀ i j, i < j → j ≤ n → lacunaryBlock m i < lacunaryBlock m j) ∧
    2 * collMod 1 n (lacunaryBlock m) = (m - 1) * (m - 2) ∧
    3 * diffL2Excess (allDiffs n (lacunaryBlock m)) = m * (m - 1) * (m - 2) := by
  have hmono : ∀ i j, i < j → j ≤ n → lacunaryBlock m i < lacunaryBlock m j :=
    fun i j hij _ => lacunaryBlock_strict_mono m hm i j hij
  let P := lacunaryBlock m
  let allPairsN := (List.range n).flatMap fun i => (List.range (n - i)).map fun d => (i, i + d + 1)
  have hmap_all : allPairsN.map (fun p => P p.2 - P p.1) = allDiffs n P := by
    unfold allPairsN allDiffs
    have hfm : ∀ (l : List Nat),
        ((l.flatMap fun i => (List.range (n - i)).map fun d => (i, i + d + 1)).map
          fun p => P p.2 - P p.1) =
        (l.flatMap fun i => (List.range (n - i)).map fun d => P (i + d + 1) - P i) := by
      intro l; induction l with
      | nil => rfl
      | cons a as iha => simp [List.flatMap_cons, List.map_append, List.map_map, iha]
    exact hfm (List.range n)
  have hout_bounds : ∀ i j, i < j → m ≤ j →
      2 * (m : Int) * (3 : Int) ^ (j - m) ≤ P j - P i ∧
      P j - P i ≤ (m : Int) * (3 : Int) ^ (j - m + 1) := by
    intro i j hij hjm
    have hPj : P j = (m : Int) * (3 : Int) ^ (j - m + 1) := by
      dsimp [P]; unfold lacunaryBlock; simp [show ¬(j < m) by omega]
    have hPi_nn : 0 ≤ P i := by
      dsimp [P]; unfold lacunaryBlock
      by_cases hi : i < m
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        have h3p := int_pow3_pos (i - m + 1)
        exact Int.mul_nonneg (by omega) (by omega)
    have hPi_le : P i ≤ (m : Int) * (3 : Int) ^ (j - m) := by
      dsimp [P]; unfold lacunaryBlock
      by_cases hi : i < m
      · simp only [hi, ↓reduceIte]
        have h1 := int_pow3_pos (j - m)
        have := Int.mul_le_mul_of_nonneg_left h1 (by omega : (0 : Int) ≤ (m : Int))
        omega
      · simp only [hi, ↓reduceIte]
        have hle := int_pow3_mono (show i - m + 1 ≤ j - m by omega)
        exact Int.mul_le_mul_of_nonneg_left hle (by omega : (0 : Int) ≤ (m : Int))
    have h3 : (3 : Int) ^ (j - m + 1) = 3 * (3 : Int) ^ (j - m) := by
      rw [Int.pow_succ]; grind
    rw [hPj, h3]
    have hmul : (m : Int) * (3 * (3 : Int) ^ (j - m)) = 3 * ((m : Int) * (3 : Int) ^ (j - m)) := by grind
    have h2 : 2 * (m : Int) * (3 : Int) ^ (j - m) = 2 * ((m : Int) * (3 : Int) ^ (j - m)) := by grind
    omega
  have hout_unique : ∀ i1 j1 i2 j2, i1 < j1 → j1 ≤ n → m ≤ j1 →
      i2 < j2 → j2 ≤ n → P j1 - P i1 = P j2 - P i2 → i1 = i2 ∧ j1 = j2 := by
    intro i1 j1 i2 j2 h1 hj1 hm1 h2 hj2 heq
    have hb1 := hout_bounds i1 j1 h1 hm1
    have hpos1 : (m : Int) < P j1 - P i1 := by
      have h1' := int_pow3_pos (j1 - m)
      have := Int.mul_le_mul_of_nonneg_left h1' (by omega : (0 : Int) ≤ 2 * (m : Int))
      omega
    have hm2 : m ≤ j2 := by
      by_cases hc : j2 < m
      · have hP2 : P j2 - P i2 = (j2 : Int) - (i2 : Int) := by
          dsimp [P]; unfold lacunaryBlock
          simp [hc, show i2 < m by omega]
        omega
      · omega
    have hb2 := hout_bounds i2 j2 h2 hm2
    have hj_eq : j1 = j2 := by
      by_cases hlt : j1 < j2
      · have hle := int_pow3_mono (show j1 - m + 1 ≤ j2 - m by omega)
        have hmul := Int.mul_le_mul_of_nonneg_left hle (by omega : (0 : Int) ≤ (m : Int))
        have hpos : (0 : Int) < (m : Int) * (3 : Int) ^ (j2 - m) :=
          Int.mul_pos (by omega : (0 : Int) < (m : Int)) (by have := int_pow3_pos (j2 - m); omega)
        have h2e : 2 * (m : Int) * (3 : Int) ^ (j2 - m) = 2 * ((m : Int) * (3 : Int) ^ (j2 - m)) := by grind
        omega
      · by_cases hgt : j2 < j1
        · have hle := int_pow3_mono (show j2 - m + 1 ≤ j1 - m by omega)
          have hmul := Int.mul_le_mul_of_nonneg_left hle (by omega : (0 : Int) ≤ (m : Int))
          have hpos : (0 : Int) < (m : Int) * (3 : Int) ^ (j1 - m) :=
            Int.mul_pos (by omega : (0 : Int) < (m : Int)) (by have := int_pow3_pos (j1 - m); omega)
          have h2e : 2 * (m : Int) * (3 : Int) ^ (j1 - m) = 2 * ((m : Int) * (3 : Int) ^ (j1 - m)) := by grind
          omega
        · omega
    subst hj_eq
    have hi_eq : i1 = i2 := by
      dsimp only [P] at heq
      by_cases hlt : i1 < i2
      · have := hmono i1 i2 hlt (by omega); omega
      · by_cases hgt : i2 < i1
        · have := hmono i2 i1 hgt (by omega); omega
        · omega
    exact ⟨hi_eq, rfl⟩
  have hall_nd : allPairsN.Nodup := by
    have hfm : ∀ (l : List Nat), l.Nodup →
        (l.flatMap fun i => (List.range (n - i)).map fun d => (i, i + d + 1)).Nodup := by
      intro l hl; induction l with
      | nil => simp
      | cons a as iha =>
        have ⟨ha, has⟩ := List.nodup_cons.mp hl
        simp only [List.flatMap_cons]
        have h1 := E34TwoAxis.nodup_map_of_inj_on (fun d => (a, a + d + 1)) (List.range (n - a))
          List.nodup_range (fun x _ y _ h => by injection h with _ h'; omega)
        exact nodup_append_disj _ _ h1 (iha has) (fun p hp1 hp2 => by
          obtain ⟨d1, _, rfl⟩ := List.mem_map.mp hp1
          obtain ⟨i, hi, hm'⟩ := List.mem_flatMap.mp hp2
          obtain ⟨d2, _, heq⟩ := List.mem_map.mp hm'
          have : i = a := by injection heq
          exact ha (this ▸ hi))
    exact hfm (List.range n) List.nodup_range
  have hall_mem_iff : ∀ p : Nat × Nat, p ∈ allPairsN ↔ p.1 < p.2 ∧ p.2 ≤ n := by
    intro p; unfold allPairsN; rw [List.mem_flatMap]
    constructor
    · rintro ⟨i, hi, hm'⟩; obtain ⟨d, hd, heq⟩ := List.mem_map.mp hm'
      have := List.mem_range.mp hi; have := List.mem_range.mp hd
      cases p; injection heq with e1 e2; omega
    · rintro ⟨h1, h2⟩
      exact ⟨p.1, List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨p.2 - p.1 - 1, List.mem_range.mpr (by omega), by cases p; congr 1; omega⟩⟩
  have hcnt_small : ∀ d : Nat, 1 ≤ d → d < m → (allDiffs n P).countP (· == (d : Int)) = m - d := by
    intro d hd1 hdm
    rw [← hmap_all, List.countP_map, List.countP_eq_length_filter]
    change (allPairsN.filter fun p => P p.2 - P p.1 == (d : Int)).length = m - d
    let smallPairs := (List.range (m - d)).map fun i => (i, i + d)
    have hsp_nd : smallPairs.Nodup :=
      E34TwoAxis.nodup_map_of_inj_on _ _ List.nodup_range (fun x _ y _ h => by injection h)
    have hfilt_nd : (allPairsN.filter fun p => P p.2 - P p.1 == (d : Int)).Nodup :=
      nodup_filter _ allPairsN hall_nd
    have hsub1 : ∀ p ∈ smallPairs, p ∈ allPairsN.filter fun p => P p.2 - P p.1 == (d : Int) := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hi' := List.mem_range.mp hi
      apply List.mem_filter.mpr
      refine ⟨(hall_mem_iff (i, i + d)).mpr ⟨by omega, by omega⟩, ?_⟩
      dsimp [P]; unfold lacunaryBlock
      simp [show i < m by omega, show i + d < m by omega]; omega
    have hsub2 : ∀ p ∈ allPairsN.filter (fun p => P p.2 - P p.1 == (d : Int)), p ∈ smallPairs := by
      intro p hp
      have ⟨hpin, heq⟩ := List.mem_filter.mp hp
      have ⟨h1, h2⟩ := (hall_mem_iff p).mp hpin
      have hdeq : P p.2 - P p.1 = (d : Int) := beq_iff_eq.mp heq
      have hp2_lt : p.2 < m := by
        by_cases hc : m ≤ p.2
        · have hb := hout_bounds p.1 p.2 h1 hc
          have h1' := int_pow3_pos (p.2 - m)
          have := Int.mul_le_mul_of_nonneg_left h1' (by omega : (0 : Int) ≤ 2 * (m : Int))
          omega
        · omega
      have hdiff : P p.2 - P p.1 = (p.2 : Int) - (p.1 : Int) := by
        dsimp [P]; unfold lacunaryBlock; simp [hp2_lt, show p.1 < m by omega]
      exact List.mem_map.mpr ⟨p.1, List.mem_range.mpr (by omega), by cases p; congr 1; omega⟩
    have hle1 := E34TwoAxis.nodup_length_le_of_subset _ _ hsp_nd hsub1
    have hle2 := E34TwoAxis.nodup_length_le_of_subset _ _ hfilt_nd hsub2
    simp only [smallPairs, List.length_map, List.length_range] at hle1 hle2
    omega
  have hcnt_large : ∀ s ∈ allDiffs n P, (m : Int) ≤ s → (allDiffs n P).countP (· == s) = 1 := by
    intro s hs hm_le
    rw [← hmap_all] at hs ⊢
    obtain ⟨p0, hp0_in, rfl⟩ := List.mem_map.mp hs
    have ⟨h0a, h0b⟩ := (hall_mem_iff p0).mp hp0_in
    have hp0_ge : m ≤ p0.2 := by
      by_cases hc : p0.2 < m
      · have : P p0.2 - P p0.1 = (p0.2 : Int) - (p0.1 : Int) := by
          dsimp [P]; unfold lacunaryBlock; simp [hc, show p0.1 < m by omega]
        omega
      · omega
    rw [List.countP_map, List.countP_eq_length_filter]
    change (allPairsN.filter fun p => P p.2 - P p.1 == P p0.2 - P p0.1).length = 1
    have hfilt_nd : (allPairsN.filter fun p => P p.2 - P p.1 == P p0.2 - P p0.1).Nodup :=
      nodup_filter _ allPairsN hall_nd
    have hsub1 : ∀ p ∈ [p0], p ∈ allPairsN.filter fun p => P p.2 - P p.1 == P p0.2 - P p0.1 := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp
      exact List.mem_filter.mpr ⟨hp0_in, by simp⟩
    have hsub2 : ∀ p ∈ allPairsN.filter (fun p => P p.2 - P p.1 == P p0.2 - P p0.1), p ∈ [p0] := by
      intro p hp
      have ⟨hpin, heq⟩ := List.mem_filter.mp hp
      have ⟨h1, h2⟩ := (hall_mem_iff p).mp hpin
      have ⟨e1, e2⟩ := hout_unique p0.1 p0.2 p.1 p.2 h0a h0b hp0_ge h1 h2 (beq_iff_eq.mp heq).symm
      exact List.mem_singleton.mpr (Prod.ext e1.symm e2.symm)
    have hnd_s : ([p0] : List (Nat × Nat)).Nodup := List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
    have hle1 := E34TwoAxis.nodup_length_le_of_subset _ _ hnd_s hsub1
    have hle2 := E34TwoAxis.nodup_length_le_of_subset _ _ hfilt_nd hsub2
    simp only [List.length_singleton] at hle1 hle2
    omega
  let ed := (allDiffs n P).eraseDups
  let edSmall := ed.filter fun d => decide (d < (m : Int))
  let edLarge := ed.filter fun d => decide ((m : Int) ≤ d)
  have hsum_part : ∀ (f : Int → Nat),
      (ed.map f).sum = (edSmall.map f).sum + (edLarge.map f).sum := by
    intro f
    have hgo : ∀ (K : List Int), (K.map f).sum =
        ((K.filter fun d => decide (d < (m : Int))).map f).sum +
        ((K.filter fun d => decide ((m : Int) ≤ d)).map f).sum := by
      intro K; induction K with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        by_cases hx : x < (m : Int)
        · have hn : ¬ ((m : Int) ≤ x) := by omega
          simp [hx, hn]; omega
        · have hge : (m : Int) ≤ x := by omega
          simp [hx, hge]; omega
    exact hgo ed
  let smallVals : List Int := (List.range (m - 1)).map fun r => ((r + 1 : Nat) : Int)
  have hsv_nd : smallVals.Nodup :=
    E34TwoAxis.nodup_map_of_inj_on _ _ List.nodup_range (fun x _ y _ h => by omega)
  have hedS_nd : edSmall.Nodup := nodup_filter _ ed (E34TwoAxis.eraseDups_nodup _)
  have hedS_iff : ∀ d : Int, d ∈ edSmall ↔ d ∈ smallVals := by
    intro d; constructor
    · intro hd
      have ⟨hdin, hdlt⟩ := List.mem_filter.mp hd
      have hmem := (E34TwoAxis.mem_eraseDups_iff _ d).mp hdin
      rw [← hmap_all] at hmem
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
      have ⟨h1, h2⟩ := (hall_mem_iff p).mp hp
      have hpos : 0 < P p.2 - P p.1 := by dsimp only [P]; have := hmono p.1 p.2 h1 h2; omega
      simp only [decide_eq_true_eq] at hdlt
      exact List.mem_map.mpr ⟨(P p.2 - P p.1).toNat - 1, List.mem_range.mpr (by omega), by omega⟩
    · intro hd
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hd
      have hr' := List.mem_range.mp hr
      apply List.mem_filter.mpr
      refine ⟨(E34TwoAxis.mem_eraseDups_iff _ _).mpr ?_, by simp; omega⟩
      rw [← hmap_all]
      refine List.mem_map.mpr ⟨(0, r + 1), (hall_mem_iff (0, r + 1)).mpr ⟨by omega, by omega⟩, ?_⟩
      dsimp [P]; unfold lacunaryBlock; simp [show 0 < m by omega, show r + 1 < m by omega]
  have hedS_sum_eq : ∀ (f : Int → Nat), (edSmall.map f).sum = (smallVals.map f).sum := by
    intro f
    have hle1 : ∀ (L1 L2 : List Int), L1.Nodup → (∀ x ∈ L1, x ∈ L2) → (L1.map f).sum ≤ (L2.map f).sum := by
      intro L1 L2 h1 h12; induction L1 generalizing L2 with
      | nil => simp
      | cons a t ih =>
        have ⟨ha, ht⟩ := List.nodup_cons.mp h1
        have ha_in := h12 a List.mem_cons_self
        have hperm := List.perm_cons_erase ha_in
        have hih := ih (L2.erase a) ht (fun x hx =>
          (List.mem_cons.mp (hperm.subset (h12 x (List.mem_cons_of_mem a hx)))).resolve_left
            (fun h => ha (h ▸ hx)))
        rw [perm_sum_eq (hperm.map f)]; simp only [List.map_cons, List.sum_cons]; omega
    exact Nat.le_antisymm (hle1 edSmall smallVals hedS_nd (fun x hx => (hedS_iff x).mp hx))
      (hle1 smallVals edSmall hsv_nd (fun x hx => (hedS_iff x).mpr hx))
  have hC_eq : collMod 1 n P = (ed.map fun d => (allDiffs n P).countP (· == d) - 1).sum := by
    unfold collMod; rw [allDiffsMod_one]
    have hsum := sum_countP_over_nodup ed (allDiffs n P) (E34TwoAxis.eraseDups_nodup _)
      (fun x hx => (E34TwoAxis.mem_eraseDups_iff _ x).mpr hx)
    have h1 : (ed.map fun d => (allDiffs n P).countP (· == d)).sum =
        (ed.map fun d => ((allDiffs n P).countP (· == d) - 1) + 1).sum := by
      congr 1; apply List.map_congr_left; intro d hd
      have hm' := (E34TwoAxis.mem_eraseDups_iff _ d).mp hd
      have hpos : 1 ≤ (allDiffs n P).countP (· == d) := by
        have hgo : ∀ (K : List Int), d ∈ K → 1 ≤ K.countP (· == d) := by
          intro K hk; induction K with
          | nil => exact absurd hk List.not_mem_nil
          | cons a as iha =>
            simp only [List.countP_cons]
            rcases List.mem_cons.mp hk with rfl | hk'
            · simp
            · have := iha hk'; cases (a == d) <;> simp <;> omega
        exact hgo _ hm'
      omega
    rw [← hsum, h1, list_sum_map_add, list_sum_map_const, Nat.mul_one]
    change ((ed.map fun d => (allDiffs n P).countP (· == d) - 1).sum + ed.length) - ed.length = _
    omega
  have hlarge_zero : ∀ (g : Nat → Nat), g 1 = 0 →
      (edLarge.map fun d => g ((allDiffs n P).countP (· == d))).sum = 0 := by
    intro g hg1
    have h0 : (edLarge.map fun d => g ((allDiffs n P).countP (· == d))).sum =
        (edLarge.map fun _ => 0).sum := by
      congr 1; apply List.map_congr_left; intro d hd
      have ⟨hdin, hge⟩ := List.mem_filter.mp hd
      simp only [decide_eq_true_eq] at hge
      rw [hcnt_large d ((E34TwoAxis.mem_eraseDups_iff _ d).mp hdin) hge, hg1]
    rw [h0, list_sum_map_const]; simp
  have hcoll_exact : 2 * collMod 1 n P = (m - 1) * (m - 2) := by
    rw [hC_eq, hsum_part, hlarge_zero (fun r => r - 1) rfl, Nat.add_zero, hedS_sum_eq]
    dsimp only [smallVals]; rw [List.map_map]
    have hval : ((List.range (m - 1)).map ((fun d => (allDiffs n P).countP (· == d) - 1) ∘
        fun r => ((r + 1 : Nat) : Int))).sum =
        ((List.range (m - 1)).map fun r => m - 2 - r).sum := by
      congr 1; apply List.map_congr_left; intro r hr
      have hr' := List.mem_range.mp hr
      simp only [Function.comp]
      rw [hcnt_small (r + 1) (by omega) (by omega)]; omega
    rw [hval]
    have htri : ∀ k : Nat, 2 * ((List.range k).map fun r => k - 1 - r).sum = k * (k - 1) := by
      intro k; induction k with
      | zero => rfl
      | succ t iht =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        have hshift : ((List.range t).map fun r => t + 1 - 1 - r).sum =
            ((List.range t).map fun r => (t - 1 - r) + 1).sum := by
          congr 1; apply List.map_congr_left; intro r hr
          have := List.mem_range.mp hr; omega
        rw [hshift, list_sum_map_add, list_sum_map_const, List.length_range, Nat.mul_one]
        cases t with
        | zero => simp
        | succ t' =>
          simp only [Nat.add_sub_cancel] at iht ⊢
          grind
    have htri' := htri (m - 1)
    have hsub2 : m - 1 - 1 = m - 2 := by omega
    rw [hsub2] at htri'; exact htri'
  have hex_exact : 3 * diffL2Excess (allDiffs n P) = m * (m - 1) * (m - 2) := by
    unfold diffL2Excess
    change 3 * (ed.map fun d => (allDiffs n P).countP (· == d) * ((allDiffs n P).countP (· == d) - 1)).sum = _
    rw [hsum_part, hlarge_zero (fun r => r * (r - 1)) rfl, Nat.add_zero, hedS_sum_eq]
    dsimp only [smallVals]; rw [List.map_map]
    have hval : ((List.range (m - 1)).map ((fun d => (allDiffs n P).countP (· == d) *
        ((allDiffs n P).countP (· == d) - 1)) ∘ fun r => ((r + 1 : Nat) : Int))).sum =
        ((List.range (m - 1)).map fun r => (m - 1 - r) * (m - 2 - r)).sum := by
      congr 1; apply List.map_congr_left; intro r hr
      have hr' := List.mem_range.mp hr
      simp only [Function.comp]
      rw [hcnt_small (r + 1) (by omega) (by omega)]
      have e1 : m - (r + 1) = m - 1 - r := by omega
      have e2 : m - 1 - r - 1 = m - 2 - r := by omega
      rw [e1, e2]
    rw [hval]
    have hcube : ∀ k : Nat, 3 * ((List.range k).map fun r => (k - r) * (k - 1 - r)).sum =
        (k + 1) * k * (k - 1) := by
      intro k; induction k with
      | zero => rfl
      | succ t iht =>
        -- Split range (t + 1) = 0 :: (range t).map (· + 1)
        have hrange_cons : ∀ u : Nat, List.range (u + 1) = 0 :: (List.range u).map (· + 1) := by
          intro u; induction u with
          | zero => rfl
          | succ w ihw =>
            calc List.range (w + 1 + 1)
                = List.range (w + 1) ++ [w + 1] := List.range_succ
              _ = (0 :: (List.range w).map (· + 1)) ++ [w + 1] := by rw [ihw]
              _ = 0 :: ((List.range w).map (· + 1) ++ [w + 1]) := List.cons_append ..
              _ = 0 :: (List.range w ++ [w]).map (· + 1) := by rw [List.map_append, List.map_singleton]
              _ = 0 :: (List.range (w + 1)).map (· + 1) := by rw [← @List.range_succ w]
        rw [hrange_cons t, List.map_cons, List.sum_cons, List.map_map]
        have hshift : ((List.range t).map ((fun r => (t + 1 - r) * (t + 1 - 1 - r)) ∘ (· + 1))).sum =
            ((List.range t).map fun r => (t - r) * (t - 1 - r)).sum := by
          congr 1; apply List.map_congr_left; intro r hr
          simp only [Function.comp]
          have e1 : t + 1 - (r + 1) = t - r := by omega
          have e2 : t + 1 - 1 - (r + 1) = t - 1 - r := by omega
          rw [e1, e2]
        rw [hshift, Nat.mul_add, iht]
        cases t with
        | zero => simp
        | succ t' =>
          simp only [Nat.sub_zero, Nat.add_sub_cancel] at iht ⊢
          grind
    have hcube' := hcube (m - 1)
    have e0 : m - 1 + 1 = m := by omega
    have e2 : m - 1 - 1 = m - 2 := by omega
    rw [e0, e2] at hcube'; exact hcube'
  exact ⟨hmono, hcoll_exact, hex_exact⟩

/-! ## Section 4: Forensic Audit of All 5 Reviewer Prime-Gap / RH Claims -/

/-- **Audit Claim 1 — TRUE (`welch_pairs_prime_gap_all_n`, `BND-16 ✓`):**
    For EVERY odd prime `p ≥ 3`, primitive root `g` mod `p` (`E34BundleA.IsPrimRoot p g`),
    and EVERY `n ≥ 2 * (p - 1)`, setting `Δ := n - 2 * (p - 1)`:
      `∃ π, IsPerm n π ∧ 3 * (n * n) ≤ 8 * affineDistinctCount 2 1 n π + 6 * Δ * n`!
    Under RH (`Δ = O(√n log n)`), this gives `f_odd(n) ≥ (3/8) n² - O(n^{3/2} log n)` for EVERY `n ≥ 1`
    with ZERO internal discrepancy error! -/
theorem welch_pairs_prime_gap_all_n (p g n : Nat) (hp : E34BundleA.PrimeNat p) (hp3 : 3 ≤ p)
    (hpr : E34BundleA.IsPrimRoot p g) (hn : 2 * (p - 1) ≤ n) :
    let Δ := n - 2 * (p - 1)
    ∃ π : Nat → Nat, IsPerm n π ∧
      3 * (n * n) ≤ 8 * affineDistinctCount 2 1 n π + 6 * Δ * n := by
  intro Δ
  obtain ⟨π, hperm, hcnt⟩ := E34BundleA.odd_welch_all_n_extension p g n hp hp3 hpr hn
  refine ⟨π, hperm, ?_⟩
  have haff : affineDistinctCount 2 1 n π = distinctSumCount n (fun i => 2 * π i + 1) := rfl
  rw [haff]
  let L := 2 * (p - 1)
  have hL_eq : 4 * (3 * (p - 1) * p) = 3 * (L * L) + 6 * L := by
    dsimp [L]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ p by omega)
    rw [hm]; simp only [Nat.add_sub_cancel]; grind
  have hn_eq : n = L + Δ := by dsimp [L, Δ]; omega
  have h4 := Nat.mul_le_mul_left 4 hcnt
  rw [hL_eq] at h4
  rw [hn_eq]; grind

/-- **Audit Claim 2A — TRUE for Ruzsa (`ruzsa_sidon_prime_gap_all_N`):**
    For EVERY `N : Nat` and EVERY `E34OddLift.IsPrimRoot p g` with `p * (p - 1) ≤ N + 1`:
    Ruzsa's construction yields `p - 1` strictly increasing integers `S(0 .. p - 2) ⊂ [0, N]`
    with ZERO collisions (`collMod 1 (p - 2) S = 0`). Under RH, `p ≥ √N - O(N^{1/4} log N)`. -/
theorem ruzsa_sidon_prime_gap_all_N (N p g : Nat) (hpr : E34OddLift.IsPrimRoot p g)
    (hfit : p * (p - 1) ≤ N + 1) :
    let m := p - 2
    ∃ S : Nat → Int,
      (∀ k ≤ m, 0 ≤ S k ∧ S k ≤ (N : Int)) ∧
      (∀ i j, i < j → j ≤ m → S i < S j) ∧
      collMod 1 m S = 0 := by
  intro m
  have hR := ruzsa_sidon_zero_coll p g hpr
  dsimp only at hR
  let L : List Nat := sortNat ((List.range (p - 1)).map (ruzsaVal p g))
  let S : Nat → Int := fun k => ((L.getD k 0 : Nat) : Int)
  have hp3 := hpr.hp
  have hspan : m * m + 3 * m + 1 = p * (p - 1) - 1 := by
    dsimp [m]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ p by omega)
    rw [ht]; grind
  refine ⟨S, fun k hk => ?_, hR.2.1, hR.2.2.1⟩
  have ⟨h0, h1⟩ := hR.1 k hk
  dsimp only [S, L, m] at h0 h1 ⊢
  dsimp only [m] at hspan
  rw [hspan] at h1
  exact ⟨h0, by omega⟩

/-- Erdős–Turán Sidon sequence `k ↦ 2 p k + (k² mod p)` (`k < p`). -/
def erdosTuranVal (p k : Nat) : Nat :=
  2 * p * k + (k * k) % p

/-- **Audit Claim 2B — MISNAMED for Erdős–Turán (`erdos_turan_span_2p2_witness`):**
    Unlike Ruzsa (`max ≤ p(p - 1) - 1`, density `1 · √N`), the Erdős–Turán Sidon set
    `{2pk + (k² mod p) : 0 ≤ k < p}` has maximum element `2p(p - 1) + 1 > 2(p - 1)²` for every `p ≥ 3`,
    so inside `[0, N]` it only reaches `∼ √(N / 2)` (NOT `√N - O(N^{1/4} log N)`)! -/
theorem erdos_turan_span_2p2_witness (p : Nat) (hp3 : 3 ≤ p) :
    erdosTuranVal p (p - 1) = 2 * p * (p - 1) + 1 ∧
    2 * (p - 1) * (p - 1) < erdosTuranVal p (p - 1) := by
  unfold erdosTuranVal
  have hsq : ((p - 1) * (p - 1)) % p = 1 := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ p by omega)
    rw [ht]
    have e : (t + 2 - 1) * (t + 2 - 1) = (t + 2) * t + 1 := by grind
    rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hsq]
  refine ⟨rfl, ?_⟩
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ p by omega)
  rw [ht]; grind

/-- The identity permutation `i ↦ i + 1` on `{1, …, n}`. -/
def idPerm (i : Nat) : Nat := i + 1

/-- **Audit Claim 3A — DIRECT REFUTATION of Reviewer's `primeAP p 1` RH Claim
    (`identity_exact_sameLen_and_large_shift_all_n`):**
    The reviewer claimed RH upgrades `primeAP p 1` from prime `n` to all `n ≥ 1` with
    `E(π) ≥ n²/2 - O(n^{3/2} log n)` and `S_{A,B}(π) ≥ n²/2 - O(n^{3/2} log n)`.
    In fact, `idPerm i := i + 1` ALREADY attains the **EXACT** triangular maximum `n(n + 1)/2`
    for **EVERY `n : Nat`** (prime or composite, ZERO error, ZERO RH, ZERO prime gaps!) in
    `sameLenCount` AND in EVERY large-shift affine view `B > A · n(n + 1)/2`! -/
theorem identity_exact_sameLen_and_large_shift_all_n (n : Nat) :
    IsPerm n idPerm ∧
    sameLenCount n idPerm = n * (n + 1) / 2 ∧
    (∀ A B, 1 ≤ A → A * (n * (n + 1) / 2) < B →
      affineDistinctCount A B n idPerm = n * (n + 1) / 2) := by
  have hperm : IsPerm n idPerm :=
    ⟨fun i hi => by unfold idPerm; omega,
     fun i j _ _ h => by unfold idPerm at h; omega,
     fun v hv1 hv2 => ⟨v - 1, by omega, by unfold idPerm; omega⟩⟩
  -- For fixed length d + 1, segSum idPerm u (u + d) is strictly increasing in u!
  have hseg_mono : ∀ u1 u2 d, u1 < u2 → segSum idPerm u1 (u1 + d) < segSum idPerm u2 (u2 + d) := by
    intro u1 u2 d hlt
    unfold segSum
    have e1 : u1 + d + 1 - u1 = d + 1 := by omega
    have e2 : u2 + d + 1 - u2 = d + 1 := by omega
    rw [e1, e2]
    have hgo : ∀ k, 1 ≤ k → rangeSum idPerm u1 k < rangeSum idPerm u2 k := by
      intro k hk; induction k with
      | zero => omega
      | succ r ihr =>
        simp only [rangeSum, idPerm]
        cases r with
        | zero => simp [rangeSum]; omega
        | succ r' => have := ihr (by omega); omega
    exact hgo (d + 1) (by omega)
  have hnd_all : (allLenSums n idPerm).Nodup := by
    unfold allLenSums
    have hfm : ∀ (l : List Nat), l.Nodup →
        (l.flatMap fun u => (List.range (n - u)).map fun d => (d + 1, segSum idPerm u (u + d))).Nodup := by
      intro l hl; induction l with
      | nil => simp
      | cons a as iha =>
        have ⟨ha, has⟩ := List.nodup_cons.mp hl
        simp only [List.flatMap_cons]
        have h1 := E34TwoAxis.nodup_map_of_inj_on (fun d => (d + 1, segSum idPerm a (a + d)))
          (List.range (n - a)) List.nodup_range (fun x _ y _ h => by injection h with h'; omega)
        exact nodup_append_disj _ _ h1 (iha has) (fun p hp1 hp2 => by
          obtain ⟨d1, _, rfl⟩ := List.mem_map.mp hp1
          obtain ⟨u, hu, hm⟩ := List.mem_flatMap.mp hp2
          obtain ⟨d2, _, heq⟩ := List.mem_map.mp hm
          injection heq with ed es
          have hd : d2 = d1 := by omega
          subst hd
          have hueq : u = a := by
            by_cases hlt : u < a
            · have := hseg_mono u a d2 hlt; omega
            · by_cases hgt : a < u
              · have := hseg_mono a u d2 hgt; omega
              · omega
          exact ha (hueq ▸ hu))
    exact hfm (List.range n) List.nodup_range
  have hE : sameLenCount n idPerm = n * (n + 1) / 2 := by
    unfold sameLenCount
    rw [eraseDups_eq_of_nodup _ hnd_all]
    have hlen : 2 * (allLenSums n idPerm).length = n * (n + 1) := by
      have hmap : (allLenSums n idPerm).length = (allDiffs n (oddPrefix idPerm)).length := by
        unfold allLenSums allDiffs
        rw [flatMap_length_eq_sum_map, flatMap_length_eq_sum_map]
        congr 1; apply List.map_congr_left; intro u _; simp
      rw [hmap]; exact allDiffs_length n (oddPrefix idPerm)
    omega
  refine ⟨hperm, hE, fun A B hA hB => ?_⟩
  rw [affineDistinctCount_eq_sameLenCount_of_large_B A B n hA hB idPerm hperm, hE]

/-- **Audit Claim 3B (`primeAP_padded_all_n`):**
    Where prime-gap padding of `primeAP p d` IS genuine (for flat slopes `d/p ≈ 1/φ`, NOT `d = 1`):
    padding `primeAP p d` by `i + 1` on `i ∈ [p, n)` gives `IsPerm n π` with
    `p * (p + 1) / 2 ≤ sameLenCount n π`. -/
theorem primeAP_padded_all_n (p d n : Nat) (hp : IsPrimeNat p) (hd1 : 1 ≤ d) (hdp : d < p)
    (hpn : p ≤ n) :
    ∃ π : Nat → Nat, IsPerm n π ∧
      (∀ i < p, π i = primeAP p d i) ∧
      p * (p + 1) / 2 ≤ sameLenCount n π := by
  let π : Nat → Nat := fun i => if i < p then primeAP p d i else i + 1
  have hpp := primeAP_isPerm p d hp hd1 hdp
  have hperm : IsPerm n π := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi; dsimp [π]
      by_cases h : i < p
      · simp only [h, ↓reduceIte]; have := hpp.1 i h; omega
      · simp only [h, ↓reduceIte]; omega
    · intro i j hi hj heq; dsimp [π] at heq
      by_cases h1 : i < p <;> by_cases h2 : j < p
      · simp only [h1, h2, ↓reduceIte] at heq; exact hpp.2.1 i j h1 h2 heq
      · simp only [h1, h2, ↓reduceIte] at heq; have := (hpp.1 i h1).2; omega
      · simp only [h1, h2, ↓reduceIte] at heq; have := (hpp.1 j h2).2; omega
      · simp only [h1, h2, ↓reduceIte] at heq; omega
    · intro v hv1 hv2
      by_cases hv : v ≤ p
      · obtain ⟨i, hi, heq⟩ := hpp.2.2 v hv1 hv
        exact ⟨i, by omega, by dsimp [π]; simp [hi, heq]⟩
      · exact ⟨v - 1, by omega, by dsimp [π]; simp [show ¬(v - 1 < p) by omega]; omega⟩
  have hsub : ∀ x ∈ (allLenSums p (primeAP p d)).eraseDups, x ∈ allLenSums n π := by
    intro x hx
    have hmem := (E34TwoAxis.mem_eraseDups_iff _ x).mp hx
    unfold allLenSums at hmem ⊢
    obtain ⟨u, hu, hm⟩ := List.mem_flatMap.mp hmem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    have hu' := List.mem_range.mp hu; have hr' := List.mem_range.mp hr
    rw [List.mem_flatMap]
    refine ⟨u, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨r, List.mem_range.mpr (by omega), ?_⟩⟩
    congr 1; unfold segSum
    have hcongr : ∀ k, u + k ≤ p → rangeSum π u k = rangeSum (primeAP p d) u k := by
      intro k hk; induction k with
      | zero => rfl
      | succ t iht =>
        simp only [rangeSum, iht (by omega)]
        dsimp [π]; simp [show u + t < p by omega]
    exact hcongr (u + r + 1 - u) (by omega)
  have hle : sameLenCount p (primeAP p d) ≤ sameLenCount n π := by
    unfold sameLenCount
    have h1 := E34TwoAxis.nodup_length_le_of_subset _ (allLenSums n π).eraseDups
      (E34TwoAxis.eraseDups_nodup _) (fun x hx => (E34TwoAxis.mem_eraseDups_iff _ x).mpr (hsub x hx))
    exact h1
  rw [primeAP_zero_sameLen p d hp hd1 hdp] at hle
  exact ⟨π, hperm, fun i hi => by dsimp [π]; simp [hi], hle⟩

/-- **Audit Claim 4A — `quadMod p` Is 2-to-1, NOT Bijective / NOT Costas (`quadMod_not_bijective`):**
    For EVERY `p ≥ 3`, `1 < p - 1` yet `quadMod p 1 = quadMod p (p - 1)` (`= 1`)! -/
theorem quadMod_not_bijective (p : Nat) (hp3 : 3 ≤ p) :
    1 < p - 1 ∧ quadMod p 1 = quadMod p (p - 1) := by
  refine ⟨by omega, ?_⟩
  unfold quadMod
  have h1 : (1 * 1) % p = 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : ((p - 1) * (p - 1)) % p = 1 := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ p by omega)
    rw [ht]
    have e : (t + 2 - 1) * (t + 2 - 1) = (t + 2) * t + 1 := by grind
    rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]

private theorem sameLenCountZ_mono_prefix (m n : Nat) (hmn : m ≤ n) (f : Nat → Int) :
    sameLenCountZ m f ≤ sameLenCountZ n f := by
  unfold sameLenCountZ
  have hle_len : ∀ r, r < m → lenDiffCount m f (r + 1) ≤ lenDiffCount n f (r + 1) := by
    intro r hr
    unfold lenDiffCount lenDiffList
    apply E34TwoAxis.nodup_length_le_of_subset _ _ (E34TwoAxis.eraseDups_nodup _)
    intro x hx
    have hm := (E34TwoAxis.mem_eraseDups_iff _ x).mp hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
    have hi' := List.mem_range.mp hi
    exact (E34TwoAxis.mem_eraseDups_iff _ _).mpr
      (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
  have hsum_le : ∀ k, k ≤ m → sumN k (fun r => lenDiffCount m f (r + 1)) ≤
      sumN k (fun r => lenDiffCount n f (r + 1)) := by
    intro k hk; induction k with
    | zero => exact Nat.le_refl 0
    | succ r ihr =>
      simp only [sumN]
      exact Nat.add_le_add (ihr (by omega)) (hle_len r (by omega))
  have hsum_mono : ∀ (g : Nat → Nat) a b, a ≤ b → sumN a g ≤ sumN b g := by
    intro g a b hab; induction hab with
    | refl => exact Nat.le_refl _
    | step _ ih => simp only [sumN]; omega
  exact Nat.le_trans (hsum_le m (Nat.le_refl m)) (hsum_mono _ m n hmn)

/-- **Audit Claim 4B (`quadMod_padded_all_n`):**
    As a (non-bijective) `[0, n]`-bounded sequence, `quadMod p` on `0 .. n` (`p - 1 ≤ n`) still has
    `≤ (n - (p - 1)) * n` same-length collisions (`O(n^{3/2} log n)` under RH). -/
theorem quadMod_padded_all_n (p n : Nat) (hp : IsPrimeNat p) (hp3 : 3 ≤ p) (hpn : p - 1 ≤ n) :
    (∀ k ≤ n, 0 ≤ quadMod p k ∧ quadMod p k ≤ (n : Int)) ∧
    n * (n + 1) / 2 - sameLenCountZ n (quadMod p) ≤ (n - (p - 1)) * n := by
  have ⟨_, hq0⟩ := quadMod_zero_sameLen p hp hp3
  have hmono := sameLenCountZ_mono_prefix (p - 1) n hpn (quadMod p)
  rw [hq0] at hmono
  refine ⟨fun k _ => ?_, ?_⟩
  · unfold quadMod
    have hlt := Nat.mod_lt (k * k) (by omega : 0 < p)
    exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (by omega)⟩
  · have htri : ∀ a : Nat, 2 * (a * (a + 1) / 2) = a * (a + 1) := by
      intro a
      have hd : 2 ∣ a * (a + 1) := by
        by_cases he : a % 2 = 0
        · refine ⟨(a / 2) * (a + 1), ?_⟩
          have h2a : 2 * (a / 2) = a := by omega
          rw [← Nat.mul_assoc, h2a]
        · refine ⟨a * ((a + 1) / 2), ?_⟩
          have h2a : 2 * ((a + 1) / 2) = a + 1 := by omega
          rw [Nat.mul_left_comm, h2a]
      exact Nat.mul_div_cancel' hd
    have h1 := htri n
    have h2 := htri (p - 1)
    by_cases heq : n = p - 1
    · subst heq; omega
    · have hdiff : n * (n + 1) - (p - 1) * (p - 1 + 1) ≤ 2 * ((n - (p - 1)) * n) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hpn
        let q := p - 1
        have hq : n = q + d := hd
        have hsub : n - q = d := by omega
        have halg : ∀ x y : Nat, (x + y) * (x + y + 1) ≤ x * (x + 1) + 2 * (y * (x + y)) := by
          intro x y
          cases y with
          | zero => simp
          | succ y' =>
            have heq : x * (x + 1) + 2 * ((y' + 1) * (x + (y' + 1))) =
                (x + (y' + 1)) * (x + (y' + 1) + 1) + (y' + 1) * y' := by grind
            omega
        have := halg q d
        change n * (n + 1) - q * (q + 1) ≤ 2 * ((n - q) * n)
        rw [hsub, hq]; omega
      omega

private theorem bundlePrime_to_isPrimeNat {p : Nat} (hp : E34BundleA.PrimeNat p) : IsPrimeNat p := by
  have hp2 : 2 ≤ p := hp.1
  refine ⟨hp2, fun d hd => ?_⟩
  have hle : d ≤ p := Nat.le_of_dvd (by omega) hd
  have hne0 : d ≠ 0 := by rintro rfl; rcases hd with ⟨k, hk⟩; simp at hk; omega
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases h2 : d = p
    · exact Or.inr h2
    · exact False.elim (hp.2 d (by omega) (by omega) (Nat.mod_eq_zero_of_dvd hd))

private theorem bundlePrime_mod_mul {p a b : Nat} (hp : E34BundleA.PrimeNat p)
    (h0 : (a * b) % p = 0) : a % p = 0 ∨ b % p = 0 := by
  rcases isPrimeNat_dvd_mul p a b (bundlePrime_to_isPrimeNat hp) (Nat.dvd_of_mod_eq_zero h0) with ha | hb
  · exact Or.inl (Nat.mod_eq_zero_of_dvd ha)
  · exact Or.inr (Nat.mod_eq_zero_of_dvd hb)

private theorem bundlePrimRoot_pow_nz {p g : Nat} (hp : E34BundleA.PrimeNat p)
    (hpr : E34BundleA.IsPrimRoot p g) (k : Nat) : (g ^ k) % p ≠ 0 := by
  induction k with
  | zero => simp; have := hp.1; omega
  | succ r ihr =>
    rw [Nat.pow_succ]; intro h0
    rcases bundlePrime_mod_mul hp h0 with h1 | h2
    · exact ihr h1
    · rw [Nat.mod_eq_of_lt hpr.2.1] at h2; have := hpr.1; omega

private theorem bundlePrimRoot_pow_inj {p g : Nat} (hp : E34BundleA.PrimeNat p) (hp3 : 3 ≤ p)
    (hpr : E34BundleA.IsPrimRoot p g) {a b : Nat} (ha : a < p - 1) (hb : b < p - 1)
    (heq : (g ^ a) % p = (g ^ b) % p) : a = b := by
  have hlt_contra : ∀ x y, x < y → y < p - 1 → (g ^ x) % p = (g ^ y) % p → False := by
    intro x y hxy hy hxy_eq
    have hyx_pos : 1 ≤ g ^ (y - x) := Nat.one_le_pow (y - x) g (by have := hpr.1; omega)
    have hgy : g ^ y = g ^ x * g ^ (y - x) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hid : g ^ x + g ^ x * (g ^ (y - x) - 1) = g ^ y := by
      rw [hgy]
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le' hyx_pos
      rw [hu]; simp only [Nat.add_sub_cancel]; grind
    have hadd : (g ^ x + g ^ x * (g ^ (y - x) - 1)) % p = g ^ x % p := by
      rw [hid]; exact hxy_eq.symm
    have hmod0 : (g ^ x * (g ^ (y - x) - 1)) % p = 0 :=
      nat_mod_add_eq_cancel p (g ^ x % p) ((g ^ x * (g ^ (y - x) - 1)) % p) 0
        (Nat.mod_lt _ (by omega)) (by omega) (by rw [← Nat.add_mod, Nat.add_zero, Nat.mod_mod]; exact hadd)
    rcases bundlePrime_mod_mul hp hmod0 with hgx | hdiff
    · exact bundlePrimRoot_pow_nz hp hpr x hgx
    · have h1 : (g ^ (y - x)) % p = 1 := by
        have e : g ^ (y - x) = (g ^ (y - x) - 1) + 1 := by omega
        rw [e, Nat.add_mod, hdiff, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      exact hpr.2.2.2 (y - x) (by omega) (by omega) h1
  by_cases h1 : a < b
  · exact False.elim (hlt_contra a b h1 hb heq)
  · by_cases h2 : b < a
    · exact False.elim (hlt_contra b a h2 ha heq.symm)
    · omega

/-- Genuine Welch Costas permutation on `{1, …, p - 1}`: `k ↦ g^k mod p` (`0 ≤ k < p - 1`). -/
def welchCostasPerm (p g k : Nat) : Nat :=
  (g ^ k) % p

/-- **Audit Claim 4C (`welch_costas_zero_sameLen`, Genuine Bijective Costas Array!):**
    For EVERY odd prime `p ≥ 3` (`E34BundleA.PrimeNat p`) and primitive root `g` mod `p`
    (`E34BundleA.IsPrimRoot p g`), `welchCostasPerm p g` is a **GENUINE BIJECTION**
    (`IsPerm (p - 1) (welchCostasPerm p g)`) with **ZERO same-length collisions** on `0 .. p - 2`! -/
theorem welch_costas_zero_sameLen (p g : Nat) (hp : E34BundleA.PrimeNat p) (hp3 : 3 ≤ p)
    (hpr : E34BundleA.IsPrimRoot p g) :
    IsPerm (p - 1) (welchCostasPerm p g) ∧
    sameLenCountZ (p - 2) (fun k => ((welchCostasPerm p g k : Nat) : Int)) = (p - 2) * (p - 1) / 2 := by
  have hp_pos : 0 < p := by omega
  have hpow_nz : ∀ k, (g ^ k) % p ≠ 0 := bundlePrimRoot_pow_nz hp hpr
  have hpow_inj : ∀ a b, a < p - 1 → b < p - 1 → (g ^ a) % p = (g ^ b) % p → a = b :=
    fun a b ha hb h => bundlePrimRoot_pow_inj hp hp3 hpr ha hb h
  have hperm : IsPerm (p - 1) (welchCostasPerm p g) := by
    refine ⟨fun i _ => ⟨by unfold welchCostasPerm; have := hpow_nz i; omega,
                        by unfold welchCostasPerm; have := Nat.mod_lt (g ^ i) hp_pos; omega⟩,
            fun i j hi hj h => hpow_inj i j hi hj h, ?_⟩
    intro v hv1 hv2
    apply Classical.byContradiction
    intro hno
    let vals := (List.range (p - 1)).map (welchCostasPerm p g)
    have hnd : vals.Nodup := E34TwoAxis.nodup_map_of_inj_on _ _ List.nodup_range
      (fun a ha b hb h => hpow_inj a b (List.mem_range.mp ha) (List.mem_range.mp hb) h)
    let target := ((List.range (p - 1)).map (· + 1)).filter (· != v)
    have hsub : ∀ x ∈ vals, x ∈ target := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have hi' := List.mem_range.mp hi
      have hnz := hpow_nz i; have hlt := Nat.mod_lt (g ^ i) hp_pos
      have hne : welchCostasPerm p g i ≠ v := fun h => hno ⟨i, hi', h⟩
      refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨welchCostasPerm p g i - 1,
        List.mem_range.mpr (by unfold welchCostasPerm; omega), by unfold welchCostasPerm; omega⟩,
        by simp [hne]⟩
    have hle := E34TwoAxis.nodup_length_le_of_subset vals target hnd hsub
    have hfilt_lt : target.length < p - 1 := by
      have hv_in : v ∈ (List.range (p - 1)).map (· + 1) :=
        List.mem_map.mpr ⟨v - 1, List.mem_range.mpr (by omega), by omega⟩
      have hgo : ∀ (L : List Nat), v ∈ L → (L.filter (· != v)).length < L.length := by
        intro L hm; induction L with
        | nil => exact absurd hm List.not_mem_nil
        | cons a as iha =>
          simp only [List.filter_cons, List.length_cons]
          by_cases hav : a = v
          · subst hav; simp; have := List.length_filter_le (· != a) as; omega
          · have hne : (a != v) = true := by simp [hav]
            rw [hne]; simp only [↓reduceIte, List.length_cons]
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact absurd rfl hav
            · have := iha hm'; omega
      have hlt' := hgo _ hv_in
      simp only [List.length_map, List.length_range] at hlt'
      exact hlt'
    simp only [vals, List.length_map, List.length_range] at hle
    omega
  -- Prove ZERO same-length collisions for f(k) = (g^k % p : Int) on 0 .. p - 2!
  let m := p - 2
  let f : Nat → Int := fun k => ((welchCostasPerm p g k : Nat) : Int)
  have hPerLen : ∀ r, r < m → lenDiffCount m f (r + 1) = m - r := by
    intro r hr
    let ℓ := r + 1
    unfold lenDiffCount lenDiffList
    have hnd : ((List.range (m + 1 - ℓ)).map fun i => f (i + ℓ) - f i).Nodup := by
      apply E34TwoAxis.nodup_map_of_inj_on _ _ List.nodup_range
      intro i hi j hj heq
      have hi' : i < m + 1 - ℓ := List.mem_range.mp hi
      have hj' : j < m + 1 - ℓ := List.mem_range.mp hj
      have hmod_eq : ∀ a b, a < b → b + ℓ < p - 1 →
          f (a + ℓ) - f a = f (b + ℓ) - f b → False := by
        intro a b hab hbl heq'
        dsimp only [f, welchCostasPerm] at heq'
        have hnatI : ((((g ^ (a + ℓ)) % p + (g ^ b) % p : Nat) : Int)) =
            ((((g ^ (b + ℓ)) % p + (g ^ a) % p : Nat) : Int)) := by
          simp only [Int.natCast_add]; omega
        have hnat : (g ^ (a + ℓ)) % p + (g ^ b) % p = (g ^ (b + ℓ)) % p + (g ^ a) % p :=
          Int.ofNat.inj hnatI
        have h1 : (g ^ (a + ℓ) + g ^ b) % p = (g ^ (b + ℓ) + g ^ a) % p := by
          rw [Nat.add_mod, Nat.add_mod (g ^ (b + ℓ)), hnat]
        have he1 : g ^ (a + ℓ) = g ^ a * g ^ ℓ := Nat.pow_add g a ℓ
        have he2 : g ^ (b + ℓ) = g ^ b * g ^ ℓ := Nat.pow_add g b ℓ
        have hba_pos : 1 ≤ g ^ (b - a) := Nat.one_le_pow (b - a) g (by have := hpr.1; omega)
        have hgl_pos : 1 ≤ g ^ ℓ := Nat.one_le_pow ℓ g (by have := hpr.1; omega)
        have hgb : g ^ b = g ^ a * g ^ (b - a) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        have hid : (g ^ (a + ℓ) + g ^ b) + g ^ a * ((g ^ (b - a) - 1) * (g ^ ℓ - 1)) =
            g ^ (b + ℓ) + g ^ a := by
          rw [he1, he2, hgb]
          obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le' hba_pos
          obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le' hgl_pos
          rw [hu, hw]; simp only [Nat.add_sub_cancel]; grind
        have hadd : ((g ^ (a + ℓ) + g ^ b) + g ^ a * ((g ^ (b - a) - 1) * (g ^ ℓ - 1))) % p =
            (g ^ (a + ℓ) + g ^ b) % p := by rw [hid]; exact h1.symm
        have hmod0 : (g ^ a * ((g ^ (b - a) - 1) * (g ^ ℓ - 1))) % p = 0 :=
          nat_mod_add_eq_cancel p ((g ^ (a + ℓ) + g ^ b) % p)
            ((g ^ a * ((g ^ (b - a) - 1) * (g ^ ℓ - 1))) % p) 0 (Nat.mod_lt _ hp_pos) hp_pos (by
              rw [← Nat.add_mod, Nat.add_zero, Nat.mod_mod]; exact hadd)
        rcases bundlePrime_mod_mul hp hmod0 with hga | hrest
        · exact hpow_nz a hga
        · rcases bundlePrime_mod_mul hp hrest with hba0 | hgl0
          · have hba1 : (g ^ (b - a)) % p = 1 := by
              have e : g ^ (b - a) = (g ^ (b - a) - 1) + 1 := by omega
              rw [e, Nat.add_mod, hba0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            exact hpr.2.2.2 (b - a) (by omega) (by omega) hba1
          · have hgl1 : (g ^ ℓ) % p = 1 := by
              have e : g ^ ℓ = (g ^ ℓ - 1) + 1 := by omega
              rw [e, Nat.add_mod, hgl0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            exact hpr.2.2.2 ℓ (by omega) (by omega) hgl1
      by_cases hij : i < j
      · exact False.elim (hmod_eq i j hij (by omega) heq)
      · by_cases hji : j < i
        · exact False.elim (hmod_eq j i hji (by omega) heq.symm)
        · omega
    rw [eraseDups_eq_of_nodup _ hnd, List.length_map, List.length_range]
    dsimp [ℓ]; omega
  have hsum : sameLenCountZ m f = m * (m + 1) / 2 := by
    unfold sameLenCountZ
    have hgen : ∀ k, k ≤ m → 2 * sumN k (fun r => lenDiffCount m f (r + 1)) =
        k * (2 * m - k + 1) := by
      intro k hk; induction k with
      | zero => simp [sumN]
      | succ r ihr =>
        simp only [sumN, Nat.mul_add, ihr (by omega), hPerLen r (by omega)]
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
        have e1 : 2 * m - r = r + 2 + 2 * d := by omega
        have e2 : m - r = 1 + d := by omega
        have e3 : 2 * m - (r + 1) = r + 1 + 2 * d := by omega
        rw [e1, e2, e3]
        have halg : ∀ x y : Nat, x * (x + 2 + 2 * y) + x * 1 + 2 * (1 + y) =
            (x + 1) * (x + 1 + 2 * y) + (x + 1) * 1 := by
          intro x y; grind
        exact halg r d
    have h2 := hgen m (Nat.le_refl m)
    have e : 2 * m - m + 1 = m + 1 := by omega
    rw [e] at h2; omega
  have hm1 : m + 1 = p - 1 := by dsimp [m]; omega
  rw [hm1] at hsum
  exact ⟨hperm, hsum⟩

/-- **Audit Claim 4D (`welch_costas_padded_all_n`, Genuine All-`n` Almost-Costas Permutations!):**
    For EVERY odd prime `p ≥ 3`, primitive root `g` mod `p`, and EVERY `n ≥ p - 1`, padding
    `welchCostasPerm p g` by `i + 1` on `i ∈ [p - 1, n)` yields a **GENUINE PERMUTATION**
    `IsPerm n π` whose same-length collisions on `0 .. n - 1` satisfy:
      `(n - 1) * n / 2 - sameLenCountZ (n - 1) (fun k => (π k : Int)) ≤ (n - (p - 1)) * n`!
    Under RH, this produces genuine bijective almost-Costas permutations of EVERY `n ≥ 2`
    with `O(n^{3/2} log n)` same-length collisions (fixing the reviewer's non-bijective `quadMod p`!). -/
theorem welch_costas_padded_all_n (p g n : Nat) (hp : E34BundleA.PrimeNat p) (hp3 : 3 ≤ p)
    (hpr : E34BundleA.IsPrimRoot p g) (hpn : p - 1 ≤ n) :
    ∃ π : Nat → Nat, IsPerm n π ∧
      (n - 1) * n / 2 - sameLenCountZ (n - 1) (fun k => ((π k : Nat) : Int)) ≤
        (n - (p - 1)) * n := by
  let L := p - 1
  let π : Nat → Nat := fun i => if i < L then welchCostasPerm p g i else i + 1
  have ⟨hw_perm, hw_cnt⟩ := welch_costas_zero_sameLen p g hp hp3 hpr
  have hperm : IsPerm n π := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi; dsimp [π]
      by_cases h : i < L
      · simp only [h, ↓reduceIte]; have := hw_perm.1 i h; omega
      · simp only [h, ↓reduceIte]; omega
    · intro i j hi hj heq; dsimp [π] at heq
      by_cases h1 : i < L <;> by_cases h2 : j < L
      · simp only [h1, h2, ↓reduceIte] at heq; exact hw_perm.2.1 i j h1 h2 heq
      · simp only [h1, h2, ↓reduceIte] at heq; have := (hw_perm.1 i h1).2; omega
      · simp only [h1, h2, ↓reduceIte] at heq; have := (hw_perm.1 j h2).2; omega
      · simp only [h1, h2, ↓reduceIte] at heq; omega
    · intro v hv1 hv2
      by_cases hv : v ≤ L
      · obtain ⟨i, hi, heq⟩ := hw_perm.2.2 v hv1 hv
        exact ⟨i, by omega, by dsimp [π]; simp [show i < L by dsimp [L]; omega, heq]⟩
      · exact ⟨v - 1, by omega, by dsimp [π]; simp [show ¬(v - 1 < L) by omega]; omega⟩
  have hcongr : sameLenCountZ (p - 2) (fun k => ((π k : Nat) : Int)) =
      sameLenCountZ (p - 2) (fun k => ((welchCostasPerm p g k : Nat) : Int)) := by
    unfold sameLenCountZ
    have hgo : ∀ k, k ≤ p - 2 → sumN k (fun r => lenDiffCount (p - 2) (fun j => ((π j : Nat) : Int)) (r + 1)) =
        sumN k (fun r => lenDiffCount (p - 2) (fun j => ((welchCostasPerm p g j : Nat) : Int)) (r + 1)) := by
      intro k hk; induction k with
      | zero => rfl
      | succ r ihr =>
        simp only [sumN, ihr (by omega)]
        congr 1; unfold lenDiffCount lenDiffList; congr 2
        apply List.map_congr_left; intro i hi
        have hi' := List.mem_range.mp hi
        dsimp [π]; simp [show i + (r + 1) < L by dsimp [L]; omega, show i < L by dsimp [L]; omega]
    exact hgo (p - 2) (Nat.le_refl _)
  have hmono := sameLenCountZ_mono_prefix (p - 2) (n - 1) (by omega) (fun k => ((π k : Nat) : Int))
  rw [hcongr, hw_cnt] at hmono
  refine ⟨π, hperm, ?_⟩
  have htri : ∀ a : Nat, 2 * (a * (a + 1) / 2) = a * (a + 1) := by
    intro a
    have hd : 2 ∣ a * (a + 1) := by
      by_cases he : a % 2 = 0
      · refine ⟨(a / 2) * (a + 1), ?_⟩
        have h2a : 2 * (a / 2) = a := by omega
        rw [← Nat.mul_assoc, h2a]
      · refine ⟨a * ((a + 1) / 2), ?_⟩
        have h2a : 2 * ((a + 1) / 2) = a + 1 := by omega
        rw [Nat.mul_left_comm, h2a]
    exact Nat.mul_div_cancel' hd
  have h1 := htri (n - 1)
  have h2 := htri (p - 2)
  have en : n - 1 + 1 = n := by omega
  have ep : p - 2 + 1 = p - 1 := by omega
  rw [en] at h1; rw [ep] at h2
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hpn
  have hdiff : (n - 1) * n - (p - 2) * (p - 1) ≤ 2 * ((n - (p - 1)) * n) := by
    let q := p - 2
    have hq1 : p - 1 = q + 1 := by omega
    have hn1 : n - 1 = q + d := by omega
    have hn0 : n = q + 1 + d := by omega
    have hsub : n - (p - 1) = d := by omega
    rw [hsub, hq1, hn1]
    change (q + d) * n - q * (q + 1) ≤ 2 * (d * n)
    have halg : ∀ x y : Nat, x * (x + 1) + 2 * (y * (x + 1 + y)) =
        (x + y) * (x + 1 + y) + (y * y + y) := by
      intro x y; grind
    have := halg q d
    rw [hn0]; omega
  omega

/-! ## Axiom Audit -/

#print axioms listEnergy_eq_eraseDups_sq
#print axioms listEnergy_eq_len_add_excess
#print axioms diffQuadCount_eq_sumQuadCount
#print axioms pairDiffs_energy_eq_pairSums_energy
#print axioms zero_odd_coll_double_disjoint
#print axioms alt_parity_pairs_mod4_counts
#print axioms alt_parity_pairs_79_160_ceiling
#print axioms primeAP_perfect_odd_all_witnesses
#print axioms shift_chain_coll_floor
#print axioms two_by_two_single_bucket_coll_floor
#print axioms two_by_two_odd_bucket_forces_even_coll
#print axioms two_by_two_L2_energy_collision_law
#print axioms real_set_L2_energy_sharp_n43_obstruction
#print axioms welch_pairs_prime_gap_all_n
#print axioms ruzsa_sidon_prime_gap_all_N
#print axioms erdos_turan_span_2p2_witness
#print axioms identity_exact_sameLen_and_large_shift_all_n
#print axioms primeAP_padded_all_n
#print axioms quadMod_not_bijective
#print axioms quadMod_padded_all_n
#print axioms welch_costas_zero_sameLen
#print axioms welch_costas_padded_all_n

end E34OddParity2x2

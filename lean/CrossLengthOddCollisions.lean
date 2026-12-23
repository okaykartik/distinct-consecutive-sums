import OEUpper
import TwoAxisAndAffineViews
import CompressedDriftAntiSidon
import OddFlatShapeReduction
import SlidingBlockFejer
import OddLiftAndModObstruction
import LocalSlidingFejer
import OddDesignAndJointCeilings
import EpanechnikovAntiSidon
import OddParityEnergyAndAltPairs

/-!
# Cross-Length `(L, L + 2)` Collisions in the Odd Problem (`BND-13` Book Proofs)

Pure Init-only Core Lean 4 (`v4.37.0`) formalization directly on `E34OE.IsPerm`,
`E34OddFlat.oddPrefix`, `E34OddFlat.allDiffs`, `E34OddFlat.collMod`, `E34OddFlat.totalColl`,
`E34OddFlat.distinctDiffCount`, `E34OddFlat.odd_flat_shape_stability`,
`E34Epanechnikov.epanechnikov_global_all_affine_ceiling`,
`E34OddParity2x2.zero_odd_coll_double_disjoint`, and
`E34OddParity2x2.two_by_two_odd_bucket_forces_even_coll`
(ZERO Mathlib, ZERO `Real`, ZERO `sorry`, ZERO `native_decide`, ZERO custom `axiom`).

## Mathematical Summary (Four Book Theorems)

1. **Book Theorem 1.1 — Exact Additive Forest Decomposition (`Section 1`):**
   - `totalColl_ge_sameLen_add_crossStep2`: For EVERY `n : Nat` and EVERY `P : Nat → Int`,
     with `U_L := (lenDiffs n P L).eraseDups`,
       `sameLenColl n P + crossStep2 n P ≤ totalColl n P`
     with sharp constant `1` and zero multiplicity loss (proved via the 5-line path-forest
     induction `step2_edges_le_verts_sub_one`).
   - `totalColl_even_odd_forest`: Parity-split forest decomposition for `oddPrefix π`, cleanly
     separating even-length and odd-length `sameLenColl + crossStep2` collisions inside
     `collMod 2 n (oddPrefix π)` and `oddColl n (oddPrefix π)`.

2. **Book Theorem 1.2 — Universal Mod-`2(n + 2)` Cross-Length Quotient-Moment Floor (`Section 2`):**
   With modulus `M = 2 * (n + 2)` and centered Euclidean division
   `s - L * (n + 2) = M * q_L(s) + r_L(s)` (`0 ≤ r_L(s) < M`):
   - `crossStep2_eq_iff_rem_quot`: Exact equivalence
     `s₁ = s₂ ↔ r_L(s₁) = r_{L+2}(s₂) ∧ q_L(s₁) - q_{L+2}(s₂) = 1`.
   - `quotPoly_le_indicator`: Universal integer polynomial inequality
     `∀ d : Int, 2 d² + d³ - d⁴ ≤ if d = 1 then 2 else 0`.
   - `crossStep2_quotient_moment_floor` & `odd_totalColl_sameLen_plus_quotient_poly`:
     Zero-`diam`, zero-`primeAP` floor
       `2 * sameLenColl n (oddPrefix π) + crossStep2QuotPoly n (oddPrefix π) ≤ 2 * totalColl n (oddPrefix π)`.
   - `crossStep2_exact_of_diam_lt_M`: When `diam(z) < 2(n + 2)` (doubling `SlidingBlockFejer`'s
     `H = n` wall!), `q_L(s) ∈ {-1, 0}`, `d ∈ {-1, 0, 1}`, and
       `2 * |U_L ∩ U_{L+2}| = ∑_{r_L = r_{L+2}} (d² + d) = 2 * ∑_{r < M} N_L^+(r) * N_{L+2}^-(r)`
     (exact identity!).
   - `quotient_poly_vanishes_large_shift`: Meta-obstruction verification — for any affine view
     `A * π + B` with `M_B = A * (n + 1) + 2 * B > diam(A * permDrift2)`, centered quotients
     vanish identically (`q_L^0 ≡ 0`), matched differences vanish identically (`d ≡ 0`), and
     both the affine quotient-moment polynomial and `crossStep2` vanish identically (`= 0`).
   - `quotPoly_neg_witness` & `idPerm_neg_quotPoly_witness`: Explicit concrete negative-kurtosis
     witnesses (`d = -2 ⇒ 2d² + d³ - d⁴ = -16 < 0`, `idPerm` at `n = 10` matched pair `(24, 96)`,
     and `idPerm` at `n = 12` with total `crossStep2QuotPoly = -42 < 0`).

3. **Book Theorem 1.3 — 2×2 Cross-Length Transpose Involution & Parity-Coupled Floor (`Section 3`):**
   - `cross_len_2x2_transpose` & `cross_len_2x2_transpose_involution`: Every `(L, L + 2)`
     collision `P(i + L) - P(i) = P(j + L + 2) - P(j)` transposes via an exact involution to
     a `(|j - i|, |j - i| ± 2)` step-2 cross-length collision (and strictly increasing `P`
     automatically excludes `i ∈ {j, j + 1, j + 2}`).
   - `zero_odd_coll_forbids_opp_parity_crossStep2`: Coupled directly with
     `OddParityEnergyAndAltPairs.zero_odd_coll_double_disjoint` — if `(allOddDiffs n (oddPrefix π)).Nodup`,
     NO opposite-index-parity even `(L, L + 2)` collision can exist.
   - `odd_crossStep2_bucket_forces_even_coll`: Coupled directly with
     `OddParityEnergyAndAltPairs.two_by_two_odd_bucket_forces_even_coll` — any odd-sum bucket of
     multiplicity `m` (and its distinct-length count `k` and step-2 overlap count `c`) forces
       `m * (m - 2) ≤ 4 * collMod 2 n (oddPrefix π)`.

4. **Book Theorem 1.4 — Unified 3-Regime `ODD-ALL` Dichotomy + `primeAP(p, d)` Dirichlet Analysis (`Section 4`):**
   - `odd_three_regime_below_half`: Unifies Regime I (`EpanechnikovAntiSidon`), Regime II
     (Book Theorem 1.2 quotient-moment floor), and Regime IIIa (`OddFlatShapeReduction`) directly
     into a single strictly-below-`1/2` ceiling on `distinctDiffCount n (oddPrefix π)` /
     `affineDistinctCount 2 1 n π`.
   - `primeAP_mod2p_crossStep2_pigeonhole`: For EVERY odd prime `p ≥ 3` and EVERY `1 ≤ d < p`,
     exact mod-`2p` pigeonhole guarantees `≥ p - 2L` residue-matched `(L, L + 2)` pairs at each
     length `1 ≤ L ≤ p - 3` and `≥ ((p - 1) / 2)²` (`4 * total ≥ (p - 1)² ≥ (p - 3)²`) total
     guaranteed mod-`2p` residue-matched `(L, L + 2)` pairs unconditionally.
   - `primeAP_dirichlet_qblock_drift_lower` & `primeAP_dirichlet_qblock_odd_below_half`:
     Unconditional Dirichlet `q`-block wrap-counting + second-difference theorem for EVERY prime `p`,
     EVERY `1 ≤ d < p`, and EVERY `q ≥ 1, r ≥ 1` with `(q * d) % p = r ∨ (q * d) % p = p - r`,
     yielding a zero-`p₀` ceiling strictly below `1/2` for all bounded-`(q, r)` rational slopes.
   - Honest open wall: Regime IIIb (mesoscopic `L⁴`-heavy drift `|z| ~ n^{3/2}`, covering random
     permutations, Ruzsa/Singer Sidon sets, and badly approximable `primeAP(p, d)` as `p → ∞`)
     remains open, so unrestricted `BND-13` (`c_odd < 1/2`) remains OPEN.
-/

set_option autoImplicit false

namespace E34CrossLen

open E34OE
open E34TwoAxis
open E34CompressedDrift
open E34OddFlat
open E34SlidingFejer
open E34OddLift
open E34LocalFejer
open E34JointDesign
open E34Epanechnikov
open E34OddParity2x2

/-! ## Section 0: Core List, Sum, and `Int` Helpers -/

private theorem nodup_filter_local {α : Type} (p : α → Bool) :
    ∀ (L : List α), L.Nodup → (L.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    have ⟨hx, hxs⟩ := List.nodup_cons.mp h
    simp only [List.filter_cons]
    cases p x
    · exact nodup_filter_local p xs hxs
    · refine List.nodup_cons.mpr ⟨?_, nodup_filter_local p xs hxs⟩
      intro hm; exact hx (List.mem_filter.mp hm).1

private theorem list_sum_map_add_local {α : Type} (f g : α → Nat) : ∀ (L : List α),
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, list_sum_map_add_local f g xs]
    omega

private theorem list_sum_map_le_local {α : Type} (f g : α → Nat) : ∀ (L : List α),
    (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (list_sum_map_le_local f g xs (fun y hy => h y (List.mem_cons_of_mem x hy)))

private theorem list_sum_map_const_local {α : Type} (c : Nat) : ∀ (L : List α),
    (L.map fun _ => c).sum = L.length * c
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, list_sum_map_const_local c xs,
      Nat.add_mul, Nat.one_mul]
    omega

private theorem sum_sumN_swap {α : Type} (D : List α) (m : Nat) (F : α → Nat → Nat) :
    sumN m (fun r => (D.map fun s => F s r).sum) =
      (D.map fun s => sumN m (fun r => F s r)).sum := by
  induction m with
  | zero =>
    simp only [sumN]
    have h0 : (D.map fun _ => (0 : Nat)).sum = 0 := by
      rw [list_sum_map_const_local]; simp
    exact h0.symm
  | succ m ih =>
    simp only [sumN, ih]
    rw [← list_sum_map_add_local]

private theorem sumN_zero (m : Nat) : sumN m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih => simp [sumN, ih]

private theorem sumN_reverse (m : Nat) (f : Nat → Nat) :
    sumN m (fun r => f (m - 1 - r)) = sumN m f := by
  induction m generalizing f with
  | zero => rfl
  | succ k ih =>
    have hL : sumN (k + 1) (fun r => f (k - r)) =
        sumN k (fun r => f (k - r)) + f 0 := by simp [sumN]
    have hstep : sumN k (fun r => f (k - r)) =
        sumN k (fun r => (fun t => f (t + 1)) (k - 1 - r)) := by
      apply sumN_congr; intro r hr
      have : k - r = (k - 1 - r) + 1 := by omega
      rw [this]
    have hR : ∀ j, sumN (j + 1) f = f 0 + sumN j (fun t => f (t + 1)) := by
      intro j; induction j with
      | zero => simp [sumN]
      | succ t iht =>
        simp only [sumN] at iht ⊢
        omega
    have hsub : (fun r => f (k + 1 - 1 - r)) = (fun r => f (k - r)) := by
      funext r; congr 1
    rw [hsub, hL, hstep, ih (fun t => f (t + 1)), hR k]
    omega

private theorem countP_mem_iff_pos {α : Type} [BEq α] [LawfulBEq α] (L : List α) (a : α) :
    a ∈ L ↔ 0 < L.countP (· == a) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mem_cons, List.countP_cons]
    by_cases hxa : x = a
    · subst hxa; simp
    · have hbf : (x == a) = false := by
        cases hc : (x == a)
        · rfl
        · exact False.elim (hxa (beq_iff_eq.mp hc))
      rw [hbf]
      have hne : a ≠ x := fun h => hxa h.symm
      simp only [Bool.false_eq_true, ↓reduceIte, hne, false_or, Nat.add_zero]
      exact ih

private theorem contains_eq_true_iff_mem {α : Type} [BEq α] [LawfulBEq α] (L : List α) (a : α) :
    L.contains a = true ↔ a ∈ L := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (ih.mp h)
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (ih.mpr h)

private theorem sum_countP_nodup_local {α : Type} [BEq α] [LawfulBEq α]
    (D L : List α) (hnd : D.Nodup) (hcov : ∀ x ∈ L, x ∈ D) :
    (D.map fun d => L.countP (· == d)).sum = L.length := by
  induction L with
  | nil =>
    have h0 : (D.map fun d => ([] : List α).countP (· == d)).sum = (D.map fun _ => 0).sum := by
      congr 1
    rw [h0, list_sum_map_const_local]; simp
  | cons x xs ih =>
    have hx : x ∈ D := hcov x List.mem_cons_self
    have hstep : (D.map fun d => (x :: xs).countP (· == d)).sum =
        (D.map fun d => (if x == d then 1 else 0) + xs.countP (· == d)).sum := by
      congr 1; apply List.map_congr_left; intro d _
      simp only [List.countP_cons]; cases (x == d) <;> omega
    rw [hstep, list_sum_map_add_local, ih (fun y hy => hcov y (List.mem_cons_of_mem x hy))]
    have hdelta : ∀ (K : List α), K.Nodup →
        (K.map fun d => if x == d then 1 else 0).sum = if x ∈ K then 1 else 0 := by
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
    rw [hdelta D hnd]; simp [hx]; omega

private theorem sum_indicator_nodup_subset {α : Type} [BEq α] [LawfulBEq α]
    (D A : List α) (hndD : D.Nodup) (hndA : A.Nodup) (hsub : ∀ x ∈ A, x ∈ D) :
    (D.map fun d => if A.contains d then 1 else 0).sum = A.length := by
  have h1 := sum_countP_nodup_local D A hndD hsub
  rw [← h1]
  congr 1; apply List.map_congr_left; intro d _
  have hcount : ∀ (K : List α), K.Nodup → K.countP (· == d) = if K.contains d then 1 else 0 := by
    intro K hK; induction K with
    | nil => simp
    | cons a as iha =>
      have ⟨ha, has⟩ := List.nodup_cons.mp hK
      simp only [List.countP_cons, iha has]
      by_cases had : a = d
      · subst had
        have hmem_cons : (a :: as).contains a = true := (contains_eq_true_iff_mem _ a).mpr List.mem_cons_self
        have hnot : as.contains a = false := by
          cases hc : as.contains a
          · rfl
          · exact False.elim (ha ((contains_eq_true_iff_mem as a).mp hc))
        rw [hmem_cons, hnot]; simp
      · have hbf : (a == d) = false := by
          cases hc : (a == d)
          · rfl
          · exact False.elim (had (beq_iff_eq.mp hc))
        have hsame : (a :: as).contains d = as.contains d := by
          cases hc : as.contains d
          · cases h2 : (a :: as).contains d
            · rfl
            · exfalso
              have hm := (contains_eq_true_iff_mem (a :: as) d).mp h2
              rcases List.mem_cons.mp hm with rfl | hmas
              · exact had rfl
              · have := (contains_eq_true_iff_mem as d).mpr hmas
                rw [hc] at this; exact Bool.false_ne_true this
          · exact (contains_eq_true_iff_mem (a :: as) d).mpr
              (List.mem_cons_of_mem a ((contains_eq_true_iff_mem as d).mp hc))
        rw [hbf, hsame]; simp
  rw [hcount A hndA]

private theorem list_coll_eq_sum_excess {α : Type} [BEq α] [LawfulBEq α]
    (D L : List α) (hndD : D.Nodup) (hcov : ∀ x ∈ L, x ∈ D) :
    L.length - L.eraseDups.length =
      (D.map fun d => L.countP (· == d) - (if L.eraseDups.contains d then 1 else 0)).sum := by
  have hL := sum_countP_nodup_local D L hndD hcov
  have hE := sum_indicator_nodup_subset D L.eraseDups hndD (E34TwoAxis.eraseDups_nodup L)
    (fun x hx => hcov x ((E34TwoAxis.mem_eraseDups_iff L x).mp hx))
  have hadd : (D.map fun d => L.countP (· == d) - (if L.eraseDups.contains d then 1 else 0)).sum +
      (D.map fun d => if L.eraseDups.contains d then 1 else 0).sum =
      (D.map fun d => L.countP (· == d)).sum := by
    rw [← list_sum_map_add_local]
    congr 1; apply List.map_congr_left; intro d _
    cases hc : L.eraseDups.contains d
    · simp
    · have hmem : d ∈ L := (E34TwoAxis.mem_eraseDups_iff L d).mp ((contains_eq_true_iff_mem _ d).mp hc)
      have hpos : 0 < L.countP (· == d) := (countP_mem_iff_pos L d).mp hmem
      simp; omega
  omega

/-- Signed list sum in `Int`. -/
def listSumI (L : List Int) : Int :=
  L.foldr (· + ·) 0

private theorem listSumI_nil : listSumI [] = 0 := rfl

private theorem listSumI_cons (x : Int) (xs : List Int) :
    listSumI (x :: xs) = x + listSumI xs := rfl

private theorem listSumI_append (L1 L2 : List Int) :
    listSumI (L1 ++ L2) = listSumI L1 + listSumI L2 := by
  induction L1 with
  | nil => simp [listSumI]
  | cons x xs ih => simp [listSumI_cons, ih]; omega

private theorem listSumI_map_le {α : Type} (f g : α → Int) : ∀ (L : List α),
    (∀ x ∈ L, f x ≤ g x) → listSumI (L.map f) ≤ listSumI (L.map g)
  | [], _ => Int.le_refl 0
  | x :: xs, h => by
    simp only [List.map_cons, listSumI_cons]
    have h1 := h x List.mem_cons_self
    have h2 := listSumI_map_le f g xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

private theorem listSumI_map_congr {α : Type} (f g : α → Int) : ∀ (L : List α),
    (∀ x ∈ L, f x = g x) → listSumI (L.map f) = listSumI (L.map g)
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, listSumI_cons]
    rw [h x List.mem_cons_self, listSumI_map_congr f g xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem listSumI_map_zero {α : Type} : ∀ (L : List α),
    listSumI (L.map fun _ => (0 : Int)) = 0
  | [] => rfl
  | _ :: xs => by simp [listSumI_cons, listSumI_map_zero xs]

private theorem listSumI_map_add {α : Type} (f g : α → Int) : ∀ (L : List α),
    listSumI (L.map fun x => f x + g x) = listSumI (L.map f) + listSumI (L.map g)
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, listSumI_cons, listSumI_map_add f g xs]
    omega

private theorem listSumI_map_mul_left {α : Type} (c : Int) (f : α → Int) : ∀ (L : List α),
    listSumI (L.map fun x => c * f x) = c * listSumI (L.map f)
  | [] => by simp [listSumI]
  | x :: xs => by
    simp only [List.map_cons, listSumI_cons, listSumI_map_mul_left c f xs, Int.mul_add]

private theorem listSumI_indicator_nodup {α : Type} [DecidableEq α] (c : Int) (a : α) :
    ∀ (L : List α), L.Nodup →
      listSumI (L.map fun x => if a = x then c else 0) = if a ∈ L then c else 0
  | [], _ => by simp [listSumI]
  | x :: xs, hnd => by
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, listSumI_cons, listSumI_indicator_nodup c a xs hxs]
    by_cases hax : a = x
    · subst hax; simp [hx]
    · simp [hax]

private theorem listSumI_indicator_mem {α : Type} (p : α → Bool) (c : Int) :
    ∀ (L : List α), listSumI (L.map fun x => if p x then c else 0) = c * ((L.filter p).length : Int)
  | [] => by simp [listSumI]
  | x :: xs => by
    simp only [List.map_cons, listSumI_cons, List.filter_cons, listSumI_indicator_mem p c xs]
    cases p x
    · simp
    · simp only [↓reduceIte, List.length_cons]; push_cast; grind

private theorem listSumI_sumI_swap {α : Type} (L : List α) (m : Nat) (F : α → Nat → Int) :
    listSumI (L.map fun x => sumI m (fun r => F x r)) =
      sumI m (fun r => listSumI (L.map fun x => F x r)) := by
  induction m with
  | zero => simp [sumI, listSumI_map_zero]
  | succ m ih =>
    simp only [sumI, listSumI_map_add, ih]

private theorem sumN_cast_eq_sumI (m : Nat) (f : Nat → Nat) :
    ((sumN m f : Nat) : Int) = sumI m (fun r => (f r : Int)) := by
  induction m with
  | zero => simp [sumN, sumI]
  | succ m ih => simp [sumN, sumI, ih]

/-! ## Section 1: Book Theorem 1.1 — Exact Additive Forest Decomposition -/

/-- Length-`L` consecutive run differences `P(i + L) - P(i)` for `0 ≤ i ≤ n - L`. -/
def lenDiffs (n : Nat) (P : Nat → Int) (L : Nat) : List Int :=
  (List.range (n + 1 - L)).map (fun i => P (i + L) - P i)

/-- Deduplicated length-`L` run differences `U_L := (lenDiffs n P L).eraseDups`. -/
def lenDiffsDedup (n : Nat) (P : Nat → Int) (L : Nat) : List Int :=
  (lenDiffs n P L).eraseDups

/-- Ordered intersection `A ∩ B` preserving `Nodup` of `A`. -/
def listInter (A B : List Int) : List Int :=
  A.filter (fun x => B.contains x)

/-- Total same-length collision count `∑_{L=1}^n (|lenDiffs n P L| - |U_L|)`. -/
def sameLenColl (n : Nat) (P : Nat → Int) : Nat :=
  sumN n (fun r => (lenDiffs n P (r + 1)).length - (lenDiffsDedup n P (r + 1)).length)

/-- Total step-2 cross-length overlap `∑_{L=1}^{n-2} |U_L ∩ U_{L+2}|`. -/
def crossStep2 (n : Nat) (P : Nat → Int) : Nat :=
  sumN (n - 2) (fun r => (listInter (lenDiffsDedup n P (r + 1)) (lenDiffsDedup n P (r + 3))).length)

/-- Odd-sum collisions `C_odd(S) = |allOddDiffs| - |allOddDiffs.eraseDups|`. -/
def oddColl (n : Nat) (S : Nat → Int) : Nat :=
  (allOddDiffs n S).length - (allOddDiffs n S).eraseDups.length

/-- Even-length same-length collisions. -/
def sameLenCollEven (n : Nat) (P : Nat → Int) : Nat :=
  sumN n (fun r => if (r + 1) % 2 = 0 then
    (lenDiffs n P (r + 1)).length - (lenDiffsDedup n P (r + 1)).length else 0)

/-- Odd-length same-length collisions. -/
def sameLenCollOdd (n : Nat) (P : Nat → Int) : Nat :=
  sumN n (fun r => if (r + 1) % 2 = 1 then
    (lenDiffs n P (r + 1)).length - (lenDiffsDedup n P (r + 1)).length else 0)

/-- Even-length step-2 cross-length overlaps (`L` even, `(L, L + 2)`). -/
def crossStep2Even (n : Nat) (P : Nat → Int) : Nat :=
  sumN (n - 2) (fun r => if (r + 1) % 2 = 0 then
    (listInter (lenDiffsDedup n P (r + 1)) (lenDiffsDedup n P (r + 3))).length else 0)

/-- Odd-length step-2 cross-length overlaps (`L` odd, `(L, L + 2)`). -/
def crossStep2Odd (n : Nat) (P : Nat → Int) : Nat :=
  sumN (n - 2) (fun r => if (r + 1) % 2 = 1 then
    (listInter (lenDiffsDedup n P (r + 1)) (lenDiffsDedup n P (r + 3))).length else 0)

theorem lenDiffs_length (n : Nat) (P : Nat → Int) (L : Nat) :
    (lenDiffs n P L).length = n + 1 - L := by
  simp [lenDiffs]

theorem sameLenColl_eq_sameLenCollZ (n : Nat) (P : Nat → Int) :
    sameLenColl n P = sameLenCollZ n P := by
  rw [← sumN_sameLenColl n P]
  unfold sameLenColl
  apply sumN_congr; intro r _
  have h1 : (lenDiffs n P (r + 1)).length = n - r := by
    rw [lenDiffs_length]; omega
  have h2 : (lenDiffsDedup n P (r + 1)).length = lenDiffCount n P (r + 1) := rfl
  rw [h1, h2]

theorem sameLenColl_oddPrefix_eq_permDrift (n : Nat) (π : Nat → Nat) :
    sameLenColl n (oddPrefix π) = sameLenCollZ n (permDrift2 n π) := by
  rw [sameLenColl_eq_sameLenCollZ]
  unfold sameLenCollZ sameLenCountZ
  congr 1
  apply sumN_congr; intro r _
  unfold lenDiffCount lenDiffList
  have hmap : ((List.range (n + 1 - (r + 1))).map (fun i => oddPrefix π (i + (r + 1)) - oddPrefix π i)) =
      (((List.range (n + 1 - (r + 1))).map (fun i => permDrift2 n π (i + (r + 1)) - permDrift2 n π i)).map
        (fun x => x + ((r + 1 : Nat) : Int) * ((n + 2 : Nat) : Int))) := by
    rw [List.map_map]
    apply List.map_congr_left; intro i _
    have h1 := oddPrefix_drift_eq n π (i + (r + 1))
    have h2 := oddPrefix_drift_eq n π i
    simp only [Function.comp]
    push_cast at h1 h2 ⊢; grind
  rw [hmap]
  exact E34TwoAxis.eraseDups_map_eq_of_inj (fun x => x + ((r + 1 : Nat) : Int) * ((n + 2 : Nat) : Int))
    _ (fun _ _ _ _ hxy => by omega)

/-- Exact multiset identity: `allDiffs n P` and `⋃_{L=1}^n lenDiffs n P L` have identical
    multiplicity `countP (· == s)` at every integer `s : Int`. -/
theorem allDiffs_countP_eq_sum_lenDiffs (n : Nat) (P : Nat → Int) (s : Int) :
    (allDiffs n P).countP (· == s) =
      sumN n (fun r => (lenDiffs n P (r + 1)).countP (· == s)) := by
  induction n with
  | zero => simp [allDiffs, sumN]
  | succ n ih =>
    -- LHS increment: flatMap over range (n + 1) adds P(n+1) - P(i) for i = 0 .. n
    have hLHS : (allDiffs (n + 1) P).countP (· == s) =
        (allDiffs n P).countP (· == s) +
          sumN (n + 1) (fun i => if P (n + 1) - P i == s then 1 else 0) := by
      unfold allDiffs
      rw [List.range_succ, List.flatMap_append, List.countP_append]
      have hlast : ((([n]).flatMap fun i =>
          (List.range (n + 1 - i)).map fun d => P (i + d + 1) - P i).countP (· == s)) =
          if P (n + 1) - P n == s then 1 else 0 := by
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hsub : n + 1 - n = 1 := by omega
        rw [hsub]
        simp [List.range_succ]
      have hprev : ∀ (K : List Nat), (∀ i ∈ K, i < n) →
          ((K.flatMap fun i => (List.range (n + 1 - i)).map fun d => P (i + d + 1) - P i).countP (· == s)) =
          ((K.flatMap fun i => (List.range (n - i)).map fun d => P (i + d + 1) - P i).countP (· == s)) +
          (K.map fun i => if P (n + 1) - P i == s then 1 else 0).sum := by
        intro K hK
        induction K with
        | nil => simp
        | cons a as iha =>
          have ha : a < n := hK a List.mem_cons_self
          have hsub : n + 1 - a = (n - a) + 1 := by omega
          simp only [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons]
          rw [hsub, List.range_succ, List.map_append, List.countP_append]
          have ha_end : a + (n - a) + 1 = n + 1 := by omega
          simp only [List.map_cons, List.map_nil, List.countP_cons, List.countP_nil, ha_end]
          rw [iha (fun y hy => hK y (List.mem_cons_of_mem a hy))]
          cases (P (n + 1) - P a == s) <;> simp <;> omega
      have hrange_sum : ∀ m (g : Nat → Nat), ((List.range m).map g).sum = sumN m g := by
        intro m g; induction m with
        | zero => simp [sumN]
        | succ m ihm => rw [List.range_succ, List.map_append, List.sum_append, ihm]; simp [sumN]
      rw [hprev (List.range n) (fun i hi => List.mem_range.mp hi), hrange_sum, hlast]
      simp only [sumN]
      omega
    -- RHS increment: sumN (n + 1) adds P(n+1) - P(n - r) for r = 0 .. n
    have hRHS : sumN (n + 1) (fun r => (lenDiffs (n + 1) P (r + 1)).countP (· == s)) =
        sumN n (fun r => (lenDiffs n P (r + 1)).countP (· == s)) +
          sumN (n + 1) (fun r => if P (n + 1) - P (n - r) == s then 1 else 0) := by
      have hlast : (lenDiffs (n + 1) P (n + 1)).countP (· == s) =
          if P (n + 1) - P (n - n) == s then 1 else 0 := by
        unfold lenDiffs
        have h1 : n + 1 + 1 - (n + 1) = 1 := by omega
        have h2 : n - n = 0 := by omega
        rw [h1, h2]
        simp [List.range_succ]
      have hprev : sumN n (fun r => (lenDiffs (n + 1) P (r + 1)).countP (· == s)) =
          sumN n (fun r => (lenDiffs n P (r + 1)).countP (· == s)) +
          sumN n (fun r => if P (n + 1) - P (n - r) == s then 1 else 0) := by
        rw [← sumN_add]
        apply sumN_congr; intro r hr
        unfold lenDiffs
        have hsub : n + 1 + 1 - (r + 1) = (n + 1 - (r + 1)) + 1 := by omega
        rw [hsub, List.range_succ, List.map_append, List.countP_append]
        simp only [List.map_cons, List.map_nil, List.countP_cons, List.countP_nil]
        have he : (n + 1 - (r + 1)) + (r + 1) = n + 1 := by omega
        have he2 : n + 1 - (r + 1) = n - r := by omega
        rw [he, he2]
        cases (P (n + 1) - P (n - r) == s) <;> simp
      simp only [sumN]
      rw [hprev, hlast]
      omega
    rw [hLHS, hRHS, ih]
    have hrev := sumN_reverse (n + 1) (fun i => if P (n + 1) - P i == s then 1 else 0)
    have hcon : sumN (n + 1) (fun r => if P (n + 1) - P (n + 1 - 1 - r) == s then 1 else 0) =
        sumN (n + 1) (fun r => if P (n + 1) - P (n - r) == s then 1 else 0) := by
      apply sumN_congr; intro r _; rfl
    rw [hcon] at hrev
    omega

theorem mem_lenDiffs_imp_mem_allDiffs (n : Nat) (P : Nat → Int) (r : Nat) (hr : r < n) (s : Int)
    (hs : s ∈ lenDiffs n P (r + 1)) : s ∈ allDiffs n P := by
  rw [countP_mem_iff_pos, allDiffs_countP_eq_sum_lenDiffs]
  have hpos : 0 < (lenDiffs n P (r + 1)).countP (· == s) := (countP_mem_iff_pos _ s).mp hs
  have hge : ∀ m, r < m → (lenDiffs n P (r + 1)).countP (· == s) ≤
      sumN m (fun t => (lenDiffs n P (t + 1)).countP (· == s)) := by
    intro m; induction m with
    | zero => intro h; omega
    | succ m ihm =>
      intro hlt; simp only [sumN]
      by_cases hrm : r = m
      · subst hrm; omega
      · have := ihm (by omega); omega
  have := hge n hr; omega

/-- **Path-Forest Lemma (`step2_edges_le_verts_sub_one`):**
    For EVERY `n : Nat` and EVERY boolean subset `f : Nat → Bool` of `{0, …, n - 1}`,
    the step-2 graph edges `E₂ = #{r < n - 2 : f r ∧ f (r + 2)}` and vertices
    `V = #{r < n : f r}` satisfy `E₂ + (if V = 0 then 0 else 1) ≤ V`. -/
theorem step2_edges_le_verts_sub_one (n : Nat) (f : Nat → Bool) :
    (if sumN n (fun r => if f r then 1 else 0) = 0 then 0 else 1) +
    sumN (n - 2) (fun r => if f r && f (r + 2) then 1 else 0) ≤
    sumN n (fun r => if f r then 1 else 0) := by
  induction n with
  | zero => simp [sumN]
  | succ k ih =>
    by_cases hk : k < 2
    · have h0 : k + 1 - 2 = 0 := by omega
      rw [h0]
      simp only [sumN, Nat.add_zero]
      by_cases hV : sumN k (fun r => if f r then 1 else 0) + (if f k = true then 1 else 0) = 0
      · simp [hV]
      · simp only [hV, ↓reduceIte]; omega
    · have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
      rw [hsub]
      simp only [sumN]
      have hk2 : k - 2 + 2 = k := by omega
      rw [hk2]
      by_cases hfk : f k = true
      · simp only [hfk, ↓reduceIte, Bool.and_true]
        by_cases hfk2 : f (k - 2) = true
        · simp only [hfk2, ↓reduceIte]
          have hpos : 0 < sumN k (fun r => if f r then 1 else 0) := by
            have hge : ∀ m, k - 2 < m → (if f (k - 2) = true then 1 else 0) ≤
                sumN m (fun r => if f r then 1 else 0) := by
              intro m; induction m with
              | zero => intro h; omega
              | succ m ihm =>
                intro hlt; simp only [sumN]
                by_cases hm : k - 2 = m
                · subst hm; omega
                · have := ihm (by omega); omega
            have := hge k (by omega)
            rw [hfk2] at this; simp at this; omega
          have hVne1 : sumN k (fun r => if f r then 1 else 0) ≠ 0 := by omega
          have hVne2 : sumN k (fun r => if f r then 1 else 0) + 1 ≠ 0 := by omega
          simp only [hVne1, ↓reduceIte] at ih
          simp only [hVne2, ↓reduceIte]
          omega
        · simp only [hfk2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have hVne : sumN k (fun r => if f r then 1 else 0) + 1 ≠ 0 := by omega
          simp only [hVne, ↓reduceIte]
          by_cases hV0 : sumN k (fun r => if f r then 1 else 0) = 0
          · simp only [hV0, ↓reduceIte] at ih; omega
          · simp only [hV0, ↓reduceIte] at ih; omega
      · have hfkf : f k = false := by cases h : f k <;> simp_all
        simp only [hfkf, Bool.false_eq_true, ↓reduceIte, Bool.and_false, Nat.add_zero]
        exact ih

/-- **Book Theorem 1.1A (`totalColl_ge_sameLen_add_crossStep2`, Exact Additive Forest Decomposition):**
    For EVERY `n : Nat` and EVERY `P : Nat → Int` (in particular every strictly increasing prefix
    sequence `P` and every `oddPrefix π`), with sharp constant `1` and ZERO multiplicity loss:
      `sameLenColl n P + crossStep2 n P ≤ totalColl n P`. -/
theorem totalColl_ge_sameLen_add_crossStep2 (n : Nat) (P : Nat → Int) :
    sameLenColl n P + crossStep2 n P ≤ totalColl n P := by
  let D : List Int := (allDiffs n P).eraseDups
  have hD_nd : D.Nodup := E34TwoAxis.eraseDups_nodup (allDiffs n P)
  have hD_cov_all : ∀ x ∈ allDiffs n P, x ∈ D := fun x hx => (E34TwoAxis.mem_eraseDups_iff _ x).mpr hx
  have hD_cov_len : ∀ r, r < n → ∀ x ∈ lenDiffs n P (r + 1), x ∈ D := fun r hr x hx =>
    hD_cov_all x (mem_lenDiffs_imp_mem_allDiffs n P r hr x hx)
  -- Express totalColl as sum over D
  have hTot : totalColl n P = (D.map fun s => (allDiffs n P).countP (· == s) - 1).sum := by
    unfold totalColl
    rw [list_coll_eq_sum_excess D (allDiffs n P) hD_nd hD_cov_all]
    congr 1; apply List.map_congr_left; intro s hs
    have hc : (allDiffs n P).eraseDups.contains s = true := (contains_eq_true_iff_mem D s).mpr hs
    rw [hc]; rfl
  -- Express sameLenColl as sum over D
  have hSame : sameLenColl n P =
      (D.map fun s => sumN n (fun r => (lenDiffs n P (r + 1)).countP (· == s) -
        (if (lenDiffsDedup n P (r + 1)).contains s then 1 else 0))).sum := by
    unfold sameLenColl
    rw [← sum_sumN_swap]
    apply sumN_congr; intro r hr
    exact list_coll_eq_sum_excess D (lenDiffs n P (r + 1)) hD_nd (hD_cov_len r hr)
  -- Express crossStep2 as sum over D
  have hCross : crossStep2 n P =
      (D.map fun s => sumN (n - 2) (fun r =>
        if (lenDiffsDedup n P (r + 1)).contains s && (lenDiffsDedup n P (r + 3)).contains s
        then 1 else 0)).sum := by
    unfold crossStep2
    rw [← sum_sumN_swap]
    apply sumN_congr; intro r hr
    let A := lenDiffsDedup n P (r + 1)
    let B := lenDiffsDedup n P (r + 3)
    have hndI : (listInter A B).Nodup :=
      nodup_filter_local _ A (E34TwoAxis.eraseDups_nodup _)
    have hsubI : ∀ x ∈ listInter A B, x ∈ D := fun x hx =>
      hD_cov_len r (by omega) x ((E34TwoAxis.mem_eraseDups_iff _ x).mp (List.mem_filter.mp hx).1)
    rw [← sum_indicator_nodup_subset D (listInter A B) hD_nd hndI hsubI]
    congr 1; apply List.map_congr_left; intro s _
    have hiff : (listInter A B).contains s = (A.contains s && B.contains s) := by
      cases hc : (listInter A B).contains s
      · cases hA : A.contains s
        · simp
        · cases hB : B.contains s
          · simp
          · exfalso
            have hmA : s ∈ A := (contains_eq_true_iff_mem A s).mp hA
            have hmI : s ∈ listInter A B := List.mem_filter.mpr ⟨hmA, hB⟩
            have hc' : (listInter A B).contains s = true := (contains_eq_true_iff_mem _ s).mpr hmI
            rw [hc] at hc'; exact Bool.false_ne_true hc'
      · have hmI : s ∈ listInter A B := (contains_eq_true_iff_mem _ s).mp hc
        have ⟨hmA, hB⟩ := List.mem_filter.mp hmI
        have hA : A.contains s = true := (contains_eq_true_iff_mem A s).mpr hmA
        rw [hA, hB]; rfl
    rw [hiff]
  rw [hTot, hSame, hCross, ← list_sum_map_add_local]
  apply list_sum_map_le_local; intro s hs
  let f : Nat → Bool := fun r => (lenDiffsDedup n P (r + 1)).contains s
  have hM : (allDiffs n P).countP (· == s) =
      sumN n (fun r => (lenDiffs n P (r + 1)).countP (· == s)) :=
    allDiffs_countP_eq_sum_lenDiffs n P s
  have hMpos : 1 ≤ (allDiffs n P).countP (· == s) := by
    have hmem : s ∈ allDiffs n P := (E34TwoAxis.mem_eraseDups_iff _ s).mp hs
    have := (countP_mem_iff_pos (allDiffs n P) s).mp hmem; omega
  have hsplit : sumN n (fun r => (lenDiffs n P (r + 1)).countP (· == s) - (if f r then 1 else 0)) +
      sumN n (fun r => if f r then 1 else 0) = (allDiffs n P).countP (· == s) := by
    rw [← sumN_add, hM]
    apply sumN_congr; intro r _
    cases hc : f r
    · simp
    · have hmem : s ∈ lenDiffs n P (r + 1) :=
        (E34TwoAxis.mem_eraseDups_iff _ s).mp ((contains_eq_true_iff_mem _ s).mp hc)
      have hpos := (countP_mem_iff_pos _ s).mp hmem
      simp; omega
  have hVpos : sumN n (fun r => if f r then 1 else 0) ≠ 0 := by
    intro hV0
    have hall0 : ∀ r, r < n → (lenDiffs n P (r + 1)).countP (· == s) = 0 := by
      intro r hr
      have hfr : f r = false := by
        cases hc : f r
        · rfl
        · exfalso
          have hge : ∀ m, r < m → (if f r then 1 else 0) ≤ sumN m (fun t => if f t then 1 else 0) := by
            intro m; induction m with
            | zero => intro h; omega
            | succ m ihm =>
              intro hlt; simp only [sumN]
              by_cases hrm : r = m
              · subst hrm; omega
              · have := ihm (by omega); omega
          have := hge n hr; rw [hc, hV0] at this; simp at this
      by_cases h0 : (lenDiffs n P (r + 1)).countP (· == s) = 0
      · exact h0
      · exfalso
        have hmem := (countP_mem_iff_pos (lenDiffs n P (r + 1)) s).mpr (by omega)
        have hmem2 : s ∈ lenDiffsDedup n P (r + 1) := (E34TwoAxis.mem_eraseDups_iff _ s).mpr hmem
        have hc' : (lenDiffsDedup n P (r + 1)).contains s = true := (contains_eq_true_iff_mem _ s).mpr hmem2
        dsimp only [f] at hfr; rw [hfr] at hc'; exact Bool.false_ne_true hc'
    have hsum0 : sumN n (fun r => (lenDiffs n P (r + 1)).countP (· == s)) = 0 := by
      rw [sumN_congr n _ _ hall0, sumN_zero]
    omega
  have hforest := step2_edges_le_verts_sub_one n f
  simp only [hVpos, ↓reduceIte] at hforest
  have hcongr_edge : sumN (n - 2) (fun r =>
      if (lenDiffsDedup n P (r + 1)).contains s && (lenDiffsDedup n P (r + 3)).contains s
      then 1 else 0) =
      sumN (n - 2) (fun r => if f r && f (r + 2) then 1 else 0) := rfl
  rw [hcongr_edge]
  dsimp only [f] at hsplit hforest ⊢
  omega

private theorem oddPrefix_diff_mod2 (π : Nat → Nat) (i L : Nat) :
    (oddPrefix π (i + L) - oddPrefix π i) % 2 = ((L % 2 : Nat) : Int) := by
  rw [oddPrefix_eq, oddPrefix_eq]
  omega

private theorem lenDiffs_oddPrefix_mod2 (n L : Nat) (π : Nat → Nat) (s : Int)
    (hs : s ∈ lenDiffs n (oddPrefix π) L) : s % 2 = ((L % 2 : Nat) : Int) := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
  exact oddPrefix_diff_mod2 π i L

/-- **Book Theorem 1.1B (`totalColl_even_odd_forest`, Parity-Split Forest Decomposition for `oddPrefix π`):**
    Because `oddPrefix π (i + L) - oddPrefix π i ≡ L (mod 2)`, `allDiffs n (oddPrefix π)` splits
    cleanly into even-sum collisions (`collMod 2`) and odd-sum collisions (`oddColl`), with:
    1. `collMod 2 n (oddPrefix π) + oddColl n (oddPrefix π) = totalColl n (oddPrefix π)`,
    2. `sameLenCollEven n (oddPrefix π) + crossStep2Even n (oddPrefix π) ≤ collMod 2 n (oddPrefix π)`,
    3. `sameLenCollOdd n (oddPrefix π) + crossStep2Odd n (oddPrefix π) ≤ oddColl n (oddPrefix π)`,
    4. `sameLenCollEven + sameLenCollOdd = sameLenColl` and `crossStep2Even + crossStep2Odd = crossStep2`. -/
theorem totalColl_even_odd_forest (n : Nat) (π : Nat → Nat) :
    collMod 2 n (oddPrefix π) + oddColl n (oddPrefix π) = totalColl n (oddPrefix π) ∧
    sameLenCollEven n (oddPrefix π) + crossStep2Even n (oddPrefix π) ≤ collMod 2 n (oddPrefix π) ∧
    sameLenCollOdd n (oddPrefix π) + crossStep2Odd n (oddPrefix π) ≤ oddColl n (oddPrefix π) ∧
    sameLenCollEven n (oddPrefix π) + sameLenCollOdd n (oddPrefix π) = sameLenColl n (oddPrefix π) ∧
    crossStep2Even n (oddPrefix π) + crossStep2Odd n (oddPrefix π) = crossStep2 n (oddPrefix π) := by
  let P := oddPrefix π
  let Lall := allDiffs n P
  let Leven := allDiffsMod 2 n P
  let Lodd := allOddDiffs n P
  -- 1. Exact parity partition of allDiffs into Leven and Lodd
  have hlen_part : Leven.length + Lodd.length = Lall.length := by
    have hgo : ∀ (K : List Int),
        (K.filter fun d => d % ((2 : Nat) : Int) == 0).length +
        (K.filter fun d => decide (d % 2 = 1)).length = K.length := by
      intro K; induction K with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filter_cons, List.length_cons]
        by_cases h0 : x % 2 = 0
        · have h1 : ¬ (x % 2 = 1) := by omega
          have hb : (x % ((2 : Nat) : Int) == 0) = true := by simp [h0]
          rw [hb]; simp only [↓reduceIte, h1, decide_false, Bool.false_eq_true, List.length_cons]; omega
        · have h1 : x % 2 = 1 := by omega
          have hb : (x % ((2 : Nat) : Int) == 0) = false := by simp [h0]
          rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, h1, decide_true, List.length_cons]; omega
    exact hgo Lall
  have hed_part : Leven.eraseDups.length + Lodd.eraseDups.length = Lall.eraseDups.length := by
    let D := Lall.eraseDups
    have hD_nd : D.Nodup := E34TwoAxis.eraseDups_nodup Lall
    have hsubE : ∀ x ∈ Leven.eraseDups, x ∈ D := fun x hx =>
      (E34TwoAxis.mem_eraseDups_iff _ x).mpr (List.mem_filter.mp ((E34TwoAxis.mem_eraseDups_iff _ x).mp hx)).1
    have hsubO : ∀ x ∈ Lodd.eraseDups, x ∈ D := fun x hx =>
      (E34TwoAxis.mem_eraseDups_iff _ x).mpr (List.mem_filter.mp ((E34TwoAxis.mem_eraseDups_iff _ x).mp hx)).1
    rw [← sum_indicator_nodup_subset D Leven.eraseDups hD_nd (E34TwoAxis.eraseDups_nodup _) hsubE,
        ← sum_indicator_nodup_subset D Lodd.eraseDups hD_nd (E34TwoAxis.eraseDups_nodup _) hsubO,
        ← list_sum_map_add_local]
    have h1 : (D.map fun d => (if Leven.eraseDups.contains d then 1 else 0) +
        (if Lodd.eraseDups.contains d then 1 else 0)).sum = (D.map fun _ => 1).sum := by
      congr 1; apply List.map_congr_left; intro d hd
      have hmem : d ∈ Lall := (E34TwoAxis.mem_eraseDups_iff _ d).mp hd
      by_cases h0 : d % 2 = 0
      · have hE : Leven.eraseDups.contains d = true := (contains_eq_true_iff_mem _ d).mpr
          ((E34TwoAxis.mem_eraseDups_iff _ d).mpr (List.mem_filter.mpr ⟨hmem, by simp [h0]⟩))
        have hO : Lodd.eraseDups.contains d = false := by
          cases hc : Lodd.eraseDups.contains d
          · rfl
          · exfalso
            have h1 := (List.mem_filter.mp ((E34TwoAxis.mem_eraseDups_iff _ d).mp
              ((contains_eq_true_iff_mem _ d).mp hc))).2
            simp only [decide_eq_true_eq] at h1; omega
        rw [hE, hO]; rfl
      · have h1 : d % 2 = 1 := by omega
        have hO : Lodd.eraseDups.contains d = true := (contains_eq_true_iff_mem _ d).mpr
          ((E34TwoAxis.mem_eraseDups_iff _ d).mpr (List.mem_filter.mpr ⟨hmem, by simp [h1]⟩))
        have hE : Leven.eraseDups.contains d = false := by
          cases hc : Leven.eraseDups.contains d
          · rfl
          · exfalso
            have h2 := (List.mem_filter.mp ((E34TwoAxis.mem_eraseDups_iff _ d).mp
              ((contains_eq_true_iff_mem _ d).mp hc))).2
            simp only [beq_iff_eq] at h2; omega
        rw [hE, hO]; rfl
    rw [h1, list_sum_map_const_local]; dsimp only [D]; omega
  have hleE : Leven.eraseDups.length ≤ Leven.length :=
    E34TwoAxis.nodup_length_le_of_subset _ _ (E34TwoAxis.eraseDups_nodup _)
      (fun x hx => (E34TwoAxis.mem_eraseDups_iff _ x).mp hx)
  have hleO : Lodd.eraseDups.length ≤ Lodd.length :=
    E34TwoAxis.nodup_length_le_of_subset _ _ (E34TwoAxis.eraseDups_nodup _)
      (fun x hx => (E34TwoAxis.mem_eraseDups_iff _ x).mp hx)
  have hSplitTot : collMod 2 n P + oddColl n P = totalColl n P := by
    unfold collMod oddColl totalColl
    dsimp only [Leven, Lodd, Lall] at hlen_part hed_part hleE hleO
    omega
  -- Helper: parity-restricted forest inequality for parity b ∈ {0, 1}
  have hParityForest : ∀ (b : Nat) (_hb : b < 2) (Lb : List Int),
      (∀ x, x ∈ Lb ↔ x ∈ Lall ∧ x % 2 = (b : Int)) →
      (∀ s, s % 2 = (b : Int) → Lb.countP (· == s) = Lall.countP (· == s)) →
      sumN n (fun r => if (r + 1) % 2 = b then
        (lenDiffs n P (r + 1)).length - (lenDiffsDedup n P (r + 1)).length else 0) +
      sumN (n - 2) (fun r => if (r + 1) % 2 = b then
        (listInter (lenDiffsDedup n P (r + 1)) (lenDiffsDedup n P (r + 3))).length else 0) ≤
      Lb.length - Lb.eraseDups.length := by
    intro b _hb Lb hLb_mem hLb_cnt
    let Db := Lb.eraseDups
    have hDb_nd : Db.Nodup := E34TwoAxis.eraseDups_nodup Lb
    have hDb_cov : ∀ x ∈ Lb, x ∈ Db := fun x hx => (E34TwoAxis.mem_eraseDups_iff _ x).mpr hx
    have hDb_cov_len : ∀ r, r < n → (r + 1) % 2 = b → ∀ x ∈ lenDiffs n P (r + 1), x ∈ Db := by
      intro r hr hpar x hx
      apply hDb_cov
      exact (hLb_mem x).mpr ⟨mem_lenDiffs_imp_mem_allDiffs n P r hr x hx,
        by rw [lenDiffs_oddPrefix_mod2 n (r + 1) π x hx, hpar]⟩
    have hTotb : Lb.length - Lb.eraseDups.length =
        (Db.map fun s => Lb.countP (· == s) - 1).sum := by
      rw [list_coll_eq_sum_excess Db Lb hDb_nd hDb_cov]
      congr 1; apply List.map_congr_left; intro s hs
      have hc : Lb.eraseDups.contains s = true := (contains_eq_true_iff_mem Db s).mpr hs
      rw [hc]; rfl
    have hSameb : sumN n (fun r => if (r + 1) % 2 = b then
          (lenDiffs n P (r + 1)).length - (lenDiffsDedup n P (r + 1)).length else 0) =
        (Db.map fun s => sumN n (fun r => if (r + 1) % 2 = b then
          (lenDiffs n P (r + 1)).countP (· == s) -
            (if (lenDiffsDedup n P (r + 1)).contains s then 1 else 0) else 0)).sum := by
      rw [← sum_sumN_swap]
      apply sumN_congr; intro r hr
      by_cases hpar : (r + 1) % 2 = b
      · simp only [hpar, ↓reduceIte]
        exact list_coll_eq_sum_excess Db (lenDiffs n P (r + 1)) hDb_nd (hDb_cov_len r hr hpar)
      · simp only [hpar, ↓reduceIte]
        rw [list_sum_map_const_local]; simp
    have hCrossb : sumN (n - 2) (fun r => if (r + 1) % 2 = b then
          (listInter (lenDiffsDedup n P (r + 1)) (lenDiffsDedup n P (r + 3))).length else 0) =
        (Db.map fun s => sumN (n - 2) (fun r => if (r + 1) % 2 = b then
          (if (lenDiffsDedup n P (r + 1)).contains s && (lenDiffsDedup n P (r + 3)).contains s
            then 1 else 0) else 0)).sum := by
      rw [← sum_sumN_swap]
      apply sumN_congr; intro r hr
      by_cases hpar : (r + 1) % 2 = b
      · simp only [hpar, ↓reduceIte]
        let A := lenDiffsDedup n P (r + 1)
        let B := lenDiffsDedup n P (r + 3)
        have hndI : (listInter A B).Nodup := nodup_filter_local _ A (E34TwoAxis.eraseDups_nodup _)
        have hsubI : ∀ x ∈ listInter A B, x ∈ Db := fun x hx =>
          hDb_cov_len r (by omega) hpar x ((E34TwoAxis.mem_eraseDups_iff _ x).mp (List.mem_filter.mp hx).1)
        rw [← sum_indicator_nodup_subset Db (listInter A B) hDb_nd hndI hsubI]
        congr 1; apply List.map_congr_left; intro s _
        have hiff : (listInter A B).contains s = (A.contains s && B.contains s) := by
          cases hc : (listInter A B).contains s
          · cases hA : A.contains s
            · simp
            · cases hB : B.contains s
              · simp
              · exfalso
                have hmA : s ∈ A := (contains_eq_true_iff_mem A s).mp hA
                have hmI : s ∈ listInter A B := List.mem_filter.mpr ⟨hmA, hB⟩
                have hc' := (contains_eq_true_iff_mem _ s).mpr hmI
                rw [hc] at hc'; exact Bool.false_ne_true hc'
          · have hmI : s ∈ listInter A B := (contains_eq_true_iff_mem _ s).mp hc
            have ⟨hmA, hB⟩ := List.mem_filter.mp hmI
            have hA := (contains_eq_true_iff_mem A s).mpr hmA
            rw [hA, hB]; rfl
        rw [hiff]
      · simp only [hpar, ↓reduceIte]
        rw [list_sum_map_const_local]; simp
    rw [hTotb, hSameb, hCrossb, ← list_sum_map_add_local]
    apply list_sum_map_le_local; intro s hs
    have hs_mem := (hLb_mem s).mp ((E34TwoAxis.mem_eraseDups_iff _ s).mp hs)
    have hs_par : s % 2 = (b : Int) := hs_mem.2
    have hcnt_eq : Lb.countP (· == s) = Lall.countP (· == s) := hLb_cnt s hs_par
    -- For any r with (r + 1) % 2 ≠ b, s ∉ lenDiffs n P (r + 1)!
    have hwrong_par : ∀ r, (r + 1) % 2 ≠ b →
        (lenDiffs n P (r + 1)).countP (· == s) = 0 ∧ (lenDiffsDedup n P (r + 1)).contains s = false := by
      intro r hne
      have hnot : s ∉ lenDiffs n P (r + 1) := by
        intro hm
        have hmod := lenDiffs_oddPrefix_mod2 n (r + 1) π s hm
        omega
      constructor
      · by_cases h0 : (lenDiffs n P (r + 1)).countP (· == s) = 0
        · exact h0
        · exact absurd ((countP_mem_iff_pos _ s).mpr (by omega)) hnot
      · cases hc : (lenDiffsDedup n P (r + 1)).contains s
        · rfl
        · exact absurd ((E34TwoAxis.mem_eraseDups_iff _ s).mp ((contains_eq_true_iff_mem _ s).mp hc)) hnot
    let f : Nat → Bool := fun r => (lenDiffsDedup n P (r + 1)).contains s
    have hS_eq : sumN n (fun r => if (r + 1) % 2 = b then
          (lenDiffs n P (r + 1)).countP (· == s) - (if f r then 1 else 0) else 0) =
        sumN n (fun r => (lenDiffs n P (r + 1)).countP (· == s) - (if f r then 1 else 0)) := by
      apply sumN_congr; intro r _
      by_cases hpar : (r + 1) % 2 = b
      · simp only [hpar, ↓reduceIte]
      · have ⟨h1, h2⟩ := hwrong_par r hpar
        simp only [hpar, ↓reduceIte, h1, f, h2, Bool.false_eq_true, Nat.sub_zero]
    have hC_eq : sumN (n - 2) (fun r => if (r + 1) % 2 = b then
          (if (lenDiffsDedup n P (r + 1)).contains s && (lenDiffsDedup n P (r + 3)).contains s
            then 1 else 0) else 0) =
        sumN (n - 2) (fun r => if f r && f (r + 2) then 1 else 0) := by
      apply sumN_congr; intro r _
      have e : r + 2 + 1 = r + 3 := by omega
      by_cases hpar : (r + 1) % 2 = b
      · simp only [hpar, ↓reduceIte, f, e]
      · have ⟨_, h2⟩ := hwrong_par r hpar
        simp only [hpar, ↓reduceIte, f, h2, Bool.false_and, Bool.false_eq_true]
    rw [hcnt_eq, hS_eq, hC_eq]
    have hM := allDiffs_countP_eq_sum_lenDiffs n P s
    have hMpos : 1 ≤ Lall.countP (· == s) := by
      have := (countP_mem_iff_pos Lall s).mp hs_mem.1; omega
    have hsplit : sumN n (fun r => (lenDiffs n P (r + 1)).countP (· == s) - (if f r then 1 else 0)) +
        sumN n (fun r => if f r then 1 else 0) = Lall.countP (· == s) := by
      rw [← sumN_add, hM]
      apply sumN_congr; intro r _
      cases hc : f r
      · simp
      · have hmem := (E34TwoAxis.mem_eraseDups_iff _ s).mp ((contains_eq_true_iff_mem _ s).mp hc)
        have hpos := (countP_mem_iff_pos _ s).mp hmem
        simp; omega
    have hVpos : sumN n (fun r => if f r then 1 else 0) ≠ 0 := by
      intro hV0
      have hall0 : ∀ r, r < n → (lenDiffs n P (r + 1)).countP (· == s) = 0 := by
        intro r hr
        have hfr : f r = false := by
          cases hc : f r
          · rfl
          · exfalso
            have hge : ∀ m, r < m → (if f r then 1 else 0) ≤ sumN m (fun t => if f t then 1 else 0) := by
              intro m; induction m with
              | zero => intro h; omega
              | succ m ihm =>
                intro hlt; simp only [sumN]
                by_cases hrm : r = m
                · subst hrm; omega
                · have := ihm (by omega); omega
            have := hge n hr; rw [hc, hV0] at this; simp at this
        by_cases h0 : (lenDiffs n P (r + 1)).countP (· == s) = 0
        · exact h0
        · exfalso
          have hmem := (countP_mem_iff_pos (lenDiffs n P (r + 1)) s).mpr (by omega)
          have hmem2 : s ∈ lenDiffsDedup n P (r + 1) := (E34TwoAxis.mem_eraseDups_iff _ s).mpr hmem
          have hc' : (lenDiffsDedup n P (r + 1)).contains s = true := (contains_eq_true_iff_mem _ s).mpr hmem2
          dsimp only [f] at hfr; rw [hfr] at hc'; exact Bool.false_ne_true hc'
      have hsum0 : sumN n (fun r => (lenDiffs n P (r + 1)).countP (· == s)) = 0 := by
        rw [sumN_congr n _ _ hall0, sumN_zero]
      dsimp only [Lall] at hMpos; omega
    have hforest := step2_edges_le_verts_sub_one n f
    simp only [hVpos, ↓reduceIte] at hforest
    omega
  have hFilterCnt : ∀ (p : Int → Bool) (K : List Int) (s : Int),
      p s = true → (K.filter p).countP (· == s) = K.countP (· == s) := by
    intro p K s hps; induction K with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons, List.countP_cons]
      by_cases hxs : x = s
      · subst hxs; simp [hps, ih]
      · have hbf : (x == s) = false := by
          cases hc : (x == s)
          · rfl
          · exact False.elim (hxs (beq_iff_eq.mp hc))
        cases p x <;> simp [hbf, ih]
  refine ⟨hSplitTot, ?_, ?_, ?_, ?_⟩
  · exact hParityForest 0 (by omega) Leven
      (fun x => by dsimp only [Leven, Lall, allDiffsMod]; simp)
      (fun s hs => hFilterCnt _ Lall s (by simp [hs]))
  · exact hParityForest 1 (by omega) Lodd
      (fun x => by dsimp only [Lodd, Lall, allOddDiffs]; simp)
      (fun s hs => hFilterCnt _ Lall s (by simp [hs]))
  · unfold sameLenCollEven sameLenCollOdd sameLenColl
    rw [← sumN_add]; apply sumN_congr; intro r _
    split <;> split <;> omega
  · unfold crossStep2Even crossStep2Odd crossStep2
    rw [← sumN_add]; apply sumN_congr; intro r _
    split <;> split <;> omega

/-! ## Section 2: Book Theorem 1.2 — Universal Mod-`2(n + 2)` Cross-Length Quotient-Moment Floor -/

/-- Modulus `M = 2 * (n + 2)` for centered `(L, L + 2)` step-2 division in `2v + 1`. -/
def crossMod (n : Nat) : Int :=
  2 * ((n + 2 : Nat) : Int)

/-- Centered Euclidean quotient `q_L(s) := (s - L * (n + 2)) / (2 * (n + 2))`. -/
def crossQuot (n L : Nat) (s : Int) : Int :=
  (s - (L : Int) * ((n + 2 : Nat) : Int)).ediv (crossMod n)

/-- Centered Euclidean remainder `r_L(s) := (s - L * (n + 2)) % (2 * (n + 2)) ∈ [0, 2(n+2))`. -/
def crossRem (n L : Nat) (s : Int) : Int :=
  (s - (L : Int) * ((n + 2 : Nat) : Int)).emod (crossMod n)

/-- Universal integer indicator polynomial `P(d) = 2 d² + d³ - d⁴`. -/
def quotPoly (d : Int) : Int :=
  2 * d ^ 2 + d ^ 3 - d ^ 4

theorem crossMod_pos (n : Nat) : 0 < crossMod n := by
  unfold crossMod; omega

theorem crossQuot_add_crossRem (n L : Nat) (s : Int) :
    crossMod n * crossQuot n L s + crossRem n L s = s - (L : Int) * ((n + 2 : Nat) : Int) ∧
    0 ≤ crossRem n L s ∧ crossRem n L s < crossMod n := by
  unfold crossQuot crossRem
  have hM : 0 < crossMod n := crossMod_pos n
  refine ⟨Int.mul_ediv_add_emod _ _, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hM⟩

/-- **Exact Centered Division Equivalence (`crossStep2_eq_iff_rem_quot`):**
    For EVERY `n, L : Nat` and EVERY `s₁, s₂ : Int`:
      `s₁ = s₂ ↔ r_L(s₁) = r_{L+2}(s₂) ∧ q_L(s₁) - q_{L+2}(s₂) = 1`. -/
theorem crossStep2_eq_iff_rem_quot (n L : Nat) (s1 s2 : Int) :
    s1 = s2 ↔ crossRem n L s1 = crossRem n (L + 2) s2 ∧
      crossQuot n L s1 - crossQuot n (L + 2) s2 = 1 := by
  have ⟨he1, hr1_lo, hr1_hi⟩ := crossQuot_add_crossRem n L s1
  have ⟨he2, hr2_lo, hr2_hi⟩ := crossQuot_add_crossRem n (L + 2) s2
  have hM : crossMod n = 2 * ((n + 2 : Nat) : Int) := rfl
  have hdiff : s1 - s2 = crossMod n * (crossQuot n L s1 - crossQuot n (L + 2) s2 - 1) +
      (crossRem n L s1 - crossRem n (L + 2) s2) := by
    push_cast at he1 he2 hM ⊢; grind
  constructor
  · intro heq
    have h0 : crossMod n * (crossQuot n L s1 - crossQuot n (L + 2) s2 - 1) +
        (crossRem n L s1 - crossRem n (L + 2) s2) = 0 := by omega
    have hq : crossQuot n L s1 - crossQuot n (L + 2) s2 - 1 = 0 := by
      by_cases hp : 1 ≤ crossQuot n L s1 - crossQuot n (L + 2) s2 - 1
      · have := Int.mul_le_mul_of_nonneg_left hp (by omega : 0 ≤ crossMod n); omega
      · by_cases hn : crossQuot n L s1 - crossQuot n (L + 2) s2 - 1 ≤ -1
        · have := Int.mul_le_mul_of_nonneg_left hn (by omega : 0 ≤ crossMod n); omega
        · omega
    rw [hq] at h0
    omega
  · rintro ⟨hr, hq⟩
    have : crossQuot n L s1 - crossQuot n (L + 2) s2 - 1 = 0 := by omega
    rw [this, hr] at hdiff
    omega

/-- **Universal Integer Polynomial Inequality (`quotPoly_le_indicator`):**
    For EVERY integer `d : Int`:
      `2 d² + d³ - d⁴ ≤ if d = 1 then 2 else 0`
    (with equality at `d ∈ {-1, 0, 1, 2}` and strict negativity for `d ≤ -2` or `d ≥ 3`). -/
theorem quotPoly_le_indicator (d : Int) :
    quotPoly d ≤ if d = 1 then 2 else 0 := by
  have hfac : quotPoly d = d ^ 2 * ((2 - d) * (1 + d)) := by
    unfold quotPoly; grind
  by_cases h1 : d = 1
  · subst h1; decide
  · simp only [h1, ↓reduceIte]
    rw [hfac]
    have hsq : 0 ≤ d ^ 2 := sq_nonneg d
    by_cases hge2 : 2 ≤ d
    · have hprod : (2 - d) * (1 + d) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      exact Int.mul_nonpos_of_nonneg_of_nonpos hsq hprod
    · by_cases hle : d ≤ -1
      · have hprod : (2 - d) * (1 + d) ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        exact Int.mul_nonpos_of_nonneg_of_nonpos hsq hprod
      · have h0 : d = 0 := by omega
        subst h0; decide

/-- Per-length matched-residue quotient-moment sum for `(L, L + 2)`:
    `∑_{s1 ∈ U_L} ∑_{s2 ∈ U_{L+2}, r_L(s1) = r_{L+2}(s2)} quotPoly (q_L(s1) - q_{L+2}(s2))`. -/
def crossStep2QuotPolyAt (n : Nat) (P : Nat → Int) (L : Nat) : Int :=
  listSumI ((lenDiffsDedup n P L).map fun s1 =>
    listSumI (((lenDiffsDedup n P (L + 2)).filter fun s2 =>
        decide (crossRem n L s1 = crossRem n (L + 2) s2)).map fun s2 =>
      quotPoly (crossQuot n L s1 - crossQuot n (L + 2) s2)))

/-- Total step-2 cross-length quotient-moment sum across `L = 1 .. n - 2`. -/
def crossStep2QuotPoly (n : Nat) (P : Nat → Int) : Int :=
  sumI (n - 2) (fun r => crossStep2QuotPolyAt n P (r + 1))

theorem crossStep2QuotPolyAt_le (n L : Nat) (P : Nat → Int) :
    crossStep2QuotPolyAt n P L ≤
      2 * ((listInter (lenDiffsDedup n P L) (lenDiffsDedup n P (L + 2))).length : Int) := by
  unfold crossStep2QuotPolyAt
  let UL := lenDiffsDedup n P L
  let UL2 := lenDiffsDedup n P (L + 2)
  have hnd2 : UL2.Nodup := E34TwoAxis.eraseDups_nodup _
  have h1 : listSumI (UL.map fun s1 =>
      listSumI ((UL2.filter fun s2 => decide (crossRem n L s1 = crossRem n (L + 2) s2)).map fun s2 =>
        quotPoly (crossQuot n L s1 - crossQuot n (L + 2) s2))) ≤
      listSumI (UL.map fun s1 => if UL2.contains s1 then (2 : Int) else 0) := by
    apply listSumI_map_le; intro s1 _
    let F := UL2.filter fun s2 => decide (crossRem n L s1 = crossRem n (L + 2) s2)
    have hndF : F.Nodup := nodup_filter_local _ UL2 hnd2
    have hleF : listSumI (F.map fun s2 => quotPoly (crossQuot n L s1 - crossQuot n (L + 2) s2)) ≤
        listSumI (F.map fun s2 => if s1 = s2 then (2 : Int) else 0) := by
      apply listSumI_map_le; intro s2 hs2
      have hrem : crossRem n L s1 = crossRem n (L + 2) s2 := by
        have := (List.mem_filter.mp hs2).2
        simp only [decide_eq_true_eq] at this; exact this
      have heq_iff : (s1 = s2) ↔ (crossQuot n L s1 - crossQuot n (L + 2) s2 = 1) := by
        rw [crossStep2_eq_iff_rem_quot n L s1 s2]
        exact ⟨fun h => h.2, fun h => ⟨hrem, h⟩⟩
      have hq := quotPoly_le_indicator (crossQuot n L s1 - crossQuot n (L + 2) s2)
      split
      · rename_i h12
        have hq1 : crossQuot n L s1 - crossQuot n (L + 2) s2 = 1 := heq_iff.mp h12
        rw [hq1] at hq ⊢; simp only [↓reduceIte] at hq; exact hq
      · rename_i h12
        have hq0 : crossQuot n L s1 - crossQuot n (L + 2) s2 ≠ 1 := fun h => h12 (heq_iff.mpr h)
        simp only [hq0, ↓reduceIte] at hq; exact hq
    rw [listSumI_indicator_nodup (2 : Int) s1 F hndF] at hleF
    have hmemF : s1 ∈ F ↔ UL2.contains s1 = true := by
      rw [contains_eq_true_iff_mem]
      constructor
      · intro hm; exact (List.mem_filter.mp hm).1
      · intro hm
        have hr : crossRem n L s1 = crossRem n (L + 2) s1 :=
          ((crossStep2_eq_iff_rem_quot n L s1 s1).mp rfl).1
        exact List.mem_filter.mpr ⟨hm, by simp [hr]⟩
    by_cases hc : UL2.contains s1 = true
    · have hm : s1 ∈ F := hmemF.mpr hc
      simp only [hc, ↓reduceIte]
      simp only [hm, ↓reduceIte] at hleF; exact hleF
    · have hm : s1 ∉ F := fun h => hc (hmemF.mp h)
      have hcf : UL2.contains s1 = false := by cases h : UL2.contains s1 <;> simp_all
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      simp only [hm, ↓reduceIte] at hleF; exact hleF
  have h2 : listSumI (UL.map fun s1 => if UL2.contains s1 then (2 : Int) else 0) =
      2 * ((listInter UL UL2).length : Int) := by
    unfold listInter
    exact listSumI_indicator_mem (fun s1 => UL2.contains s1) 2 UL
  exact Int.le_trans h1 (Int.le_of_eq h2)

/-- **Book Theorem 1.2A (`crossStep2_quotient_moment_floor`, Zero-`diam` Universal Floor):**
    For EVERY `n : Nat` and EVERY `P : Nat → Int`:
      `crossStep2QuotPoly n P ≤ 2 * (crossStep2 n P : Int)`. -/
theorem crossStep2_quotient_moment_floor (n : Nat) (P : Nat → Int) :
    crossStep2QuotPoly n P ≤ 2 * (crossStep2 n P : Int) := by
  unfold crossStep2QuotPoly crossStep2
  rw [sumN_cast_eq_sumI, ← sumI_mul_left]
  apply sumI_le; intro r _
  have e : r + 1 + 2 = r + 3 := by omega
  have h := crossStep2QuotPolyAt_le n (r + 1) P
  rw [e] at h; exact h

/-- **Book Theorem 1.2B (`odd_totalColl_sameLen_plus_quotient_poly`):**
    For EVERY `n : Nat` and EVERY `π : Nat → Nat` (ZERO `diam`, ZERO `primeAP`, ZERO `IsPerm`):
      `2 * sameLenColl n (oddPrefix π) + crossStep2QuotPoly n (oddPrefix π) ≤ 2 * totalColl n (oddPrefix π)`. -/
theorem odd_totalColl_sameLen_plus_quotient_poly (n : Nat) (π : Nat → Nat) :
    2 * (sameLenColl n (oddPrefix π) : Int) + crossStep2QuotPoly n (oddPrefix π) ≤
      2 * (totalColl n (oddPrefix π) : Int) := by
  have h1 := totalColl_ge_sameLen_add_crossStep2 n (oddPrefix π)
  have h2 := crossStep2_quotient_moment_floor n (oddPrefix π)
  omega

/-- Per-length quadratic-plus-linear matched-pair sum `∑_{r_L = r_{L+2}} (d² + d)`. -/
def crossStep2QuadLinearAt (n : Nat) (P : Nat → Int) (L : Nat) : Int :=
  listSumI ((lenDiffsDedup n P L).map fun s1 =>
    listSumI (((lenDiffsDedup n P (L + 2)).filter fun s2 =>
        decide (crossRem n L s1 = crossRem n (L + 2) s2)).map fun s2 =>
      let d := crossQuot n L s1 - crossQuot n (L + 2) s2
      d ^ 2 + d))

/-- Count `N_L^+(r)` of `s ∈ U_L` with `r_L(s) = r` and `q_L(s) = 0` (`0 ≤ w_L(s) < M`). -/
def posQuotCount (n : Nat) (P : Nat → Int) (L : Nat) (r : Int) : Nat :=
  ((lenDiffsDedup n P L).filter fun s =>
    decide (crossRem n L s = r ∧ crossQuot n L s = 0)).length

/-- Count `N_L^-(r)` of `s ∈ U_L` with `r_L(s) = r` and `q_L(s) = -1` (`-M < w_L(s) < 0`). -/
def negQuotCount (n : Nat) (P : Nat → Int) (L : Nat) (r : Int) : Nat :=
  ((lenDiffsDedup n P L).filter fun s =>
    decide (crossRem n L s = r ∧ crossQuot n L s = -1)).length

private theorem ediv_in_neg1_zero {w M : Int} (hM : 0 < M) (hlo : -M < w) (hhi : w < M) :
    w.ediv M = 0 ∨ w.ediv M = -1 := by
  have h := Int.mul_ediv_add_emod w M
  have hr_lo := Int.emod_nonneg w (by omega : M ≠ 0)
  have hr_hi := Int.emod_lt_of_pos w hM
  change M * w.ediv M + w.emod M = w at h
  change 0 ≤ w.emod M at hr_lo
  change w.emod M < M at hr_hi
  by_cases h0 : 0 ≤ w
  · left
    by_cases hp : 1 ≤ w.ediv M
    · have := Int.mul_le_mul_of_nonneg_left hp (by omega : 0 ≤ M); omega
    · by_cases hn : w.ediv M ≤ -1
      · have := Int.mul_le_mul_of_nonneg_left hn (by omega : 0 ≤ M); omega
      · omega
  · right
    by_cases hp : 0 ≤ w.ediv M
    · have := Int.mul_le_mul_of_nonneg_left hp (by omega : 0 ≤ M); omega
    · by_cases hn : w.ediv M ≤ -2
      · have := Int.mul_le_mul_of_nonneg_left hn (by omega : 0 ≤ M); omega
      · omega

/-- **Book Theorem 1.2C (`crossStep2_exact_of_diam_lt_M`, Sharp `diam(z) < 2(n + 2)` Exact Identity):**
    When the centered drift `z(k) := P(k) - k * (n + 2)` satisfies `diam(z) < M = 2 * (n + 2)`
    (doubling `SlidingBlockFejer`'s `H = n` wall!), for EVERY `1 ≤ L ≤ n - 2`:
    1. Every `s ∈ U_L` has `q_L(s) ∈ {-1, 0}` (and likewise for `U_{L+2}`),
    2. `2 * |U_L ∩ U_{L+2}| = ∑_{r_L = r_{L+2}} (d² + d) = ∑_{r_L = r_{L+2}} (2 d² + d³ - d⁴)`,
    3. `2 * |U_L ∩ U_{L+2}| = 2 * ∑_{r < 2(n+2)} N_L^+(r) * N_{L+2}^-(r)` (EXACT!),
    4. Summing over `L = 1 .. n - 2`: `2 * crossStep2 n P = crossStep2QuotPoly n P`. -/
theorem crossStep2_exact_of_diam_lt_M (n : Nat) (P : Nat → Int)
    (hDiam : ∀ i j, i ≤ n → j ≤ n →
      (P j - (j : Int) * ((n + 2 : Nat) : Int)) - (P i - (i : Int) * ((n + 2 : Nat) : Int)) <
        crossMod n) :
    (∀ L, 1 ≤ L → L ≤ n → ∀ s ∈ lenDiffsDedup n P L,
      crossQuot n L s = 0 ∨ crossQuot n L s = -1) ∧
    (∀ L, 1 ≤ L → L + 2 ≤ n →
      2 * ((listInter (lenDiffsDedup n P L) (lenDiffsDedup n P (L + 2))).length : Int) =
        crossStep2QuadLinearAt n P L ∧
      crossStep2QuadLinearAt n P L = crossStep2QuotPolyAt n P L ∧
      crossStep2QuadLinearAt n P L =
        2 * sumI (2 * (n + 2)) (fun r =>
          (posQuotCount n P L (r : Int) : Int) * (negQuotCount n P (L + 2) (r : Int) : Int))) ∧
    2 * (crossStep2 n P : Int) = crossStep2QuotPoly n P := by
  have hQ01 : ∀ L, 1 ≤ L → L ≤ n → ∀ s ∈ lenDiffsDedup n P L,
      crossQuot n L s = 0 ∨ crossQuot n L s = -1 := by
    intro L hL1 hLn s hs
    have hs' := (E34TwoAxis.mem_eraseDups_iff _ s).mp hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs'
    have hi' : i < n + 1 - L := List.mem_range.mp hi
    have hhi := hDiam i (i + L) (by omega) (by omega)
    have hlo := hDiam (i + L) i (by omega) (by omega)
    have hw : (P (i + L) - P i) - (L : Int) * ((n + 2 : Nat) : Int) =
        (P (i + L) - ((i + L : Nat) : Int) * ((n + 2 : Nat) : Int)) -
        (P i - (i : Int) * ((n + 2 : Nat) : Int)) := by
      push_cast; grind
    unfold crossQuot
    rw [hw]
    exact ediv_in_neg1_zero (crossMod_pos n) (by omega) hhi
  have hPerL : ∀ L, 1 ≤ L → L + 2 ≤ n →
      2 * ((listInter (lenDiffsDedup n P L) (lenDiffsDedup n P (L + 2))).length : Int) =
        crossStep2QuadLinearAt n P L ∧
      crossStep2QuadLinearAt n P L = crossStep2QuotPolyAt n P L ∧
      crossStep2QuadLinearAt n P L =
        2 * sumI (2 * (n + 2)) (fun r =>
          (posQuotCount n P L (r : Int) : Int) * (negQuotCount n P (L + 2) (r : Int) : Int)) := by
    intro L hL1 hL2n
    let UL := lenDiffsDedup n P L
    let UL2 := lenDiffsDedup n P (L + 2)
    have hnd2 : UL2.Nodup := E34TwoAxis.eraseDups_nodup _
    -- 1. 2 * |UL ∩ UL2| = crossStep2QuadLinearAt
    have hEq1 : 2 * ((listInter UL UL2).length : Int) = crossStep2QuadLinearAt n P L := by
      unfold crossStep2QuadLinearAt listInter
      rw [← listSumI_indicator_mem (fun s1 => UL2.contains s1) 2 UL]
      apply listSumI_map_congr; intro s1 hs1
      have hq1 := hQ01 L hL1 (by omega) s1 hs1
      let F := UL2.filter fun s2 => decide (crossRem n L s1 = crossRem n (L + 2) s2)
      have hndF : F.Nodup := nodup_filter_local _ UL2 hnd2
      have hpt : listSumI (F.map fun s2 => (crossQuot n L s1 - crossQuot n (L + 2) s2) ^ 2 +
            (crossQuot n L s1 - crossQuot n (L + 2) s2)) =
          listSumI (F.map fun s2 => if s1 = s2 then (2 : Int) else 0) := by
        apply listSumI_map_congr; intro s2 hs2
        have ⟨hs2_mem, hrem_b⟩ := List.mem_filter.mp hs2
        simp only [decide_eq_true_eq] at hrem_b
        have hq2 := hQ01 (L + 2) (by omega) hL2n s2 hs2_mem
        have heq_iff : (s1 = s2) ↔ (crossQuot n L s1 - crossQuot n (L + 2) s2 = 1) := by
          rw [crossStep2_eq_iff_rem_quot n L s1 s2]
          exact ⟨fun h => h.2, fun h => ⟨hrem_b, h⟩⟩
        rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2
        · have hne : s1 ≠ s2 := fun h => by have := heq_iff.mp h; omega
          rw [h1, h2]; simp [hne]
        · have heq : s1 = s2 := heq_iff.mpr (by omega)
          rw [h1, h2]; simp [heq]
        · have hne : s1 ≠ s2 := fun h => by have := heq_iff.mp h; omega
          rw [h1, h2]; simp [hne]
        · have hne : s1 ≠ s2 := fun h => by have := heq_iff.mp h; omega
          rw [h1, h2]; simp [hne]
      rw [hpt, listSumI_indicator_nodup (2 : Int) s1 F hndF]
      have hmemF : s1 ∈ F ↔ UL2.contains s1 = true := by
        rw [contains_eq_true_iff_mem]
        constructor
        · intro hm; exact (List.mem_filter.mp hm).1
        · intro hm
          have hr := ((crossStep2_eq_iff_rem_quot n L s1 s1).mp rfl).1
          exact List.mem_filter.mpr ⟨hm, by simp [hr]⟩
      by_cases hc : UL2.contains s1 = true
      · have hm : s1 ∈ F := hmemF.mpr hc
        rw [hc]; simp only [hm, ↓reduceIte]
      · have hm : s1 ∉ F := fun h => hc (hmemF.mp h)
        have hcf : UL2.contains s1 = false := by cases h : UL2.contains s1 <;> simp_all
        rw [hcf]; simp only [Bool.false_eq_true, hm, ↓reduceIte]
    -- 2. crossStep2QuadLinearAt = crossStep2QuotPolyAt
    have hEq2 : crossStep2QuadLinearAt n P L = crossStep2QuotPolyAt n P L := by
      unfold crossStep2QuadLinearAt crossStep2QuotPolyAt
      apply listSumI_map_congr; intro s1 hs1
      have hq1 := hQ01 L hL1 (by omega) s1 hs1
      apply listSumI_map_congr; intro s2 hs2
      have hq2 := hQ01 (L + 2) (by omega) hL2n s2 (List.mem_filter.mp hs2).1
      unfold quotPoly
      rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2 <;> simp [h1, h2]
    -- 3. crossStep2QuadLinearAt = 2 * ∑_{r < 2(n+2)} N_L^+(r) * N_{L+2}^-(r)
    have hEq3 : crossStep2QuadLinearAt n P L =
        2 * sumI (2 * (n + 2)) (fun r =>
          (posQuotCount n P L (r : Int) : Int) * (negQuotCount n P (L + 2) (r : Int) : Int)) := by
      unfold crossStep2QuadLinearAt
      -- Rewrite inner sum for each s1 ∈ UL as if q_L(s1) = 0 then 2 * N_{L+2}^-(r_L(s1)) else 0
      have hInner : ∀ s1 ∈ UL,
          listSumI ((UL2.filter fun s2 => decide (crossRem n L s1 = crossRem n (L + 2) s2)).map fun s2 =>
            (crossQuot n L s1 - crossQuot n (L + 2) s2) ^ 2 +
            (crossQuot n L s1 - crossQuot n (L + 2) s2)) =
          sumI (2 * (n + 2)) (fun r =>
            if crossRem n L s1 = (r : Int) ∧ crossQuot n L s1 = 0 then
              2 * (negQuotCount n P (L + 2) (r : Int) : Int)
            else 0) := by
        intro s1 hs1
        have hq1 := hQ01 L hL1 (by omega) s1 hs1
        have ⟨_, hr_lo, hr_hi⟩ := crossQuot_add_crossRem n L s1
        let r0 : Nat := (crossRem n L s1).toNat
        have hr0_lt : r0 < 2 * (n + 2) := by
          unfold crossMod at hr_hi; dsimp [r0]; omega
        have hr0_eq : (r0 : Int) = crossRem n L s1 := by dsimp [r0]; omega
        have hsum_r : sumI (2 * (n + 2)) (fun r =>
            if crossRem n L s1 = (r : Int) ∧ crossQuot n L s1 = 0 then
              2 * (negQuotCount n P (L + 2) (r : Int) : Int)
            else 0) =
            if crossQuot n L s1 = 0 then 2 * (negQuotCount n P (L + 2) (crossRem n L s1) : Int) else 0 := by
          have hcon : sumI (2 * (n + 2)) (fun r =>
              if crossRem n L s1 = (r : Int) ∧ crossQuot n L s1 = 0 then
                2 * (negQuotCount n P (L + 2) (r : Int) : Int)
              else 0) =
              sumI (2 * (n + 2)) (fun r =>
                if r = r0 then
                  (if crossQuot n L s1 = 0 then 2 * (negQuotCount n P (L + 2) (crossRem n L s1) : Int) else 0)
                else 0) := by
            apply sumI_congr; intro r _
            by_cases hrr : r = r0
            · subst hrr; simp [hr0_eq]
            · have hne : crossRem n L s1 ≠ (r : Int) := by omega
              simp [hrr, hne]
          rw [hcon, sumI_indicator_eq (2 * (n + 2)) r0 hr0_lt]
        rw [hsum_r]
        rcases hq1 with h1 | h1
        · simp only [h1, ↓reduceIte]
          let F := UL2.filter fun s2 => decide (crossRem n L s1 = crossRem n (L + 2) s2)
          have hpt : listSumI (F.map fun s2 => (0 - crossQuot n (L + 2) s2) ^ 2 + (0 - crossQuot n (L + 2) s2)) =
              listSumI (F.map fun s2 => if decide (crossQuot n (L + 2) s2 = -1) then (2 : Int) else 0) := by
            apply listSumI_map_congr; intro s2 hs2
            have hq2 := hQ01 (L + 2) (by omega) hL2n s2 (List.mem_filter.mp hs2).1
            rcases hq2 with h2 | h2 <;> simp [h2]
          rw [hpt, listSumI_indicator_mem]
          congr 1
          have hfilt : (F.filter fun s2 => decide (crossQuot n (L + 2) s2 = -1)) =
              UL2.filter fun s2 => decide (crossRem n (L + 2) s2 = crossRem n L s1 ∧
                crossQuot n (L + 2) s2 = -1) := by
            dsimp [F]
            rw [List.filter_filter]
            apply List.filter_congr; intro s2 _
            by_cases hr : crossRem n L s1 = crossRem n (L + 2) s2 <;>
            by_cases hq : crossQuot n (L + 2) s2 = -1 <;> simp_all [eq_comm]
          unfold negQuotCount; rw [hfilt]
        · simp only [h1, show (-1 : Int) ≠ 0 by omega, ↓reduceIte]
          have hpt : listSumI ((UL2.filter fun s2 => decide (crossRem n L s1 = crossRem n (L + 2) s2)).map fun s2 =>
              ((-1 : Int) - crossQuot n (L + 2) s2) ^ 2 + ((-1 : Int) - crossQuot n (L + 2) s2)) =
              listSumI ((UL2.filter fun s2 => decide (crossRem n L s1 = crossRem n (L + 2) s2)).map fun _ => (0 : Int)) := by
            apply listSumI_map_congr; intro s2 hs2
            have hq2 := hQ01 (L + 2) (by omega) hL2n s2 (List.mem_filter.mp hs2).1
            rcases hq2 with h2 | h2 <;> simp [h2]
          rw [hpt, listSumI_map_zero]
      rw [listSumI_map_congr _ _ UL hInner, listSumI_sumI_swap, ← sumI_mul_left]
      apply sumI_congr; intro r _
      have hcon : listSumI (UL.map fun s1 =>
          if crossRem n L s1 = (r : Int) ∧ crossQuot n L s1 = 0 then
            2 * (negQuotCount n P (L + 2) (r : Int) : Int) else 0) =
          listSumI (UL.map fun s1 =>
            if decide (crossRem n L s1 = (r : Int) ∧ crossQuot n L s1 = 0) then
              2 * (negQuotCount n P (L + 2) (r : Int) : Int) else 0) := by
        apply listSumI_map_congr; intro s1 _
        by_cases h : crossRem n L s1 = (r : Int) ∧ crossQuot n L s1 = 0 <;> simp [h]
      rw [hcon, listSumI_indicator_mem]
      unfold posQuotCount
      grind
    exact ⟨hEq1, hEq2, hEq3⟩
  refine ⟨hQ01, hPerL, ?_⟩
  unfold crossStep2 crossStep2QuotPoly
  rw [sumN_cast_eq_sumI, ← sumI_mul_left]
  apply sumI_congr; intro r hr
  have ⟨h1, h2, _⟩ := hPerL (r + 1) (by omega) (by omega)
  have e : r + 1 + 2 = r + 3 := by omega
  rw [e] at h1
  omega

/-! ### Book Theorem 1.2 Meta-Obstruction & Concrete Negative-Kurtosis Witnesses -/

/-- General affine prefix sums `P_{A, B}(k) = ∑_{i < k} (A * π(i) + B)` in `Int`. -/
def affinePrefix (A B : Nat) (π : Nat → Nat) (k : Nat) : Int :=
  ((rangeSum (affineSeq A B π) 0 k : Nat) : Int)

/-- General affine step-2 modulus `M_B = A * (n + 1) + 2 * B` (equals `2 * (n + 2)` at `(2, 1)`). -/
def affineMod (A B n : Nat) : Int :=
  (A : Int) * ((n + 1 : Nat) : Int) + 2 * (B : Int)

/-- Unshifted scaled affine quotient `(2 s - L * M_B) / (2 * M_B)`. -/
def affineCrossQuot (A B n L : Nat) (s : Int) : Int :=
  (2 * s - (L : Int) * affineMod A B n).ediv (2 * affineMod A B n)

/-- Unshifted scaled affine remainder `(2 s - L * M_B) % (2 * M_B)`. -/
def affineCrossRem (A B n L : Nat) (s : Int) : Int :=
  (2 * s - (L : Int) * affineMod A B n).emod (2 * affineMod A B n)

/-- Half-period centered affine quotient `(2 s - L * M_B + M_B) / (2 * M_B)`. -/
def affineCrossQuotCentered (A B n L : Nat) (s : Int) : Int :=
  (2 * s - (L : Int) * affineMod A B n + affineMod A B n).ediv (2 * affineMod A B n)

/-- Half-period centered affine remainder `(2 s - L * M_B + M_B) % (2 * M_B)`. -/
def affineCrossRemCentered (A B n L : Nat) (s : Int) : Int :=
  (2 * s - (L : Int) * affineMod A B n + affineMod A B n).emod (2 * affineMod A B n)

/-- Unshifted affine quotient-moment polynomial sum across `L = 1 .. n - 2`. -/
def affineCrossStep2QuotPoly (A B n : Nat) (π : Nat → Nat) : Int :=
  sumI (n - 2) (fun r =>
    let L := r + 1
    listSumI ((lenDiffsDedup n (affinePrefix A B π) L).map fun s1 =>
      listSumI (((lenDiffsDedup n (affinePrefix A B π) (L + 2)).filter fun s2 =>
          decide (affineCrossRem A B n L s1 = affineCrossRem A B n (L + 2) s2)).map fun s2 =>
        quotPoly (affineCrossQuot A B n L s1 - affineCrossQuot A B n (L + 2) s2))))

/-- Centered affine quotient-moment polynomial sum across `L = 1 .. n - 2`. -/
def affineCrossStep2QuotPolyCentered (A B n : Nat) (π : Nat → Nat) : Int :=
  sumI (n - 2) (fun r =>
    let L := r + 1
    listSumI ((lenDiffsDedup n (affinePrefix A B π) L).map fun s1 =>
      listSumI (((lenDiffsDedup n (affinePrefix A B π) (L + 2)).filter fun s2 =>
          decide (affineCrossRemCentered A B n L s1 = affineCrossRemCentered A B n (L + 2) s2)).map fun s2 =>
        quotPoly (affineCrossQuotCentered A B n L s1 - affineCrossQuotCentered A B n (L + 2) s2))))

theorem two_mul_affinePrefix_sub_mod (A B n : Nat) (π : Nat → Nat) (k : Nat) :
    2 * affinePrefix A B π k - (k : Int) * affineMod A B n = (A : Int) * permDrift2 n π k := by
  unfold affinePrefix affineMod permDrift2
  rw [E34TwoAxis.affine_rangeSum]
  push_cast; grind

/-- **Book Theorem 1.2D (`quotient_poly_vanishes_large_shift`, Meta-Obstruction Calibration):**
    For EVERY affine view `A * π + B` (`1 ≤ A`) with `M_B = A * (n + 1) + 2 * B > diam(A * permDrift2)`:
    1. Every length-`L` run sum `s ∈ U_L` has centered quotient `q_L^0(s) = 0` identically,
    2. Every unshifted residue-matched pair `(s₁, s₂)` (`r_L(s₁) = r_{L+2}(s₂)`) has `q_L(s₁) - q_{L+2}(s₂) = 0`,
    3. Both the unshifted and centered quotient-moment polynomial sums vanish identically (`= 0`),
    4. `crossStep2 n (affinePrefix A B π) = 0` (confirming large-shift affine separation!). -/
theorem quotient_poly_vanishes_large_shift (A B n : Nat) (hA : 1 ≤ A) (π : Nat → Nat)
    (hDiam : ∀ i j, i ≤ n → j ≤ n →
      (A : Int) * permDrift2 n π j - (A : Int) * permDrift2 n π i < affineMod A B n) :
    (∀ L, 1 ≤ L → L ≤ n → ∀ s ∈ lenDiffsDedup n (affinePrefix A B π) L,
      affineCrossQuotCentered A B n L s = 0) ∧
    (∀ L, 1 ≤ L → L + 2 ≤ n →
      ∀ s1 ∈ lenDiffsDedup n (affinePrefix A B π) L,
      ∀ s2 ∈ lenDiffsDedup n (affinePrefix A B π) (L + 2),
      affineCrossRem A B n L s1 = affineCrossRem A B n (L + 2) s2 →
      affineCrossQuot A B n L s1 - affineCrossQuot A B n (L + 2) s2 = 0) ∧
    affineCrossStep2QuotPolyCentered A B n π = 0 ∧
    affineCrossStep2QuotPoly A B n π = 0 ∧
    crossStep2 n (affinePrefix A B π) = 0 := by
  have hMB_pos : 0 < affineMod A B n := by
    unfold affineMod
    have : (1 : Int) ≤ (A : Int) * ((n + 1 : Nat) : Int) := by
      have h1 : 1 ≤ A * (n + 1) := Nat.mul_pos hA (Nat.succ_pos n)
      have := Int.ofNat_le.mpr h1; push_cast at this; exact this
    omega
  have hw_bnd : ∀ L, 1 ≤ L → L ≤ n → ∀ s ∈ lenDiffsDedup n (affinePrefix A B π) L,
      -affineMod A B n < 2 * s - (L : Int) * affineMod A B n ∧
      2 * s - (L : Int) * affineMod A B n < affineMod A B n := by
    intro L hL1 hLn s hs
    have hs' := (E34TwoAxis.mem_eraseDups_iff _ s).mp hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs'
    have hi' : i < n + 1 - L := List.mem_range.mp hi
    have hhi := hDiam i (i + L) (by omega) (by omega)
    have hlo := hDiam (i + L) i (by omega) (by omega)
    have h1 := two_mul_affinePrefix_sub_mod A B n π (i + L)
    have h2 := two_mul_affinePrefix_sub_mod A B n π i
    have hw : 2 * (affinePrefix A B π (i + L) - affinePrefix A B π i) - (L : Int) * affineMod A B n =
        (A : Int) * permDrift2 n π (i + L) - (A : Int) * permDrift2 n π i := by
      push_cast at h1 h2 ⊢; grind
    omega
  -- 1. Centered quotient = 0 identically
  have hQ0 : ∀ L, 1 ≤ L → L ≤ n → ∀ s ∈ lenDiffsDedup n (affinePrefix A B π) L,
      affineCrossQuotCentered A B n L s = 0 := by
    intro L hL1 hLn s hs
    have ⟨hlo, hhi⟩ := hw_bnd L hL1 hLn s hs
    unfold affineCrossQuotCentered
    have hd := Int.mul_ediv_add_emod (2 * s - (L : Int) * affineMod A B n + affineMod A B n) (2 * affineMod A B n)
    have hr1 := Int.emod_nonneg (2 * s - (L : Int) * affineMod A B n + affineMod A B n) (by omega : 2 * affineMod A B n ≠ 0)
    have hr2 := Int.emod_lt_of_pos (2 * s - (L : Int) * affineMod A B n + affineMod A B n) (by omega : 0 < 2 * affineMod A B n)
    change (2 * affineMod A B n) * (2 * s - (L : Int) * affineMod A B n + affineMod A B n).ediv (2 * affineMod A B n) +
      (2 * s - (L : Int) * affineMod A B n + affineMod A B n).emod (2 * affineMod A B n) =
      2 * s - (L : Int) * affineMod A B n + affineMod A B n at hd
    change 0 ≤ (2 * s - (L : Int) * affineMod A B n + affineMod A B n).emod (2 * affineMod A B n) at hr1
    change (2 * s - (L : Int) * affineMod A B n + affineMod A B n).emod (2 * affineMod A B n) < 2 * affineMod A B n at hr2
    by_cases hp : 1 ≤ (2 * s - (L : Int) * affineMod A B n + affineMod A B n).ediv (2 * affineMod A B n)
    · have := Int.mul_le_mul_of_nonneg_left hp (by omega : 0 ≤ 2 * affineMod A B n); omega
    · by_cases hn : (2 * s - (L : Int) * affineMod A B n + affineMod A B n).ediv (2 * affineMod A B n) ≤ -1
      · have := Int.mul_le_mul_of_nonneg_left hn (by omega : 0 ≤ 2 * affineMod A B n); omega
      · omega
  -- 2. Unshifted matched pairs have q1 - q2 = 0
  have hU_rem : ∀ L, 1 ≤ L → L ≤ n → ∀ s ∈ lenDiffsDedup n (affinePrefix A B π) L,
      (affineCrossQuot A B n L s = 0 ∧ affineCrossRem A B n L s < affineMod A B n) ∨
      (affineCrossQuot A B n L s = -1 ∧ affineMod A B n < affineCrossRem A B n L s) := by
    intro L hL1 hLn s hs
    have ⟨hlo, hhi⟩ := hw_bnd L hL1 hLn s hs
    have hq := ediv_in_neg1_zero (w := 2 * s - (L : Int) * affineMod A B n) (M := 2 * affineMod A B n)
      (by omega) (by omega) (by omega)
    have hd := Int.mul_ediv_add_emod (2 * s - (L : Int) * affineMod A B n) (2 * affineMod A B n)
    change (2 * affineMod A B n) * (2 * s - (L : Int) * affineMod A B n).ediv (2 * affineMod A B n) +
      (2 * s - (L : Int) * affineMod A B n).emod (2 * affineMod A B n) =
      2 * s - (L : Int) * affineMod A B n at hd
    unfold affineCrossQuot affineCrossRem
    rcases hq with h0 | hm1
    · left; refine ⟨h0, ?_⟩; rw [h0] at hd; omega
    · right; refine ⟨hm1, ?_⟩; rw [hm1] at hd; omega
  have hMatched0 : ∀ L, 1 ≤ L → L + 2 ≤ n →
      ∀ s1 ∈ lenDiffsDedup n (affinePrefix A B π) L,
      ∀ s2 ∈ lenDiffsDedup n (affinePrefix A B π) (L + 2),
      affineCrossRem A B n L s1 = affineCrossRem A B n (L + 2) s2 →
      affineCrossQuot A B n L s1 - affineCrossQuot A B n (L + 2) s2 = 0 := by
    intro L hL1 hL2n s1 hs1 s2 hs2 hrem
    rcases hU_rem L hL1 (by omega) s1 hs1 with ⟨hq1, hr1⟩ | ⟨hq1, hr1⟩ <;>
    rcases hU_rem (L + 2) (by omega) hL2n s2 hs2 with ⟨hq2, hr2⟩ | ⟨hq2, hr2⟩ <;>
    omega
  -- 3. Centered poly = 0
  have hPolyC : affineCrossStep2QuotPolyCentered A B n π = 0 := by
    unfold affineCrossStep2QuotPolyCentered
    have h0 : sumI (n - 2) (fun r =>
        let L := r + 1
        listSumI ((lenDiffsDedup n (affinePrefix A B π) L).map fun s1 =>
          listSumI (((lenDiffsDedup n (affinePrefix A B π) (L + 2)).filter fun s2 =>
              decide (affineCrossRemCentered A B n L s1 = affineCrossRemCentered A B n (L + 2) s2)).map fun s2 =>
            quotPoly (affineCrossQuotCentered A B n L s1 - affineCrossQuotCentered A B n (L + 2) s2)))) =
        sumI (n - 2) (fun _ => (0 : Int)) := by
      apply sumI_congr; intro r hr
      dsimp only
      have h1 : listSumI ((lenDiffsDedup n (affinePrefix A B π) (r + 1)).map fun s1 =>
          listSumI (((lenDiffsDedup n (affinePrefix A B π) (r + 1 + 2)).filter fun s2 =>
              decide (affineCrossRemCentered A B n (r + 1) s1 = affineCrossRemCentered A B n (r + 1 + 2) s2)).map fun s2 =>
            quotPoly (affineCrossQuotCentered A B n (r + 1) s1 - affineCrossQuotCentered A B n (r + 1 + 2) s2))) =
          listSumI ((lenDiffsDedup n (affinePrefix A B π) (r + 1)).map fun _ => (0 : Int)) := by
        apply listSumI_map_congr; intro s1 hs1
        have hq1 := hQ0 (r + 1) (by omega) (by omega) s1 hs1
        have h2 : listSumI (((lenDiffsDedup n (affinePrefix A B π) (r + 1 + 2)).filter fun s2 =>
              decide (affineCrossRemCentered A B n (r + 1) s1 = affineCrossRemCentered A B n (r + 1 + 2) s2)).map fun s2 =>
            quotPoly (affineCrossQuotCentered A B n (r + 1) s1 - affineCrossQuotCentered A B n (r + 1 + 2) s2)) =
            listSumI (((lenDiffsDedup n (affinePrefix A B π) (r + 1 + 2)).filter fun s2 =>
              decide (affineCrossRemCentered A B n (r + 1) s1 = affineCrossRemCentered A B n (r + 1 + 2) s2)).map fun _ => (0 : Int)) := by
          apply listSumI_map_congr; intro s2 hs2
          have hq2 := hQ0 (r + 1 + 2) (by omega) (by omega) s2 (List.mem_filter.mp hs2).1
          rw [hq1, hq2]; decide
        rw [h2, listSumI_map_zero]
      rw [h1, listSumI_map_zero]
    rw [h0, sumI_const]; simp
  -- 4. Unshifted poly = 0
  have hPolyU : affineCrossStep2QuotPoly A B n π = 0 := by
    unfold affineCrossStep2QuotPoly
    have h0 : sumI (n - 2) (fun r =>
        let L := r + 1
        listSumI ((lenDiffsDedup n (affinePrefix A B π) L).map fun s1 =>
          listSumI (((lenDiffsDedup n (affinePrefix A B π) (L + 2)).filter fun s2 =>
              decide (affineCrossRem A B n L s1 = affineCrossRem A B n (L + 2) s2)).map fun s2 =>
            quotPoly (affineCrossQuot A B n L s1 - affineCrossQuot A B n (L + 2) s2)))) =
        sumI (n - 2) (fun _ => (0 : Int)) := by
      apply sumI_congr; intro r hr
      dsimp only
      have h1 : listSumI ((lenDiffsDedup n (affinePrefix A B π) (r + 1)).map fun s1 =>
          listSumI (((lenDiffsDedup n (affinePrefix A B π) (r + 1 + 2)).filter fun s2 =>
              decide (affineCrossRem A B n (r + 1) s1 = affineCrossRem A B n (r + 1 + 2) s2)).map fun s2 =>
            quotPoly (affineCrossQuot A B n (r + 1) s1 - affineCrossQuot A B n (r + 1 + 2) s2))) =
          listSumI ((lenDiffsDedup n (affinePrefix A B π) (r + 1)).map fun _ => (0 : Int)) := by
        apply listSumI_map_congr; intro s1 hs1
        have h2 : listSumI (((lenDiffsDedup n (affinePrefix A B π) (r + 1 + 2)).filter fun s2 =>
              decide (affineCrossRem A B n (r + 1) s1 = affineCrossRem A B n (r + 1 + 2) s2)).map fun s2 =>
            quotPoly (affineCrossQuot A B n (r + 1) s1 - affineCrossQuot A B n (r + 1 + 2) s2)) =
            listSumI (((lenDiffsDedup n (affinePrefix A B π) (r + 1 + 2)).filter fun s2 =>
              decide (affineCrossRem A B n (r + 1) s1 = affineCrossRem A B n (r + 1 + 2) s2)).map fun _ => (0 : Int)) := by
          apply listSumI_map_congr; intro s2 hs2
          have ⟨hs2m, hrem⟩ := List.mem_filter.mp hs2
          simp only [decide_eq_true_eq] at hrem
          have hd0 := hMatched0 (r + 1) (by omega) (by omega) s1 hs1 s2 hs2m hrem
          rw [hd0]; decide
        rw [h2, listSumI_map_zero]
      rw [h1, listSumI_map_zero]
    rw [h0, sumI_const]; simp
  -- 5. crossStep2 = 0
  have hCross0 : crossStep2 n (affinePrefix A B π) = 0 := by
    unfold crossStep2
    have h0 : sumN (n - 2) (fun r =>
        (listInter (lenDiffsDedup n (affinePrefix A B π) (r + 1))
          (lenDiffsDedup n (affinePrefix A B π) (r + 3))).length) =
        sumN (n - 2) (fun _ => 0) := by
      apply sumN_congr; intro r hr
      have hempty : listInter (lenDiffsDedup n (affinePrefix A B π) (r + 1))
          (lenDiffsDedup n (affinePrefix A B π) (r + 3)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro s hs
        have ⟨hs1, hs2b⟩ := List.mem_filter.mp hs
        have hs2 : s ∈ lenDiffsDedup n (affinePrefix A B π) (r + 3) :=
          (contains_eq_true_iff_mem _ s).mp hs2b
        have ⟨_, hhi1⟩ := hw_bnd (r + 1) (by omega) (by omega) s hs1
        have ⟨hlo2, _⟩ := hw_bnd (r + 3) (by omega) (by omega) s hs2
        have hstep : ((r + 3 : Nat) : Int) * affineMod A B n =
            ((r + 1 : Nat) : Int) * affineMod A B n + 2 * affineMod A B n := by
          push_cast; grind
        omega
      rw [hempty]; rfl
    rw [h0, sumN_zero]
  exact ⟨hQ0, hMatched0, hPolyC, hPolyU, hCross0⟩

/-- **Explicit Negative-Kurtosis Polynomial Witness (`quotPoly_neg_witness`):**
    Whenever `d ≤ -2` or `3 ≤ d`, `quotPoly d = 2 d² + d³ - d⁴ < 0`, with concrete values
    `quotPoly (-2) = -16 < 0` and `quotPoly 3 = -36 < 0` (explaining why high-kurtosis /
    mesoscopic-drift sequences like Ruzsa/Singer and random permutations drive `quotPoly < 0`). -/
theorem quotPoly_neg_witness :
    quotPoly (-2) = -16 ∧ quotPoly (-2) < 0 ∧
    quotPoly 3 = -36 ∧ quotPoly 3 < 0 ∧
    ∀ d : Int, (d ≤ -2 ∨ 3 ≤ d) → quotPoly d < 0 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro d hd
  have hfac : quotPoly d = d ^ 2 * ((2 - d) * (1 + d)) := by unfold quotPoly; grind
  rw [hfac]
  rcases hd with hle | hge
  · have hsq : 0 < d ^ 2 := by
      have : 0 ≤ (-d - 2) * (-d + 2) := Int.mul_nonneg (by omega) (by omega)
      grind
    have hprod : (2 - d) * (1 + d) < 0 := Int.mul_neg_of_pos_of_neg (by omega) (by omega)
    exact Int.mul_neg_of_pos_of_neg hsq hprod
  · have hsq : 0 < d ^ 2 := by
      have : 0 ≤ (d - 3) * (d + 3) := Int.mul_nonneg (by omega) (by omega)
      grind
    have hprod : (2 - d) * (1 + d) < 0 := Int.mul_neg_of_neg_of_pos (by omega) (by omega)
    exact Int.mul_neg_of_pos_of_neg hsq hprod

/-- **Concrete Permutation High-Kurtosis Witness (`idPerm_neg_quotPoly_witness`):**
    On the identity permutation `idPerm k = k + 1`:
    1. At `n = 10`, `s₁ = 24 ∈ U₄` and `s₂ = 96 ∈ U₆` have matched mod-24 residues
       `r₄(24) = r₆(96) = 0`, quotient jump `d = q₄(24) - q₆(96) = -2`, and `quotPoly (-2) = -16 < 0`.
    2. At `n = 12`, the TOTAL quotient-moment sum is already strictly negative:
       `crossStep2QuotPoly 12 (oddPrefix (fun i => i + 1)) = -42 < 0`. -/
theorem idPerm_neg_quotPoly_witness :
    let idP : Nat → Nat := fun i => i + 1
    IsPerm 10 idP ∧
    (24 : Int) ∈ lenDiffsDedup 10 (oddPrefix idP) 4 ∧
    (96 : Int) ∈ lenDiffsDedup 10 (oddPrefix idP) 6 ∧
    crossRem 10 4 24 = crossRem 10 6 96 ∧
    crossQuot 10 4 24 - crossQuot 10 6 96 = -2 ∧
    quotPoly (crossQuot 10 4 24 - crossQuot 10 6 96) = -16 ∧
    IsPerm 12 idP ∧
    crossStep2QuotPoly 12 (oddPrefix idP) = -42 := by
  intro idP
  have hidPerm : ∀ m, IsPerm m idP := fun m =>
    ⟨fun i hi => ⟨by dsimp [idP]; omega, by dsimp [idP]; omega⟩,
     fun i j _ _ h => by dsimp [idP] at h; omega,
     fun v hv1 hvm => ⟨v - 1, by omega, by dsimp [idP]; omega⟩⟩
  refine ⟨hidPerm 10, ?_, ?_, by decide, by decide, by decide, hidPerm 12, ?_⟩
  · decide
  · decide
  · decide

/-! ## Section 3: Book Theorem 1.3 — 2×2 Cross-Length Transpose Involution & Parity-Coupled Floor -/

/-- The 2×2 cross-length transpose map on `(i, j, L)`:
    - if `i < j`, `(i, j, L) ↦ (i, i + L, j - i)`,
    - if `j + 2 < i`, `(i, j, L) ↦ (j + L + 2, j, i - j - 2)`. -/
def crossStep2Transpose (t : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let (i, j, L) := t
  if i < j then (i, i + L, j - i) else (j + L + 2, j, i - j - 2)

/-- **Book Theorem 1.3A (`cross_len_2x2_transpose`, 2×2 Cross-Length Transpose Identity & Involution):**
    For EVERY `P : Nat → Int`, `i j L : Nat` (`1 ≤ L`) with `(L, L + 2)` collision
    `P(i + L) - P(i) = P(j + L + 2) - P(j)`:
    1. Exact transpose identity: `P(j) - P(i) = P(j + L + 2) - P(i + L)`.
    2. If `i < j`: letting `K := j - i ≥ 1`, `P(i + K) - P(i) = P((i + L) + (K + 2)) - P(i + L)`.
    3. If `j + 2 < i`: letting `K := i - j - 2 ≥ 1`, `P((j + L + 2) + K) - P(j + L + 2) = P(j + (K + 2)) - P(j)`.
    4. If `P` is strictly increasing on `0 .. n` and `i + L ≤ n`, `j + L + 2 ≤ n`, then
       `i < j ∨ j + 2 < i` holds automatically (`i ∉ {j, j + 1, j + 2}`). -/
theorem cross_len_2x2_transpose (P : Nat → Int) (i j L : Nat) (_hL : 1 ≤ L)
    (hcoll : P (i + L) - P i = P (j + L + 2) - P j) :
    (P j - P i = P (j + L + 2) - P (i + L)) ∧
    (i < j → 1 ≤ j - i ∧ P (i + (j - i)) - P i = P ((i + L) + ((j - i) + 2)) - P (i + L)) ∧
    (j + 2 < i → 1 ≤ i - j - 2 ∧
      P ((j + L + 2) + (i - j - 2)) - P (j + L + 2) = P (j + ((i - j - 2) + 2)) - P j) := by
  refine ⟨by omega, ?_, ?_⟩
  · intro hij
    have e1 : i + (j - i) = j := by omega
    have e2 : (i + L) + ((j - i) + 2) = j + L + 2 := by omega
    rw [e1, e2]; exact ⟨by omega, by omega⟩
  · intro hji
    have e1 : (j + L + 2) + (i - j - 2) = i + L := by omega
    have e2 : j + ((i - j - 2) + 2) = i := by omega
    rw [e1, e2]; exact ⟨by omega, by omega⟩

theorem cross_len_2x2_strict_mono_excludes_diag (n : Nat) (P : Nat → Int)
    (hmono : ∀ a b, a < b → b ≤ n → P a < P b)
    (i j L : Nat) (hi : i + L ≤ n) (hj : j + L + 2 ≤ n)
    (hcoll : P (i + L) - P i = P (j + L + 2) - P j) :
    i < j ∨ j + 2 < i := by
  by_cases h1 : i < j
  · exact Or.inl h1
  · by_cases h2 : j + 2 < i
    · exact Or.inr h2
    · exfalso
      by_cases hij0 : i = j
      · subst hij0
        have := hmono (i + L) (i + L + 2) (by omega) hj; omega
      · by_cases hij1 : i = j + 1
        · subst hij1
          have ha := hmono j (j + 1) (by omega) (by omega)
          have hb := hmono (j + 1 + L) (j + L + 2) (by omega) hj
          omega
        · have hij2 : i = j + 2 := by omega
          subst hij2
          have he : j + 2 + L = j + L + 2 := by omega
          rw [he] at hcoll
          have ha := hmono j (j + 2) (by omega) (by omega)
          omega

theorem cross_len_2x2_transpose_involution (i j L : Nat) (hL : 1 ≤ L)
    (hvalid : i < j ∨ j + 2 < i) :
    crossStep2Transpose (crossStep2Transpose (i, j, L)) = (i, j, L) := by
  unfold crossStep2Transpose
  rcases hvalid with hij | hji
  · simp only [hij, ↓reduceIte]
    have hlt : i < i + L := by omega
    simp only [hlt, ↓reduceIte]
    have e1 : i + (j - i) = j := by omega
    have e2 : i + L - i = L := by omega
    rw [e1, e2]
  · have hnot : ¬ (i < j) := by omega
    simp only [hnot, ↓reduceIte]
    have hnot2 : ¬ (j + L + 2 < j) := by omega
    simp only [hnot2, ↓reduceIte]
    have e1 : j + (i - j - 2) + 2 = i := by omega
    have e2 : j + L + 2 - j - 2 = L := by omega
    rw [e1, e2]

private theorem pairSums_nodup_inj (A B : List Int) (hnd : (pairSums A B).Nodup)
    (a1 a2 b1 b2 : Int) (ha1 : a1 ∈ A) (ha2 : a2 ∈ A) (hb1 : b1 ∈ B) (hb2 : b2 ∈ B)
    (hsum : a1 + b1 = a2 + b2) : a1 = a2 ∧ b1 = b2 := by
  have ha_eq : a1 = a2 := by
    apply Classical.byContradiction; intro hne
    have hge2 : 2 ≤ (pairSums A B).countP (· == a1 + b1) := by
      unfold pairSums
      have hfm : ∀ (L : List Int), (L.flatMap fun a => B.map fun b => a + b).countP (· == a1 + b1) =
          (L.map fun a => (B.map fun b => a + b).countP (· == a1 + b1)).sum := by
        intro L; induction L with
        | nil => rfl
        | cons x xs ih => simp [List.flatMap_cons, List.countP_append, ih]
      rw [hfm]
      have hpos1 : 1 ≤ (B.map fun b => a1 + b).countP (· == a1 + b1) := by
        have hm : a1 + b1 ∈ B.map fun b => a1 + b := List.mem_map.mpr ⟨b1, hb1, rfl⟩
        have := (countP_mem_iff_pos _ (a1 + b1)).mp hm; omega
      have hpos2 : 1 ≤ (B.map fun b => a2 + b).countP (· == a1 + b1) := by
        have hm : a1 + b1 ∈ B.map fun b => a2 + b := List.mem_map.mpr ⟨b2, hb2, hsum.symm⟩
        have := (countP_mem_iff_pos _ (a1 + b1)).mp hm; omega
      have hmem_le : ∀ (K : List Int) (f : Int → Nat) (z : Int), z ∈ K → f z ≤ (K.map f).sum := by
        intro K f z hz; induction K with
        | nil => exact absurd hz List.not_mem_nil
        | cons y ys ihy =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hz with rfl | hzy
          · omega
          · have := ihy hzy; omega
      have htwo : ∀ (L : List Int) (f : Int → Nat),
          a1 ∈ L → a2 ∈ L → a1 ≠ a2 → f a1 + f a2 ≤ (L.map f).sum := by
        intro L f h1 h2 hne'
        induction L with
        | nil => exact absurd h1 List.not_mem_nil
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp h1 with rfl | h1'
          · rcases List.mem_cons.mp h2 with h2eq | h2'
            · exact absurd h2eq.symm hne'
            · have := hmem_le xs f a2 h2'; omega
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · have := hmem_le xs f a1 h1'; omega
            · have := ih h1' h2'; omega
      have := htwo A (fun a => (B.map fun b => a + b).countP (· == a1 + b1)) ha1 ha2 hne
      omega
    have hle1 : ∀ (K : List Int) (x : Int), K.Nodup → K.countP (· == x) ≤ 1 := by
      intro K x hK; induction K with
      | nil => simp
      | cons y ys ih =>
        have ⟨hy, hys⟩ := List.nodup_cons.mp hK
        simp only [List.countP_cons]
        by_cases hyx : y = x
        · subst hyx
          have h0 : ys.countP (· == y) = 0 := by
            by_cases h : ys.countP (· == y) = 0
            · exact h
            · exact absurd ((countP_mem_iff_pos ys y).mpr (by omega)) hy
          simp [h0]
        · have hbf : (y == x) = false := by
            cases hc : (y == x)
            · rfl
            · exact False.elim (hyx (beq_iff_eq.mp hc))
          rw [hbf]; simp [ih hys]
    have := hle1 (pairSums A B) (a1 + b1) hnd
    omega
  exact ⟨ha_eq, by omega⟩

/-- **Book Theorem 1.3B (`zero_odd_coll_forbids_opp_parity_crossStep2`):**
    Coupled directly with `OddParityEnergyAndAltPairs.zero_odd_coll_double_disjoint`:
    if `(allOddDiffs n (oddPrefix π)).Nodup` (ZERO odd-sum collisions in `2v + 1`), then
    NO opposite-index-parity even `(L, L + 2)` collision can exist! -/
theorem zero_odd_coll_forbids_opp_parity_crossStep2 (n : Nat) (π : Nat → Nat)
    (hodd_nd : (allOddDiffs n (oddPrefix π)).Nodup)
    (i j L : Nat) (hL : 1 ≤ L) (hLeven : L % 2 = 0)
    (hi : i + L ≤ n) (hj : j + L + 2 ≤ n) (hopp : i % 2 ≠ j % 2) :
    oddPrefix π (i + L) - oddPrefix π i ≠ oddPrefix π (j + L + 2) - oddPrefix π j := by
  intro hcoll
  have hdd := zero_odd_coll_double_disjoint n π hodd_nd
  dsimp only at hdd
  have hps_nd : (pairSums (evenOddPrefixes n π).1 (evenOddPrefixes n π).2).Nodup := hdd.2.1
  have hmemA : ∀ k, k ≤ n → k % 2 = 0 → oddPrefix π k ∈ (evenOddPrefixes n π).1 := by
    intro k hk hke
    unfold evenOddPrefixes; dsimp only
    exact List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hke]⟩, rfl⟩
  have hmemB : ∀ k, k ≤ n → k % 2 = 1 → oddPrefix π k ∈ (evenOddPrefixes n π).2 := by
    intro k hk hko
    unfold evenOddPrefixes; dsimp only
    exact List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hko]⟩, rfl⟩
  by_cases hi_even : i % 2 = 0
  · have hj_odd : j % 2 = 1 := by omega
    have h1 := pairSums_nodup_inj (evenOddPrefixes n π).1 (evenOddPrefixes n π).2 hps_nd
      (oddPrefix π (i + L)) (oddPrefix π i) (oddPrefix π j) (oddPrefix π (j + L + 2))
      (hmemA (i + L) hi (by omega)) (hmemA i (by omega) hi_even)
      (hmemB j (by omega) hj_odd) (hmemB (j + L + 2) hj (by omega))
      (by omega)
    have hlt := oddPrefix_strict_mono π i (i + L) (by omega)
    omega
  · have hi_odd : i % 2 = 1 := by omega
    have hj_even : j % 2 = 0 := by omega
    have h1 := pairSums_nodup_inj (evenOddPrefixes n π).1 (evenOddPrefixes n π).2 hps_nd
      (oddPrefix π j) (oddPrefix π (j + L + 2)) (oddPrefix π (i + L)) (oddPrefix π i)
      (hmemA j (by omega) hj_even) (hmemA (j + L + 2) hj (by omega))
      (hmemB (i + L) hi (by omega)) (hmemB i (by omega) hi_odd)
      (by omega)
    have hlt := oddPrefix_strict_mono π j (j + L + 2) (by omega)
    omega

/-- **Book Theorem 1.3C (`odd_crossStep2_bucket_forces_even_coll`):**
    Coupled directly with `OddParityEnergyAndAltPairs.two_by_two_odd_bucket_forces_even_coll`:
    for EVERY `n`, EVERY `π`, and EVERY odd sum `s > 0` (`s % 2 = 1`), letting
    `m := (allDiffs n (oddPrefix π)).countP (· == s)`,
    `k := #{1 ≤ L ≤ n : s ∈ U_L}`, and `c := #{1 ≤ L ≤ n - 2 : s ∈ U_L ∩ U_{L+2}}`:
    1. `m * (m - 2) ≤ 4 * collMod 2 n (oddPrefix π)`,
    2. `k ≤ m` and `k * (k - 2) ≤ 4 * collMod 2 n (oddPrefix π)`,
    3. If `1 ≤ m`, then `c + 1 ≤ k` and `(c + 1) * (c - 1) ≤ 4 * collMod 2 n (oddPrefix π)`. -/
theorem odd_crossStep2_bucket_forces_even_coll (n : Nat) (π : Nat → Nat) (s : Int)
    (hs : 0 < s) (hs_odd : s % 2 = 1) :
    let P := oddPrefix π
    let m := (allDiffs n P).countP (· == s)
    let k := sumN n (fun r => if (lenDiffsDedup n P (r + 1)).contains s then 1 else 0)
    let c := sumN (n - 2) (fun r =>
      if (lenDiffsDedup n P (r + 1)).contains s && (lenDiffsDedup n P (r + 3)).contains s
      then 1 else 0)
    m * (m - 2) ≤ 4 * collMod 2 n P ∧
    k ≤ m ∧
    k * (k - 2) ≤ 4 * collMod 2 n P ∧
    (1 ≤ m → c + 1 ≤ k ∧ (c + 1) * (c - 1) ≤ 4 * collMod 2 n P) := by
  intro P m k c
  have h2x2 := two_by_two_odd_bucket_forces_even_coll n P s hs hs_odd
    (fun i j hij _ => oddPrefix_strict_mono π i j hij)
  dsimp only at h2x2
  have hkm : k ≤ m := by
    dsimp only [k, m]
    rw [allDiffs_countP_eq_sum_lenDiffs n P s]
    apply sumN_le; intro r _
    cases hc : (lenDiffsDedup n P (r + 1)).contains s
    · simp
    · have hm := (E34TwoAxis.mem_eraseDups_iff _ s).mp ((contains_eq_true_iff_mem _ s).mp hc)
      have hpos := (countP_mem_iff_pos _ s).mp hm
      simp; omega
  have hkk : k * (k - 2) ≤ m * (m - 2) := Nat.mul_le_mul hkm (by omega)
  refine ⟨h2x2, hkm, Nat.le_trans hkk h2x2, ?_⟩
  intro hm1
  let f : Nat → Bool := fun r => (lenDiffsDedup n P (r + 1)).contains s
  have hkpos : k ≠ 0 := by
    intro hk0
    have hall0 : ∀ r, r < n → (lenDiffs n P (r + 1)).countP (· == s) = 0 := by
      intro r hr
      have hfr : f r = false := by
        cases hc : f r
        · rfl
        · exfalso
          have hge : ∀ t, r < t → (if f r then 1 else 0) ≤ sumN t (fun u => if f u then 1 else 0) := by
            intro t; induction t with
            | zero => intro h; omega
            | succ t iht =>
              intro hlt; simp only [sumN]
              by_cases hrt : r = t
              · subst hrt; omega
              · have := iht (by omega); omega
          have := hge n hr; rw [hc] at this; dsimp [k] at hk0; rw [hk0] at this; simp at this
      by_cases h0 : (lenDiffs n P (r + 1)).countP (· == s) = 0
      · exact h0
      · exfalso
        have hm : s ∈ lenDiffs n P (r + 1) := (countP_mem_iff_pos (lenDiffs n P (r + 1)) s).mpr (by omega)
        have hm2 : s ∈ lenDiffsDedup n P (r + 1) := (E34TwoAxis.mem_eraseDups_iff _ s).mpr hm
        have hc' : (lenDiffsDedup n P (r + 1)).contains s = true := (contains_eq_true_iff_mem _ s).mpr hm2
        dsimp only [f] at hfr; rw [hfr] at hc'; exact Bool.false_ne_true hc'
    have hsum0 : m = 0 := by
      dsimp only [m]; rw [allDiffs_countP_eq_sum_lenDiffs n P s, sumN_congr n _ _ hall0, sumN_zero]
    omega
  have hforest := step2_edges_le_verts_sub_one n f
  have hk_eq : sumN n (fun r => if f r then 1 else 0) = k := rfl
  have hc_eq : sumN (n - 2) (fun r => if f r && f (r + 2) then 1 else 0) = c := rfl
  rw [hk_eq, hc_eq] at hforest
  simp only [hkpos, ↓reduceIte] at hforest
  have hck : c + 1 ≤ k := by omega
  have hcc : (c + 1) * (c - 1) ≤ k * (k - 2) := by
    have : c - 1 = c + 1 - 2 := by omega
    rw [this]; exact Nat.mul_le_mul hck (by omega)
  exact ⟨hck, Nat.le_trans hcc (Nat.le_trans hkk h2x2)⟩

/-! ## Section 4: Book Theorem 1.4 — Unified 3-Regime `ODD-ALL` Dichotomy & `primeAP(p, d)` Dirichlet Analysis -/

theorem two_mul_distinctDiffCount_add_totalColl (n : Nat) (P : Nat → Int) :
    2 * distinctDiffCount n P + 2 * totalColl n P = n * n + n := by
  unfold distinctDiffCount totalColl
  have hlen := allDiffs_length n P
  have hed_le : (allDiffs n P).eraseDups.length ≤ (allDiffs n P).length :=
    E34TwoAxis.nodup_length_le_of_subset _ _ (E34TwoAxis.eraseDups_nodup _)
      (fun x hx => (E34TwoAxis.mem_eraseDups_iff _ x).mp hx)
  have htri : n * (n + 1) = n * n + n := by grind
  omega

/-- **Book Theorem 1.4A (`odd_three_regime_below_half`, Unified 3-Regime `ODD-ALL` Dichotomy):**
    Combines all three proved regimes directly on `distinctDiffCount n (oddPrefix π)` (which equals
    `affineDistinctCount 2 1 n π`):
    - **Regime I (`EpanechnikovAntiSidon`):** `L²`-drift variance below `(36/125)((s - r)/s)² n²`
      around ANY integer center `μ` (zero `diam` hypothesis!).
    - **Regime II (Book Theorem 1.2):** `2 * sameLenColl + crossStep2QuotPoly ≥ 2 * (p_poly / q_poly) * n²`
      (bounded-kurtosis matched-pair cross-length quotient polynomial floor!).
    - **Regime IIIa (`OddFlatShapeReduction`):** macroscopic non-flatness
      `∃ k ≤ n, q_flat * |permDrift2 n π k| ≥ p_flat * (n² + 2n)`.
    Yields BOTH the exact per-regime 3-way ceiling AND a single unified strictly-below-`1/2`
    ceiling with explicit positive margin `δ > 0` across ALL `n : Nat` (ZERO `n₀`!).
    (Honest scope note: Regime IIIb — mesoscopic `L⁴`-heavy drift `|z| ~ n^{3/2}` where random
    permutations and Ruzsa/Singer live — remains open, so unrestricted `BND-13` remains OPEN.) -/
theorem odd_three_regime_below_half
    (n r s p_poly q_poly p_flat q_flat : Nat)
    (hr : 1 ≤ r) (hrs : r < s)
    (hpp : 1 ≤ p_poly) (hpq_poly : 2 * p_poly < q_poly)
    (hpf : 0 < p_flat) (hpq_flat : 4 * p_flat ≤ q_flat)
    (π : Nat → Nat) (hperm : IsPerm n π)
    (hRegime :
      (∃ μ : Int, 125 * (s : Int) ^ 2 * sumI (n + 1) (fun k => (permDrift2 n π k - μ) ^ 2) ≤
        36 * ((s - r : Nat) : Int) ^ 2 * ((n + 1 : Nat) : Int) * (n : Int) ^ 2) ∨
      (2 * (p_poly : Int) * ((n * n : Nat) : Int) ≤
        (q_poly : Int) * (2 * (sameLenColl n (oddPrefix π) : Int) +
          crossStep2QuotPoly n (oddPrefix π))) ∨
      (∃ k, k ≤ n ∧ (p_flat : Int) * ((n * n + 2 * n : Nat) : Int) ≤
        (q_flat : Int) * (((permDrift2 n π k).natAbs : Nat) : Int))) :
    let S := distinctDiffCount n (oddPrefix π)
    let D := 24000 * s ^ 3 * q_poly * q_flat ^ 4
    let δ := min (r ^ 3 * q_poly * q_flat ^ 4)
      (min (24000 * s ^ 3 * p_poly * q_flat ^ 4) (4800 * s ^ 3 * q_poly * p_flat ^ 4))
    0 < δ ∧
    2 * δ < D ∧
    D * S ≤ (D / 2 - δ) * (n * n) +
      (31200 * s ^ 3 * q_poly * q_flat ^ 4 + 100000 * s ^ 6 * q_poly * q_flat ^ 4) * n +
      12000 * s ^ 3 * q_poly * q_flat ^ 4 ∧
    ((24000 * s ^ 3 * S ≤
        (12000 * s ^ 3 - r ^ 3) * (n * n) + (12000 * s ^ 3 + 100000 * s ^ 6) * n + 12000 * s ^ 3) ∨
     (2 * q_poly * S ≤ (q_poly - 2 * p_poly) * (n * n) + q_poly * n) ∨
     (10 * q_flat ^ 4 * S ≤ (5 * q_flat ^ 4 - 2 * p_flat ^ 4) * (n * n) + 13 * q_flat ^ 4 * n)) := by
  intro S D δ
  have hSeq : S = affineDistinctCount 2 1 n π := distinctDiffCount_oddPrefix_eq n π
  have hs_pos : 0 < s := by omega
  have hqp_pos : 0 < q_poly := by omega
  have hqf_pos : 0 < q_flat := by omega
  have hpow_pos : ∀ a k, 0 < a → 0 < a ^ k := fun a k ha => Nat.pow_pos ha
  have hr3_pos : 0 < r ^ 3 := hpow_pos r 3 (by omega)
  have hs3_pos : 0 < s ^ 3 := hpow_pos s 3 hs_pos
  have hpf4_pos : 0 < p_flat ^ 4 := hpow_pos p_flat 4 hpf
  have hqf4_pos : 0 < q_flat ^ 4 := hpow_pos q_flat 4 hqf_pos
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have h1 : 0 < r ^ 3 * q_poly * q_flat ^ 4 := Nat.mul_pos (Nat.mul_pos hr3_pos hqp_pos) hqf4_pos
    have h2 : 0 < 24000 * s ^ 3 * p_poly * q_flat ^ 4 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hs3_pos) hpp) hqf4_pos
    have h3 : 0 < 4800 * s ^ 3 * q_poly * p_flat ^ 4 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hs3_pos) hqp_pos) hpf4_pos
    omega
  have hr3_lt : r ^ 3 < s ^ 3 := by
    have h1 : r * r ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
    have h2 : r * r * r < s * s * s := by
      have : r * r * r < s * s * s := by
        have ha : r * r * r ≤ s * s * r := Nat.mul_le_mul_right r h1
        have hb : s * s * r < s * s * s := Nat.mul_lt_mul_of_pos_left hrs (Nat.mul_pos hs_pos hs_pos)
        omega
      exact this
    have e1 : r ^ 3 = r * r * r := by grind
    have e2 : s ^ 3 = s * s * s := by grind
    omega
  have hD_half : D / 2 = 12000 * s ^ 3 * q_poly * q_flat ^ 4 := by
    dsimp only [D]
    have : 24000 * s ^ 3 * q_poly * q_flat ^ 4 = 2 * (12000 * s ^ 3 * q_poly * q_flat ^ 4) := by grind
    rw [this]; omega
  have h2δ_lt : 2 * δ < D := by
    have hle1 : δ ≤ r ^ 3 * q_poly * q_flat ^ 4 := Nat.min_le_left _ _
    have h1 : 2 * (r ^ 3 * q_poly * q_flat ^ 4) < 24000 * s ^ 3 * q_poly * q_flat ^ 4 := by
      have hq : 0 < q_poly * q_flat ^ 4 := Nat.mul_pos hqp_pos hqf4_pos
      have : 2 * r ^ 3 < 24000 * s ^ 3 := by omega
      have := Nat.mul_lt_mul_of_pos_right this hq
      grind
    dsimp only [D]; omega
  have h3way :
      (24000 * s ^ 3 * S ≤
        (12000 * s ^ 3 - r ^ 3) * (n * n) + (12000 * s ^ 3 + 100000 * s ^ 6) * n + 12000 * s ^ 3) ∨
      (2 * q_poly * S ≤ (q_poly - 2 * p_poly) * (n * n) + q_poly * n) ∨
      (10 * q_flat ^ 4 * S ≤ (5 * q_flat ^ 4 - 2 * p_flat ^ 4) * (n * n) + 13 * q_flat ^ 4 * n) := by
    rcases hRegime with ⟨μ, hVar⟩ | hPoly | hDev
    · left
      have hEp := epanechnikov_global_all_affine_ceiling n r s 2 1 hr hrs (by omega) π hperm μ hVar
      rw [hSeq]
      exact Nat.le_trans hEp.1 hEp.2
    · right; left
      have hFloor := odd_totalColl_sameLen_plus_quotient_poly n π
      have hC_int : (2 * p_poly : Int) * ((n * n : Nat) : Int) ≤
          (q_poly : Int) * (2 * (totalColl n (oddPrefix π) : Int)) := by
        have hmul := Int.mul_le_mul_of_nonneg_left hFloor (by omega : (0 : Int) ≤ (q_poly : Int))
        omega
      have hC_nat : 2 * p_poly * (n * n) ≤ 2 * q_poly * totalColl n (oddPrefix π) := by
        have hI : ((2 * p_poly * (n * n) : Nat) : Int) ≤ ((2 * q_poly * totalColl n (oddPrefix π) : Nat) : Int) := by
          push_cast; grind
        exact Int.ofNat_le.mp hI
      have hSplit := two_mul_distinctDiffCount_add_totalColl n (oddPrefix π)
      have hmulS : 2 * q_poly * S + 2 * q_poly * totalColl n (oddPrefix π) =
          q_poly * (n * n) + q_poly * n := by
        have := congrArg (fun x => q_poly * x) hSplit
        dsimp only [S]; grind
      have hsub : (q_poly - 2 * p_poly) * (n * n) + 2 * p_poly * (n * n) = q_poly * (n * n) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    · right; right
      rw [hSeq]
      exact odd_flat_shape_stability n p_flat q_flat hpf hpq_flat π hperm hDev
  refine ⟨hδ_pos, h2δ_lt, ?_, h3way⟩
  rw [hD_half]
  rcases h3way with hR1 | hR2 | hR3
  · -- Scale Regime I by q_poly * q_flat ^ 4
    let K := q_poly * q_flat ^ 4
    have hm := Nat.mul_le_mul_right K hR1
    have hδ1 : δ ≤ r ^ 3 * K := by
      dsimp only [δ, K]
      rw [← Nat.mul_assoc]
      exact Nat.min_le_left _ _
    have hD1 : D * S = 24000 * s ^ 3 * S * K := by dsimp only [D, K]; grind
    have hsub1 : (12000 * s ^ 3 - r ^ 3) * (n * n) * K ≤
        (12000 * s ^ 3 * q_poly * q_flat ^ 4 - δ) * (n * n) := by
      have h1 : (12000 * s ^ 3 - r ^ 3) * K = 12000 * s ^ 3 * K - r ^ 3 * K := Nat.mul_sub_right_distrib _ _ _
      have h2 : 12000 * s ^ 3 * K - r ^ 3 * K ≤ 12000 * s ^ 3 * K - δ := by omega
      have h3 := Nat.mul_le_mul_right (n * n) h2
      have h4 : (12000 * s ^ 3 - r ^ 3) * (n * n) * K = (12000 * s ^ 3 - r ^ 3) * K * (n * n) := by grind
      have h5 : 12000 * s ^ 3 * K = 12000 * s ^ 3 * q_poly * q_flat ^ 4 := by dsimp only [K]; grind
      rw [h4, h1, ← h5]; exact h3
    have hlin1 : (12000 * s ^ 3 + 100000 * s ^ 6) * n * K ≤
        (31200 * s ^ 3 * q_poly * q_flat ^ 4 + 100000 * s ^ 6 * q_poly * q_flat ^ 4) * n := by
      have h1 : (12000 * s ^ 3 + 100000 * s ^ 6) * K ≤
          (31200 * s ^ 3 + 100000 * s ^ 6) * K := Nat.mul_le_mul_right K (by omega)
      have h2 := Nat.mul_le_mul_right n h1
      have h3 : (12000 * s ^ 3 + 100000 * s ^ 6) * n * K = (12000 * s ^ 3 + 100000 * s ^ 6) * K * n := by grind
      have h4 : (31200 * s ^ 3 + 100000 * s ^ 6) * K =
          31200 * s ^ 3 * q_poly * q_flat ^ 4 + 100000 * s ^ 6 * q_poly * q_flat ^ 4 := by
        dsimp only [K]; grind
      rw [h3, ← h4]; exact h2
    have hcon1 : 12000 * s ^ 3 * K = 12000 * s ^ 3 * q_poly * q_flat ^ 4 := by dsimp only [K]; grind
    have hdist : ((12000 * s ^ 3 - r ^ 3) * (n * n) + (12000 * s ^ 3 + 100000 * s ^ 6) * n + 12000 * s ^ 3) * K =
        (12000 * s ^ 3 - r ^ 3) * (n * n) * K + (12000 * s ^ 3 + 100000 * s ^ 6) * n * K + 12000 * s ^ 3 * K := by
      rw [Nat.add_mul, Nat.add_mul]
    rw [hD1]; omega
  · -- Scale Regime II by 12000 * s ^ 3 * q_flat ^ 4
    let K := 12000 * s ^ 3 * q_flat ^ 4
    have hm := Nat.mul_le_mul_right K hR2
    have hδ2 : δ ≤ 2 * p_poly * K := by
      have h1 : δ ≤ 24000 * s ^ 3 * p_poly * q_flat ^ 4 :=
        Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
      dsimp only [K]; grind
    have hD2 : D * S = 2 * q_poly * S * K := by dsimp only [D, K]; grind
    have hsub2 : (q_poly - 2 * p_poly) * (n * n) * K ≤
        (12000 * s ^ 3 * q_poly * q_flat ^ 4 - δ) * (n * n) := by
      have h1 : (q_poly - 2 * p_poly) * K = q_poly * K - 2 * p_poly * K := Nat.mul_sub_right_distrib _ _ _
      have h2 : q_poly * K - 2 * p_poly * K ≤ q_poly * K - δ := by omega
      have h3 := Nat.mul_le_mul_right (n * n) h2
      have h4 : (q_poly - 2 * p_poly) * (n * n) * K = (q_poly - 2 * p_poly) * K * (n * n) := by grind
      have h5 : q_poly * K = 12000 * s ^ 3 * q_poly * q_flat ^ 4 := by dsimp only [K]; grind
      rw [h4, h1, ← h5]; exact h3
    have hlin2 : q_poly * n * K ≤
        (31200 * s ^ 3 * q_poly * q_flat ^ 4 + 100000 * s ^ 6 * q_poly * q_flat ^ 4) * n := by
      have h1 : q_poly * K ≤ 31200 * s ^ 3 * q_poly * q_flat ^ 4 := by dsimp only [K]; grind
      have h2 := Nat.mul_le_mul_right n (Nat.le_trans h1 (Nat.le_add_right _ (100000 * s ^ 6 * q_poly * q_flat ^ 4)))
      have h3 : q_poly * n * K = q_poly * K * n := by grind
      rw [h3]; exact h2
    have hdist : ((q_poly - 2 * p_poly) * (n * n) + q_poly * n) * K =
        (q_poly - 2 * p_poly) * (n * n) * K + q_poly * n * K := Nat.add_mul _ _ _
    rw [hD2]; omega
  · -- Scale Regime IIIa by 2400 * s ^ 3 * q_poly
    let K := 2400 * s ^ 3 * q_poly
    have hm := Nat.mul_le_mul_right K hR3
    have hδ3 : δ ≤ 2 * p_flat ^ 4 * K := by
      have h1 : δ ≤ 4800 * s ^ 3 * q_poly * p_flat ^ 4 :=
        Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
      dsimp only [K]; grind
    have hD3 : D * S = 10 * q_flat ^ 4 * S * K := by dsimp only [D, K]; grind
    have hsub3 : (5 * q_flat ^ 4 - 2 * p_flat ^ 4) * (n * n) * K ≤
        (12000 * s ^ 3 * q_poly * q_flat ^ 4 - δ) * (n * n) := by
      have h1 : (5 * q_flat ^ 4 - 2 * p_flat ^ 4) * K = 5 * q_flat ^ 4 * K - 2 * p_flat ^ 4 * K :=
        Nat.mul_sub_right_distrib _ _ _
      have h2 : 5 * q_flat ^ 4 * K - 2 * p_flat ^ 4 * K ≤ 5 * q_flat ^ 4 * K - δ := by omega
      have h3 := Nat.mul_le_mul_right (n * n) h2
      have h4 : (5 * q_flat ^ 4 - 2 * p_flat ^ 4) * (n * n) * K = (5 * q_flat ^ 4 - 2 * p_flat ^ 4) * K * (n * n) := by grind
      have h5 : 5 * q_flat ^ 4 * K = 12000 * s ^ 3 * q_poly * q_flat ^ 4 := by dsimp only [K]; grind
      rw [h4, h1, ← h5]; exact h3
    have hlin3 : 13 * q_flat ^ 4 * n * K ≤
        (31200 * s ^ 3 * q_poly * q_flat ^ 4 + 100000 * s ^ 6 * q_poly * q_flat ^ 4) * n := by
      have h1 : 13 * q_flat ^ 4 * K = 31200 * s ^ 3 * q_poly * q_flat ^ 4 := by dsimp only [K]; grind
      have h2 := Nat.mul_le_mul_right n (Nat.le_trans (Nat.le_of_eq h1) (Nat.le_add_right _ (100000 * s ^ 6 * q_poly * q_flat ^ 4)))
      have h3 : 13 * q_flat ^ 4 * n * K = 13 * q_flat ^ 4 * K * n := by grind
      rw [h3]; exact h2
    have hdist : ((5 * q_flat ^ 4 - 2 * p_flat ^ 4) * (n * n) + 13 * q_flat ^ 4 * n) * K =
        (5 * q_flat ^ 4 - 2 * p_flat ^ 4) * (n * n) * K + 13 * q_flat ^ 4 * n * K := Nat.add_mul _ _ _
    rw [hD3]; omega

/-! ### Book Theorem 1.4B: Exact Mod-`2p` Pigeonhole for ALL `primeAP(p, d)` -/

private theorem rangeSum_primeAP_mod_local (p d i L : Nat) :
    rangeSum (primeAP p d) i L % p =
      (L + d * L * i + d * sumN L (fun t => t + 1)) % p := by
  induction L with
  | zero => simp [rangeSum, sumN]
  | succ L ih =>
    have hstep : rangeSum (primeAP p d) i (L + 1) =
        rangeSum (primeAP p d) i L + primeAP p d (i + L) := by
      have h := E34OE.rangeSum_add (primeAP p d) i L 1
      have h1 : rangeSum (primeAP p d) (i + L) 1 = primeAP p d (i + L) := by simp [rangeSum]
      rw [h, h1]
    rw [hstep, Nat.add_mod, ih]
    unfold primeAP
    have hA : (1 + (d * (i + L + 1)) % p) % p = (1 + d * (i + L + 1)) % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hA, ← Nat.add_mod]
    simp only [sumN]
    congr 1; grind

private theorem nat_mod_add_cancel_local (p a b c : Nat) (hb : b < p) (hc : c < p)
    (h : (a + b) % p = (a + c) % p) : b = c := by
  have hp : 0 < p := by omega
  by_cases hbc : b ≤ c
  · have h1 : (a + c) % p = (a + b + (c - b)) % p := by congr 1; omega
    rw [h1] at h
    have h2 : ((a + b) % p + (c - b) % p) % p = (a + b) % p := by
      rw [← Nat.add_mod]; exact h.symm
    have hlt1 : (a + b) % p < p := Nat.mod_lt _ hp
    have hlt2 : c - b < p := by omega
    have hcb : (c - b) % p = c - b := Nat.mod_eq_of_lt hlt2
    rw [hcb] at h2
    by_cases hsum : (a + b) % p + (c - b) < p
    · rw [Nat.mod_eq_of_lt hsum] at h2; omega
    · have hmod2 : ((a + b) % p + (c - b)) % p = (a + b) % p + (c - b) - p := by
        have hsub : (a + b) % p + (c - b) = p + ((a + b) % p + (c - b) - p) := by omega
        calc ((a + b) % p + (c - b)) % p
            = (p + ((a + b) % p + (c - b) - p)) % p := congrArg (· % p) hsub
          _ = ((a + b) % p + (c - b) - p) % p := Nat.add_mod_left _ _
          _ = (a + b) % p + (c - b) - p := Nat.mod_eq_of_lt (by omega)
      rw [hmod2] at h2; omega
  · have h1 : (a + b) % p = (a + c + (b - c)) % p := by congr 1; omega
    rw [h1] at h
    have h2 : ((a + c) % p + (b - c) % p) % p = (a + c) % p := by
      rw [← Nat.add_mod]; exact h
    have hlt1 : (a + c) % p < p := Nat.mod_lt _ hp
    have hlt2 : b - c < p := by omega
    have hbc' : (b - c) % p = b - c := Nat.mod_eq_of_lt hlt2
    rw [hbc'] at h2
    by_cases hsum : (a + c) % p + (b - c) < p
    · rw [Nat.mod_eq_of_lt hsum] at h2; omega
    · have hmod2 : ((a + c) % p + (b - c)) % p = (a + c) % p + (b - c) - p := by
        have hsub : (a + c) % p + (b - c) = p + ((a + c) % p + (b - c) - p) := by omega
        calc ((a + c) % p + (b - c)) % p
            = (p + ((a + c) % p + (b - c) - p)) % p := congrArg (· % p) hsub
          _ = ((a + c) % p + (b - c) - p) % p := Nat.add_mod_left _ _
          _ = (a + c) % p + (b - c) - p := Nat.mod_eq_of_lt (by omega)
      rw [hmod2] at h2; omega

private theorem list_pigeonhole_inter (U A B : List Nat)
    (hndA : A.Nodup) (hndB : B.Nodup)
    (hsubA : ∀ x ∈ A, x ∈ U) (hsubB : ∀ x ∈ B, x ∈ U) :
    A.length + B.length ≤ U.length + (A.filter fun x => B.contains x).length := by
  let A_only := A.filter fun x => !B.contains x
  let A_both := A.filter fun x => B.contains x
  have hlenA : A_only.length + A_both.length = A.length := by
    have hgo : ∀ (K : List Nat),
        (K.filter fun x => !B.contains x).length + (K.filter fun x => B.contains x).length = K.length := by
      intro K; induction K with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filter_cons, List.length_cons]
        cases hbx : B.contains x
        · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    exact hgo A
  have hnd_union : (A_only ++ B).Nodup := by
    have hnd_Ao : A_only.Nodup := nodup_filter_local _ A hndA
    have hdisj : ∀ x ∈ A_only, x ∉ B := by
      intro x hx hmB
      have hnb := (List.mem_filter.mp hx).2
      have hb := (contains_eq_true_iff_mem B x).mpr hmB
      rw [hb] at hnb; simp at hnb
    have hgo_nd : ∀ (L1 : List Nat), L1.Nodup → (∀ x ∈ L1, x ∉ B) → (L1 ++ B).Nodup := by
      intro L1; induction L1 with
      | nil => intro _ _; exact hndB
      | cons x xs ih =>
        intro hndL hd
        have ⟨hx, hxs⟩ := List.nodup_cons.mp hndL
        simp only [List.cons_append, List.nodup_cons]
        refine ⟨?_, ih hxs (fun y hy => hd y (List.mem_cons_of_mem x hy))⟩
        intro hm; rcases List.mem_append.mp hm with h1 | h2
        · exact hx h1
        · exact hd x List.mem_cons_self h2
    exact hgo_nd A_only hnd_Ao hdisj
  have hsub_union : ∀ x ∈ A_only ++ B, x ∈ U := by
    intro x hx; rcases List.mem_append.mp hx with h1 | h2
    · exact hsubA x (List.mem_filter.mp h1).1
    · exact hsubB x h2
  have hle := E34TwoAxis.nodup_length_le_of_subset (A_only ++ B) U hnd_union hsub_union
  rw [List.length_append] at hle
  dsimp only [A_both] at hlenA
  omega

/-- Mod-`p` residues of odd length-`L` run sums of `primeAP p d`. -/
def primeAPModPRes (p d L : Nat) : List Nat :=
  (List.range (p + 1 - L)).map fun i =>
    (2 * rangeSum (primeAP p d) i L + L) % p

/-- Mod-`2p` residues of odd length-`L` run sums of `primeAP p d`. -/
def primeAPMod2PRes (p d L : Nat) : List Nat :=
  (List.range (p + 1 - L)).map fun i =>
    (2 * rangeSum (primeAP p d) i L + L) % (2 * p)

/-- **Book Theorem 1.4B (`primeAP_mod2p_crossStep2_pigeonhole`, Unconditional Mod-`2p` Pigeonhole):**
    For EVERY odd prime `p ≥ 3`, EVERY `1 ≤ d < p`, and EVERY `1 ≤ L ≤ p - 2`:
    1. `primeAPModPRes p d L` and `primeAPMod2PRes p d L` are `Nodup` of length `p + 1 - L` for all `1 ≤ L ≤ p`.
    2. Mod-`p` (and simultaneously mod-`2p`!) overlap at `(L, L + 2)` satisfies
         `p - 2 * L ≤ |(primeAPMod2PRes p d L) ∩ (primeAPMod2PRes p d (L + 2))|`
       (strictly stronger than `p - 4 - 2 * L`).
    3. Summing over `L = 1 .. p - 2` gives AT LEAST `((p - 1) / 2)²` guaranteed mod-`2p`
       residue-matched `(L, L + 2)` pairs (`4 * total ≥ (p - 1)² ≥ (p - 3)²`) for EVERY prime `p`
       and EVERY `1 ≤ d < p`! -/
theorem primeAP_mod2p_crossStep2_pigeonhole (p d : Nat)
    (hp : IsPrimeNat p) (hp_odd : p % 2 = 1) (hd1 : 1 ≤ d) (hdp : d < p) :
    (∀ L, 1 ≤ L → L ≤ p →
      (primeAPModPRes p d L).Nodup ∧ (primeAPMod2PRes p d L).Nodup) ∧
    (∀ L, 1 ≤ L → L + 2 ≤ p →
      p - 2 * L ≤ ((primeAPMod2PRes p d L).filter fun r =>
        (primeAPMod2PRes p d (L + 2)).contains r).length) ∧
    ((p - 1) / 2) ^ 2 ≤ sumN (p - 2) (fun r =>
      ((primeAPMod2PRes p d (r + 1)).filter fun x =>
        (primeAPMod2PRes p d (r + 3)).contains x).length) ∧
    (p - 3) ^ 2 ≤ 4 * sumN (p - 2) (fun r =>
      ((primeAPMod2PRes p d (r + 1)).filter fun x =>
        (primeAPMod2PRes p d (r + 3)).contains x).length) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hModP_inj : ∀ L, 1 ≤ L → L ≤ p →
      ∀ i j, i < p + 1 - L → j < p + 1 - L →
      (2 * rangeSum (primeAP p d) i L + L) % p = (2 * rangeSum (primeAP p d) j L + L) % p →
      i = j := by
    intro L hL1 hLp i j hi hj heq
    by_cases hLeq : L = p
    · omega
    have hLlt : L < p := by omega
    have hMod : ∀ k, (2 * rangeSum (primeAP p d) k L + L) % p =
        (3 * L + 2 * d * sumN L (fun t => t + 1) + (2 * d * L) * k) % p := by
      intro k
      have hr := rangeSum_primeAP_mod_local p d k L
      rw [Nat.add_mod, Nat.mul_mod, hr, ← Nat.mul_mod, ← Nat.add_mod]
      congr 1; grind
    rw [hMod i, hMod j] at heq
    have hdvd_diff : ∀ a b, a ≤ b → b < p →
        (3 * L + 2 * d * sumN L (fun t => t + 1) + (2 * d * L) * a) % p =
        (3 * L + 2 * d * sumN L (fun t => t + 1) + (2 * d * L) * b) % p →
        a = b := by
      intro a b hab hbp he
      let C := 3 * L + 2 * d * sumN L (fun t => t + 1) + (2 * d * L) * a
      have hsplit : 3 * L + 2 * d * sumN L (fun t => t + 1) + (2 * d * L) * b =
          C + (2 * d * L) * (b - a) := by
        dsimp only [C]
        have hmul : (2 * d * L) * b = (2 * d * L) * a + (2 * d * L) * (b - a) := by
          rw [← Nat.mul_add]; congr 1; omega
        omega
      rw [hsplit] at he
      have h0 : ((C + (2 * d * L) * (b - a) % p) % p) = (C + 0) % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_zero]
        exact he.symm
      have hrem0 : ((2 * d * L) * (b - a)) % p = 0 :=
        nat_mod_add_cancel_local p C (((2 * d * L) * (b - a)) % p) 0 (Nat.mod_lt _ (by omega)) (by omega) h0
      have hdvd : p ∣ (2 * d * L) * (b - a) := Nat.dvd_of_mod_eq_zero hrem0
      rcases isPrimeNat_dvd_mul p (2 * d * L) (b - a) hp hdvd with h2dL | hba
      · rcases isPrimeNat_dvd_mul p (2 * d) L hp h2dL with h2d | hL
        · rcases isPrimeNat_dvd_mul p 2 d hp h2d with h2 | hd
          · have := Nat.le_of_dvd (by omega) h2; omega
          · have := Nat.le_of_dvd (by omega) hd; omega
        · have := Nat.le_of_dvd (by omega) hL; omega
      · by_cases h0' : b - a = 0
        · omega
        · have := Nat.le_of_dvd (by omega) hba; omega
    by_cases hij : i ≤ j
    · exact hdvd_diff i j hij (by omega) heq
    · exact (hdvd_diff j i (by omega) (by omega) heq.symm).symm
  have hNd : ∀ L, 1 ≤ L → L ≤ p →
      (primeAPModPRes p d L).Nodup ∧ (primeAPMod2PRes p d L).Nodup := by
    intro L hL1 hLp
    have h1 : (primeAPModPRes p d L).Nodup :=
      E34TwoAxis.nodup_map_of_inj_on _ _ List.nodup_range (fun i hi j hj h =>
        hModP_inj L hL1 hLp i j (List.mem_range.mp hi) (List.mem_range.mp hj) h)
    have h2 : (primeAPMod2PRes p d L).Nodup :=
      E34TwoAxis.nodup_map_of_inj_on _ _ List.nodup_range (fun i hi j hj h => by
        have hmodp : (2 * rangeSum (primeAP p d) i L + L) % p =
            (2 * rangeSum (primeAP p d) j L + L) % p := by
          have := congrArg (fun x => x % p) h
          rw [Nat.mod_mul_left_mod, Nat.mod_mul_left_mod] at this
          exact this
        exact hModP_inj L hL1 hLp i j (List.mem_range.mp hi) (List.mem_range.mp hj) hmodp)
    exact ⟨h1, h2⟩
  have hPerL : ∀ L, 1 ≤ L → L + 2 ≤ p →
      p - 2 * L ≤ ((primeAPMod2PRes p d L).filter fun r =>
        (primeAPMod2PRes p d (L + 2)).contains r).length := by
    intro L hL1 hL2p
    let A := primeAPModPRes p d L
    let B := primeAPModPRes p d (L + 2)
    have hPig := list_pigeonhole_inter (List.range p) A B (hNd L hL1 (by omega)).1
      (hNd (L + 2) (by omega) hL2p).1
      (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact List.mem_range.mpr (Nat.mod_lt _ (by omega)))
      (fun x hx => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    have hAlen : A.length = p + 1 - L := by simp [A, primeAPModPRes]
    have hBlen : B.length = p + 1 - (L + 2) := by simp [B, primeAPModPRes]
    have hUlen : (List.range p).length = p := List.length_range
    -- Every r ∈ A ∩ B lifts uniquely to r2 ∈ (primeAPMod2PRes L) ∩ (primeAPMod2PRes (L+2)) via (if r % 2 = L % 2 then r else r + p)!
    let lift : Nat → Nat := fun r => if r % 2 = L % 2 then r else r + p
    have hlift_inj : ∀ r1 r2, r1 < p → r2 < p → lift r1 = lift r2 → r1 = r2 := by
      intro r1 r2 hr1 hr2 h
      dsimp only [lift] at h
      by_cases h1 : r1 % 2 = L % 2 <;> by_cases h2 : r2 % 2 = L % 2 <;> simp_all <;> omega
    let AB := A.filter fun r => B.contains r
    let AB2 := (primeAPMod2PRes p d L).filter fun r => (primeAPMod2PRes p d (L + 2)).contains r
    have hsub : ∀ x ∈ AB.map lift, x ∈ AB2 := by
      intro x hx
      obtain ⟨r, hrAB, rfl⟩ := List.mem_map.mp hx
      have ⟨hrA, hrB_b⟩ := List.mem_filter.mp hrAB
      have hrB : r ∈ B := (contains_eq_true_iff_mem B r).mp hrB_b
      obtain ⟨i, hi, hri⟩ := List.mem_map.mp hrA
      obtain ⟨j, hj, hrj⟩ := List.mem_map.mp hrB
      have h2p_eq : ∀ v, v % 2 = L % 2 → v % p = r → v % (2 * p) = lift r := by
        intro v hv2 hvp
        have hvlt : v % (2 * p) < 2 * p := Nat.mod_lt v (by omega)
        have hv_modp : (v % (2 * p)) % p = r := by rw [Nat.mod_mul_left_mod]; exact hvp
        have hv_mod2 : (v % (2 * p)) % 2 = L % 2 := by
          have : 2 * p = p * 2 := Nat.mul_comm 2 p
          rw [this, Nat.mod_mul_left_mod]; exact hv2
        have hrlt : r < p := by rw [← hvp]; exact Nat.mod_lt v (by omega)
        by_cases hltp : v % (2 * p) < p
        · have hEq : v % (2 * p) = r := by rw [← hv_modp, Nat.mod_eq_of_lt hltp]
          dsimp only [lift]; rw [← hEq, hv_mod2]; simp
        · have hEq : v % (2 * p) = r + p := by
            have h1 : v % (2 * p) - p < p := by omega
            have h2 : (v % (2 * p)) % p = v % (2 * p) - p := by
              have hs : v % (2 * p) = p + (v % (2 * p) - p) := by omega
              calc (v % (2 * p)) % p
                  = (p + (v % (2 * p) - p)) % p := congrArg (· % p) hs
                _ = (v % (2 * p) - p) % p := Nat.add_mod_left _ _
                _ = v % (2 * p) - p := Nat.mod_eq_of_lt h1
            omega
          have hne : r % 2 ≠ L % 2 := by omega
          dsimp only [lift]; simp [hne, hEq]
      have hmi : lift r ∈ primeAPMod2PRes p d L := List.mem_map.mpr
        ⟨i, hi, (h2p_eq (2 * rangeSum (primeAP p d) i L + L) (by omega) hri)⟩
      have hmj : lift r ∈ primeAPMod2PRes p d (L + 2) := List.mem_map.mpr
        ⟨j, hj, (h2p_eq (2 * rangeSum (primeAP p d) j (L + 2) + (L + 2)) (by omega) hrj)⟩
      exact List.mem_filter.mpr ⟨hmi, (contains_eq_true_iff_mem _ _).mpr hmj⟩
    have hnd_lift : (AB.map lift).Nodup :=
      E34TwoAxis.nodup_map_of_inj_on lift AB (nodup_filter_local _ A (hNd L hL1 (by omega)).1)
        (fun r1 hr1 r2 hr2 h => by
          obtain ⟨i1, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr1).1
          obtain ⟨i2, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr2).1
          exact hlift_inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h)
    have hle := E34TwoAxis.nodup_length_le_of_subset (AB.map lift) AB2 hnd_lift hsub
    rw [List.length_map] at hle
    dsimp only [AB, AB2] at hle
    rw [hAlen, hBlen, hUlen] at hPig
    omega
  have hSum : ((p - 1) / 2) ^ 2 ≤ sumN (p - 2) (fun r =>
      ((primeAPMod2PRes p d (r + 1)).filter fun x =>
        (primeAPMod2PRes p d (r + 3)).contains x).length) := by
    let m := (p - 1) / 2
    have hpm : p = 2 * m + 1 := by dsimp [m]; omega
    have hm_le : m ≤ p - 2 := by omega
    have hmono : ∀ a b (f : Nat → Nat), a ≤ b → sumN a f ≤ sumN b f := by
      intro a b f hab; induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; exact Nat.le_refl _
      | succ k ihk =>
        by_cases hak : a = k + 1
        · subst hak; exact Nat.le_refl _
        · simp only [sumN]; have := ihk (by omega); omega
    have h1 : sumN m (fun r => p - 2 * (r + 1)) ≤
        sumN m (fun r => ((primeAPMod2PRes p d (r + 1)).filter fun x =>
          (primeAPMod2PRes p d (r + 3)).contains x).length) := by
      apply sumN_le; intro r hr
      exact hPerL (r + 1) (by omega) (by omega)
    have h2 : sumN m (fun r => p - 2 * (r + 1)) = m ^ 2 := by
      have hcon : sumN m (fun r => p - 2 * (r + 1)) = sumN m (fun r => 2 * (m - 1 - r) + 1) := by
        apply sumN_congr; intro r hr; omega
      rw [hcon, sumN_reverse m (fun t => 2 * t + 1)]
      clear hcon h1 hpm hm_le
      induction m with
      | zero => simp [sumN]
      | succ k ihk => simp only [sumN, ihk]; grind
    have h3 := hmono m (p - 2) (fun r => ((primeAPMod2PRes p d (r + 1)).filter fun x =>
      (primeAPMod2PRes p d (r + 3)).contains x).length) hm_le
    have h2' : ((p - 1) / 2) ^ 2 = m ^ 2 := rfl
    omega
  refine ⟨hNd, hPerL, hSum, ?_⟩
  have h4 : (p - 3) ^ 2 ≤ 4 * ((p - 1) / 2) ^ 2 := by
    have h1 : p - 3 ≤ 2 * ((p - 1) / 2) := by omega
    have h2 := Nat.mul_le_mul h1 h1
    have e1 : (p - 3) ^ 2 = (p - 3) * (p - 3) := by grind
    have e2 : 2 * ((p - 1) / 2) * (2 * ((p - 1) / 2)) = 4 * ((p - 1) / 2) ^ 2 := by grind
    omega
  omega

/-! ### Book Theorem 1.4C: Unconditional Dirichlet `q`-Block Drift & `< 1/2` Ceiling for Rational-Slope `primeAP(p, d)` -/

/-- 1D boolean wrap-free run pigeonhole: if `K = sumN N (fun t => if bad t then 1 else 0)` bad
    positions occur in `{0, …, N - 1}`, then there is a contiguous `bad`-free run `[t0, t0 + L)`
    inside `[0, N)` with `(K + 1) * (L + 1) ≥ N + 1`! -/
private theorem bool_longest_false_run (N : Nat) (bad : Nat → Bool) :
    let K := sumN N (fun t => if bad t then 1 else 0)
    ∃ t0 L : Nat, t0 + L ≤ N ∧
      (∀ s, s < L → bad (t0 + s) = false) ∧
      N + 1 ≤ (K + 1) * (L + 1) := by
  -- Strong induction on N!
  have hStrong : ∀ M N, N ≤ M →
      ∃ t0 L : Nat, t0 + L ≤ N ∧
        (∀ s, s < L → bad (t0 + s) = false) ∧
        N + 1 ≤ (sumN N (fun t => if bad t then 1 else 0) + 1) * (L + 1) := by
    intro M
    induction M with
    | zero =>
      intro N hN
      have : N = 0 := by omega
      subst this
      exact ⟨0, 0, by omega, fun s hs => by omega, by simp [sumN]⟩
    | succ M ih =>
      intro N hN
      by_cases hN0 : N = 0
      · subst hN0; exact ⟨0, 0, by omega, fun s hs => by omega, by simp [sumN]⟩
      · -- Check if ANY t < N has bad t = true
        by_cases hall : ∀ t, t < N → bad t = false
        · refine ⟨0, N, by omega, fun s hs => by simpa using hall s hs, ?_⟩
          have hK0 : sumN N (fun t => if bad t then 1 else 0) = 0 := by
            rw [sumN_congr N _ (fun _ => 0) (fun t ht => by simp [hall t ht]), sumN_zero]
          rw [hK0]; omega
        · -- Find the largest index u < N with bad u = true!
          have hex : ∃ u, u < N ∧ bad u = true ∧ ∀ t, u < t → t < N → bad t = false := by
            have hgo : ∀ m, (∃ t, t < m ∧ bad t = true) →
                ∃ u, u < m ∧ bad u = true ∧ ∀ t, u < t → t < m → bad t = false := by
              intro m; induction m with
              | zero => rintro ⟨t, ht, _⟩; omega
              | succ k ihk =>
                intro h
                cases hbk : bad k
                · have h' : ∃ t, t < k ∧ bad t = true := by
                    obtain ⟨t, ht, hbt⟩ := h
                    by_cases htk : t = k
                    · subst htk; rw [hbk] at hbt; exact absurd hbt Bool.false_ne_true
                    · exact ⟨t, by omega, hbt⟩
                  obtain ⟨u, huk, hbu, hmax⟩ := ihk h'
                  refine ⟨u, by omega, hbu, fun t hut htlt => ?_⟩
                  by_cases htk : t = k
                  · subst htk; exact hbk
                  · exact hmax t hut (by omega)
                · exact ⟨k, by omega, hbk, fun t hut htlt => by omega⟩
            apply hgo N
            apply Classical.byContradiction; intro hno
            apply hall; intro t ht
            cases hbt : bad t
            · rfl
            · exact False.elim (hno ⟨t, ht, hbt⟩)
          obtain ⟨u, huN, hbu, htail⟩ := hex
          -- Apply IH to [0, u) (u ≤ M)
          obtain ⟨t1, L1, ht1, hrun1, hbd1⟩ := ih u (by omega)
          -- Compare prefix run L1 vs suffix run L2 = N - 1 - u
          let L2 := N - 1 - u
          -- Note sumN N ≥ sumN u + 1 since bad u = true!
          have hK_ge : sumN u (fun t => if bad t then 1 else 0) + 1 ≤
              sumN N (fun t => if bad t then 1 else 0) := by
            have hmono : ∀ m, u + 1 ≤ m → sumN (u + 1) (fun t => if bad t then 1 else 0) ≤
                sumN m (fun t => if bad t then 1 else 0) := by
              intro m; induction m with
              | zero => intro h; omega
              | succ k ihk =>
                intro hle
                by_cases he : u + 1 = k + 1
                · rw [he]; exact Nat.le_refl _
                · have hstep : sumN (k + 1) (fun t => if bad t then 1 else 0) =
                      sumN k (fun t => if bad t then 1 else 0) + (if bad k then 1 else 0) := rfl
                  rw [hstep]; have := ihk (by omega); omega
            have h1 := hmono N (by omega)
            simp only [sumN, hbu, ↓reduceIte] at h1
            exact h1
          by_cases hcmp : L1 ≤ L2
          · refine ⟨u + 1, L2, by omega, fun s hs => htail (u + 1 + s) (by omega) (by omega), ?_⟩
            have h1 : u + 1 ≤ (sumN u (fun t => if bad t then 1 else 0) + 1) * (L2 + 1) :=
              Nat.le_trans hbd1 (Nat.mul_le_mul_left _ (by omega))
            have h2 : N + 1 = (u + 1) + (L2 + 1) := by dsimp [L2]; omega
            have h3 : (sumN u (fun t => if bad t then 1 else 0) + 1) * (L2 + 1) + (L2 + 1) =
                (sumN u (fun t => if bad t then 1 else 0) + 2) * (L2 + 1) := by grind
            have h4 : (sumN u (fun t => if bad t then 1 else 0) + 2) * (L2 + 1) ≤
                (sumN N (fun t => if bad t then 1 else 0) + 1) * (L2 + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          · refine ⟨t1, L1, by omega, hrun1, ?_⟩
            have h2 : N + 1 ≤ (u + 1) + (L1 + 1) := by dsimp [L2] at hcmp; omega
            have h3 : (sumN u (fun t => if bad t then 1 else 0) + 1) * (L1 + 1) + (L1 + 1) =
                (sumN u (fun t => if bad t then 1 else 0) + 2) * (L1 + 1) := by grind
            have h4 : (sumN u (fun t => if bad t then 1 else 0) + 2) * (L1 + 1) ≤
                (sumN N (fun t => if bad t then 1 else 0) + 1) * (L1 + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
  exact hStrong N N (Nat.le_refl N)

private theorem rangeSum_qblocks (f : Nat → Nat) (q t0 : Nat) : ∀ m,
    rangeSum f (q * t0) (q * m) = sumN m (fun s => rangeSum f (q * (t0 + s)) q)
  | 0 => by simp [rangeSum, sumN]
  | m + 1 => by
    have e : q * (m + 1) = q * m + q := Nat.mul_succ q m
    rw [e, E34OE.rangeSum_add, rangeSum_qblocks f q t0 m]
    simp only [sumN]
    congr 2; grind

private theorem sumN_rangeSum_eq (f : Nat → Nat) (a : Nat) : ∀ L,
    rangeSum f a L = sumN L (fun j => f (a + j))
  | 0 => rfl
  | L + 1 => by
    have h := E34OE.rangeSum_add f a L 1
    have h1 : rangeSum f (a + L) 1 = f (a + L) := by simp [rangeSum]
    rw [h, h1, sumN_rangeSum_eq f a L]; rfl

/-- **Book Theorem 1.4C (`primeAP_dirichlet_qblock_drift_lower`, Unconditional Dirichlet `q`-Block Drift Floor):**
    For EVERY `p ≥ 2`, `1 ≤ d < p`, and EVERY `q ≥ 1`, `1 ≤ r < p` satisfying
    `(q * d) % p = r ∨ (q * d) % p = p - r`:
    counting total mod-`p` wraps across the `q` residue lanes over `T = p / q` blocks via
    1-line telescoping bounds total wrap steps by `r + q - 1`, forcing a wrap-free `q`-block
    interval where `B_q(t)` advances linearly with slope `± q * r`, so the exact discrete
    second difference yields `k ≤ p` and `m : Nat` with:
      `p / q ≤ (r + q) * (2 * m + 1)` AND `m ^ 2 * q * r ≤ 2 * (permDrift2 p (primeAP p d) k).natAbs`. -/
theorem primeAP_dirichlet_qblock_drift_lower (p d q r : Nat)
    (hp : 2 ≤ p) (hq : 1 ≤ q) (hr1 : 1 ≤ r) (hrp : r < p)
    (hdir : (q * d) % p = r ∨ (q * d) % p = p - r) :
    ∃ (m k : Nat), k ≤ p ∧
      p / q ≤ (r + q) * (2 * m + 1) ∧
      m ^ 2 * q * r ≤ 2 * (permDrift2 p (primeAP p d) k).natAbs := by
  let T := p / q
  by_cases hT0 : T = 0
  · refine ⟨0, 0, by omega, ?_, by simp⟩
    dsimp only [T] at hT0; rw [hT0]; exact Nat.zero_le _
  have hT1 : 1 ≤ T := Nat.pos_of_ne_zero hT0
  have hqT_le : q * T ≤ p := Nat.mul_div_le p q
  -- Define lane values u(t, j) := (d * (q * t + j + 1)) % p
  let u : Nat → Nat → Nat := fun t j => (d * (q * t + j + 1)) % p
  have hu_step : ∀ t j, u (t + 1) j = (u t j + (q * d) % p) % p := by
    intro t j
    dsimp only [u]
    have h1 : d * (q * (t + 1) + j + 1) = d * (q * t + j + 1) + q * d := by grind
    rw [h1, Nat.add_mod]
  -- Handle both +r and -r symmetrically
  have hFromWrapFree : ∀ (sgn : Int), (sgn = 1 ∨ sgn = -1) →
      (∃ t0 L : Nat, t0 + L ≤ T - 1 ∧
        T ≤ (r + q) * (L + 1) ∧
        ∀ s, s < L →
          (rangeSum (primeAP p d) (q * (t0 + s + 1)) q : Int) =
            (rangeSum (primeAP p d) (q * (t0 + s)) q : Int) + sgn * ((q * r : Nat) : Int)) →
      ∃ (m k : Nat), k ≤ p ∧
        p / q ≤ (r + q) * (2 * m + 1) ∧
        m ^ 2 * q * r ≤ 2 * (permDrift2 p (primeAP p d) k).natAbs := by
    intro sgn hsgn ⟨t0, L, ht0L, hTL, hlin⟩
    have hlin_iter : ∀ s, s ≤ L →
        (rangeSum (primeAP p d) (q * (t0 + s)) q : Int) =
          (rangeSum (primeAP p d) (q * t0) q : Int) + sgn * ((s * q * r : Nat) : Int) := by
      intro s; induction s with
      | zero => intro _; simp
      | succ s ihs =>
        intro hsl
        have hstep := hlin s (by omega)
        have hprev := ihs (by omega)
        have e : t0 + (s + 1) = t0 + s + 1 := by omega
        rw [e, hstep, hprev]
        push_cast; grind
    let m := (L + 1) / 2
    have h2m_le : 2 * m ≤ L + 1 := by dsimp [m]; omega
    have h2m_ge : L + 1 ≤ 2 * m + 1 := by dsimp [m]; omega
    have hTm : T ≤ (r + q) * (2 * m + 1) :=
      Nat.le_trans hTL (Nat.mul_le_mul_left (r + q) h2m_ge)
    let a := q * t0
    let h := q * m
    have ha2h_le : a + 2 * h ≤ p := by
      have : a + 2 * h = q * (t0 + 2 * m) := by dsimp [a, h]; grind
      have ht : t0 + 2 * m ≤ T := by omega
      have := Nat.mul_le_mul_left q ht
      omega
    -- Exact second difference of permDrift2 at a, a + h, a + 2h!
    have hD1 : permDrift2 p (primeAP p d) (a + h) - permDrift2 p (primeAP p d) a =
        2 * (rangeSum (primeAP p d) a h : Int) - (h : Int) * ((p + 1 : Nat) : Int) := by
      unfold permDrift2
      have hadd := E34OE.rangeSum_add (primeAP p d) 0 a h
      simp only [Nat.zero_add] at hadd
      rw [hadd]; push_cast; grind
    have hD2 : permDrift2 p (primeAP p d) (a + 2 * h) - permDrift2 p (primeAP p d) (a + h) =
        2 * (rangeSum (primeAP p d) (a + h) h : Int) - (h : Int) * ((p + 1 : Nat) : Int) := by
      unfold permDrift2
      have hadd := E34OE.rangeSum_add (primeAP p d) 0 (a + h) h
      simp only [Nat.zero_add] at hadd
      have e : a + 2 * h = a + h + h := by omega
      rw [e, hadd]; push_cast; grind
    have hSec : permDrift2 p (primeAP p d) (a + 2 * h) - 2 * permDrift2 p (primeAP p d) (a + h) +
        permDrift2 p (primeAP p d) a =
        2 * sgn * ((m ^ 2 * q * r : Nat) : Int) := by
      have hsub : (rangeSum (primeAP p d) (a + h) h : Int) - (rangeSum (primeAP p d) a h : Int) =
          sgn * ((m ^ 2 * q * r : Nat) : Int) := by
        have ha_eq : a + h = q * (t0 + m) := by dsimp [a, h]; grind
        rw [ha_eq]
        dsimp only [a, h]
        rw [rangeSum_qblocks (primeAP p d) q (t0 + m) m, rangeSum_qblocks (primeAP p d) q t0 m,
            sumN_cast_eq_sumI, sumN_cast_eq_sumI, ← sumI_sub]
        have hcon : sumI m (fun s =>
            (rangeSum (primeAP p d) (q * (t0 + m + s)) q : Int) -
            (rangeSum (primeAP p d) (q * (t0 + s)) q : Int)) =
            sumI m (fun _ => sgn * ((m * q * r : Nat) : Int)) := by
          apply sumI_congr; intro s hs
          have e1 : t0 + m + s = t0 + (m + s) := by omega
          rw [e1, hlin_iter (m + s) (by omega), hlin_iter s (by omega)]
          push_cast; grind
        rw [hcon, sumI_const]
        push_cast; grind
      grind
    -- Triangle inequality: max of |z(a)|, |z(a+h)|, |z(a+2h)| ≥ (m^2 * q * r) / 2
    let z0 := (permDrift2 p (primeAP p d) a).natAbs
    let z1 := (permDrift2 p (primeAP p d) (a + h)).natAbs
    let z2 := (permDrift2 p (primeAP p d) (a + 2 * h)).natAbs
    have htri : 2 * ((m ^ 2 * q * r : Nat) : Int) ≤ (z2 : Int) + 2 * (z1 : Int) + (z0 : Int) := by
      have ha0 : -(z0 : Int) ≤ permDrift2 p (primeAP p d) a ∧ permDrift2 p (primeAP p d) a ≤ (z0 : Int) := by
        dsimp [z0]; omega
      have ha1 : -(z1 : Int) ≤ permDrift2 p (primeAP p d) (a + h) ∧ permDrift2 p (primeAP p d) (a + h) ≤ (z1 : Int) := by
        dsimp [z1]; omega
      have ha2 : -(z2 : Int) ≤ permDrift2 p (primeAP p d) (a + 2 * h) ∧ permDrift2 p (primeAP p d) (a + 2 * h) ≤ (z2 : Int) := by
        dsimp [z2]; omega
      rcases hsgn with rfl | rfl <;> omega
    have htriN : 2 * (m ^ 2 * q * r) ≤ z2 + 2 * z1 + z0 := by
      have hI : ((2 * (m ^ 2 * q * r) : Nat) : Int) ≤ ((z2 + 2 * z1 + z0 : Nat) : Int) := by
        push_cast; exact htri
      exact Int.ofNat_le.mp hI
    by_cases h0 : m ^ 2 * q * r ≤ 2 * z0
    · exact ⟨m, a, by omega, hTm, h0⟩
    · by_cases h1 : m ^ 2 * q * r ≤ 2 * z1
      · exact ⟨m, a + h, by omega, hTm, h1⟩
      · exact ⟨m, a + 2 * h, by omega, hTm, by omega⟩
  -- Now prove wrap count ≤ r + q - 1 for BOTH cases (q*d) % p = r and (q*d) % p = p - r!
  rcases hdir with hpos | hneg
  · -- Case 1: (q * d) % p = r
    apply hFromWrapFree 1 (Or.inl rfl)
    let wrap : Nat → Nat → Nat := fun t j => if p ≤ u t j + r then 1 else 0
    have hstep_lane : ∀ t j, (u (t + 1) j : Int) - (u t j : Int) =
        (r : Int) - (p : Int) * (wrap t j : Int) := by
      intro t j
      rw [hu_step t j, hpos]
      have hult : u t j < p := Nat.mod_lt _ (by omega)
      dsimp only [wrap]
      by_cases hw : p ≤ u t j + r
      · simp only [hw, ↓reduceIte]
        have hmod : (u t j + r) % p = u t j + r - p := by
          have hs : u t j + r = p + (u t j + r - p) := by omega
          calc (u t j + r) % p
              = (p + (u t j + r - p)) % p := congrArg (· % p) hs
            _ = (u t j + r - p) % p := Nat.add_mod_left _ _
            _ = u t j + r - p := Nat.mod_eq_of_lt (by omega)
        rw [hmod]; omega
      · simp only [hw, ↓reduceIte]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    have htele : ∀ j, (p : Int) * sumI (T - 1) (fun t => (wrap t j : Int)) =
        ((T - 1 : Nat) : Int) * (r : Int) + (u 0 j : Int) - (u (T - 1) j : Int) := by
      intro j
      have hgo : ∀ m, (u m j : Int) - (u 0 j : Int) =
          (m : Int) * (r : Int) - (p : Int) * sumI m (fun t => (wrap t j : Int)) := by
        intro m; induction m with
        | zero => simp [sumI]
        | succ k ihk =>
          simp only [sumI]
          have hs := hstep_lane k j
          push_cast; grind
      have := hgo (T - 1); omega
    let bad : Nat → Bool := fun t => decide (0 < sumN q (fun j => wrap t j))
    have hK_le : sumN (T - 1) (fun t => if bad t then 1 else 0) ≤ r + q - 1 := by
      have h1 : sumN (T - 1) (fun t => if bad t then 1 else 0) ≤
          sumN (T - 1) (fun t => sumN q (fun j => wrap t j)) := by
        apply sumN_le; intro t _
        dsimp only [bad]
        by_cases h0 : 0 < sumN q (fun j => wrap t j) <;> simp [h0] <;> omega
      have hW_lt : (p : Int) * ((sumN (T - 1) (fun t => sumN q (fun j => wrap t j)) : Nat) : Int) <
          (p : Int) * ((r + q : Nat) : Int) := by
        rw [sumN_cast_eq_sumI]
        have hcon : sumI (T - 1) (fun t => ((sumN q (fun j => wrap t j) : Nat) : Int)) =
            sumI (T - 1) (fun t => sumI q (fun j => (wrap t j : Int))) :=
          sumI_congr (T - 1) _ _ (fun t _ => sumN_cast_eq_sumI q (fun j => wrap t j))
        rw [hcon, sumI_swap, ← sumI_mul_left]
        have hpt : sumI q (fun j => (p : Int) * sumI (T - 1) (fun t => (wrap t j : Int))) ≤
            sumI q (fun _ => ((T - 1 : Nat) : Int) * (r : Int) + ((p : Int) - 1)) := by
          apply sumI_le; intro j _
          rw [htele j]
          have h0 : u 0 j < p := Nat.mod_lt _ (by omega)
          omega
        rw [sumI_const] at hpt
        have hqTr : (q : Int) * (((T - 1 : Nat) : Int) * (r : Int)) ≤ (p : Int) * (r : Int) := by
          have h1' : q * (T - 1) * r ≤ p * r :=
            Nat.mul_le_mul_right r (Nat.le_trans (Nat.mul_le_mul_left q (Nat.sub_le T 1)) hqT_le)
          have h2' := Int.ofNat_le.mpr h1'; push_cast at h2'; grind
        have hq_pos : (1 : Int) ≤ (q : Int) := by omega
        push_cast; grind
      have hW_nat : sumN (T - 1) (fun t => sumN q (fun j => wrap t j)) < r + q := by
        by_cases hge : r + q ≤ sumN (T - 1) (fun t => sumN q (fun j => wrap t j))
        · have := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hge) (by omega : (0 : Int) ≤ (p : Int))
          omega
        · omega
      omega
    obtain ⟨t0, L, ht0L, hrun, hbd⟩ := bool_longest_false_run (T - 1) bad
    refine ⟨t0, L, ht0L, ?_, ?_⟩
    · have h1 : (sumN (T - 1) (fun t => if bad t then 1 else 0) + 1) * (L + 1) ≤ (r + q) * (L + 1) :=
        Nat.mul_le_mul_right (L + 1) (by omega)
      omega
    · intro s hs
      have hnotbad := hrun s hs
      have hsum0 : sumN q (fun j => wrap (t0 + s) j) = 0 := by
        dsimp only [bad] at hnotbad
        by_cases h0 : 0 < sumN q (fun j => wrap (t0 + s) j)
        · simp [h0] at hnotbad
        · omega
      have hwrap0 : ∀ j, j < q → wrap (t0 + s) j = 0 := by
        intro j hj
        have hge : ∀ m, j < m → wrap (t0 + s) j ≤ sumN m (fun l => wrap (t0 + s) l) := by
          intro m; induction m with
          | zero => intro h; omega
          | succ m ihm =>
            intro hlt; simp only [sumN]
            by_cases hjm : j = m
            · subst hjm; omega
            · have := ihm (by omega); omega
        have := hge q hj; omega
      rw [sumN_rangeSum_eq, sumN_rangeSum_eq, sumN_cast_eq_sumI, sumN_cast_eq_sumI]
      have hdiff : sumI q (fun j => (primeAP p d (q * (t0 + s + 1) + j) : Int)) -
          sumI q (fun j => (primeAP p d (q * (t0 + s) + j) : Int)) = ((q * r : Nat) : Int) := by
        rw [← sumI_sub]
        have hcon : sumI q (fun j => (primeAP p d (q * (t0 + s + 1) + j) : Int) -
            (primeAP p d (q * (t0 + s) + j) : Int)) = sumI q (fun _ => (r : Int)) := by
          apply sumI_congr; intro j hj
          have hs_lane := hstep_lane (t0 + s) j
          rw [hwrap0 j hj] at hs_lane
          unfold primeAP; dsimp only [u] at hs_lane
          omega
        rw [hcon, sumI_const]; push_cast; grind
      omega
  · -- Case 2: (q * d) % p = p - r (symmetric downward step `-r`, wrapping when `u t j < r`)
    apply hFromWrapFree (-1) (Or.inr rfl)
    let wrap : Nat → Nat → Nat := fun t j => if u t j < r then 1 else 0
    have hstep_lane : ∀ t j, (u (t + 1) j : Int) - (u t j : Int) =
        -(r : Int) + (p : Int) * (wrap t j : Int) := by
      intro t j
      rw [hu_step t j, hneg]
      have hult : u t j < p := Nat.mod_lt _ (by omega)
      dsimp only [wrap]
      by_cases hw : u t j < r
      · simp only [hw, ↓reduceIte]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · simp only [hw, ↓reduceIte]
        have hmod : (u t j + (p - r)) % p = u t j - r := by
          have hs : u t j + (p - r) = p + (u t j - r) := by omega
          calc (u t j + (p - r)) % p
              = (p + (u t j - r)) % p := congrArg (· % p) hs
            _ = (u t j - r) % p := Nat.add_mod_left _ _
            _ = u t j - r := Nat.mod_eq_of_lt (by omega)
        rw [hmod]; omega
    have htele : ∀ j, (p : Int) * sumI (T - 1) (fun t => (wrap t j : Int)) =
        ((T - 1 : Nat) : Int) * (r : Int) + (u (T - 1) j : Int) - (u 0 j : Int) := by
      intro j
      have hgo : ∀ m, (u m j : Int) - (u 0 j : Int) =
          -((m : Int) * (r : Int)) + (p : Int) * sumI m (fun t => (wrap t j : Int)) := by
        intro m; induction m with
        | zero => simp [sumI]
        | succ k ihk =>
          simp only [sumI]
          have hs := hstep_lane k j
          push_cast; grind
      have := hgo (T - 1); omega
    let bad : Nat → Bool := fun t => decide (0 < sumN q (fun j => wrap t j))
    have hK_le : sumN (T - 1) (fun t => if bad t then 1 else 0) ≤ r + q - 1 := by
      have h1 : sumN (T - 1) (fun t => if bad t then 1 else 0) ≤
          sumN (T - 1) (fun t => sumN q (fun j => wrap t j)) := by
        apply sumN_le; intro t _
        dsimp only [bad]
        by_cases h0 : 0 < sumN q (fun j => wrap t j) <;> simp [h0] <;> omega
      have hW_lt : (p : Int) * ((sumN (T - 1) (fun t => sumN q (fun j => wrap t j)) : Nat) : Int) <
          (p : Int) * ((r + q : Nat) : Int) := by
        rw [sumN_cast_eq_sumI]
        have hcon : sumI (T - 1) (fun t => ((sumN q (fun j => wrap t j) : Nat) : Int)) =
            sumI (T - 1) (fun t => sumI q (fun j => (wrap t j : Int))) :=
          sumI_congr (T - 1) _ _ (fun t _ => sumN_cast_eq_sumI q (fun j => wrap t j))
        rw [hcon, sumI_swap, ← sumI_mul_left]
        have hpt : sumI q (fun j => (p : Int) * sumI (T - 1) (fun t => (wrap t j : Int))) ≤
            sumI q (fun _ => ((T - 1 : Nat) : Int) * (r : Int) + ((p : Int) - 1)) := by
          apply sumI_le; intro j _
          rw [htele j]
          have h0 : u (T - 1) j < p := Nat.mod_lt _ (by omega)
          omega
        rw [sumI_const] at hpt
        have hqTr : (q : Int) * (((T - 1 : Nat) : Int) * (r : Int)) ≤ (p : Int) * (r : Int) := by
          have h1' : q * (T - 1) * r ≤ p * r :=
            Nat.mul_le_mul_right r (Nat.le_trans (Nat.mul_le_mul_left q (Nat.sub_le T 1)) hqT_le)
          have h2' := Int.ofNat_le.mpr h1'; push_cast at h2'; grind
        have hq_pos : (1 : Int) ≤ (q : Int) := by omega
        push_cast; grind
      have hW_nat : sumN (T - 1) (fun t => sumN q (fun j => wrap t j)) < r + q := by
        by_cases hge : r + q ≤ sumN (T - 1) (fun t => sumN q (fun j => wrap t j))
        · have := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hge) (by omega : (0 : Int) ≤ (p : Int))
          omega
        · omega
      omega
    obtain ⟨t0, L, ht0L, hrun, hbd⟩ := bool_longest_false_run (T - 1) bad
    refine ⟨t0, L, ht0L, ?_, ?_⟩
    · have h1 : (sumN (T - 1) (fun t => if bad t then 1 else 0) + 1) * (L + 1) ≤ (r + q) * (L + 1) :=
        Nat.mul_le_mul_right (L + 1) (by omega)
      omega
    · intro s hs
      have hnotbad := hrun s hs
      have hsum0 : sumN q (fun j => wrap (t0 + s) j) = 0 := by
        dsimp only [bad] at hnotbad
        by_cases h0 : 0 < sumN q (fun j => wrap (t0 + s) j)
        · simp [h0] at hnotbad
        · omega
      have hwrap0 : ∀ j, j < q → wrap (t0 + s) j = 0 := by
        intro j hj
        have hge : ∀ m, j < m → wrap (t0 + s) j ≤ sumN m (fun l => wrap (t0 + s) l) := by
          intro m; induction m with
          | zero => intro h; omega
          | succ m ihm =>
            intro hlt; simp only [sumN]
            by_cases hjm : j = m
            · subst hjm; omega
            · have := ihm (by omega); omega
        have := hge q hj; omega
      rw [sumN_rangeSum_eq, sumN_rangeSum_eq, sumN_cast_eq_sumI, sumN_cast_eq_sumI]
      have hdiff : sumI q (fun j => (primeAP p d (q * (t0 + s + 1) + j) : Int)) -
          sumI q (fun j => (primeAP p d (q * (t0 + s) + j) : Int)) = -((q * r : Nat) : Int) := by
        rw [← sumI_sub]
        have hcon : sumI q (fun j => (primeAP p d (q * (t0 + s + 1) + j) : Int) -
            (primeAP p d (q * (t0 + s) + j) : Int)) = sumI q (fun _ => -(r : Int)) := by
          apply sumI_congr; intro j hj
          have hs_lane := hstep_lane (t0 + s) j
          rw [hwrap0 j hj] at hs_lane
          unfold primeAP; dsimp only [u] at hs_lane
          omega
        rw [hcon, sumI_const]; push_cast; grind
      omega

/-- **Book Theorem 1.4D (`primeAP_dirichlet_qblock_odd_below_half`, Unconditional Zero-`p₀` Ceiling):**
    For EVERY prime `p`, EVERY `1 ≤ d < p`, and EVERY `q ≥ 1, 1 ≤ r < p` with
    `(q * d) % p = r ∨ (q * d) % p = p - r`, letting `Q := 20 * q * (r + q)²`:
      `10 * Q⁴ * distinctDiffCount p (oddPrefix (primeAP p d)) ≤`
      `  (5 * Q⁴ - 2 * r⁴) * p² + (13 * Q⁴ + 24 * q * (r + q) * r⁴) * p`!
    (ZERO `p₀`! Proves `S_odd(primeAP p d) / p² ≤ 1/2 - r⁴ / (5 Q⁴) + O_{q,r}(1/p)` for EVERY
    bounded-`(q, r)` rational slope — including `d = 1, 2, …, (p ± 1)/2, (p ± 1)/3, …`!) -/
theorem primeAP_dirichlet_qblock_odd_below_half (p d q r : Nat)
    (hp : IsPrimeNat p) (hd1 : 1 ≤ d) (hdp : d < p)
    (hq : 1 ≤ q) (hr1 : 1 ≤ r) (hrp : r < p)
    (hdir : (q * d) % p = r ∨ (q * d) % p = p - r) :
    let Q := 20 * q * (r + q) ^ 2
    10 * Q ^ 4 * distinctDiffCount p (oddPrefix (primeAP p d)) ≤
      (5 * Q ^ 4 - 2 * r ^ 4) * (p * p) +
        (13 * Q ^ 4 + 24 * q * (r + q) * r ^ 4) * p := by
  intro Q
  have hp2 : 2 ≤ p := hp.1
  have hperm : IsPerm p (primeAP p d) := primeAP_isPerm p d hp hd1 hdp
  have hSeq : distinctDiffCount p (oddPrefix (primeAP p d)) = affineDistinctCount 2 1 p (primeAP p d) :=
    distinctDiffCount_oddPrefix_eq p (primeAP p d)
  have h4rQ : 4 * r ≤ Q := by
    dsimp only [Q]
    have h1 : r ≤ (r + q) ^ 2 := by
      have : r ≤ r + q := by omega
      have : r + q ≤ (r + q) * (r + q) := Nat.le_mul_of_pos_right _ (by omega)
      have e : (r + q) ^ 2 = (r + q) * (r + q) := by grind
      omega
    have h2 : 4 * r ≤ 20 * (r + q) ^ 2 := by omega
    have h3 : 20 * (r + q) ^ 2 ≤ 20 * q * (r + q) ^ 2 := by
      have := Nat.mul_le_mul_left 20 (Nat.le_mul_of_pos_left ((r + q) ^ 2) hq)
      grind
    omega
  have h2r4 : 2 * r ^ 4 ≤ 5 * Q ^ 4 := by
    have : r ^ 4 ≤ Q ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega
  by_cases hSmall : p < 12 * q * (r + q)
  · -- Small p: trivial triangular bound 2 * S ≤ p^2 + p absorbs 2 * r^4 * p^2 ≤ 24 * q * (r + q) * r^4 * p
    have htri := two_mul_distinctDiffCount_add_totalColl p (oddPrefix (primeAP p d))
    have hS2 : 2 * distinctDiffCount p (oddPrefix (primeAP p d)) ≤ p * p + p := by omega
    have hmul := Nat.mul_le_mul_left (5 * Q ^ 4) hS2
    have h10 : 5 * Q ^ 4 * (2 * distinctDiffCount p (oddPrefix (primeAP p d))) =
        10 * Q ^ 4 * distinctDiffCount p (oddPrefix (primeAP p d)) := by grind
    have hsub : (5 * Q ^ 4 - 2 * r ^ 4) * (p * p) + 2 * r ^ 4 * (p * p) = 5 * Q ^ 4 * (p * p) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel h2r4]
    have hp2_le : 2 * r ^ 4 * (p * p) ≤ 24 * q * (r + q) * r ^ 4 * p := by
      have hpp : p * p ≤ (12 * q * (r + q)) * p := Nat.mul_le_mul_right p (Nat.le_of_lt hSmall)
      have h1 := Nat.mul_le_mul_left (2 * r ^ 4) hpp
      grind
    have hR : 5 * Q ^ 4 * (p * p + p) = 5 * Q ^ 4 * (p * p) + 5 * Q ^ 4 * p := Nat.mul_add _ _ _
    have hL : (13 * Q ^ 4 + 24 * q * (r + q) * r ^ 4) * p =
        13 * Q ^ 4 * p + 24 * q * (r + q) * r ^ 4 * p := Nat.add_mul _ _ _
    have h5_13 : 5 * Q ^ 4 * p ≤ 13 * Q ^ 4 * p := Nat.mul_le_mul_right p (by omega)
    rw [h10, hR] at hmul
    omega
  · -- Large p ≥ 12 * q * (r + q): apply Dirichlet q-block drift lower bound + odd_flat_shape_stability!
    have hLarge : 12 * q * (r + q) ≤ p := by omega
    obtain ⟨m, k, hkp, hTm, hDrift⟩ := primeAP_dirichlet_qblock_drift_lower p d q r hp2 hq hr1 hrp hdir
    -- Show 5 * p ≤ 12 * q * (r + q) * m
    have hdiv : p ≤ q * (p / q) + q := by
      have h1 := Nat.div_add_mod p q
      have h2 := Nat.mod_lt p (by omega : 0 < q)
      omega
    have h5p : 5 * p ≤ 12 * q * (r + q) * m := by
      have h1 := Nat.mul_le_mul_left q hTm
      have h2 : p ≤ q * (r + q) * (2 * m + 1) + q := by grind
      have h3 : q * (r + q) * (2 * m + 1) = 2 * q * (r + q) * m + q * (r + q) := by grind
      have h4 : q ≤ q * (r + q) := Nat.le_mul_of_pos_right q (by omega)
      have e2 : 2 * q * (r + q) = q * (r + q) + q * (r + q) := by grind
      have h5 : p ≤ 2 * q * (r + q) * m + 2 * q * (r + q) := by omega
      have e12m : 12 * q * (r + q) * m = 6 * (2 * q * (r + q) * m) := by grind
      have e12 : 12 * q * (r + q) = 6 * (2 * q * (r + q)) := by grind
      omega
    -- Square: 25 * p^2 ≤ 144 * q^2 * (r + q)^2 * m^2
    have hsq := Nat.mul_le_mul h5p h5p
    have h25p2 : 25 * (p * p) ≤ 144 * q * (r + q) ^ 2 * (m ^ 2 * q) := by
      have eL : (5 * p) * (5 * p) = 25 * (p * p) := by grind
      have eR : (12 * q * (r + q) * m) * (12 * q * (r + q) * m) =
          144 * q * (r + q) ^ 2 * (m ^ 2 * q) := by grind
      omega
    have h25r := Nat.mul_le_mul_right r h25p2
    have h25_drift : 25 * r * (p * p) ≤ 288 * q * (r + q) ^ 2 * (permDrift2 p (primeAP p d) k).natAbs := by
      have h1 := Nat.mul_le_mul_left (144 * q * (r + q) ^ 2) hDrift
      have e1 : 144 * q * (r + q) ^ 2 * (m ^ 2 * q) * r = 144 * q * (r + q) ^ 2 * (m ^ 2 * q * r) := by grind
      have e2 : 144 * q * (r + q) ^ 2 * (2 * (permDrift2 p (primeAP p d) k).natAbs) =
          288 * q * (r + q) ^ 2 * (permDrift2 p (primeAP p d) k).natAbs := by grind
      have e3 : 25 * (p * p) * r = 25 * r * (p * p) := by grind
      omega
    have hp12 : 24 ≤ p := by
      have h1 : 2 ≤ q * (r + q) := by
        have : 2 ≤ r + q := by omega
        exact Nat.le_trans this (Nat.le_mul_of_pos_left (r + q) hq)
      have e12 : 12 * q * (r + q) = 12 * (q * (r + q)) := by grind
      omega
    have hp2_2p : 21 * (p * p + 2 * p) ≤ 25 * (p * p) := by
      have : 42 * p ≤ 4 * (p * p) := by
        have : 11 ≤ p := by omega
        have := Nat.mul_le_mul_right p this
        omega
      omega
    have hdev_nat : r * (p * p + 2 * p) ≤ Q * (permDrift2 p (primeAP p d) k).natAbs := by
      have h1 := Nat.mul_le_mul_left r hp2_2p
      have e1 : r * (21 * (p * p + 2 * p)) = 21 * (r * (p * p + 2 * p)) := by grind
      have e2 : r * (25 * (p * p)) = 25 * r * (p * p) := by grind
      have h2 : 288 * q * (r + q) ^ 2 ≤ 21 * Q := by dsimp only [Q]; grind
      have h3 := Nat.mul_le_mul_right (permDrift2 p (primeAP p d) k).natAbs h2
      have h4 : 21 * (r * (p * p + 2 * p)) ≤ 21 * (Q * (permDrift2 p (primeAP p d) k).natAbs) := by grind
      exact Nat.le_of_mul_le_mul_left h4 (by omega)
    have hdev : ∃ k', k' ≤ p ∧ (r : Int) * ((p * p + 2 * p : Nat) : Int) ≤
        (Q : Int) * (((permDrift2 p (primeAP p d) k').natAbs : Nat) : Int) := by
      refine ⟨k, hkp, ?_⟩
      have hI := Int.ofNat_le.mpr hdev_nat
      push_cast at hI; exact hI
    have hStab := odd_flat_shape_stability p r Q (by omega) h4rQ (primeAP p d) hperm hdev
    rw [hSeq]
    have hadd_p : 13 * Q ^ 4 * p ≤ (13 * Q ^ 4 + 24 * q * (r + q) * r ^ 4) * p :=
      Nat.mul_le_mul_right p (Nat.le_add_right _ _)
    omega

/-! ## Section 5: Axiom Audit -/

#print axioms E34CrossLen.step2_edges_le_verts_sub_one
#print axioms E34CrossLen.totalColl_ge_sameLen_add_crossStep2
#print axioms E34CrossLen.totalColl_even_odd_forest
#print axioms E34CrossLen.crossStep2_eq_iff_rem_quot
#print axioms E34CrossLen.quotPoly_le_indicator
#print axioms E34CrossLen.crossStep2_quotient_moment_floor
#print axioms E34CrossLen.odd_totalColl_sameLen_plus_quotient_poly
#print axioms E34CrossLen.crossStep2_exact_of_diam_lt_M
#print axioms E34CrossLen.quotient_poly_vanishes_large_shift
#print axioms E34CrossLen.quotPoly_neg_witness
#print axioms E34CrossLen.idPerm_neg_quotPoly_witness
#print axioms E34CrossLen.cross_len_2x2_transpose
#print axioms E34CrossLen.cross_len_2x2_strict_mono_excludes_diag
#print axioms E34CrossLen.cross_len_2x2_transpose_involution
#print axioms E34CrossLen.zero_odd_coll_forbids_opp_parity_crossStep2
#print axioms E34CrossLen.odd_crossStep2_bucket_forces_even_coll
#print axioms E34CrossLen.odd_three_regime_below_half
#print axioms E34CrossLen.primeAP_mod2p_crossStep2_pigeonhole
#print axioms E34CrossLen.primeAP_dirichlet_qblock_drift_lower
#print axioms E34CrossLen.primeAP_dirichlet_qblock_odd_below_half

end E34CrossLen

import OEUpper
import Layouts
import FixedParity
import MomentChirality
import FourierKantorovich
import FourierCertEngine
import FourierPhiEngine
import FourierEndToEnd
import AllUpperHeader
import AllUpperEndToEnd
import FiveThreeUpperEndToEnd

/-!
# Curved-Shape Stability Dichotomy & Conditional Reduction Below `7/16` (Erdős #34)

Zero-shortcut, Init-only Core Lean 4 formalization directly on `E34OE.distinctSumCount`
(ZERO Mathlib, ZERO `Real`, ZERO `Complex`, ZERO `AnalyticBridge`, ZERO `FloorBridge`,
ZERO `sorry`, ZERO `native_decide`, ZERO custom `axiom`).

## Main Theorems

1. **Exact Kernel-Weighted Slack Identity (`indicator_to_kernel_exact`) & Upper-Half Tail Bound
   (`allUpper_upperHalf_excess_le_slack`):**
   Retaining the exact nonnegative slack dropped by `indicator_to_kernel_bound` gives
   `distinctSumCount n π + arithSlack n π Λ_C = T + ∑ Λ_C(s) - pairSumQ n P_π Λ_C`.
   Using a 3-piece degree-12 rational Bernstein certificate (`D = 5`) on `[-1, -2/5]` together
   with `E34AllUpper.certTab.rows`, we certify `1 - Λ_C(s) ≥ 19/20` for every upper-half target
   `T / 2 ≤ s ≤ T`, hence `(19 / 20) * upperHalfExcessCollisions n π ≤ arithSlack n π Λ_C`.

2. **Retained Quadratic PSD Shape Slack & Macroscopic Stability (`all_upper_with_slack_and_shape`):**
   Reusing `E34AllUpper.h_all_chunks` directly (zero re-verification of bin sums), we retain BOTH
   `arithSlack` and the positive-mode quadratic PSD slack `leafPsdSlack`. Kernel-verifying global
   bounding boxes across all 367 leaves forces every permutation beating `0.43745 < 7/16` into the
   reversal-invariant curved `$f^*$` Fourier window `CurvedMacroShape n π`:
   `Gp_re(1)/n ∈ [0.145, 0.295]`, `|Gp_im(1)|/n ≤ 0.117`, `Gp_re(2)/n ∈ [-0.597, -0.186]`
   (unconditionally ruling out flat / near-flat permutations, since flat sits at `Gp_re(1)/n ≈ +0.4542`).

3. **Universal Odd-Step Cancellation & Near-`5:3` Exclusion (`near_five_three_below_7_16`):**
   Generalizing `fixed_parity_odd_cancel` to arbitrary permutations via `parityDefect n c π`
   (the count of even entries in minor parity class `c`, which vanishes iff `FixedParity`),
   and placing the unconditional even-entry Fourier vector `FE` inside `E34FiveThreeUpper.certTree`,
   we prove that EVERY permutation with `500 * parityDefect n c π ≤ n` (an explicit open
   neighborhood of all `5:3` permutations) satisfies
   `10^7 * distinctSumCount n π ≤ 4373500 * n^2 + C * n` (`0.43735 < 7/16`).

4. **Unconditional Corner Dichotomy (`above_7_16_forced_into_curved_non53_corner`):**
   Every permutation `π ∈ S_n` either satisfies `10^7 * distinctSumCount n π ≤ 4374500 * n^2 + C * n`
   strictly below `7/16`, OR is forced into the reversal-invariant curved non-`5:3` corner
   `InCurvedNon53Corner n π` with tiny upper-half excess collisions (`< 4 / 9500 ≈ 0.00042105 n^2`).

5. **Clean Zero-Axiom Conditional `< 7/16` Reductions (`curved_anti_tiling_implies_below_7_16`,
   `bounded_L2_energy_implies_below_7_16`, `arith_slack_implies_below_7_16`) & Counterexample
   (`uncapped_L2_energy_insufficient`):**
   Assuming the **Curved-Shape Anti-Tiling Bolt** (`CurvedShapeAntiTiling 4 10000`, i.e.
   `upperHalfExcessCollisions n π ≥ (4 / 10000) n^2 - O(n)` on `InCurvedNon53Corner n π`) as a
   theorem hypothesis — ZERO custom `axiom` — proves for EVERY `π ∈ S_n`:
   `10^7 * distinctSumCount n π ≤ 4374700 * n^2 + C * n` (`0.43747 < 7/16`, piercing the
   `DiscreteMetaBarrier` linear-certificate wall `0.4375029`).
   We also prove the bounded-multiplicity `L^2` additive-energy corollary and a formal
   counterexample (`uncapped_L2_energy_insufficient`) showing why uncapped global `∑ r^2`
   does NOT imply linear-or-quadratic distinct-sum collision loss.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
set_option autoImplicit false

namespace E34CurvedReduction

open E34OE E34MomentChirality E34FK E34FK.QC E34Cert E34Phi
open E34EndToEnd hiding SA SB SA_pos SB_pos Q.le_total

local instance instDecidableQLe (a b : Q) : Decidable (a ≤q b) :=
  inferInstanceAs (Decidable (a.p * (b.q : Int) ≤ b.p * (a.q : Int)))

/-! ## Section 0: Small Local Arithmetic & List Helpers -/

private theorem getD_cons_zero {α : Type} (x : α) (xs : List α) (d : α) :
    (x :: xs).getD 0 d = x := rfl

private theorem getD_cons_succ {α : Type} (x : α) (xs : List α) (n : Nat) (d : α) :
    (x :: xs).getD (n + 1) d = xs.getD n d := rfl

private theorem ite_none_eq_some {α : Type} {c : Bool} {x : Option α} {y : α}
    (h : (if c = true then x else none) = some y) : c = true ∧ x = some y := by
  cases c <;> simp at h
  exact ⟨rfl, h⟩

private theorem q_round_err_1 (num : Int) (d : Nat) (hd : 0 < d) (k : Int)
    (hlo : -(d : Int) ≤ num * (SF : Int) - k * (d : Int))
    (hhi : num * (SF : Int) - k * (d : Int) ≤ (d : Int)) :
    Q.abs (qOfScaled num d hd - qOfScaled k SF SF_pos) ≤q qOfScaled 1 SF SF_pos := by
  simp only [qOfScaled, Q.abs, Q.sub_def, Q.sub, Q.add, Q.neg, Q.le]
  have h1 : ((num * (SF : Int) + -k * (d : Int)).natAbs : Int) ≤ (d : Int) := by
    have heq : num * (SF : Int) + -k * (d : Int) = num * (SF : Int) - k * (d : Int) := by grind
    rw [heq]; omega
  have hsf : (0 : Int) ≤ (SF : Int) := by decide
  have hm := Int.mul_le_mul_of_nonneg_right h1 hsf
  push_cast at hm ⊢
  have hR : 1 * ((d : Int) * (SF : Int)) = (d : Int) * (SF : Int) := Int.one_mul _
  rw [hR]; exact hm

private theorem q_neg_mul_scaled (ap al : Int) (a_den : Nat) (hden : 0 < a_den) :
    -(qOfScaled ap a_den hden * qOfScaled al SA SA_pos) ≈
    qOfScaled (-ap * al) (a_den * SA) (Nat.mul_pos hden SA_pos) := by
  simp only [qOfScaled, Q.neg_def, Q.mul_def, Q.neg, Q.mul, Q.eq]; push_cast; grind

private theorem q_psd_const_scaled (ap al be : Int) (a_den : Nat) (hden : 0 < a_den) :
    Q.divPos (qOfScaled ap a_den hden) (Q.ofInt 2) (by decide) *
      (qOfScaled al SA SA_pos * qOfScaled al SA SA_pos + qOfScaled be SA SA_pos * qOfScaled be SA SA_pos) ≈
    qOfScaled (ap * (al * al + be * be)) (2 * a_den * SA * SA)
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SA_pos) SA_pos) := by
  simp only [qOfScaled, Q.divPos, Q.invPos, Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.eq]
  have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; push_cast; grind

private theorem q_secant_lin_scaled (b_m l u lam : Int) (a_den : Nat) (hden : 0 < a_den) :
    Q.divPos (qOfScaled b_m a_den hden) (Q.ofInt 2) (by decide) *
      (qOfScaled l SB SB_pos + qOfScaled u SB SB_pos) - qOfScaled lam SA SA_pos ≈
    qOfScaled (b_m * (l + u) * (SA : Int) - 2 * (a_den : Int) * lam * (SB : Int)) (2 * a_den * SA * SB)
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SA_pos) SB_pos) := by
  simp only [qOfScaled, Q.divPos, Q.invPos, Q.sub_def, Q.add_def, Q.mul_def, Q.ofInt, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]
  have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; push_cast; grind

private theorem q_secant_const_scaled (b_m l u : Int) (a_den : Nat) (hden : 0 < a_den) :
    Q.divPos (qOfScaled b_m a_den hden) (Q.ofInt 2) (by decide) *
      (-(qOfScaled l SB SB_pos * qOfScaled u SB SB_pos)) ≈
    qOfScaled (b_m * (-l * u)) (2 * a_den * SB * SB)
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SB_pos) SB_pos) := by
  simp only [qOfScaled, Q.divPos, Q.invPos, Q.neg_def, Q.mul_def, Q.ofInt, Q.neg, Q.mul, Q.eq]
  have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; push_cast; grind

private theorem q_lam_const_scaled (lam x : Int) :
    qOfScaled lam SA SA_pos * qOfScaled x SB SB_pos ≈
    qOfScaled (lam * x) (SA * SB) (Nat.mul_pos SA_pos SB_pos) := by
  simp only [qOfScaled, Q.mul_def, Q.mul, Q.eq]

private theorem q_53_pos_lin_scaled (ap alp am alm : Int) (a_den : Nat) (hden : 0 < a_den) :
    -(qOfScaled ap a_den hden * qOfScaled alp SA SA_pos) +
      -(qOfScaled am a_den hden * qOfScaled alm SA SA_pos) ≈
    qOfScaled (-ap * alp - am * alm) (a_den * SA) (Nat.mul_pos hden SA_pos) := by
  simp only [qOfScaled, Q.add_def, Q.neg_def, Q.mul_def, Q.add, Q.neg, Q.mul, Q.eq]; push_cast; grind

private theorem q_53_neg_lin_scaled (ap alp b_m l u lam : Int) (a_den : Nat) (hden : 0 < a_den) :
    -(qOfScaled ap a_den hden * qOfScaled alp SA SA_pos) +
      (Q.divPos (qOfScaled b_m a_den hden) (Q.ofInt 2) (by decide) *
        (qOfScaled l SB SB_pos + qOfScaled u SB SB_pos) - qOfScaled lam SA SA_pos) ≈
    qOfScaled (-2 * ap * alp * (SB : Int) + b_m * (l + u) * (SA : Int) - 2 * (a_den : Int) * lam * (SB : Int))
      (2 * a_den * SA * SB)
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SA_pos) SB_pos) := by
  simp only [qOfScaled, Q.divPos, Q.invPos, Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.ofInt, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]
  have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; push_cast; grind

private theorem q_cst_bound (a_den K : Nat) (_hden : 0 < a_den) (sumPSD sumNegQ sumLam cstSF : Int)
    (hD1 : 0 < 2 * a_den * SA * SA) (hD2 : 0 < 2 * a_den * SB * SB) (hD3 : 0 < SA * SB)
    (hle : (sumPSD * (SB : Int) * (SB : Int) + sumNegQ * (SA : Int) * (SA : Int) +
            sumLam * (2 * (a_den : Int) * (SA : Int) * (SB : Int))) * (SF : Int) ≤
           (cstSF - 2 * (K : Int)) * (2 * (a_den : Int) * (SA : Int) * (SA : Int) * (SB : Int) * (SB : Int))) :
    qOfScaled sumPSD (2 * a_den * SA * SA) hD1 +
    qOfScaled sumNegQ (2 * a_den * SB * SB) hD2 +
    qOfScaled sumLam (SA * SB) hD3 +
    qOfScaled (2 * (K : Int)) SF SF_pos ≤q qOfScaled cstSF SF SF_pos := by
  have hD_pos : 0 < 2 * a_den * SA * SA * SB * SB :=
    Nat.mul_pos (Nat.mul_pos hD1 SB_pos) SB_pos
  have hcomb : qOfScaled sumPSD (2 * a_den * SA * SA) hD1 +
      qOfScaled sumNegQ (2 * a_den * SB * SB) hD2 + qOfScaled sumLam (SA * SB) hD3 ≈
      qOfScaled (sumPSD * (SB : Int) * (SB : Int) + sumNegQ * (SA : Int) * (SA : Int) +
                 sumLam * (2 * (a_den : Int) * (SA : Int) * (SB : Int)))
        (2 * a_den * SA * SA * SB * SB) hD_pos := by
    simp only [qOfScaled, Q.add_def, Q.add, Q.eq]
    push_cast
    generalize (a_den : Int) = ad; generalize (SA : Int) = sa; generalize (SB : Int) = sb
    have h1 : sumPSD * (2 * ad * sb * sb) * (sa * sb) * (2 * ad * sa * sa * sb * sb) =
        sumPSD * sb * sb * (2 * ad * sa * sa * (2 * ad * sb * sb) * (sa * sb)) := by ac_rfl
    have h2 : sumNegQ * (2 * ad * sa * sa) * (sa * sb) * (2 * ad * sa * sa * sb * sb) =
        sumNegQ * sa * sa * (2 * ad * sa * sa * (2 * ad * sb * sb) * (sa * sb)) := by ac_rfl
    have h3 : sumLam * (2 * ad * sa * sa * (2 * ad * sb * sb)) * (2 * ad * sa * sa * sb * sb) =
        sumLam * (2 * ad * sa * sb) * (2 * ad * sa * sa * (2 * ad * sb * sb) * (sa * sb)) := by ac_rfl
    simp only [Int.add_mul, h1, h2, h3]
  refine Q.le_of_eq_of_le (Q.add_eq_add hcomb (Q.eq_refl _)) ?_
  have hstep : qOfScaled (sumPSD * (SB : Int) * (SB : Int) + sumNegQ * (SA : Int) * (SA : Int) +
                 sumLam * (2 * (a_den : Int) * (SA : Int) * (SB : Int)))
        (2 * a_den * SA * SA * SB * SB) hD_pos ≤q qOfScaled (cstSF - 2 * (K : Int)) SF SF_pos := by
    simp only [qOfScaled, Q.le]; push_cast; exact hle
  have hadd := Q.add_le_add hstep (Q.le_refl (qOfScaled (2 * (K : Int)) SF SF_pos))
  have hfin : qOfScaled (cstSF - 2 * (K : Int)) SF SF_pos + qOfScaled (2 * (K : Int)) SF SF_pos ≈ qOfScaled cstSF SF SF_pos := by
    simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; grind
  exact Q.le_of_le_of_eq hadd hfin

private theorem q_leaf_budget_all (N_leaf U_num : Nat) (_hN : 0 < N_leaf) (baseSF cstSF phiSum shiftSum : Int)
    (hD1 : 0 < 2 * N_leaf * SSL * SF)
    (hle : phiSum + (baseSF + cstSF + shiftSum) * (2 * (N_leaf : Int) * (SSL : Int)) ≤
           (U_num : Int) * (200 * (N_leaf : Int) * (SSL : Int))) :
    qOfScaled baseSF SF SF_pos + qOfScaled cstSF SF SF_pos +
    (qOfScaled phiSum (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum SF SF_pos) ≤q
    qOfScaled (U_num : Int) SU SU_pos := by
  have hsum : qOfScaled baseSF SF SF_pos + qOfScaled cstSF SF SF_pos +
      (qOfScaled phiSum (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum SF SF_pos) ≈
      qOfScaled (phiSum + (baseSF + cstSF + shiftSum) * (2 * (N_leaf : Int) * (SSL : Int)))
        (2 * N_leaf * SSL * SF) hD1 := by
    have hbcq : qOfScaled baseSF SF SF_pos + qOfScaled cstSF SF SF_pos +
        (qOfScaled phiSum (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum SF SF_pos) ≈
        qOfScaled phiSum (2 * N_leaf * SSL * SF) hD1 + qOfScaled (baseSF + cstSF + shiftSum) SF SF_pos := by
      have ha : ∀ a b c d : Q, a + b + (c + d) ≈ c + (a + b + d) := fun a b c d => by
        simp only [Q.add_def, Q.add, Q.eq]; grind
      have hb : qOfScaled baseSF SF SF_pos + qOfScaled cstSF SF SF_pos + qOfScaled shiftSum SF SF_pos ≈
          qOfScaled (baseSF + cstSF + shiftSum) SF SF_pos := by
        simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; grind
      exact Q.eq_trans (ha _ _ _ _) (Q.add_eq_add (Q.eq_refl _) hb)
    refine Q.eq_trans hbcq ?_
    simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; push_cast
    generalize (baseSF + cstSF + shiftSum) = bcs
    generalize (N_leaf : Int) = nl; generalize (SSL : Int) = ss; generalize (SF : Int) = sf
    have h1 : phiSum * sf * (2 * nl * ss * sf) = phiSum * (2 * nl * ss * sf * sf) := by ac_rfl
    have h2 : bcs * (2 * nl * ss * sf) * (2 * nl * ss * sf) = bcs * (2 * nl * ss) * (2 * nl * ss * sf * sf) := by ac_rfl
    rw [Int.add_mul, Int.add_mul, h1, h2]
  refine Q.le_of_eq_of_le hsum ?_
  simp only [qOfScaled, Q.le]; push_cast
  have hsu : (0 : Int) ≤ (SU : Int) := by decide
  have hm := Int.mul_le_mul_of_nonneg_right hle hsu
  have h100 : (SF : Int) = 100 * (SU : Int) := by decide
  have h200 : (200 : Int) = 2 * 100 := rfl
  have hR : (U_num : Int) * (200 * (N_leaf : Int) * (SSL : Int)) * (SU : Int) =
      (U_num : Int) * (2 * (N_leaf : Int) * (SSL : Int) * (SF : Int)) := by
    rw [h100, h200]; ac_rfl
  rw [← hR]; exact hm

private theorem q_leaf_budget_53 (N_leaf U_num : Nat) (_hN : 0 < N_leaf)
    (baseSF cstSF phiSum shiftSum : Int)
    (hD1 : 0 < 2 * N_leaf * SSL * SF) (hD2 : 0 < 2 * SF)
    (hle : phiSum + (2 * (baseSF + cstSF) + shiftSum) * ((N_leaf : Int) * (SSL : Int)) ≤
           (U_num : Int) * (200 * (N_leaf : Int) * (SSL : Int))) :
    qOfScaled baseSF SF SF_pos + qOfScaled cstSF SF SF_pos +
    (qOfScaled phiSum (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum (2 * SF) hD2) ≤q
    qOfScaled (U_num : Int) SU SU_pos := by
  have hsum : qOfScaled baseSF SF SF_pos + qOfScaled cstSF SF SF_pos +
      (qOfScaled phiSum (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum (2 * SF) hD2) ≈
      qOfScaled (phiSum + (2 * (baseSF + cstSF) + shiftSum) * ((N_leaf : Int) * (SSL : Int)))
        (2 * N_leaf * SSL * SF) hD1 := by
    have hbcq : qOfScaled baseSF SF SF_pos + qOfScaled cstSF SF SF_pos +
        (qOfScaled phiSum (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum (2 * SF) hD2) ≈
        qOfScaled phiSum (2 * N_leaf * SSL * SF) hD1 + qOfScaled (2 * (baseSF + cstSF) + shiftSum) (2 * SF) hD2 := by
      have ha : ∀ a b c d : Q, a + b + (c + d) ≈ c + (a + b + d) := fun a b c d => by
        simp only [Q.add_def, Q.add, Q.eq]; grind
      have hb : qOfScaled baseSF SF SF_pos + qOfScaled cstSF SF SF_pos + qOfScaled shiftSum (2 * SF) hD2 ≈
          qOfScaled (2 * (baseSF + cstSF) + shiftSum) (2 * SF) hD2 := by
        simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; push_cast; grind
      exact Q.eq_trans (ha _ _ _ _) (Q.add_eq_add (Q.eq_refl _) hb)
    refine Q.eq_trans hbcq ?_
    simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; push_cast
    generalize (2 * (baseSF + cstSF) + shiftSum) = bcs
    generalize (N_leaf : Int) = nl; generalize (SSL : Int) = ss; generalize (SF : Int) = sf
    have h1 : phiSum * (2 * sf) * (2 * nl * ss * sf) = phiSum * (2 * nl * ss * sf * (2 * sf)) := by ac_rfl
    have h2 : bcs * (2 * nl * ss * sf) * (2 * nl * ss * sf) = bcs * (nl * ss) * (2 * nl * ss * sf * (2 * sf)) := by ac_rfl
    rw [Int.add_mul, Int.add_mul, h1, h2]
  refine Q.le_of_eq_of_le hsum ?_
  simp only [qOfScaled, Q.le]; push_cast
  have hsu : (0 : Int) ≤ (SU : Int) := by decide
  have hm := Int.mul_le_mul_of_nonneg_right hle hsu
  have h100 : (SF : Int) = 100 * (SU : Int) := by decide
  have h200 : (200 : Int) = 2 * 100 := rfl
  have hR : (U_num : Int) * (200 * (N_leaf : Int) * (SSL : Int)) * (SU : Int) =
      (U_num : Int) * (2 * (N_leaf : Int) * (SSL : Int) * (SF : Int)) := by
    rw [h100, h200]; ac_rfl
  rw [← hR]; exact hm

private theorem q_root_lt_53 (N_leaf : Nat) (_hN : 0 < N_leaf) (phiSum shiftSum boundSB : Int)
    (hD1 : 0 < 2 * N_leaf * SSL * SF) (hD2 : 0 < 2 * SF)
    (hlt : (phiSum + shiftSum * ((N_leaf : Int) * (SSL : Int))) * (SB : Int) <
           boundSB * (2 * (N_leaf : Int) * (SSL : Int) * (SF : Int))) :
    qOfScaled phiSum (2 * N_leaf * SSL * SF) hD1 +
    qOfScaled shiftSum (2 * SF) hD2 <q qOfScaled boundSB SB SB_pos := by
  simp only [qOfScaled, Q.add_def, Q.add, Q.lt]
  have h2sf : (0 : Int) < 2 * (SF : Int) := by decide
  have hm := Int.mul_lt_mul_of_pos_right hlt h2sf
  push_cast at hm ⊢
  generalize (N_leaf : Int) = nl at hm ⊢
  generalize (SSL : Int) = ss at hm ⊢
  generalize (SF : Int) = sf at hm ⊢
  generalize (SB : Int) = sb at hm ⊢
  have hL : (phiSum * (2 * sf) + shiftSum * (2 * nl * ss * sf)) * sb =
      (phiSum + shiftSum * (nl * ss)) * sb * (2 * sf) := by
    rw [Int.add_mul, Int.add_mul, Int.add_mul]
    have h1 : phiSum * (2 * sf) * sb = phiSum * sb * (2 * sf) := by ac_rfl
    have h2 : shiftSum * (2 * nl * ss * sf) * sb = shiftSum * (nl * ss) * sb * (2 * sf) := by ac_rfl
    rw [h1, h2]
  have hR : boundSB * (2 * nl * ss * sf * (2 * sf)) = boundSB * (2 * nl * ss * sf) * (2 * sf) := by ac_rfl
  rw [hL, hR]; exact hm

private def scZero : SplitCoeffs := ⟨[], [], [], [], YSHIFT * SF * SC, YSHIFT * SF * SC⟩
private def ptZero : PhiTree := .leaf (YSHIFT * SF) 0 1000000000

private theorem checkSplitCoeffs_scZero (K : Nat) : checkSplitCoeffs K [] [] scZero = true := by
  simp [checkSplitCoeffs, scZero]

private theorem checkPhiAux_ptZero :
    checkPhiAux 4 (YSHIFT * SF) (YSHIFT * SF + 1) 0 1 0 ptZero = some (1000000000, 1000000000, 1) := by
  decide

private theorem checkChunkAllGo_mem (H : CertHeader) (nrows : List (List FlatRow)) :
    ∀ (ch : List (List Int × List Int × LeafAll)), checkChunkAllGo H nrows ch = true →
      ∀ item ∈ ch, checkLeafAll H nrows item.1 item.2.1 item.2.2 = true
  | [], _ => fun _ h => by simp at h
  | (_, _, _) :: rest, h => by
    simp only [checkChunkAllGo, Bool.and_eq_true] at h
    intro item hmem
    rcases List.mem_cons.mp hmem with rfl | hr
    · exact h.1
    · exact checkChunkAllGo_mem H nrows rest h.2 item hr

private theorem checkChunk53Go_mem (H : CertHeader) (nrows : List (List FlatRow)) :
    ∀ (ch : List (List Int × List Int × Leaf53)), checkChunk53Go H nrows ch = true →
      ∀ item ∈ ch, checkLeaf53 H nrows item.1 item.2.1 item.2.2 = true
  | [], _ => fun _ h => by simp at h
  | (_, _, _) :: rest, h => by
    simp only [checkChunk53Go, Bool.and_eq_true] at h
    intro item hmem
    rcases List.mem_cons.mp hmem with rfl | hr
    · exact h.1
    · exact checkChunk53Go_mem H nrows rest h.2 item hr

private theorem fe_plus_fo_abs_le_n (π : Nat → Nat) (f : Nat → Q) (n : Nat)
    (hf : ∀ j, j < n → Q.abs (f j) ≤q Q.one) :
    Q.abs (Q.sumRange (fun j => if π j % 2 = 0 then f j else Q.zero) n) +
    Q.abs (Q.sumRange (fun j => if π j % 2 = 0 then Q.zero else f j) n) ≤q Q.ofNat n := by
  have hE := Q.abs_sumRange_le (fun j => if π j % 2 = 0 then f j else Q.zero) n
  have hO := Q.abs_sumRange_le (fun j => if π j % 2 = 0 then Q.zero else f j) n
  have hsum := Q.add_le_add hE hO
  have hcomb := (Q.sumRange_add
    (fun j => Q.abs (if π j % 2 = 0 then f j else Q.zero))
    (fun j => Q.abs (if π j % 2 = 0 then Q.zero else f j)) n).symm
  have hpw := Q.sumRange_add_le
    (fun j => Q.abs (if π j % 2 = 0 then f j else Q.zero) + Q.abs (if π j % 2 = 0 then Q.zero else f j))
    (fun _ => Q.one) n (fun j hj => by
      split
      · exact Q.le_of_eq_of_le (Q.eq_trans (Q.add_eq_add (Q.eq_refl _) (by simp only [Q.abs, Q.zero, Q.ofInt, Q.eq]; decide)) (Q.add_zero _)) (hf j hj)
      · exact Q.le_of_eq_of_le (Q.eq_trans (Q.add_eq_add (by simp only [Q.abs, Q.zero, Q.ofInt, Q.eq]; decide) (Q.eq_refl _)) (Q.zero_add _)) (hf j hj))
  exact Q.le_trans (Q.le_of_le_of_eq hsum hcomb)
    (Q.le_of_le_of_eq hpw (Q.eq_trans (Q.sumRange_const Q.one n) (Q.mul_one _)))

private theorem gp_eq_fe_fo_plus_end (π : Nat → Nat) (f : Nat → Q) (n : Nat) :
    Q.sumRange f (n + 1) ≈
    Q.sumRange (fun j => if π j % 2 = 0 then f j else Q.zero) n +
    Q.sumRange (fun j => if π j % 2 = 0 then Q.zero else f j) n + f n := by
  simp only [Q.sumRange]
  apply Q.add_eq_add _ (Q.eq_refl _)
  refine Q.eq_trans (Q.sumRange_eq f
    (fun j => (if π j % 2 = 0 then f j else Q.zero) + (if π j % 2 = 0 then Q.zero else f j)) n
    (fun j _ => by
      split
      · exact (Q.add_zero _).symm
      · exact (Q.zero_add _).symm)) ?_
  exact Q.sumRange_add _ _ n

/-! ## Section 1: Exact Run-Sum Multiplicity, Weighted-Collision Slack & Reversal Invariance -/

/-- Exact run-sum multiplicity `r_π(s) = #{0 ≤ i < j ≤ n : P(j) - P(i) = s}`. -/
def runMult (n : Nat) (π : Nat → Nat) (s : Nat) : Nat :=
  (allConsecSums n π).countP (· == s)

/-- Exact nonnegative kernel-weighted arithmetic slack dropped by `indicator_to_kernel_bound`:
    `∑_{s=1}^T (Λ(s) · 1_{r_π(s)=0} + (1 - Λ(s)) · (r_π(s) - 1)_+)`. -/
def arithSlack (n : Nat) (π : Nat → Nat) (Λ : Nat → Q) : Q :=
  Q.sumRange (fun s =>
    if runMult n π (s + 1) = 0 then Λ (s + 1)
    else Q.ofNat (runMult n π (s + 1) - 1) * (Q.one - Λ (s + 1))) (rangeSum π 0 n)

/-- Excess `L^1` run-sum collisions in the under-saturated upper half `[T/2, T]`:
    `∑_{s ∈ [T/2, T]} (r_π(s) - 1)_+`. -/
def upperHalfExcessCollisions (n : Nat) (π : Nat → Nat) : Nat :=
  let T := rangeSum π 0 n
  sumTo (fun s => if T ≤ 2 * (s + 1) then runMult n π (s + 1) - 1 else 0) T

/-- Excess `L^2` additive energy in the upper half `[T/2, T]`:
    `∑_{s ∈ [T/2, T]} r_π(s) (r_π(s) - 1) = ∑ r^2 - ∑ r`. -/
def upperHalfL2Excess (n : Nat) (π : Nat → Nat) : Nat :=
  let T := rangeSum π 0 n
  sumTo (fun s => if T ≤ 2 * (s + 1) then runMult n π (s + 1) * (runMult n π (s + 1) - 1) else 0) T

private theorem countP_flatMap {α β : Type} (p : β → Bool) (f : α → List β) :
    ∀ (l : List α), (l.flatMap f).countP p = ((l.map fun a => (f a).countP p).sum)
  | [] => rfl
  | a :: as => by
    simp only [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons, countP_flatMap p f as]

private theorem countP_map_eq {α β : Type} (p : β → Bool) (f : α → β) :
    ∀ (l : List α), (l.map f).countP p = ((l.map fun a => if p (f a) then 1 else 0).sum)
  | [] => rfl
  | a :: as => by
    simp only [List.map_cons, List.countP_cons, List.sum_cons, countP_map_eq p f as]
    split <;> omega

private theorem sumTo_tri_rev (g : Nat → Nat → Nat) :
    ∀ n : Nat,
      sumTo (fun i => sumTo (fun d => g (n - (i + d + 1)) (n - i)) (n - i)) n =
      sumTo (fun i => sumTo (fun d => g i (i + d + 1)) (n - i)) n
  | 0 => rfl
  | n + 1 => by
    -- Peel i = 0 from LHS and j = n + 1 (last d = n - i) from RHS!
    have hL : sumTo (fun i => sumTo (fun d => g (n + 1 - (i + d + 1)) (n + 1 - i)) (n + 1 - i)) (n + 1) =
        sumTo (fun d => g (n - d) (n + 1)) (n + 1) +
        sumTo (fun i => sumTo (fun d => g (n - (i + d + 1)) (n - i)) (n - i)) n := by
      have hsh : ∀ (f : Nat → Nat) (k : Nat), sumTo f (k + 1) = f 0 + sumTo (fun i => f (i + 1)) k := by
        intro f k; induction k with
        | zero => simp [sumTo]
        | succ k ihk =>
          change sumTo f (k + 1) + f (k + 1) = f 0 + (sumTo (fun i => f (i + 1)) k + f (k + 1))
          omega
      rw [hsh]
      congr 1
      · apply sumTo_ext; intro d hd
        have e1 : n + 1 - (0 + d + 1) = n - d := by omega
        have e2 : n + 1 - 0 = n + 1 := by omega
        rw [e1, e2]
      · apply sumTo_ext; intro i hi
        have e1 : n + 1 - (i + 1) = n - i := by omega
        rw [e1]
        apply sumTo_ext; intro d hd
        have e2 : n + 1 - (i + 1 + d + 1) = n - (i + d + 1) := by omega
        rw [e2]
    have hR : sumTo (fun i => sumTo (fun d => g i (i + d + 1)) (n + 1 - i)) (n + 1) =
        sumTo (fun i => g i (n + 1)) (n + 1) +
        sumTo (fun i => sumTo (fun d => g i (i + d + 1)) (n - i)) n := by
      have hlast : sumTo (fun i => sumTo (fun d => g i (i + d + 1)) (n + 1 - i)) (n + 1) =
          sumTo (fun i => sumTo (fun d => g i (i + d + 1)) (n + 1 - i)) n + g n (n + 1) := by
        have e1 : n + 1 - n = 1 := by omega
        simp only [sumTo, e1, Nat.zero_add]
      have hsplit : sumTo (fun i => sumTo (fun d => g i (i + d + 1)) (n + 1 - i)) n =
          sumTo (fun i => sumTo (fun d => g i (i + d + 1)) (n - i)) n +
          sumTo (fun i => g i (n + 1)) n := by
        rw [← sumTo_add]
        apply sumTo_ext; intro i hi
        have e1 : n + 1 - i = (n - i) + 1 := by omega
        have e2 : i + (n - i) + 1 = n + 1 := by omega
        rw [e1]; simp only [sumTo, e2]
      rw [hlast, hsplit]; simp only [sumTo]; omega
    have hcol : sumTo (fun d => g (n - d) (n + 1)) (n + 1) = sumTo (fun i => g i (n + 1)) (n + 1) := by
      have h := sumTo_rev (fun i => g i (n + 1)) (n + 1)
      simpa only [show ∀ d, n + 1 - 1 - d = n - d by intro d; omega] using h
    rw [hL, hR, hcol, sumTo_tri_rev g n]

/-- Reversal preserves EVERY individual run-sum multiplicity identically. -/
theorem runMult_rev (n : Nat) (π : Nat → Nat) (s : Nat) :
    runMult n (revPerm n π) s = runMult n π s := by
  have hform : ∀ (σ : Nat → Nat),
      runMult n σ s = sumTo (fun i => sumTo (fun d => if rangeSum σ i (d + 1) == s then 1 else 0) (n - i)) n := by
    intro σ
    unfold runMult allConsecSums
    rw [countP_flatMap]
    have hm : ((List.range n).map fun i => ((List.range (n - i)).map fun d => segSum σ i (i + d)).countP (· == s)) =
        (List.range n).map fun i => sumTo (fun d => if rangeSum σ i (d + 1) == s then 1 else 0) (n - i) := by
      apply List.map_congr_left; intro i _
      rw [countP_map_eq, ← sum_map_range]
      congr 1; apply List.map_congr_left; intro d _
      have e : i + d + 1 - i = d + 1 := by omega
      simp only [segSum, e]
    rw [hm, sum_map_range]
  rw [hform (revPerm n π), hform π]
  have h1 : sumTo (fun i => sumTo (fun d => if rangeSum (revPerm n π) i (d + 1) == s then 1 else 0) (n - i)) n =
      sumTo (fun i => sumTo (fun d => if rangeSum π (n - (i + d + 1)) ((n - i) - (n - (i + d + 1))) == s then 1 else 0) (n - i)) n := by
    apply sumTo_ext; intro i hi
    apply sumTo_ext; intro d hd
    have hrev := rangeSum_rev π n i (d + 1) (by omega)
    have e1 : n - i - (d + 1) = n - (i + d + 1) := by omega
    have e2 : (n - i) - (n - (i + d + 1)) = d + 1 := by omega
    rw [hrev, e1, e2]
  have h2 : sumTo (fun i => sumTo (fun d => if rangeSum π i ((i + d + 1) - i) == s then 1 else 0) (n - i)) n =
      sumTo (fun i => sumTo (fun d => if rangeSum π i (d + 1) == s then 1 else 0) (n - i)) n := by
    apply sumTo_ext; intro i _
    apply sumTo_ext; intro d _
    have e : i + d + 1 - i = d + 1 := by omega
    rw [e]
  rw [h1, ← h2]
  exact sumTo_tri_rev (fun a b => if rangeSum π a (b - a) == s then 1 else 0) n

theorem upperHalfExcessCollisions_rev (n : Nat) (π : Nat → Nat) :
    upperHalfExcessCollisions n (revPerm n π) = upperHalfExcessCollisions n π := by
  unfold upperHalfExcessCollisions
  rw [rangeSum_rev_full π n]
  apply sumTo_ext; intro s _
  rw [runMult_rev n π (s + 1)]

theorem arithSlack_rev (n : Nat) (π : Nat → Nat) (Λ : Nat → Q) :
    arithSlack n (revPerm n π) Λ ≈ arithSlack n π Λ := by
  unfold arithSlack
  rw [rangeSum_rev_full π n]
  apply Q.sumRange_eq; intro s _
  rw [runMult_rev n π (s + 1)]
  exact Q.eq_refl _

theorem arithSlack_nonneg (n : Nat) (π : Nat → Nat) (Λ : Nat → Q)
    (hΛ0 : ∀ s, 1 ≤ s → s ≤ rangeSum π 0 n → Q.zero ≤q Λ s)
    (hΛ1 : ∀ s, 1 ≤ s → s ≤ rangeSum π 0 n → Λ s ≤q Q.one) :
    Q.zero ≤q arithSlack n π Λ := by
  unfold arithSlack
  have h0 : Q.zero ≈ Q.sumRange (fun _ => Q.zero) (rangeSum π 0 n) :=
    (Q.eq_trans (Q.sumRange_const Q.zero _) (Q.mul_zero _)).symm
  refine Q.le_of_eq_of_le h0 (Q.sumRange_add_le _ _ _ fun s hs => ?_)
  split
  · exact hΛ0 (s + 1) (by omega) (by omega)
  · have h1m : Q.zero ≤q Q.one - Λ (s + 1) :=
      Q.le_of_eq_of_le (Q.sub_self (Λ (s + 1))).symm (Q.sub_le_sub (hΛ1 (s + 1) (by omega) (by omega)) (Q.le_refl _))
    exact Q.le_of_eq_of_le (Q.zero_mul _).symm
      (Q.mul_le_mul_of_nonneg_right h1m (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))

private theorem mult_range_sum (F : Nat → Q) (T : Nat) :
    ∀ (l : List Nat), (∀ x ∈ l, 1 ≤ x ∧ x ≤ T) →
      Q.sumRange (fun s => Q.ofNat (l.countP (· == s + 1)) * F (s + 1)) T ≈ Q.sumList (l.map F)
  | [], _ => by
    have h0 : Q.sumRange (fun s => Q.ofNat 0 * F (s + 1)) T ≈ Q.sumRange (fun _ => Q.zero) T :=
      Q.sumRange_eq _ _ T (fun s _ => Q.zero_mul _)
    exact Q.eq_trans h0 (Q.eq_trans (Q.sumRange_const Q.zero T) (Q.mul_zero _))
  | x :: xs, hb => by
    have hx := hb x List.mem_cons_self
    have ih := mult_range_sum F T xs (fun y hy => hb y (List.mem_cons_of_mem x hy))
    have hsplit : Q.sumRange (fun s => Q.ofNat ((x :: xs).countP (· == s + 1)) * F (s + 1)) T ≈
        Q.sumRange (fun s => (if x = s + 1 then F (s + 1) else Q.zero) +
                             Q.ofNat (xs.countP (· == s + 1)) * F (s + 1)) T := by
      apply Q.sumRange_eq; intro s _
      simp only [List.countP_cons, beq_iff_eq]
      split
      · rename_i heq
        have h1 : Q.ofNat (xs.countP (· == s + 1) + 1) ≈ Q.one + Q.ofNat (xs.countP (· == s + 1)) := by
          simp only [Q.add_def, Q.ofNat, Q.one, Q.ofInt, Q.add, Q.eq]; push_cast; omega
        exact Q.eq_trans (Q.mul_eq_mul h1 (Q.eq_refl _))
          (Q.eq_trans (Q.right_distrib _ _ _) (Q.add_eq_add (Q.one_mul _) (Q.eq_refl _)))
      · exact (Q.zero_add _).symm
    have hdelta : ∀ (K : Nat) (y : Nat), 1 ≤ y → y ≤ K →
        Q.sumRange (fun s => if y = s + 1 then F (s + 1) else Q.zero) K ≈ F y := by
      intro K
      induction K with
      | zero => intro y hy1 hy2; omega
      | succ K ihK =>
        intro y hy1 hy2
        simp only [Q.sumRange]
        by_cases hyK : y = K + 1
        · subst hyK
          have h0 : Q.sumRange (fun s => if K + 1 = s + 1 then F (s + 1) else Q.zero) K ≈ Q.zero := by
            have he := Q.sumRange_eq (fun s => if K + 1 = s + 1 then F (s + 1) else Q.zero) (fun _ => Q.zero) K (fun s hs => by
              have hne : ¬ (K + 1 = s + 1) := by omega
              simp only [hne, ↓reduceIte]; exact Q.eq_refl _)
            exact Q.eq_trans he (Q.eq_trans (Q.sumRange_const Q.zero K) (Q.mul_zero _))
          simp only [↓reduceIte]
          exact Q.eq_trans (Q.add_eq_add h0 (Q.eq_refl _)) (Q.zero_add _)
        · simp only [hyK, ↓reduceIte]
          exact Q.eq_trans (Q.add_zero _) (ihK y hy1 (by omega))
    have hadd := Q.sumRange_add (fun s => if x = s + 1 then F (s + 1) else Q.zero)
      (fun s => Q.ofNat (xs.countP (· == s + 1)) * F (s + 1)) T
    simp only [List.map_cons, Q.sumList]
    exact Q.eq_trans hsplit (Q.eq_trans hadd (Q.add_eq_add (hdelta T x hx.1 hx.2) ih))

private theorem distinct_count_eq_ind_sum (l : List Nat) (T : Nat) (hb : ∀ x ∈ l, 1 ≤ x ∧ x ≤ T) :
    l.eraseDups.length = sumTo (fun s => if 1 ≤ l.countP (· == s + 1) then 1 else 0) T := by
  have hnd := nodup_eraseDups l
  have hmem_iff : ∀ y, y ∈ l.eraseDups ↔ 1 ≤ l.countP (· == y) := by
    intro y
    rw [List.mem_eraseDups, List.countP_eq_length_filter]
    constructor
    · intro hy
      have hne : (l.filter (· == y)) ≠ [] := by
        intro hnil
        have : y ∈ l.filter (· == y) := List.mem_filter.mpr ⟨hy, by simp⟩
        rw [hnil] at this; cases this
      cases hf : l.filter (· == y) with
      | nil => exact absurd hf hne
      | cons _ _ => simp
    · intro hlen
      cases hf : l.filter (· == y) with
      | nil => rw [hf] at hlen; simp at hlen
      | cons a as =>
        have ha : a ∈ l.filter (· == y) := by rw [hf]; exact List.mem_cons_self
        have ⟨hal, hay⟩ := List.mem_filter.mp ha
        have hEq : a = y := by simpa using hay
        rwa [← hEq]
  have hcount : ∀ (K : Nat) (u : List Nat), u.Nodup → (∀ x ∈ u, 1 ≤ x ∧ x ≤ K) →
      u.length = sumTo (fun s => if s + 1 ∈ u then 1 else 0) K := by
    intro K
    induction K with
    | zero =>
      intro u _ hbu
      cases u with
      | nil => simp [sumTo]
      | cons x _ => have := hbu x List.mem_cons_self; omega
    | succ K ih =>
      intro u hndu hbu
      simp only [sumTo]
      by_cases hm : K + 1 ∈ u
      · have hnd' : (u.erase (K + 1)).Nodup := List.Nodup.sublist List.erase_sublist hndu
        have hbu' : ∀ x ∈ u.erase (K + 1), 1 ≤ x ∧ x ≤ K := by
          intro x hx
          have h1 := hbu x (List.mem_of_mem_erase hx)
          have hne : x ≠ K + 1 := fun h => List.Nodup.not_mem_erase hndu (h ▸ hx)
          omega
        have hih := ih (u.erase (K + 1)) hnd' hbu'
        have heq_s : sumTo (fun s => if s + 1 ∈ u.erase (K + 1) then 1 else 0) K =
            sumTo (fun s => if s + 1 ∈ u then 1 else 0) K := by
          apply sumTo_ext; intro s hs
          have hne : s + 1 ≠ K + 1 := by omega
          have hiff : s + 1 ∈ u.erase (K + 1) ↔ s + 1 ∈ u :=
            ⟨List.mem_of_mem_erase, fun h => mem_erase_of_ne h hne⟩
          by_cases h : s + 1 ∈ u
          · simp [h, hiff.mpr h]
          · simp [h, show s + 1 ∉ u.erase (K + 1) from fun h' => h (hiff.mp h')]
        have her := length_erase_lt hm
        simp only [hm, ↓reduceIte]; omega
      · have hbu' : ∀ x ∈ u, 1 ≤ x ∧ x ≤ K := by
          intro x hx; have h1 := hbu x hx; have hne : x ≠ K + 1 := fun h => hm (h ▸ hx); omega
        have hih := ih u hndu hbu'
        simp only [hm, ↓reduceIte]; omega
  rw [hcount T l.eraseDups hnd (fun x hx => hb x (List.mem_eraseDups.mp hx))]
  apply sumTo_ext; intro s _
  by_cases h : s + 1 ∈ l.eraseDups
  · simp [h, (hmem_iff (s + 1)).mp h]
  · have hnot : ¬ (1 ≤ l.countP (· == s + 1)) := fun hc => h ((hmem_iff (s + 1)).mpr hc)
    simp [h, hnot]

private theorem sumList_allConsecSums (n : Nat) (π : Nat → Nat) (F : Nat → Q) :
    Q.sumList ((allConsecSums n π).map F) ≈ pairSumQ n (rangeSum π 0) F := by
  have hfm : ∀ (l : List Nat) (g : Nat → List Nat),
      Q.sumList ((l.flatMap g).map F) ≈ Q.sumList (l.map fun u => Q.sumList ((g u).map F)) := by
    intro l g
    induction l with
    | nil => exact Q.eq_refl _
    | cons u us ih =>
      simp only [List.flatMap_cons, List.map_append, List.map_cons, Q.sumList]
      exact Q.eq_trans (Q.sumList_append _ _) (Q.add_eq_add (Q.eq_refl _) ih)
  unfold allConsecSums pairSumQ
  have h1 := hfm (List.range n) (fun u => (List.range (n - u)).map fun d => segSum π u (u + d))
  have h2 := Q.sumRange_eq_sumList_map
    (fun i => Q.sumRange (fun d => F (rangeSum π 0 (i + d + 1) - rangeSum π 0 i)) (n - i)) n
  have h3 : Q.sumList ((List.range n).map fun u =>
      Q.sumList (((List.range (n - u)).map fun d => segSum π u (u + d)).map F)) ≈
      Q.sumList ((List.range n).map fun u =>
        Q.sumRange (fun d => F (rangeSum π 0 (u + d + 1) - rangeSum π 0 u)) (n - u)) := by
    have hext : ∀ (ls : List Nat) (f1 f2 : Nat → Q), (∀ x ∈ ls, f1 x ≈ f2 x) →
        Q.sumList (ls.map f1) ≈ Q.sumList (ls.map f2) := by
      intro ls f1 f2 h
      induction ls with
      | nil => exact Q.eq_refl _
      | cons x xs ih =>
        simp only [List.map_cons, Q.sumList]
        exact Q.add_eq_add (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))
    apply hext; intro u _
    rw [List.map_map]
    have hs := (Q.sumRange_eq_sumList_map (fun d => F (segSum π u (u + d))) (n - u)).symm
    have hseg : Q.sumRange (fun d => F (segSum π u (u + d))) (n - u) ≈
        Q.sumRange (fun d => F (rangeSum π 0 (u + d + 1) - rangeSum π 0 u)) (n - u) := by
      apply Q.sumRange_eq; intro d _
      have hse := seg_eq π u d
      have e1 : u + (d + 1) = u + d + 1 := by omega
      rw [e1] at hse
      have hdiff : segSum π u (u + d) = rangeSum π 0 (u + d + 1) - rangeSum π 0 u := by omega
      rw [hdiff]; exact Q.eq_refl _
    exact Q.eq_trans hs hseg
  exact Q.eq_trans h1 (Q.eq_trans h3 h2.symm)

/-- **Exact Indicator-to-Kernel Identity:**
    For EVERY permutation `π` of `{1..n}` and EVERY kernel `Λ : Nat → Q`:
      `distinctSumCount n π + arithSlack n π Λ = T + ∑_{s=1}^T Λ(s) - ∑_{0 ≤ i < j ≤ n} Λ(P(j) - P(i))`. -/
theorem indicator_to_kernel_exact (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (Λ : Nat → Q) :
    Q.ofNat (distinctSumCount n π) + arithSlack n π Λ ≈
      Q.ofNat (rangeSum π 0 n) +
      Q.sumRange (fun s => Λ (s + 1)) (rangeSum π 0 n) -
      pairSumQ n (rangeSum π 0) Λ := by
  let T := rangeSum π 0 n
  let l := allConsecSums n π
  have hb : ∀ x ∈ l, 1 ≤ x ∧ x ≤ T := fun x hx => sum_bounds n π (fun i hi => (hp.1 i hi).1) x hx
  have hS : Q.ofNat (distinctSumCount n π) ≈
      Q.sumRange (fun s => Q.ofNat (if 1 ≤ l.countP (· == s + 1) then 1 else 0)) T := by
    unfold distinctSumCount
    rw [distinct_count_eq_ind_sum l T hb]
    exact (Q.sumRange_ofNat _ T).symm
  have hLHS : Q.ofNat (distinctSumCount n π) + arithSlack n π Λ ≈
      Q.sumRange (fun s =>
        Λ (s + 1) + (Q.ofNat (l.countP (· == s + 1)) - Q.ofNat (l.countP (· == s + 1)) * Λ (s + 1))) T := by
    refine Q.eq_trans (Q.add_eq_add hS (Q.eq_refl _)) ?_
    refine Q.eq_trans (Q.sumRange_add _ _ T).symm ?_
    apply Q.sumRange_eq; intro s _
    change Q.ofNat (if 1 ≤ l.countP (· == s + 1) then 1 else 0) +
        (if l.countP (· == s + 1) = 0 then Λ (s + 1) else Q.ofNat (l.countP (· == s + 1) - 1) * (Q.one - Λ (s + 1))) ≈ _
    generalize hr : l.countP (· == s + 1) = r
    cases r with
    | zero =>
      simp only [show 1 ≤ 0 ↔ False by decide, ↓reduceIte]
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.ofNat, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind
    | succ r =>
      have h1 : 1 ≤ r + 1 := by omega
      have h2 : ¬ (r + 1 = 0) := by omega
      simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel]
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.ofNat, Q.one, Q.ofInt, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]
      push_cast; grind
  have hR1 := Q.sumRange_add (fun s => Λ (s + 1))
    (fun s => Q.ofNat (l.countP (· == s + 1)) - Q.ofNat (l.countP (· == s + 1)) * Λ (s + 1)) T
  have hR2 := Q.sumRange_sub (fun s => Q.ofNat (l.countP (· == s + 1)))
    (fun s => Q.ofNat (l.countP (· == s + 1)) * Λ (s + 1)) T
  have hmult_one : Q.sumRange (fun s => Q.ofNat (l.countP (· == s + 1))) T ≈ Q.ofNat T := by
    have h1 := Q.sumRange_eq (fun s => Q.ofNat (l.countP (· == s + 1)))
      (fun s => Q.ofNat (l.countP (· == s + 1)) * Q.one) T (fun _ _ => (Q.mul_one _).symm)
    have h2 := mult_range_sum (fun _ => Q.one) T l hb
    have h3 : Q.sumList (l.map fun _ => Q.one) ≈ Q.ofNat l.length := by
      clear h1 h2 hS hLHS hR1 hR2 hb
      induction l with
      | nil => exact Q.eq_refl _
      | cons _ xs ih =>
        simp only [List.map_cons, Q.sumList, List.length_cons]
        have h4 : Q.one + Q.ofNat xs.length ≈ Q.ofNat (xs.length + 1) := by
          simp only [Q.add_def, Q.one, Q.ofInt, Q.ofNat, Q.add, Q.eq]; push_cast; omega
        exact Q.eq_trans (Q.add_eq_add (Q.eq_refl Q.one) ih) h4
    have hlen : l.length = T := by
      have htri : 2 * (allConsecSums n π).length = n * (n + 1) := by
        have hlen_all : ∀ m : Nat, ((List.range m).flatMap fun u =>
            (List.range (m - u)).map fun d => segSum π u (u + d)).length = sumTo (fun u => m - u) m := by
          intro m
          have hfl : ∀ (ls : List Nat) (g : Nat → List Nat),
              (ls.flatMap g).length = (ls.map fun u => (g u).length).sum := by
            intro ls g; induction ls with | nil => simp | cons a as ih => simp [ih]
          rw [hfl]
          have : ((List.range m).map fun u => ((List.range (m - u)).map fun d => segSum π u (u + d)).length) =
              (List.range m).map fun u => m - u := by
            apply List.map_congr_left; intro u _; simp
          rw [this, sum_map_range]
        have hsum_tri : ∀ m : Nat, 2 * sumTo (fun u => m - u) m = m * (m + 1) := by
          intro m; induction m with
          | zero => simp [sumTo]
          | succ m ihm =>
            have hst : sumTo (fun u => m + 1 - u) (m + 1) = sumTo (fun u => m - u) m + (m + 1) := by
              have h1 : sumTo (fun u => m + 1 - u) (m + 1) = sumTo (fun u => m + 1 - u) m + 1 := by simp only [sumTo]; omega
              have h2 : sumTo (fun u => m + 1 - u) m = sumTo (fun u => m - u) m + m := by
                have h3 : sumTo (fun u => m + 1 - u) m = sumTo (fun u => (m - u) + 1) m := sumTo_ext _ _ m (fun u hu => by omega)
                rw [h3, sumTo_add]
                have hones : ∀ k : Nat, sumTo (fun _ => 1) k = k := fun k => by induction k with | zero => rfl | succ k ihk => simp [sumTo, ihk]
                rw [hones]
              omega
            rw [hst]
            have e : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by simp only [Nat.add_mul, Nat.mul_add]; omega
            omega
        unfold allConsecSums; rw [hlen_all n, hsum_tri n]
      have hT := perm_total_eq n π hp
      dsimp [l, T]; omega
    rw [hlen] at h3
    exact Q.eq_trans h1 (Q.eq_trans h2 h3)
  have hmult_Λ : Q.sumRange (fun s => Q.ofNat (l.countP (· == s + 1)) * Λ (s + 1)) T ≈
      pairSumQ n (rangeSum π 0) Λ :=
    Q.eq_trans (mult_range_sum Λ T l hb) (sumList_allConsecSums n π Λ)
  have hfinal : Q.sumRange (fun s => Λ (s + 1)) T + (Q.ofNat T - pairSumQ n (rangeSum π 0) Λ) ≈
      Q.ofNat T + Q.sumRange (fun s => Λ (s + 1)) T - pairSumQ n (rangeSum π 0) Λ := by
    simp only [Q.add_def, Q.sub_def, Q.eq, Q.add, Q.sub, Q.neg]; grind
  exact Q.eq_trans hLHS
    (Q.eq_trans hR1
      (Q.eq_trans (Q.add_eq_add (Q.eq_refl _) (Q.eq_trans hR2 (Q.sub_eq_sub hmult_one hmult_Λ)))
        hfinal))

/-- Lower bound on `arithSlack` from upper-half excess collisions whenever `Λ(s) ≤ 1/20` on `[T/2, T]`. -/
theorem upperHalf_excess_le_arithSlack_of_tail (n : Nat) (π : Nat → Nat) (Λ : Nat → Q)
    (hΛ0 : ∀ s, 1 ≤ s → s ≤ rangeSum π 0 n → Q.zero ≤q Λ s)
    (hΛ1 : ∀ s, 1 ≤ s → s ≤ rangeSum π 0 n → Λ s ≤q Q.one)
    (htail : ∀ s, 1 ≤ s → s ≤ rangeSum π 0 n → rangeSum π 0 n ≤ 2 * s → Λ s ≤q qOfScaled 1 20 (by decide)) :
    qOfScaled 19 20 (by decide) * Q.ofNat (upperHalfExcessCollisions n π) ≤q arithSlack n π Λ := by
  let T := rangeSum π 0 n
  have hsum_nat : qOfScaled 19 20 (by decide) * Q.ofNat (upperHalfExcessCollisions n π) ≈
      Q.sumRange (fun s => qOfScaled 19 20 (by decide) *
        Q.ofNat (if T ≤ 2 * (s + 1) then runMult n π (s + 1) - 1 else 0)) T := by
    unfold upperHalfExcessCollisions
    have h1 := Q.sumRange_ofNat (fun s => if T ≤ 2 * (s + 1) then runMult n π (s + 1) - 1 else 0) T
    exact Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) h1.symm) (Q.sumRange_mul_left _ _ T).symm
  refine Q.le_of_eq_of_le hsum_nat ?_
  unfold arithSlack
  apply Q.sumRange_add_le; intro s hs
  by_cases hup : T ≤ 2 * (s + 1)
  · simp only [hup, ↓reduceIte]
    cases hr : runMult n π (s + 1) with
    | zero =>
      simp only [↓reduceIte, Nat.zero_sub]
      exact Q.le_of_eq_of_le (Q.mul_zero _) (hΛ0 (s + 1) (by omega) (by omega))
    | succ r =>
      have hne : ¬ (r + 1 = 0) := by omega
      simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
      have h1m : qOfScaled 19 20 (by decide) ≤q Q.one - Λ (s + 1) := by
        have ht := htail (s + 1) (by omega) (by omega) hup
        have hsub := Q.sub_le_sub (Q.le_refl Q.one) ht
        have heq : Q.one - qOfScaled 1 20 (by decide) ≈ qOfScaled 19 20 (by decide) := by
          simp only [qOfScaled, Q.sub_def, Q.one, Q.ofInt, Q.sub, Q.add, Q.neg, Q.eq]; decide
        exact Q.le_of_eq_of_le heq.symm hsub
      exact Q.le_of_eq_of_le (Q.mul_comm _ _)
        (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) h1m)
  · simp only [hup, ↓reduceIte]
    refine Q.le_of_eq_of_le (Q.mul_zero _) ?_
    split
    · exact hΛ0 (s + 1) (by omega) (by omega)
    · have h1m : Q.zero ≤q Q.one - Λ (s + 1) :=
        Q.le_of_eq_of_le (Q.sub_self (Λ (s + 1))).symm (Q.sub_le_sub (hΛ1 (s + 1) (by omega) (by omega)) (Q.le_refl _))
      exact Q.le_of_eq_of_le (Q.zero_mul _).symm
        (Q.mul_le_mul_of_nonneg_right h1m (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))

/-- Bounded-multiplicity upper-half `L^2` excess implies `L^1` excess collisions:
    if `r_π(s) ≤ M` on `[T/2, T]`, then `upperHalfL2Excess n π ≤ M * upperHalfExcessCollisions n π`. -/
theorem upperHalfL2Excess_le_mul_excess (n M : Nat) (π : Nat → Nat)
    (hbdd : ∀ s, rangeSum π 0 n ≤ 2 * s → runMult n π s ≤ M) :
    upperHalfL2Excess n π ≤ M * upperHalfExcessCollisions n π := by
  have hmul_sum : ∀ (f : Nat → Nat) (k : Nat), M * sumTo f k = sumTo (fun s => M * f s) k := by
    intro f k; induction k with
    | zero => simp [sumTo]
    | succ k ih => simp only [sumTo, Nat.mul_add, ih]
  have hsum_mono : ∀ (f g : Nat → Nat) (k : Nat), (∀ s, s < k → f s ≤ g s) → sumTo f k ≤ sumTo g k := by
    intro f g k hle; induction k with
    | zero => exact Nat.le_refl 0
    | succ k ih =>
      simp only [sumTo]
      exact Nat.add_le_add (ih (fun s hs => hle s (by omega))) (hle k (by omega))
  unfold upperHalfL2Excess upperHalfExcessCollisions
  rw [hmul_sum]
  apply hsum_mono; intro s _
  split
  · rename_i hup
    exact Nat.mul_le_mul_right _ (hbdd (s + 1) hup)
  · simp

/-! ## Section 2: Certified Upper-Half Kernel Tail Bound (`Λ_C(s) ≤ 1/20` on `[T/2, T]`) -/

/-- Exact 3-piece degree-12 Bernstein certificate (`D = 5`) proving `5000 - trigToPoly(ap_C)(u) ≥ 0`
    on `u ∈ [-1, -2/5]`, i.e., `Λ_C(u) ≤ 1/20` (hence `1 - Λ_C(u) ≥ 19/20`). -/
def tailBernPieces : List (Int × Int × List Int) := [
  (-5, -4, [1220214843750, 14658496093750, 80029335937500, 265307574218750, 596475814843750,
            957260410937500, 1122058506125000, 965886530537500, 605157690211250, 268957131328750,
            80493692443900, 14573119496230, 1208007724002]),
  (-4, -3, [1208007724002, 14419065879818, 78799102663368, 260924022622170, 583697405267990,
            930431164658788, 1084668875161952, 932171184800212, 586010752342990, 262567670365330,
            79469175197368, 14557979417682, 1217768903002]),
  (-3, -2, [1217768903002, 14668474254366, 80684618400892, 267333630975510, 592441101728890,
            921668261875116, 1027244864944168, 821243087505996, 463121673627790, 177007148417910,
            42327941223932, 5329397212766, 212030929662])
]

theorem h_tail_bern :
    let pTail := polySub [5000] (trigToPoly E34AllUpper.certHeader.ap_nums)
    checkBernPieces (polySubstScale 5 pTail) (pTail.length - 1) (-5) (-2) tailBernPieces = true := by
  decide +kernel

theorem tail_bern_sound :
    ∀ u : Q, -Q.one ≤q u → u ≤q qOfScaled (-2) 5 (by decide) →
      polyEvalInt (trigToPoly E34AllUpper.certHeader.ap_nums) u ≤q Q.ofInt 5000 := by
  intro u huLo huHi
  let pTail := polySub [5000] (trigToPoly E34AllUpper.certHeader.ap_nums)
  let d := pTail.length - 1
  let pScaled := polySubstScale 5 pTail
  have hpcs : checkBernPieces pScaled d (-5) (-2) tailBernPieces = true := h_tail_bern
  let x := Q.ofInt 5 * u
  have hxLo : Q.ofInt (-5) ≤q x := by
    have h1 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.le]; decide : Q.zero ≤q Q.ofInt 5) huLo
    exact Q.le_of_eq_of_le (by simp only [Q.mul_def, Q.neg_def, Q.one, Q.ofInt, Q.mul, Q.neg, Q.eq]; decide) h1
  have hxHi : x ≤q Q.ofInt (-2) := by
    have h1 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.le]; decide : Q.zero ≤q Q.ofInt 5) huHi
    exact Q.le_of_le_of_eq h1 (by simp only [qOfScaled, Q.mul_def, Q.ofInt, Q.mul, Q.eq]; decide)
  have hwalk : ∀ (cur : Int) (pcs : List (Int × Int × List Int)),
      checkBernPieces pScaled d cur (-2) pcs = true →
      (Q.ofInt cur ≤q x ∧ x ≤q Q.ofInt (-2)) →
      (pcs = [] → False) →
      Q.zero ≤q polyEvalInt pScaled x := by
    intro cur pcs
    induction pcs generalizing cur with
    | nil => intro _ _ hne; exact absurd rfl hne
    | cons pc rest ih =>
      rcases pc with ⟨a, b, cs⟩
      intro h ⟨hlo, hhi⟩ _
      simp only [checkBernPieces, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨ha_eq, hab⟩, _⟩, hcs_nn⟩, htrim⟩, hrest⟩ := h
      subst ha_eq
      rcases Q.le_total x (Q.ofInt b) with hxb | hbx
      · have hnn_b := polyEvalInt_bernExpandAux_nonneg a b d x hlo hxb 0 cs (fun c hc => hcs_nn c hc)
        have heq_t : polyEvalInt (bernExpand a b d cs) x ≈ polyEvalInt (polyScale ((b - a) ^ d) pScaled) x :=
          Q.eq_trans (polyEvalInt_trim _ x).symm (htrim ▸ polyEvalInt_trim _ x)
        have hnn_s := Q.le_of_le_of_eq hnn_b (Q.eq_trans heq_t (polyEvalInt_scale ((b - a) ^ d) pScaled x))
        have hpos_ba : (0 : Int) < (b - a) ^ d := by
          clear hnn_b heq_t hnn_s hrest htrim hcs_nn hlo hhi hxb hpcs
          induction d with | zero => simp | succ k ihk => rw [Int.pow_succ]; exact Int.mul_pos ihk (by omega)
        exact Q.le_of_mul_le_mul_left_pos (c := Q.ofInt ((b - a) ^ d)) (by simp only [Q.ofInt]; exact hpos_ba)
          (Q.le_of_eq_of_le (Q.mul_zero _) hnn_s)
      · cases rest with
        | nil =>
          simp only [checkBernPieces, beq_iff_eq] at hrest
          subst hrest
          have hnn_b := polyEvalInt_bernExpandAux_nonneg a (-2) d x hlo hhi 0 cs (fun c hc => hcs_nn c hc)
          have heq_t : polyEvalInt (bernExpand a (-2) d cs) x ≈ polyEvalInt (polyScale ((-2 - a) ^ d) pScaled) x :=
            Q.eq_trans (polyEvalInt_trim _ x).symm (htrim ▸ polyEvalInt_trim _ x)
          have hnn_s := Q.le_of_le_of_eq hnn_b (Q.eq_trans heq_t (polyEvalInt_scale ((-2 - a) ^ d) pScaled x))
          have hpos_ba : (0 : Int) < (-2 - a) ^ d := by
            clear hnn_b heq_t hnn_s htrim hcs_nn hlo hhi hbx hpcs
            induction d with | zero => simp | succ k ihk => rw [Int.pow_succ]; exact Int.mul_pos ihk (by omega)
          exact Q.le_of_mul_le_mul_left_pos (c := Q.ofInt ((-2 - a) ^ d)) (by simp only [Q.ofInt]; exact hpos_ba)
            (Q.le_of_eq_of_le (Q.mul_zero _) hnn_s)
        | cons pc2 rest2 =>
          exact ih b hrest ⟨hbx, hhi⟩ (by intro hc; cases hc)
  have hpS_nn : Q.zero ≤q polyEvalInt pScaled x :=
    hwalk (-5) tailBernPieces hpcs ⟨hxLo, hxHi⟩ (by intro h; cases h)
  have hsub := polyEvalInt_substScaleAux 5 u pTail d (by simp only [d]; omega)
  have hpos5 : (0 : Int) < (5 : Int) ^ d := by
    clear hpS_nn hsub hwalk hpcs hxLo hxHi
    induction d with | zero => simp | succ k ihk => rw [Int.pow_succ]; exact Int.mul_pos ihk (by omega)
  have hpTail_nn : Q.zero ≤q polyEvalInt pTail u :=
    Q.le_of_mul_le_mul_left_pos (c := Q.ofInt ((5 : Int) ^ d)) (by simp only [Q.ofInt]; exact hpos5)
      (Q.le_of_eq_of_le (Q.mul_zero _) (Q.le_of_le_of_eq hpS_nn hsub))
  have hpsub := polyEvalInt_sub [5000] (trigToPoly E34AllUpper.certHeader.ap_nums) u
  have h5000 : polyEvalInt [5000] u ≈ Q.ofInt 5000 := by
    simp only [polyEvalInt, Q.mul_def, Q.add_def, Q.zero, Q.ofInt, Q.mul, Q.add, Q.eq]; grind
  have hdiff : Q.zero ≤q Q.ofInt 5000 - polyEvalInt (trigToPoly E34AllUpper.certHeader.ap_nums) u :=
    Q.le_of_le_of_eq hpTail_nn (Q.eq_trans hpsub (Q.sub_eq_sub h5000 (Q.eq_refl _)))
  simp only [Q.sub_def, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg, Q.le] at hdiff ⊢; grind

/-- Kernel-verifiable check on `E34AllUpper.certTab.rows`: for every `j ∈ [0, 2048]`,
    `Re(rows[2048][0] · rows[j][0]) ≤ -41/100 · SC^2` (cushion `> 0.017` below `-2/5`). -/
def checkUpperHalfRows (rows : List (List (Int × Int))) : Bool :=
  let pH := (rows.getD 2048 []).getD 0 (0, 0)
  rows.all fun r =>
    let pj := r.getD 0 (0, 0)
    decide (100 * (pH.1 * pj.1 - pH.2 * pj.2) ≤ -41 * (SC : Int) * (SC : Int))

theorem h_upper_half_rows : checkUpperHalfRows E34AllUpper.certTab.rows = true := by
  decide +kernel

private theorem allUpper_rows_prod_re_le (j : Nat) (hj : j ≤ E34AllUpper.certTab.Nhalf) :
    let rH := qcOfInt ((E34AllUpper.certTab.rows.getD 2048 []).getD 0 (0, 0))
    let rj := qcOfInt ((E34AllUpper.certTab.rows.getD j []).getD 0 (0, 0))
    (rH * rj).re ≤q qOfScaled (-41) 100 (by decide) := by
  have htab := checkTrigTable_sound E34AllUpper.certTab (checkHeaderCore_tab false E34AllUpper.certHeader E34AllUpper.h_header)
  have hlen : E34AllUpper.certTab.rows.length = E34AllUpper.certTab.Nhalf + 1 := htab.2.2.2.2.1
  have hmem : E34AllUpper.certTab.rows.getD j [] ∈ E34AllUpper.certTab.rows := by
    have hlt : j < E34AllUpper.certTab.rows.length := by omega
    have hget : E34AllUpper.certTab.rows.getD j [] = E34AllUpper.certTab.rows[j]'hlt := by
      simp [List.getD, List.getElem?_eq_getElem hlt]
    rw [hget]; exact List.getElem_mem hlt
  have hall := h_upper_half_rows
  unfold checkUpperHalfRows at hall
  rw [List.all_eq_true] at hall
  have hj_ok := decide_eq_true_eq.mp (hall _ hmem)
  simp only [qcOfInt, QC.mul_def, QC.mul, qOfScaled, Q.sub_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.le]
  push_cast
  generalize ((E34AllUpper.certTab.rows.getD 2048 []).getD 0 (0, 0)).1 = cH at hj_ok ⊢
  generalize ((E34AllUpper.certTab.rows.getD 2048 []).getD 0 (0, 0)).2 = sH at hj_ok ⊢
  generalize ((E34AllUpper.certTab.rows.getD j []).getD 0 (0, 0)).1 = cj at hj_ok ⊢
  generalize ((E34AllUpper.certTab.rows.getD j []).getD 0 (0, 0)).2 = sj at hj_ok ⊢
  have hsc2 : (0 : Int) ≤ (SC : Int) * (SC : Int) := by decide
  have hm := Int.mul_le_mul_of_nonneg_right hj_ok hsc2
  have hL : (cH * cj + -(sH * sj)) * ((SC : Int) * (SC : Int)) * 100 =
      100 * (cH * cj - sH * sj) * ((SC : Int) * (SC : Int)) := by grind
  have hR : -41 * ((SC : Int) * (SC : Int) * ((SC : Int) * (SC : Int))) =
      -41 * (SC : Int) * (SC : Int) * ((SC : Int) * (SC : Int)) := by ac_rfl
  grind

private theorem qc_re_le_of_normSq (a b : QC) (e : Q) (he : Q.zero ≤q e)
    (hns : normSq (a - b) ≤q e * e) : a.re ≤q b.re + e := by
  have habs := qc_abs_re_le (a - b) e he hns
  have h1 := Q.le_trans (Q.le_abs_self (a - b).re) habs
  have h2 : a.re - b.re ≤q e := h1
  have h3 := Q.add_le_add (Q.le_refl b.re) h2
  have hL : b.re + (a.re - b.re) ≈ a.re := by simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
  exact Q.le_of_eq_of_le hL.symm h3

private theorem qc_mul_assoc (a b c : QC) : a * (b * c) ≈c (a * b) * c := by
  constructor <;> (simp only [QC.mul_def, QC.mul, Q.add_def, Q.sub_def, Q.mul_def, Q.add, Q.sub, Q.neg, Q.mul, Q.eq]; grind)

private theorem pow_sq_eq_pow_two_mul (z : QC) : ∀ k : Nat, pow (z * z) k ≈c pow z (2 * k)
  | 0 => QC.eq_refl QC.one
  | k + 1 => by
    have ha : pow (z * z) (k + 1) = pow (z * z) k * (z * z) := rfl
    have hb : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [ha, hb]
    have hc : pow z (2 * k + 1 + 1) = pow z (2 * k) * z * z := rfl
    rw [hc]
    exact QC.eq_trans (QC.mul_eq_mul (pow_sq_eq_pow_two_mul z k) (QC.eq_refl _)) (qc_mul_assoc _ z z)

private theorem qc_mul_sub_right (a b c : QC) : a * b - a * c ≈c a * (b - c) := by
  constructor <;> (simp only [QC.sub_def, QC.mul_def, QC.sub, QC.mul, Q.add_def, Q.sub_def, Q.mul_def, Q.add, Q.sub, Q.neg, Q.mul, Q.eq]; grind)

private theorem qc_re_eq_sub_add (a b : QC) : a.re ≈ (a - b).re + b.re := by
  simp only [QC.sub_def, QC.sub, Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind

private theorem qc_im_eq_sub_add (a b : QC) : a.im ≈ (a - b).im + b.im := by
  simp only [QC.sub_def, QC.sub, Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind

private theorem qc_mul_sub_split (a b c d : QC) : a * b - c * d ≈c (a - c) * b + c * (b - d) := by
  constructor <;> (simp only [QC.sub_def, QC.add_def, QC.mul_def, QC.sub, QC.add, QC.mul, Q.sub_def, Q.add_def, Q.mul_def, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; grind)

private theorem normSq_sub_comm (a b : QC) : normSq (a - b) ≈ normSq (b - a) := by
  simp only [normSq, QC.sub_def, QC.sub, Q.sub_def, Q.add_def, Q.mul_def, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; grind

private theorem q_sq_eq_abs_sq (x : Q) : x * x ≈ Q.abs x * Q.abs x := by
  simp only [Q.abs, Q.mul_def, Q.mul, Q.eq]
  have h : x.p * x.p = (x.p.natAbs : Int) * (x.p.natAbs : Int) := by
    rcases Int.natAbs_eq x.p with h | h <;> (conv => lhs; rw [h]) <;> grind
  rw [h]; rfl

private theorem q_add_sub_cancel_left (a b : Q) : b + (a - b) ≈ a := by
  simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind

private theorem errRow_mono_allUpper (j : Nat) (hj : j ≤ 2048) :
    E34AllUpper.certTab.errRow 1 j ≤ E34AllUpper.certTab.errRow 1 2048 := by
  unfold TrigTable.errRow
  have hmono : ∀ (e1 e0 a b : Nat), a ≤ b → mulErrIter e1 e0 a ≤ mulErrIter e1 e0 b := by
    intro e1 e0 a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | @step m _ ih =>
      have hstep : mulErrIter e1 e0 (m + 1) = mulErrSC e1 (mulErrIter e1 e0 m) := rfl
      rw [hstep]; unfold mulErrSC
      have h0 : 0 ≤ e1 * mulErrIter e1 e0 m / SC := Nat.zero_le _
      omega
  exact hmono _ _ j 2048 hj

private theorem errRow_allUpper_2048_le :
    E34AllUpper.certTab.errRow 1 2048 ≤ 100000000 := by
  decide +kernel

/-- Exact upper-half cosine ceiling on `E34AllUpper.certHeader`:
    for all `n ≥ N0_tab E34AllUpper.certTab` and every `s ∈ [T/2, T]`,
    `Re((zh * zh)^s) ≤ -2/5`. -/
theorem allUpper_upperHalf_cos_le (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (hn : N0_tab E34AllUpper.certTab ≤ n) (s : Nat)
    (hs_lo : rangeSum π 0 n ≤ 2 * s) (hs_hi : s ≤ rangeSum π 0 n) :
    let hq : 0 < E34AllUpper.certTab.tw_q := checkHeaderCore_twq false E34AllUpper.certHeader E34AllUpper.h_header
    let tw_sub : Q := ⟨(E34AllUpper.certTab.tw_p : Int), E34AllUpper.certTab.tw_q, hq⟩
    let T := rangeSum π 0 n
    let B := T / (E34AllUpper.certTab.S * E34AllUpper.certTab.N)
    have hB : 0 < B := (N0_tab_props E34AllUpper.certTab (checkHeaderCore_tab false E34AllUpper.certHeader E34AllUpper.h_header) n T hn (perm_total_eq n π hp)).1
    let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
    (pow (zh * zh) s).re ≤q qOfScaled (-2) 5 (by decide) := by
  intro hq tw_sub T B hB zh
  have htab_ok := checkHeaderCore_tab false E34AllUpper.certHeader E34AllUpper.h_header
  have htab := checkTrigTable_sound E34AllUpper.certTab htab_ok
  have hprops := N0_tab_props E34AllUpper.certTab htab_ok n T hn (perm_total_eq n π hp)
  obtain ⟨_, hB_lo, hB_hi, _, _, _⟩ := hprops
  let S := E34AllUpper.certTab.S
  let N := E34AllUpper.certTab.N
  let Nhalf := E34AllUpper.certTab.Nhalf
  have hS_val : S = 64 := rfl
  have hN_val : N = 4096 := rfl
  have hNh_val : Nhalf = 2048 := rfl
  have hB_ge : N ≤ B := by
    have hTge : S * N * (20 * E34AllUpper.certTab.K * E34AllUpper.certTab.tw_p + 1) ≤ T := by
      have h2T := perm_total_eq n π hp
      unfold N0_tab at hn
      have e : 2 * (S * N * (20 * E34AllUpper.certTab.K * E34AllUpper.certTab.tw_p + 1)) =
          2 * E34AllUpper.certTab.S * E34AllUpper.certTab.N * (20 * E34AllUpper.certTab.K * E34AllUpper.certTab.tw_p + 1) := by
        dsimp [S, N]; grind
      have h1 : 2 * (S * N * (20 * E34AllUpper.certTab.K * E34AllUpper.certTab.tw_p + 1)) ≤ n := by omega
      have h2 : n * 1 ≤ n * (n + 1) := Nat.mul_le_mul_left n (by omega)
      omega
    have hdiv := Nat.div_le_div_right (c := S * N) hTge
    rw [Nat.mul_div_cancel_left _ (by rw [hS_val, hN_val]; decide)] at hdiv
    have hbig : N ≤ 20 * E34AllUpper.certTab.K * E34AllUpper.certTab.tw_p + 1 := by
      rw [hN_val]; decide
    exact Nat.le_trans hbig hdiv
  let q := s / (S * B)
  let r := s % (S * B)
  have hSB_pos : 0 < S * B := Nat.mul_pos (by rw [hS_val]; decide) hB
  have hsr : s = q * (S * B) + r := by
    have := Nat.div_add_mod s (S * B); rw [Nat.mul_comm] at this; exact this.symm
  have hr_lt : r < S * B := Nat.mod_lt s hSB_pos
  have hq_lo : Nhalf ≤ q := by
    have h1 : 2 * (Nhalf * (S * B)) ≤ 2 * s := by
      have e : 2 * (Nhalf * (S * B)) = S * N * B := by rw [hS_val, hN_val, hNh_val]; grind
      rw [e]; exact Nat.le_trans hB_lo hs_lo
    have h2 : Nhalf * (S * B) ≤ s := by omega
    have h3 := Nat.div_le_div_right (c := S * B) h2
    rwa [Nat.mul_div_cancel _ hSB_pos] at h3
  have hq_hi : q ≤ N := by
    have h1 : s < (N + 1) * (S * B) := by
      have hB_hi' : T < S * N * (B + 1) := hB_hi
      have hSN_le : S * N ≤ S * B := Nat.mul_le_mul_left S hB_ge
      have e1 : S * N * (B + 1) = S * N * B + S * N := by rw [Nat.mul_add, Nat.mul_one]
      have e2 : (N + 1) * (S * B) = S * N * B + S * B := by grind
      omega
    have h2 : q * (S * B) < (N + 1) * (S * B) := by omega
    exact Classical.byContradiction fun hgt => by
      have hge : N + 1 ≤ q := by omega
      have := Nat.mul_le_mul_right (S * B) hge
      omega
  let j := q - Nhalf
  have hj_le : j ≤ Nhalf := by rw [hNh_val]; rw [hN_val] at hq_hi; rw [hNh_val] at hq_lo; omega
  have hq_eq : q = Nhalf + j := by omega
  let t_half : Q := Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)
  have ht_nn : Q.zero ≤q t_half := by
    simp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]
    have htp : 0 ≤ (E34AllUpper.certTab.tw_p : Int) := by decide
    omega
  have hu_zh : normSq zh ≈ Q.one := normSq_psi _
  let w : QC := pow (psi tw_sub) (2 * S)
  have hu_w : normSq w ≈ Q.one := normSq_pow (psi tw_sub) (normSq_psi tw_sub) (2 * S)
  -- Step 1: |pow (zh*zh) s - pow (pow zh (2*(S*B))) q| ≤ 4 * S * tw_sub
  let z2H : QC := pow zh (2 * (S * B))
  have hu_z2H : normSq z2H ≈ Q.one := normSq_pow zh hu_zh (2 * (S * B))
  have hstep1 : normSq (pow (zh * zh) s - pow z2H q) ≤q
      (Q.ofNat (4 * S) * tw_sub) * (Q.ofNat (4 * S) * tw_sub) := by
    have hpow_eq : pow (zh * zh) s ≈c pow z2H q * pow zh (2 * r) := by
      have h1 : pow (zh * zh) s ≈c pow zh (2 * s) := pow_sq_eq_pow_two_mul zh s
      have h2 : 2 * s = 2 * (S * B) * q + 2 * r := by rw [hsr]; grind
      have h3 : pow zh (2 * s) ≈c pow zh (2 * (S * B) * q) * pow zh (2 * r) := by
        rw [h2]; exact pow_add zh (2 * (S * B) * q) (2 * r)
      have h4 : pow zh (2 * (S * B) * q) ≈c pow z2H q := pow_mul zh (2 * (S * B)) q
      exact QC.eq_trans h1 (QC.eq_trans h3 (QC.mul_eq_mul h4 (QC.eq_refl _)))
    have hdiff : pow (zh * zh) s - pow z2H q ≈c pow z2H q * (pow zh (2 * r) - QC.one) := by
      have h1 : pow (zh * zh) s - pow z2H q ≈c pow z2H q * pow zh (2 * r) - pow z2H q * QC.one :=
        ⟨Q.sub_eq_sub hpow_eq.1 (QC.mul_one _).1.symm, Q.sub_eq_sub hpow_eq.2 (QC.mul_one _).2.symm⟩
      exact QC.eq_trans h1 (qc_mul_sub_right (pow z2H q) (pow zh (2 * r)) QC.one)
    have hnorm : normSq (pow (zh * zh) s - pow z2H q) ≈ normSq (pow zh (2 * r) - QC.one) :=
      Q.eq_trans (normSq_eq hdiff)
        (Q.eq_trans (normSq_mul _ _)
          (Q.eq_trans (Q.mul_eq_mul (normSq_pow z2H hu_z2H q) (Q.eq_refl _)) (Q.one_mul _)))
    have hpsi0 : psi Q.zero ≈c QC.one := by
      constructor <;> (simp only [psi, QC.one, Q.zero, Q.one, Q.ofInt, Q.eq]; decide)
    have hzh1 : normSq (zh - QC.one) ≤q Q.ofInt 4 * (t_half * t_half) := by
      have hsp : zh - QC.one ≈c psi t_half - psi Q.zero :=
        ⟨Q.sub_eq_sub (Q.eq_refl _) hpsi0.1.symm, Q.sub_eq_sub (Q.eq_refl _) hpsi0.2.symm⟩
      have hsub : (t_half - Q.zero) * (t_half - Q.zero) ≈ t_half * t_half := by
        simp only [Q.sub_def, Q.mul_def, Q.zero, Q.ofInt, Q.eq, Q.sub, Q.add, Q.neg, Q.mul]; grind
      exact Q.le_of_eq_of_le (normSq_eq hsp)
        (Q.le_of_le_of_eq (psi_diff_normSq Q.zero t_half) (Q.mul_eq_mul (Q.eq_refl _) hsub))
    have hpow1 : pow QC.one (2 * r) ≈c QC.one := by
      induction (2 * r) with
      | zero => exact QC.eq_refl QC.one
      | succ k ihk => simp only [pow]; exact QC.eq_trans (QC.mul_eq_mul ihk (QC.eq_refl QC.one)) (QC.mul_one QC.one)
    have hpr : normSq (pow zh (2 * r) - QC.one) ≤q (Q.ofNat (4 * r) * t_half) * (Q.ofNat (4 * r) * t_half) := by
      have hsp : pow zh (2 * r) - QC.one ≈c pow zh (2 * r) - pow QC.one (2 * r) :=
        ⟨Q.sub_eq_sub (Q.eq_refl _) hpow1.1.symm, Q.sub_eq_sub (Q.eq_refl _) hpow1.2.symm⟩
      have hp := pow_diff_normSq zh QC.one hu_zh (normSq_pow zh hu_zh 0) (2 * r)
      have hle := Q.le_trans (Q.le_of_eq_of_le (normSq_eq hsp) hp)
        (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) hzh1)
      have hfac : Q.ofNat (2 * r * (2 * r)) * (Q.ofInt 4 * (t_half * t_half)) ≈
          (Q.ofNat (4 * r) * t_half) * (Q.ofNat (4 * r) * t_half) := by
        simp only [Q.mul_def, Q.ofNat, Q.ofInt, Q.eq, Q.mul]; push_cast; grind
      exact Q.le_of_le_of_eq hle hfac
    have hrt : Q.ofNat (4 * r) * t_half ≤q Q.ofNat (4 * S) * tw_sub := by
      have h1 : Q.ofNat (4 * r) * t_half ≤q Q.ofNat (4 * (S * B)) * t_half :=
        Q.mul_le_mul_of_nonneg_right ht_nn (by simp only [Q.ofNat, Q.le]; omega)
      have h2 : Q.ofNat (4 * (S * B)) * t_half ≈ Q.ofNat (4 * S) * tw_sub := by
        simp only [t_half, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.mul, Q.eq]
        have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
        push_cast; rw [hBn]; grind
      exact Q.le_of_le_of_eq h1 h2
    have hnn1 : Q.zero ≤q Q.ofNat (4 * r) * t_half :=
      Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right ht_nn (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))
    have hsq := Q.le_trans (Q.mul_le_mul_of_nonneg_right hnn1 hrt) (Q.mul_le_mul_of_nonneg_left (Q.le_trans hnn1 hrt) hrt)
    exact Q.le_of_eq_of_le hnorm (Q.le_trans hpr hsq)
  -- Step 2: |pow z2H q - pow w q| ≤ 4 * N * S * tw_sub^3
  have htw_nn : Q.zero ≤q tw_sub := by simp only [tw_sub, Q.zero, Q.ofInt, Q.le]; decide
  have htw_10 : tw_sub ≤q ⟨1, 10, by decide⟩ := by simp only [tw_sub, Q.le]; decide
  have hstep2 : normSq (pow z2H q - pow w q) ≤q
      (Q.ofNat (4 * N * S) * (tw_sub * (tw_sub * tw_sub))) * (Q.ofNat (4 * N * S) * (tw_sub * (tw_sub * tw_sub))) := by
    have h2H := pow_zhalf_2H_approx tw_sub htw_nn htw_10 S B hB
    have hp := pow_diff_normSq z2H w hu_z2H hu_w q
    have hle := Q.le_trans hp (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) h2H)
    have hqq : Q.ofNat (q * q) ≤q Q.ofNat (N * N) := by
      have := Nat.mul_le_mul hq_hi hq_hi; simp only [Q.ofNat, Q.le]; omega
    have hnn3 : Q.zero ≤q (Q.ofNat (4 * S) * (tw_sub * (tw_sub * tw_sub))) * (Q.ofNat (4 * S) * (tw_sub * (tw_sub * tw_sub))) := Q.sq_nonneg _
    have hle2 := Q.le_trans hle (Q.mul_le_mul_of_nonneg_right hnn3 hqq)
    have hfac : Q.ofNat (N * N) * ((Q.ofNat (4 * S) * (tw_sub * (tw_sub * tw_sub))) * (Q.ofNat (4 * S) * (tw_sub * (tw_sub * tw_sub)))) ≈
        (Q.ofNat (4 * N * S) * (tw_sub * (tw_sub * tw_sub))) * (Q.ofNat (4 * N * S) * (tw_sub * (tw_sub * tw_sub))) := by
      simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind
    exact Q.le_of_le_of_eq hle2 hfac
  -- Step 3: |pow w q - rH * rj| ≤ 3 * 10^8 / SC
  let rH := qcOfInt ((E34AllUpper.certTab.rows.getD 2048 []).getD 0 (0, 0))
  let rj := qcOfInt ((E34AllUpper.certTab.rows.getD j []).getD 0 (0, 0))
  let eR : Q := qOfScaled 100000000 SC SC_pos
  have heR_nn : Q.zero ≤q eR := by simp only [eR, qOfScaled, Q.zero, Q.ofInt, Q.le]; decide
  have hrowH : normSq (rH - pow w Nhalf) ≤q eR * eR := by
    have h := htab.2.2.2.2.2.2 1 (by decide) (by decide) Nhalf (Nat.le_refl _)
    simp only [Nat.one_mul, Nat.sub_self, hNh_val] at h
    have he1 : qOfScaled (E34AllUpper.certTab.errRow 1 2048 : Int) SC SC_pos ≤q eR := by
      have := errRow_allUpper_2048_le
      simp only [eR, qOfScaled, Q.le]
      exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide : (0 : Int) ≤ (SC : Int))
    have hnn0 : Q.zero ≤q qOfScaled (E34AllUpper.certTab.errRow 1 2048 : Int) SC SC_pos := by
      simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega
    exact Q.le_trans h (Q.le_trans (Q.mul_le_mul_of_nonneg_right hnn0 he1) (Q.mul_le_mul_of_nonneg_left heR_nn he1))
  have hrowj : normSq (rj - pow w j) ≤q eR * eR := by
    have h := htab.2.2.2.2.2.2 1 (by decide) (by decide) j hj_le
    simp only [Nat.one_mul, Nat.sub_self] at h
    have he1 : qOfScaled (E34AllUpper.certTab.errRow 1 j : Int) SC SC_pos ≤q eR := by
      have h1 := errRow_mono_allUpper j (by rw [hNh_val] at hj_le; exact hj_le)
      have h2 := errRow_allUpper_2048_le
      simp only [eR, qOfScaled, Q.le]
      exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide : (0 : Int) ≤ (SC : Int))
    have hnn0 : Q.zero ≤q qOfScaled (E34AllUpper.certTab.errRow 1 j : Int) SC SC_pos := by
      simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega
    exact Q.le_trans h (Q.le_trans (Q.mul_le_mul_of_nonneg_right hnn0 he1) (Q.mul_le_mul_of_nonneg_left heR_nn he1))
  have hrH_norm : normSq rH ≤q Q.ofInt 4 := by
    have hre := qc_abs_re_le (rH - pow w Nhalf) eR heR_nn hrowH
    have him := qc_abs_im_le (rH - pow w Nhalf) eR heR_nn hrowH
    have hwr := unit_abs_re_le_one (pow w Nhalf) (normSq_pow w hu_w Nhalf)
    have hwi := unit_abs_im_le_one (pow w Nhalf) (normSq_pow w hu_w Nhalf)
    have hr_le : Q.abs rH.re ≤q Q.one + eR :=
      Q.le_trans (Q.le_of_eq_of_le (Q.abs_eq_of_eq (qc_re_eq_sub_add rH (pow w Nhalf))) (Q.abs_add_le _ _))
        (Q.le_of_le_of_eq (Q.add_le_add hre hwr) (Q.add_comm _ _))
    have hi_le : Q.abs rH.im ≤q Q.one + eR :=
      Q.le_trans (Q.le_of_eq_of_le (Q.abs_eq_of_eq (qc_im_eq_sub_add rH (pow w Nhalf))) (Q.abs_add_le _ _))
        (Q.le_of_le_of_eq (Q.add_le_add him hwi) (Q.add_comm _ _))
    have hre2 : rH.re * rH.re ≤q Q.ofInt 2 := by
      have hle11 : Q.abs rH.re ≤q qOfScaled 11 10 (by decide) :=
        Q.le_trans hr_le (by simp only [eR, qOfScaled, Q.add_def, Q.one, Q.ofInt, Q.add, Q.le]; decide)
      have hsq1 := Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.abs_nonneg rH.re) hle11)
        (Q.mul_le_mul_of_nonneg_left (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; decide) hle11)
      exact Q.le_of_eq_of_le (q_sq_eq_abs_sq rH.re) (Q.le_trans hsq1 (by simp only [qOfScaled, Q.mul_def, Q.ofInt, Q.mul, Q.le]; decide))
    have him2 : rH.im * rH.im ≤q Q.ofInt 2 := by
      have hle11 : Q.abs rH.im ≤q qOfScaled 11 10 (by decide) :=
        Q.le_trans hi_le (by simp only [eR, qOfScaled, Q.add_def, Q.one, Q.ofInt, Q.add, Q.le]; decide)
      have hsq1 := Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.abs_nonneg rH.im) hle11)
        (Q.mul_le_mul_of_nonneg_left (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; decide) hle11)
      exact Q.le_of_eq_of_le (q_sq_eq_abs_sq rH.im) (Q.le_trans hsq1 (by simp only [qOfScaled, Q.mul_def, Q.ofInt, Q.mul, Q.le]; decide))
    unfold normSq
    exact Q.le_of_le_of_eq (Q.add_le_add hre2 him2) (by simp only [Q.add_def, Q.ofInt, Q.add, Q.eq]; decide)
  -- Bound Re(pow w q) ≤ Re(rH * rj) + 3 * eR
  have hstep3 : (pow w q).re ≤q (rH * rj).re + Q.ofInt 3 * eR := by
    have hsplit : pow w q - rH * rj ≈c (pow w Nhalf - rH) * pow w j + rH * (pow w j - rj) := by
      have hpw : pow w q ≈c pow w Nhalf * pow w j := by rw [hq_eq]; exact pow_add w Nhalf j
      have h1 : pow w q - rH * rj ≈c pow w Nhalf * pow w j - rH * rj :=
        ⟨Q.sub_eq_sub hpw.1 (Q.eq_refl _), Q.sub_eq_sub hpw.2 (Q.eq_refl _)⟩
      exact QC.eq_trans h1 (qc_mul_sub_split (pow w Nhalf) (pow w j) rH rj)
    have hns1 : normSq ((pow w Nhalf - rH) * pow w j) ≤q eR * eR := by
      have h1 := Q.eq_trans (normSq_mul _ _) (Q.eq_trans (Q.mul_eq_mul (normSq_sub_comm (pow w Nhalf) rH) (normSq_pow w hu_w j)) (Q.mul_one _))
      exact Q.le_of_eq_of_le h1 hrowH
    have hns2 : normSq (rH * (pow w j - rj)) ≤q (Q.ofInt 2 * eR) * (Q.ofInt 2 * eR) := by
      have h1 : normSq (rH * (pow w j - rj)) ≈ normSq rH * normSq (rj - pow w j) :=
        Q.eq_trans (normSq_mul _ _) (Q.mul_eq_mul (Q.eq_refl _) (normSq_sub_comm (pow w j) rj))
      have h2 := Q.le_trans (Q.mul_le_mul_of_nonneg_left (normSq_nonneg rH) hrowj)
        (Q.mul_le_mul_of_nonneg_right (Q.sq_nonneg eR) hrH_norm)
      have h3 : Q.ofInt 4 * (eR * eR) ≈ (Q.ofInt 2 * eR) * (Q.ofInt 2 * eR) := by
        simp only [Q.mul_def, Q.ofInt, Q.mul, Q.eq]; grind
      exact Q.le_of_eq_of_le h1 (Q.le_of_le_of_eq h2 h3)
    have hr1 := Q.le_trans (Q.le_abs_self _) (qc_abs_re_le _ eR heR_nn hns1)
    have hr2 := Q.le_trans (Q.le_abs_self _)
      (qc_abs_re_le _ (Q.ofInt 2 * eR) (Q.le_of_eq_of_le (Q.mul_zero _).symm (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.le]; decide) heR_nn)) hns2)
    have hsum := Q.add_le_add hr1 hr2
    have hL : (pow w q - rH * rj).re ≈ ((pow w Nhalf - rH) * pow w j).re + (rH * (pow w j - rj)).re := hsplit.1
    have hR : eR + Q.ofInt 2 * eR ≈ Q.ofInt 3 * eR := by
      simp only [Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.eq]; grind
    have hd : (pow w q).re - (rH * rj).re ≤q Q.ofInt 3 * eR := Q.le_of_eq_of_le hL (Q.le_of_le_of_eq hsum hR)
    have hadd := Q.add_le_add (Q.le_refl (rH * rj).re) hd
    exact Q.le_of_eq_of_le (q_add_sub_cancel_left (pow w q).re (rH * rj).re).symm hadd
  -- Combine Steps 1, 2, 3 and row bound ≤ -41/100!
  have h4S : Q.zero ≤q Q.ofNat (4 * S) := by
    rw [hS_val]; simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; decide
  have h4NS : Q.zero ≤q Q.ofNat (4 * N * S) := by
    rw [hN_val, hS_val]; simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; decide
  have htw3 : Q.zero ≤q tw_sub * (tw_sub * tw_sub) :=
    Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right (Q.sq_nonneg tw_sub) htw_nn)
  have h1 := qc_re_le_of_normSq (pow (zh * zh) s) (pow z2H q) (Q.ofNat (4 * S) * tw_sub)
    (Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw_nn h4S)) hstep1
  have h2 := qc_re_le_of_normSq (pow z2H q) (pow w q) (Q.ofNat (4 * N * S) * (tw_sub * (tw_sub * tw_sub)))
    (Q.le_of_eq_of_le (Q.mul_zero _).symm (Q.mul_le_mul_of_nonneg_left h4NS htw3)) hstep2
  have hrow_re := allUpper_rows_prod_re_le j hj_le
  have hcomb : (pow (zh * zh) s).re ≤q
      qOfScaled (-41) 100 (by decide) + Q.ofInt 3 * eR +
      Q.ofNat (4 * N * S) * (tw_sub * (tw_sub * tw_sub)) + Q.ofNat (4 * S) * tw_sub := by
    have ha := Q.le_trans h1 (Q.add_le_add (Q.le_trans h2 (Q.add_le_add (Q.le_trans hstep3 (Q.add_le_add hrow_re (Q.le_refl _))) (Q.le_refl _))) (Q.le_refl _))
    exact ha
  have hnum : qOfScaled (-41) 100 (by decide) + Q.ofInt 3 * eR +
      Q.ofNat (4 * N * S) * (tw_sub * (tw_sub * tw_sub)) + Q.ofNat (4 * S) * tw_sub ≤q
      qOfScaled (-2) 5 (by decide) := by
    have he1 : Q.ofInt 3 * eR ≤q qOfScaled 1 1000 (by decide) := by
      simp only [eR, qOfScaled, Q.mul_def, Q.ofInt, Q.mul, Q.le]; decide
    have he2 : Q.ofNat (4 * N * S) * (tw_sub * (tw_sub * tw_sub)) ≤q qOfScaled 1 1000 (by decide) := by
      rw [hN_val, hS_val]; simp only [tw_sub, qOfScaled, Q.mul_def, Q.ofNat, Q.mul, Q.le]; decide
    have he3 : Q.ofNat (4 * S) * tw_sub ≤q qOfScaled 2 1000 (by decide) := by
      rw [hS_val]; simp only [tw_sub, qOfScaled, Q.mul_def, Q.ofNat, Q.mul, Q.le]; decide
    have hsum := Q.add_le_add (Q.add_le_add (Q.add_le_add (Q.le_refl (qOfScaled (-41) 100 (by decide))) he1) he2) he3
    exact Q.le_trans hsum (by simp only [qOfScaled, Q.add_def, Q.add, Q.le]; decide)
  exact Q.le_trans hcomb hnum

/-- **Certified Upper-Half Tail Bound on `E34AllUpper.certHeader`:**
    For every `n ≥ N0_tab E34AllUpper.certTab` and `IsPerm n π`:
      `(19 / 20) * upperHalfExcessCollisions n π ≤ arithSlack n π Λ_C`. -/
theorem allUpper_upperHalf_excess_le_slack (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (hn : N0_tab E34AllUpper.certTab ≤ n) :
    let H := E34AllUpper.certHeader
    let hq : 0 < H.tab.tw_q := checkHeaderCore_twq false H E34AllUpper.h_header
    let hden : 0 < H.a_den := checkHeaderCore_den false H E34AllUpper.h_header
    let tw_sub : Q := ⟨(H.tab.tw_p : Int), H.tab.tw_q, hq⟩
    let T := rangeSum π 0 n
    let B := T / (H.tab.S * H.tab.N)
    have hB : 0 < B := (N0_tab_props H.tab (checkHeaderCore_tab false H E34AllUpper.h_header) n T hn (perm_total_eq n π hp)).1
    let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
    let Λ_C : Nat → Q := parityKernel H.a_den hden H.ap_nums H.am_nums (zh * zh)
    qOfScaled 19 20 (by decide) * Q.ofNat (upperHalfExcessCollisions n π) ≤q arithSlack n π Λ_C := by
  intro H hq hden tw_sub T B hB zh Λ_C
  have hf := checkHeaderCore_facts false H E34AllUpper.h_header
  have hker := checkKernelCerts_sound H.a_den hden H.ap_nums H.am_nums H.bcE0 H.bcE1 H.bcO0 H.bcO1 hf.hker
  have hu_zh : normSq zh ≈ Q.one := normSq_psi _
  have hu_zn : normSq (zh * zh) ≈ Q.one :=
    Q.eq_trans (normSq_mul zh zh) (Q.eq_trans (Q.mul_eq_mul hu_zh hu_zh) (Q.one_mul _))
  have hΛ_bd := hker.2 (zh * zh) hu_zn
  apply upperHalf_excess_le_arithSlack_of_tail n π Λ_C
    (fun s _ _ => (hΛ_bd s).1) (fun s _ _ => (hΛ_bd s).2)
  intro s hs1 hsT hup
  have hcos_hi := allUpper_upperHalf_cos_le n π hp hn s hup hsT
  have hcos_lo : -Q.one ≤q (pow (zh * zh) s).re :=
    (Q.abs_le_iff.mp (unit_abs_re_le_one (pow (zh * zh) s) (normSq_pow (zh * zh) hu_zn s))).1
  have hpoly_le := tail_bern_sound (pow (zh * zh) s).re hcos_lo hcos_hi
  -- Relate Λ_C s to polyEvalInt (trigToPoly H.ap_nums) (pow (zh*zh) s).re / H.a_den
  have hΛ_poly : Λ_C s ≈ Q.divPos (polyEvalInt (trigToPoly H.ap_nums) (pow (zh * zh) s).re) (Q.ofNat H.a_den) (by simp only [Q.ofNat]; omega) := by
    have htr := polyEvalInt_trigToPoly H.ap_nums (zh * zh) hu_zn s
    unfold Λ_C parityKernel
    have hc_eq : ∀ m, (if s % 2 = 0 then H.ap_nums.getD m 0 + H.am_nums.getD m 0
        else H.ap_nums.getD m 0 - H.am_nums.getD m 0) = H.ap_nums.getD m 0 := by
      intro m
      have ham : H.am_nums.getD m 0 = 0 := by
        change ([0,0,0,0,0,0,0,0,0,0,0,0,0] : List Int).getD m 0 = 0
        rcases (by omega : m < 13 ∨ 13 ≤ m) with hlt | hge
        · match m with
          | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl
          | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl
          | _ + 13 => omega
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
      rw [ham]; split <;> omega
    have hsum_eq : Q.sumRange (fun m => Q.ofInt (if s % 2 = 0 then H.ap_nums.getD m 0 + H.am_nums.getD m 0
          else H.ap_nums.getD m 0 - H.am_nums.getD m 0) * (pow (zh * zh) (m * s)).re) H.ap_nums.length ≈
        polyEvalInt (trigToPoly H.ap_nums) (pow (zh * zh) s).re :=
      Q.eq_trans (Q.sumRange_eq _ _ _ (fun m _ => by rw [hc_eq m]; exact Q.eq_refl _)) htr.symm
    exact Q.mul_eq_mul hsum_eq (Q.eq_refl _)
  have hdiv := Q.divPos_le_divPos_of_le (c := Q.ofNat H.a_den) (by simp only [Q.ofNat]; omega) hpoly_le
  have h5000 : Q.divPos (Q.ofInt 5000) (Q.ofNat H.a_den) (by simp only [Q.ofNat]; omega) ≈ qOfScaled 1 20 (by decide) := by
    change Q.divPos (Q.ofInt 5000) (Q.ofNat 100000) _ ≈ qOfScaled 1 20 _
    simp only [qOfScaled, Q.divPos, Q.invPos, Q.ofInt, Q.ofNat, Q.mul, Q.eq]; decide
  exact Q.le_of_eq_of_le hΛ_poly (Q.le_of_le_of_eq hdiv h5000)

/-! ## Section 3: Retained Arithmetic + PSD Quadratic Shape Slack on `E34AllUpper` -/

/-- Exact PSD identity (retaining the nonnegative quadratic slack `(a/2) ((Gr - n al)^2 + (Gi - n be)^2)`). -/
theorem psd_scaled_exact (n : Nat) (a Gr Gi al be : Q) :
    -(Q.divPos a (Q.ofInt 2) (by decide)) * (Gr * Gr + Gi * Gi) +
    Q.divPos a (Q.ofInt 2) (by decide) *
      ((Gr - Q.ofNat n * al) * (Gr - Q.ofNat n * al) +
       (Gi - Q.ofNat n * be) * (Gi - Q.ofNat n * be)) ≈
    Q.ofNat (n * n) * (Q.divPos a (Q.ofInt 2) (by decide) * (al * al + be * be)) +
      Q.ofNat n * ((-(a * al)) * Gr + (-(a * be)) * Gi) := by
  simp only [Q.divPos, Q.invPos, Q.sub_def, Q.add_def, Q.mul_def, Q.neg_def, Q.ofNat, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]
  have h2 : Int.toNat 2 = 2 := rfl
  rw [h2]; push_cast; grind

/-- Exact `kernel_to_fourier_all` retaining `+ arithSlack n π Λ` on the left-hand side. -/
theorem kernel_to_fourier_all_with_slack (H : CertHeader) (hH : checkHeaderAll H = true) :
    let hq : 0 < H.tab.tw_q := checkHeaderCore_twq false H hH
    let hden : 0 < H.a_den := checkHeaderCore_den false H hH
    let tw_sub : Q := ⟨(H.tab.tw_p : Int), H.tab.tw_q, hq⟩
    ∃ C_ker : Nat, ∀ (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hn : N0_tab H.tab ≤ n),
      let T := rangeSum π 0 n
      let B := T / (H.tab.S * H.tab.N)
      have hB : 0 < B := (N0_tab_props H.tab (checkHeaderCore_tab false H hH) n T hn (perm_total_eq n π hp)).1
      let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
      let Λ : Nat → Q := parityKernel H.a_den hden H.ap_nums H.am_nums (zh * zh)
      let Gp_re : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
      let Gp_im : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
      Q.ofNat (distinctSumCount n π) + arithSlack n π Λ ≤q
        Q.ofNat (n * n) * qOfScaled H.baseSF SF SF_pos +
        Q.sumRange (fun i =>
          -(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1))) H.tab.K +
        Q.ofNat (C_ker * n) := by
  intro hq hden tw_sub
  have hf := checkHeaderCore_facts false H hH
  have htab_ok := hf.htab
  have hap_len := hf.hap_len
  have hker_ok := hf.hker
  have hint_ok := hf.hint
  have ham0 : H.am_nums.getD 0 0 = 0 := by have h := hf.ham0; simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h; exact h
  have hsigns := hf.hsigns
  have hbase := hf.hbase
  have htab := checkTrigTable_sound H.tab htab_ok
  have htwp : 0 < H.tab.tw_p := htab.2.2.1
  have hker := checkKernelCerts_sound H.a_den hden H.ap_nums H.am_nums H.bcE0 H.bcE1 H.bcO0 H.bcO1 hker_ok
  have hint := checkIntegTermsGo_sound H.tab htab_ok H.a_den hden H.ap_nums 0 H.integTermsSF hint_ok
  have hms := checkModeSignsGo_sound false H.tab.K H.ap_nums H.am_nums H.neg_ms 0 H.tab.K hsigns
  let C_int_sum : Q := Q.sumRange (fun i =>
    let m := i + 1
    let wN_im := ((H.tab.wN_chains.getD i []).getD H.tab.kN (0, 0)).2
    let den_m : Q := Q.ofNat (8 * m * H.tab.S * H.tab.N) * tw_sub
    have hdm_pos : 0 < den_m.p := by
      simp only [den_m, tw_sub, Q.mul_def, Q.ofNat, Q.mul]
      have h1 : 0 < 8 * m * H.tab.S * H.tab.N :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (two_pow_pos H.tab.kS)) (two_pow_pos H.tab.kN)
      exact Int.mul_pos (by exact_mod_cast h1) (by exact_mod_cast htwp)
    let δ_int_m : Q := Q.divPos
      (qOfScaled (H.tab.errWN m : Int) SC SC_pos + Q.ofNat (4 * m * H.tab.N * H.tab.S) * (tw_sub * (tw_sub * tw_sub)))
      den_m hdm_pos
    let C_int_m : Q := Q.ofNat (H.tab.S * H.tab.N + 4) + δ_int_m +
      Q.abs (qOfScaled wN_im SC SC_pos) * Q.divPos (Q.ofNat (1 + 2 * H.tab.S * H.tab.N)) den_m hdm_pos
    Q.abs (qOfScaled (H.ap_nums.getD m 0) H.a_den hden) * (C_int_m + Q.one)) H.tab.K
  let C_q : Q := Q.one + C_int_sum
  obtain ⟨C_ker, hCker⟩ := q_exists_nat_bound C_q
  refine ⟨C_ker, fun n π hp hn => ?_⟩
  intro T B hB zh Λ Gp_re Gp_im
  have h2T := perm_total_eq n π hp
  have hprops := N0_tab_props H.tab htab_ok n T hn h2T
  obtain ⟨_, hB_lo, hB_hi, hsmall, _, _⟩ := hprops
  have hn_pos : 0 < n := by unfold N0_tab at hn; omega
  have hu_zh : normSq zh ≈ Q.one := normSq_psi _
  have hind := Q.le_of_eq (indicator_to_kernel_exact n π hp Λ)
  have hΛ_eq : ∀ s, Λ s ≈ Q.sumRange (fun m =>
      qOfScaled (H.ap_nums.getD m 0) H.a_den hden * (pow (zh * zh) (m * s)).re) (H.tab.K + 1) := by
    intro s
    have hsp := parityKernel_eq_split H.a_den hden H.ap_nums H.am_nums hker.1 (zh * zh) s
    rw [hap_len] at hsp
    have ham_zero : Q.sumRange (fun m =>
        Q.divPos (Q.ofInt (H.am_nums.getD m 0)) (Q.ofNat H.a_den) (by simp only [Q.ofNat]; omega) *
        (pow (zh * zh) (m * s)).re) (H.tab.K + 1) ≈ Q.zero := by
      refine Q.eq_trans (Q.sumRange_eq _ (fun _ => Q.zero) (H.tab.K + 1) fun m hm => ?_)
        (Q.eq_trans (Q.sumRange_const Q.zero (H.tab.K + 1)) (Q.mul_zero _))
      have hm0 : H.am_nums.getD m 0 = 0 := by
        cases m with
        | zero => exact ham0
        | succ i =>
          have := hms i (by omega); simp only [Nat.zero_add, Bool.false_eq_true, ↓reduceIte] at this
          exact this.1
      rw [hm0]
      simp only [Q.divPos, Q.invPos, Q.mul_def, Q.ofInt, Q.ofNat, Q.zero, Q.mul, Q.eq, Int.zero_mul]
    have hfirst : Q.sumRange (fun m =>
        Q.divPos (Q.ofInt (H.ap_nums.getD m 0)) (Q.ofNat H.a_den) (by simp only [Q.ofNat]; omega) *
        (pow (zh * zh) (m * s)).re) (H.tab.K + 1) ≈
        Q.sumRange (fun m => qOfScaled (H.ap_nums.getD m 0) H.a_den hden * (pow (zh * zh) (m * s)).re) (H.tab.K + 1) := by
      apply Q.sumRange_eq; intro m _
      apply Q.mul_eq_mul _ (Q.eq_refl _)
      simp only [qOfScaled, Q.divPos, Q.invPos, Q.ofInt, Q.ofNat, Q.mul, Q.eq]
      have ha_nat : ((H.a_den : Int).toNat : Int) = (H.a_den : Int) := Int.toNat_of_nonneg (by omega)
      push_cast; rw [ha_nat]; grind
    exact Q.eq_trans hsp (Q.eq_trans (Q.add_eq_add hfirst (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) ham_zero) (Q.mul_zero _))) (Q.add_zero _))
  have hsingle : Q.sumRange (fun s => Λ (s + 1)) T ≈
      qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * Q.ofNat T +
      Q.sumRange (fun i => qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden *
        (sumPow (pow (zh * zh) (i + 1)) T).re) H.tab.K := by
    have h1 := Q.sumRange_eq (fun s => Λ (s + 1))
      (fun s => Q.sumRange (fun m => qOfScaled (H.ap_nums.getD m 0) H.a_den hden * (pow (zh * zh) (m * (s + 1))).re) (H.tab.K + 1))
      T (fun s _ => hΛ_eq (s + 1))
    have h2 := Q.sumRange_swap (fun s m => qOfScaled (H.ap_nums.getD m 0) H.a_den hden * (pow (zh * zh) (m * (s + 1))).re) T (H.tab.K + 1)
    have h3 := Q.sumRange_shift (fun m => Q.sumRange (fun s => qOfScaled (H.ap_nums.getD m 0) H.a_den hden * (pow (zh * zh) (m * (s + 1))).re) T) H.tab.K
    have hm0 : Q.sumRange (fun s => qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * (pow (zh * zh) (0 * (s + 1))).re) T ≈
        qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * Q.ofNat T := by
      have ha : Q.sumRange (fun s => qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * (pow (zh * zh) (0 * (s + 1))).re) T ≈
          Q.sumRange (fun _ => qOfScaled (H.ap_nums.getD 0 0) H.a_den hden) T := by
        apply Q.sumRange_eq; intro s _; simp only [Nat.zero_mul, pow, QC.one]; exact Q.mul_one _
      exact Q.eq_trans ha (Q.eq_trans (Q.sumRange_const _ T) (Q.mul_comm _ _))
    have hrest : Q.sumRange (fun i => Q.sumRange (fun s => qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (pow (zh * zh) ((i + 1) * (s + 1))).re) T) H.tab.K ≈
        Q.sumRange (fun i => qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (sumPow (pow (zh * zh) (i + 1)) T).re) H.tab.K := by
      apply Q.sumRange_eq; intro i _
      exact Q.eq_trans (Q.sumRange_mul_left _ _ T) (Q.mul_eq_mul (Q.eq_refl _) (sumRange_pow_re_eq_sumPow (zh * zh) (i + 1) T))
    exact Q.eq_trans h1 (Q.eq_trans h2 (Q.eq_trans h3 (Q.add_eq_add hm0 hrest)))
  have hpair : pairSumQ n (rangeSum π 0) Λ ≈
      qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * Q.ofNat T +
      Q.sumRange (fun i =>
        Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
        (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1))) H.tab.K := by
    unfold pairSumQ
    have h1 : Q.sumRange (fun i => Q.sumRange (fun d => Λ (rangeSum π 0 (i + d + 1) - rangeSum π 0 i)) (n - i)) n ≈
        Q.sumRange (fun m => qOfScaled (H.ap_nums.getD m 0) H.a_den hden *
          pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) (m * s)).re)) (H.tab.K + 1) := by
      have ha : Q.sumRange (fun i => Q.sumRange (fun d => Λ (rangeSum π 0 (i + d + 1) - rangeSum π 0 i)) (n - i)) n ≈
          Q.sumRange (fun i => Q.sumRange (fun m => Q.sumRange (fun d =>
            qOfScaled (H.ap_nums.getD m 0) H.a_den hden *
            (pow (zh * zh) (m * (rangeSum π 0 (i + d + 1) - rangeSum π 0 i))).re) (n - i)) (H.tab.K + 1)) n := by
        apply Q.sumRange_eq; intro i _
        have hinner := Q.sumRange_eq (fun d => Λ (rangeSum π 0 (i + d + 1) - rangeSum π 0 i))
          (fun d => Q.sumRange (fun m => qOfScaled (H.ap_nums.getD m 0) H.a_den hden *
            (pow (zh * zh) (m * (rangeSum π 0 (i + d + 1) - rangeSum π 0 i))).re) (H.tab.K + 1))
          (n - i) (fun d _ => hΛ_eq _)
        exact Q.eq_trans hinner (Q.sumRange_swap _ (n - i) (H.tab.K + 1))
      have hb := Q.sumRange_swap (fun i m => Q.sumRange (fun d =>
        qOfScaled (H.ap_nums.getD m 0) H.a_den hden *
        (pow (zh * zh) (m * (rangeSum π 0 (i + d + 1) - rangeSum π 0 i))).re) (n - i)) n (H.tab.K + 1)
      have hc : Q.sumRange (fun m => Q.sumRange (fun i => Q.sumRange (fun d =>
            qOfScaled (H.ap_nums.getD m 0) H.a_den hden *
            (pow (zh * zh) (m * (rangeSum π 0 (i + d + 1) - rangeSum π 0 i))).re) (n - i)) n) (H.tab.K + 1) ≈
          Q.sumRange (fun m => qOfScaled (H.ap_nums.getD m 0) H.a_den hden *
            pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) (m * s)).re)) (H.tab.K + 1) := by
        apply Q.sumRange_eq; intro m _
        have h2 := Q.sumRange_eq (fun i => Q.sumRange (fun d =>
              qOfScaled (H.ap_nums.getD m 0) H.a_den hden *
              (pow (zh * zh) (m * (rangeSum π 0 (i + d + 1) - rangeSum π 0 i))).re) (n - i))
            (fun i => qOfScaled (H.ap_nums.getD m 0) H.a_den hden *
              Q.sumRange (fun d => (pow (zh * zh) (m * (rangeSum π 0 (i + d + 1) - rangeSum π 0 i))).re) (n - i))
            n (fun i _ => Q.sumRange_mul_left _ _ (n - i))
        exact Q.eq_trans h2 (Q.sumRange_mul_left _ _ n)
      exact Q.eq_trans ha (Q.eq_trans hb hc)
    have hsh := Q.sumRange_shift (fun m => qOfScaled (H.ap_nums.getD m 0) H.a_den hden *
      pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) (m * s)).re)) H.tab.K
    have hm0 : qOfScaled (H.ap_nums.getD 0 0) H.a_den hden *
        pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) (0 * s)).re) ≈
        qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * Q.ofNat T := by
      apply Q.mul_eq_mul (Q.eq_refl _)
      refine Q.eq_trans ?_ (pairSumQ_const_one n T (rangeSum π 0) h2T)
      unfold pairSumQ; apply Q.sumRange_eq; intro i _; apply Q.sumRange_eq; intro d _
      simp only [Nat.zero_mul, pow, QC.one]; exact Q.eq_refl _
    have hrest : Q.sumRange (fun i => qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden *
          pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) ((i + 1) * s)).re)) H.tab.K ≈
        Q.sumRange (fun i =>
          Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
          (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1))) H.tab.K := by
      apply Q.sumRange_eq; intro i _
      have hf := (fourier_pair_factor zh hu_zh T (i + 1) (rangeSum π 0) (rangeSum_mono π 0) (fun _ => Q.one) n).2
      have hps : pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) ((i + 1) * s)).re) ≈
          Q.sumRange (fun i0 => Q.sumRange (fun d =>
            Q.one * Q.one * (pow (zh * zh) ((i + 1) * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re) (n - i0)) n := by
        unfold pairSumQ; apply Q.sumRange_eq; intro i0 _; apply Q.sumRange_eq; intro d _
        exact (Q.eq_trans (Q.mul_eq_mul (Q.one_mul Q.one) (Q.eq_refl _)) (Q.one_mul _)).symm
      have hC : Q.sumRange (fun j => Q.one * (zetaPhase zh T (i + 1) (rangeSum π 0 j)).re) (n + 1) ≈ Gp_re (i + 1) :=
        Q.sumRange_eq _ _ (n + 1) (fun j _ => Q.one_mul _)
      have hS : Q.sumRange (fun j => Q.one * (zetaPhase zh T (i + 1) (rangeSum π 0 j)).im) (n + 1) ≈ Gp_im (i + 1) :=
        Q.sumRange_eq _ _ (n + 1) (fun j _ => Q.one_mul _)
      have hdiag : Q.sumRange (fun _ => Q.one * Q.one) (n + 1) ≈ Q.ofNat (n + 1) :=
        Q.eq_trans (Q.sumRange_eq _ (fun _ => Q.one) (n + 1) (fun _ _ => Q.one_mul Q.one))
          (Q.eq_trans (Q.sumRange_const Q.one (n + 1)) (Q.mul_one _))
      have h2p : Q.ofInt 2 * pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) ((i + 1) * s)).re) ≈
          Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1) :=
        Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) hps)
          (Q.eq_trans hf (Q.sub_eq_sub (Q.add_eq_add (Q.mul_eq_mul hC hC) (Q.mul_eq_mul hS hS)) hdiag))
      have ha2 : qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden ≈
          Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) * Q.ofInt 2 := by
        simp only [Q.divPos, Q.invPos, Q.mul_def, Q.ofInt, Q.mul, Q.eq]
        have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; grind
      exact Q.eq_trans (Q.mul_eq_mul ha2 (Q.eq_refl _)) (Q.eq_trans (Q.mul_assoc _ _ _) (Q.mul_eq_mul (Q.eq_refl _) h2p))
    exact Q.eq_trans h1 (Q.eq_trans hsh (Q.add_eq_add hm0 hrest))
  have hmodes : Q.sumRange (fun i =>
        qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (sumPow (pow (zh * zh) (i + 1)) T).re -
        Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
          (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1))) H.tab.K ≤q
      Q.ofNat (n * n) * Q.sumRange (fun i => qOfScaled (H.integTermsSF.getD i 0) SF SF_pos) H.tab.K +
      Q.sumRange (fun i =>
        -(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
          (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1))) H.tab.K +
      Q.ofNat n * C_int_sum := by
    have hpw : ∀ i, i < H.tab.K →
        qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (sumPow (pow (zh * zh) (i + 1)) T).re -
        Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
          (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1)) ≤q
        Q.ofNat (n * n) * qOfScaled (H.integTermsSF.getD i 0) SF SF_pos +
        (-(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
          (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1))) +
        Q.ofNat n * (Q.abs (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) * (
          (let m := i + 1
           let wN_im := ((H.tab.wN_chains.getD i []).getD H.tab.kN (0, 0)).2
           let den_m : Q := Q.ofNat (8 * m * H.tab.S * H.tab.N) * tw_sub
           have hdm_pos : 0 < den_m.p := by
             simp only [den_m, tw_sub, Q.mul_def, Q.ofNat, Q.mul]
             have h1 : 0 < 8 * m * H.tab.S * H.tab.N :=
               Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (two_pow_pos H.tab.kS)) (two_pow_pos H.tab.kN)
             exact Int.mul_pos (by exact_mod_cast h1) (by exact_mod_cast htwp)
           let δ_int_m : Q := Q.divPos
             (qOfScaled (H.tab.errWN m : Int) SC SC_pos + Q.ofNat (4 * m * H.tab.N * H.tab.S) * (tw_sub * (tw_sub * tw_sub)))
             den_m hdm_pos
           Q.ofNat (H.tab.S * H.tab.N + 4) + δ_int_m +
             Q.abs (qOfScaled wN_im SC SC_pos) * Q.divPos (Q.ofNat (1 + 2 * H.tab.S * H.tab.N)) den_m hdm_pos) + Q.one)) := by
      intro i hi
      let m := i + 1
      have hgeom := geomSum_approx H.tab htab_ok n T B m hn_pos h2T hB hB_lo hB_hi (by omega) (by omega) (hsmall m (by omega))
      have hit := hint.2 i (by omega); simp only [Nat.zero_add] at hit
      let apQ := qOfScaled (H.ap_nums.getD m 0) H.a_den hden
      let wN_im := ((H.tab.wN_chains.getD i []).getD H.tab.kN (0, 0)).2
      let den_m : Q := Q.ofNat (8 * m * H.tab.S * H.tab.N) * tw_sub
      have hdm_pos : 0 < den_m.p := by
        simp only [den_m, tw_sub, Q.mul_def, Q.ofNat, Q.mul]
        have h1 : 0 < 8 * m * H.tab.S * H.tab.N :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (two_pow_pos H.tab.kS)) (two_pow_pos H.tab.kN)
        exact Int.mul_pos (by exact_mod_cast h1) (by exact_mod_cast htwp)
      let I_m : Q := Q.divPos (qOfScaled wN_im SC SC_pos) den_m hdm_pos
      let δ_int_m : Q := Q.divPos
        (qOfScaled (H.tab.errWN m : Int) SC SC_pos + Q.ofNat (4 * m * H.tab.N * H.tab.S) * (tw_sub * (tw_sub * tw_sub)))
        den_m hdm_pos
      let C_int_m : Q := Q.ofNat (H.tab.S * H.tab.N + 4) + δ_int_m +
        Q.abs (qOfScaled wN_im SC SC_pos) * Q.divPos (Q.ofNat (1 + 2 * H.tab.S * H.tab.N)) den_m hdm_pos
      have hpart1 : apQ * (sumPow (pow (zh * zh) m) T).re ≤q
          Q.ofNat (n * n) * qOfScaled (H.integTermsSF.getD i 0) SF SF_pos + Q.ofNat n * (Q.abs apQ * C_int_m) := by
        have hdiff_le : apQ * ((sumPow (pow (zh * zh) m) T).re - Q.ofNat (n * n) * I_m) ≤q
            Q.abs apQ * (Q.ofNat (n * n) * δ_int_m + Q.ofNat n * C_int_m) := by
          have h1 := Q.le_of_le_of_eq (Q.le_abs_self (apQ * ((sumPow (pow (zh * zh) m) T).re - Q.ofNat (n * n) * I_m))) (Q.abs_mul _ _)
          exact Q.le_trans h1 (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg apQ) hgeom)
        have hadd := Q.add_le_add (Q.le_refl (apQ * (Q.ofNat (n * n) * I_m))) hdiff_le
        have hL := q_part1_L apQ (Q.ofNat (n * n)) I_m (sumPow (pow (zh * zh) m) T).re
        have hR := q_part1_R apQ (Q.abs apQ) (Q.ofNat (n * n)) (Q.ofNat n) I_m δ_int_m C_int_m
        have hit_m := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (n * n)) hit
        exact Q.le_trans (Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq hadd hR)) (Q.add_le_add hit_m (Q.le_refl _))
      have hpart2 : Q.divPos apQ (Q.ofInt 2) (by decide) * Q.ofNat (n + 1) ≤q Q.ofNat n * (Q.abs apQ * Q.one) := by
        have h1 : Q.divPos apQ (Q.ofInt 2) (by decide) * Q.ofNat (n + 1) ≤q
            Q.divPos (Q.abs apQ) (Q.ofInt 2) (by decide) * Q.ofNat (2 * n) := by
          have ha1 := Q.mul_le_mul_of_nonneg_right (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (n + 1))
            (Q.divPos_le_divPos_of_le (c := Q.ofInt 2) (by decide) (Q.le_abs_self apQ))
          have ha2 := Q.mul_le_mul_of_nonneg_left (Q.divPos_nonneg (c := Q.ofInt 2) (by decide) (Q.abs_nonneg apQ))
            (by simp only [Q.ofNat, Q.le]; omega : Q.ofNat (n + 1) ≤q Q.ofNat (2 * n))
          exact Q.le_trans ha1 ha2
        have h2 : Q.divPos (Q.abs apQ) (Q.ofInt 2) (by decide) * Q.ofNat (2 * n) ≈ Q.ofNat n * (Q.abs apQ * Q.one) := by
          simp only [Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.one, Q.ofInt, Q.mul, Q.eq]
          have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; push_cast; grind
        exact Q.le_of_le_of_eq h1 h2
      have hcomb := Q.add_le_add (Q.add_le_add hpart1 (Q.le_refl (-(Q.divPos apQ (Q.ofInt 2) (by decide)) * (Gp_re m * Gp_re m + Gp_im m * Gp_im m)))) hpart2
      have hL := q_all_mode_L (apQ * (sumPow (pow (zh * zh) m) T).re) (Q.divPos apQ (Q.ofInt 2) (by decide))
        (Gp_re m * Gp_re m + Gp_im m * Gp_im m) (Q.ofNat (n + 1))
      have hR := q_all_mode_R (Q.ofNat (n * n)) (qOfScaled (H.integTermsSF.getD i 0) SF SF_pos) (Q.ofNat n)
        (Q.abs apQ) C_int_m (-(Q.divPos apQ (Q.ofInt 2) (by decide)) * (Gp_re m * Gp_re m + Gp_im m * Gp_im m))
      exact Q.le_of_eq_of_le hL (Q.le_of_le_of_eq hcomb hR)
    have hsum := Q.sumRange_add_le _ _ H.tab.K hpw
    have hR : Q.sumRange (fun i =>
          Q.ofNat (n * n) * qOfScaled (H.integTermsSF.getD i 0) SF SF_pos +
          (-(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1))) +
          Q.ofNat n * (Q.abs (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) * (
            (let m := i + 1
             let wN_im := ((H.tab.wN_chains.getD i []).getD H.tab.kN (0, 0)).2
             let den_m : Q := Q.ofNat (8 * m * H.tab.S * H.tab.N) * tw_sub
             have hdm_pos : 0 < den_m.p := by
               simp only [den_m, tw_sub, Q.mul_def, Q.ofNat, Q.mul]
               have h1 : 0 < 8 * m * H.tab.S * H.tab.N :=
                 Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (two_pow_pos H.tab.kS)) (two_pow_pos H.tab.kN)
               exact Int.mul_pos (by exact_mod_cast h1) (by exact_mod_cast htwp)
             let δ_int_m : Q := Q.divPos
               (qOfScaled (H.tab.errWN m : Int) SC SC_pos + Q.ofNat (4 * m * H.tab.N * H.tab.S) * (tw_sub * (tw_sub * tw_sub)))
               den_m hdm_pos
             Q.ofNat (H.tab.S * H.tab.N + 4) + δ_int_m +
               Q.abs (qOfScaled wN_im SC SC_pos) * Q.divPos (Q.ofNat (1 + 2 * H.tab.S * H.tab.N)) den_m hdm_pos) + Q.one))) H.tab.K ≈
        Q.ofNat (n * n) * Q.sumRange (fun i => qOfScaled (H.integTermsSF.getD i 0) SF SF_pos) H.tab.K +
        Q.sumRange (fun i =>
          -(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1))) H.tab.K +
        Q.ofNat n * C_int_sum :=
      Q.eq_trans (Q.sumRange_add _ _ H.tab.K)
        (Q.add_eq_add (Q.eq_trans (Q.sumRange_add _ _ H.tab.K)
          (Q.add_eq_add (Q.sumRange_mul_left _ _ H.tab.K) (Q.eq_refl _)))
          (Q.sumRange_mul_left _ _ H.tab.K))
    exact Q.le_of_le_of_eq hsum hR
  have hT_bd : Q.ofNat T ≤q Q.ofNat (n * n) * ⟨1, 2, by decide⟩ + Q.ofNat n * Q.one := by
    simp only [Q.add_def, Q.mul_def, Q.ofNat, Q.one, Q.ofInt, Q.add, Q.mul, Q.le]
    have hnn1 : 2 * T = n * n + n := by rw [h2T, Nat.mul_add, Nat.mul_one]
    have : ((2 * T : Nat) : Int) = ((n * n + n : Nat) : Int) := by exact_mod_cast hnn1
    push_cast at this ⊢; omega
  have hbase_q : ⟨1, 2, by decide⟩ + Q.sumRange (fun i => qOfScaled (H.integTermsSF.getD i 0) SF SF_pos) H.tab.K ≤q
      qOfScaled H.baseSF SF SF_pos := by
    have hs := (sumInt_eq_sumRange (fun i => H.integTermsSF.getD i 0) SF SF_pos H.tab.K).symm
    refine Q.le_of_eq_of_le (Q.add_eq_add (Q.eq_refl _) hs) ?_
    simp only [qOfScaled, Q.add_def, Q.add, Q.le]
    rw [ham0] at hbase
    have h4 : (4 * (H.a_den : Int)) * ((SF : Int) + 2 * sumInt (fun i => H.integTermsSF.getD i 0) H.tab.K) ≤
        (4 * (H.a_den : Int)) * (2 * H.baseSF) := by grind
    have hle2 : (SF : Int) + 2 * sumInt (fun i => H.integTermsSF.getD i 0) H.tab.K ≤ 2 * H.baseSF := by
      by_cases hlt : 2 * H.baseSF < (SF : Int) + 2 * sumInt (fun i => H.integTermsSF.getD i 0) H.tab.K
      · have := Int.mul_lt_mul_of_pos_left hlt (by omega : (0 : Int) < 4 * (H.a_den : Int)); omega
      · omega
    have hsf : (0 : Int) ≤ (SF : Int) := by decide
    have hm := Int.mul_le_mul_of_nonneg_right hle2 hsf
    push_cast at hm ⊢; grind
  have hbase_n2 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (n * n)) hbase_q
  have hC_step : Q.ofNat n * C_q ≤q Q.ofNat (C_ker * n) := by
    have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hCker
    exact Q.le_of_le_of_eq hm (by simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind)
  have hrhs_eq : Q.ofNat T + Q.sumRange (fun s => Λ (s + 1)) T - pairSumQ n (rangeSum π 0) Λ ≈
      Q.ofNat T + Q.sumRange (fun i =>
        qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (sumPow (pow (zh * zh) (i + 1)) T).re -
        Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
          (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1))) H.tab.K := by
    have hsub := Q.sub_eq_sub (Q.add_eq_add (Q.eq_refl (Q.ofNat T)) hsingle) hpair
    have hcancel := q_cancel_1 (Q.ofNat T) (qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * Q.ofNat T)
      (Q.sumRange (fun i => qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (sumPow (pow (zh * zh) (i + 1)) T).re) H.tab.K)
      (Q.sumRange (fun i => Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
        (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1))) H.tab.K)
    exact Q.eq_trans hsub (Q.eq_trans hcancel (Q.add_eq_add (Q.eq_refl _) (Q.sumRange_sub_fn _ _ H.tab.K).symm))
  have hstep1 := Q.le_trans (Q.le_of_le_of_eq hind hrhs_eq) (Q.add_le_add hT_bd hmodes)
  have hre := q_rearr_all (Q.ofNat (n * n)) (Q.ofNat n) ⟨1, 2, by decide⟩
    (Q.sumRange (fun i => qOfScaled (H.integTermsSF.getD i 0) SF SF_pos) H.tab.K)
    (Q.sumRange (fun i => -(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
      (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1))) H.tab.K)
    Q.one C_int_sum
  exact Q.le_trans (Q.le_of_le_of_eq hstep1 hre)
    (Q.add_le_add (Q.add_le_add hbase_n2 (Q.le_refl _)) hC_step)

/-- Positive-mode quadratic PSD slack for a single mode index `i` (`m = i + 1`). -/
def modePsdSlack (H : CertHeader) (hden : 0 < H.a_den) (lf : LeafAll) (n i : Nat) (Gp_re Gp_im : Nat → Q) : Q :=
  match findNegIdx H.neg_ms (i + 1) 0 with
  | none =>
    Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
      ((Gp_re (i + 1) - Q.ofNat n * qOfScaled (lf.al.getD i 0) SA SA_pos) *
       (Gp_re (i + 1) - Q.ofNat n * qOfScaled (lf.al.getD i 0) SA SA_pos) +
       (Gp_im (i + 1) - Q.ofNat n * qOfScaled (lf.be.getD i 0) SA SA_pos) *
       (Gp_im (i + 1) - Q.ofNat n * qOfScaled (lf.be.getD i 0) SA SA_pos))
  | some _ => Q.zero

/-- Total retained PSD quadratic slack across all positive modes of a leaf `lf`. -/
def leafPsdSlack (H : CertHeader) (hden : 0 < H.a_den) (lf : LeafAll) (n : Nat) (Gp_re Gp_im : Nat → Q) : Q :=
  Q.sumRange (fun i => modePsdSlack H hden lf n i Gp_re Gp_im) H.tab.K

theorem modePsdSlack_nonneg (H : CertHeader) (hH : checkHeaderAll H = true) (lf : LeafAll)
    (n i : Nat) (hi : i < H.tab.K) (Gp_re Gp_im : Nat → Q) :
    Q.zero ≤q modePsdSlack H (checkHeaderCore_den false H hH) lf n i Gp_re Gp_im := by
  have hf := checkHeaderCore_facts false H hH
  have hms := checkModeSignsGo_sound false H.tab.K H.ap_nums H.am_nums H.neg_ms 0 H.tab.K hf.hsigns i hi
  simp only [Nat.zero_add, Bool.false_eq_true, ↓reduceIte] at hms
  unfold modePsdSlack
  cases hfn : findNegIdx H.neg_ms (i + 1) 0 with
  | some _ => exact Q.le_refl Q.zero
  | none =>
    have hap_nn : 0 ≤ H.ap_nums.getD (i + 1) 0 := hms.2.2 (by change (findNegIdx H.neg_ms (i + 1) 0).isSome = false; rw [hfn]; rfl)
    have ha_nn : Q.zero ≤q Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den (checkHeaderCore_den false H hH)) (Q.ofInt 2) (by decide) :=
      Q.divPos_nonneg (by decide) (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega)
    let dr : Q := Gp_re (i + 1) - Q.ofNat n * qOfScaled (lf.al.getD i 0) SA SA_pos
    let di : Q := Gp_im (i + 1) - Q.ofNat n * qOfScaled (lf.be.getD i 0) SA SA_pos
    have hsq : Q.zero ≤q dr * dr + di * di :=
      Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add (Q.sq_nonneg dr) (Q.sq_nonneg di))
    exact Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right hsq ha_nn)

theorem modePsdSlack_le_leafPsdSlack (H : CertHeader) (hH : checkHeaderAll H = true) (lf : LeafAll)
    (n idx : Nat) (hidx : idx < H.tab.K) (Gp_re Gp_im : Nat → Q) :
    modePsdSlack H (checkHeaderCore_den false H hH) lf n idx Gp_re Gp_im ≤q
      leafPsdSlack H (checkHeaderCore_den false H hH) lf n Gp_re Gp_im := by
  unfold leafPsdSlack
  have hgen : ∀ (k : Nat) (f : Nat → Q), (∀ j, j < k → Q.zero ≤q f j) → idx < k → f idx ≤q Q.sumRange f k := by
    intro k f hnn hlt
    induction k with
    | zero => omega
    | succ k ih =>
      simp only [Q.sumRange]
      rcases (by omega : idx = k ∨ idx < k) with rfl | hlt'
      · have hsum_nn : Q.zero ≤q Q.sumRange f idx := by
          have h0 : Q.zero ≈ Q.sumRange (fun _ => Q.zero) idx := (Q.eq_trans (Q.sumRange_const Q.zero _) (Q.mul_zero _)).symm
          exact Q.le_of_eq_of_le h0 (Q.sumRange_add_le _ _ _ (fun j hj => hnn j (by omega)))
        exact Q.le_of_eq_of_le (Q.zero_add _).symm (Q.add_le_add hsum_nn (Q.le_refl _))
      · exact Q.le_trans (ih (fun j hj => hnn j (by omega)) hlt')
          (Q.le_of_eq_of_le (Q.add_zero _).symm (Q.add_le_add (Q.le_refl _) (hnn k (by omega))))
  exact hgen H.tab.K _ (fun j hj => modePsdSlack_nonneg H hH lf n j hj Gp_re Gp_im) hidx

private theorem checkLeafAllCoeffsGo_with_slack (H : CertHeader) (hH : checkHeaderAll H = true)
    (lo hi : List Int) (hlo : lo.length = 2 * H.neg_ms.length) (lf : LeafAll) :
    let hden : 0 < H.a_den := checkHeaderCore_den false H hH
    let hD1 : 0 < 2 * H.a_den * SA * SA := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SA_pos) SA_pos
    let hD2 : 0 < 2 * H.a_den * SB * SB := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SB_pos) SB_pos
    let hD3 : 0 < SA * SB := Nat.mul_pos SA_pos SB_pos
    ∀ (i rem : Nat) (sPSD0 sNeg0 sLam0 sPSD1 sNeg1 sLam1 : Int),
      i + rem ≤ H.tab.K →
      checkLeafAllCoeffsGo H lo hi lf i rem sPSD0 sNeg0 sLam0 = some (sPSD1, sNeg1, sLam1) →
      ∀ (n : Nat) (zh : QC), normSq zh ≈ Q.one → ∀ (T : Nat) (P : Nat → Nat),
        let Gp_re : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (P j)).re) (n + 1)
        let Gp_im : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (P j)).im) (n + 1)
        let Gp_re_n : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (P j)).re) n
        let Gp_im_n : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (P j)).im) n
        inBoxScaled n lo hi (fun d => if d % 2 = 0 then Gp_re (H.neg_ms.getD (d / 2) 0) else Gp_im (H.neg_ms.getD (d / 2) 0)) →
        Q.sumRange (fun j =>
          -(Q.divPos (qOfScaled (H.ap_nums.getD (i + j + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gp_re (i + j + 1) * Gp_re (i + j + 1) + Gp_im (i + j + 1) * Gp_im (i + j + 1)) +
          modePsdSlack H hden lf n (i + j) Gp_re Gp_im) rem ≤q
        Q.ofNat (n * n) * (
          qOfScaled (sPSD1 - sPSD0) (2 * H.a_den * SA * SA) hD1 +
          qOfScaled (sNeg1 - sNeg0) (2 * H.a_den * SB * SB) hD2 +
          qOfScaled (sLam1 - sLam0) (SA * SB) hD3 +
          qOfScaled (2 * (rem : Int)) SF SF_pos) +
        Q.ofNat n * Q.sumRange (fun j =>
          qOfScaled (lf.kc.getD (i + j) 0) SF SF_pos * Gp_re_n (i + j + 1) +
          qOfScaled (lf.ks.getD (i + j) 0) SF SF_pos * Gp_im_n (i + j + 1)) rem +
        Q.ofNat n * Q.sumRange (fun j =>
          qOfScaled 2 SF SF_pos +
          Q.abs (qOfScaled (lf.kc.getD (i + j) 0) SF SF_pos) +
          Q.abs (qOfScaled (lf.ks.getD (i + j) 0) SF SF_pos)) rem := by
  intro hden hD1 hD2 hD3 i rem
  induction rem generalizing i with
  | zero =>
    intro sPSD0 sNeg0 sLam0 sPSD1 sNeg1 sLam1 _ h n zh _ T P _ _ _ _ _
    simp only [checkLeafAllCoeffsGo, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [Q.sumRange, Int.sub_self, Int.ofNat_zero, Int.mul_zero]
    simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.zero, Q.ofInt, Q.add, Q.mul, Q.le]; grind
  | succ rem ih =>
    intro sPSD0 sNeg0 sLam0 sPSD1 sNeg1 sLam1 hleK h n zh hu T P Gp_re Gp_im Gp_re_n Gp_im_n hin
    have hf := checkHeaderCore_facts false H hH
    have hms := checkModeSignsGo_sound false H.tab.K H.ap_nums H.am_nums H.neg_ms 0 H.tab.K hf.hsigns i (by omega)
    simp only [Nat.zero_add, Bool.false_eq_true, ↓reduceIte] at hms
    let m := i + 1
    let ap_m := H.ap_nums.getD m 0
    let c_i := lf.kc.getD i 0
    let s_i := lf.ks.getD i 0
    have hGp_re_bd : Q.abs (Gp_re m) ≤q Q.ofNat (n + 1) := by
      have h1 := Q.abs_sumRange_le (fun j => (zetaPhase zh T m (P j)).re) (n + 1)
      have h2 := Q.sumRange_add_le (fun j => Q.abs (zetaPhase zh T m (P j)).re) (fun _ => Q.one) (n + 1)
        (fun j _ => unit_abs_re_le_one _ (normSq_zetaPhase zh hu T m (P j)))
      exact Q.le_trans h1 (Q.le_of_le_of_eq h2 (Q.eq_trans (Q.sumRange_const Q.one (n + 1)) (Q.mul_one _)))
    have hGp_im_bd : Q.abs (Gp_im m) ≤q Q.ofNat (n + 1) := by
      have h1 := Q.abs_sumRange_le (fun j => (zetaPhase zh T m (P j)).im) (n + 1)
      have h2 := Q.sumRange_add_le (fun j => Q.abs (zetaPhase zh T m (P j)).im) (fun _ => Q.one) (n + 1)
        (fun j _ => unit_abs_im_le_one _ (normSq_zetaPhase zh hu T m (P j)))
      exact Q.le_trans h1 (Q.le_of_le_of_eq h2 (Q.eq_trans (Q.sumRange_const Q.one (n + 1)) (Q.mul_one _)))
    have hlin_round : ∀ (kC_ex kS_ex : Q),
        Q.abs (kC_ex - qOfScaled c_i SF SF_pos) ≤q qOfScaled 1 SF SF_pos →
        Q.abs (kS_ex - qOfScaled s_i SF SF_pos) ≤q qOfScaled 1 SF SF_pos →
        Q.ofNat n * (kC_ex * Gp_re m + kS_ex * Gp_im m) ≤q
          Q.ofNat (n * n) * qOfScaled 2 SF SF_pos +
          Q.ofNat n * (qOfScaled c_i SF SF_pos * Gp_re_n m + qOfScaled s_i SF SF_pos * Gp_im_n m) +
          Q.ofNat n * (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled c_i SF SF_pos) + Q.abs (qOfScaled s_i SF SF_pos)) := by
      intro kC_ex kS_ex hdC hdS
      have hC1 := linear_round_bound kC_ex (qOfScaled c_i SF SF_pos) (Gp_re m) (Q.ofNat (n + 1)) hdC hGp_re_bd
      have hS1 := linear_round_bound kS_ex (qOfScaled s_i SF SF_pos) (Gp_im m) (Q.ofNat (n + 1)) hdS hGp_im_bd
      have hC_end : qOfScaled c_i SF SF_pos * Gp_re m ≤q
          qOfScaled c_i SF SF_pos * Gp_re_n m + Q.abs (qOfScaled c_i SF SF_pos) := by
        have hsp : qOfScaled c_i SF SF_pos * Gp_re m ≈
            qOfScaled c_i SF SF_pos * Gp_re_n m + qOfScaled c_i SF SF_pos * (zetaPhase zh T m (P n)).re := Q.left_distrib _ _ _
        have he : qOfScaled c_i SF SF_pos * (zetaPhase zh T m (P n)).re ≤q Q.abs (qOfScaled c_i SF SF_pos) :=
          Q.le_of_le_of_eq (Q.le_trans (Q.le_of_le_of_eq (Q.le_abs_self _) (Q.abs_mul _ _))
            (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg _) (unit_abs_re_le_one _ (normSq_zetaPhase zh hu T m (P n))))) (Q.mul_one _)
        exact Q.le_of_eq_of_le hsp (Q.add_le_add (Q.le_refl _) he)
      have hS_end : qOfScaled s_i SF SF_pos * Gp_im m ≤q
          qOfScaled s_i SF SF_pos * Gp_im_n m + Q.abs (qOfScaled s_i SF SF_pos) := by
        have hsp : qOfScaled s_i SF SF_pos * Gp_im m ≈
            qOfScaled s_i SF SF_pos * Gp_im_n m + qOfScaled s_i SF SF_pos * (zetaPhase zh T m (P n)).im := Q.left_distrib _ _ _
        have he : qOfScaled s_i SF SF_pos * (zetaPhase zh T m (P n)).im ≤q Q.abs (qOfScaled s_i SF SF_pos) :=
          Q.le_of_le_of_eq (Q.le_trans (Q.le_of_le_of_eq (Q.le_abs_self _) (Q.abs_mul _ _))
            (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg _) (unit_abs_im_le_one _ (normSq_zetaPhase zh hu T m (P n))))) (Q.mul_one _)
        exact Q.le_of_eq_of_le hsp (Q.add_le_add (Q.le_refl _) he)
      have hcomb := Q.add_le_add (Q.le_trans hC1 (Q.add_le_add hC_end (Q.le_refl _)))
                                 (Q.le_trans hS1 (Q.add_le_add hS_end (Q.le_refl _)))
      have hmul := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hcomb
      have hR_eq : Q.ofNat n * ((qOfScaled c_i SF SF_pos * Gp_re_n m + Q.abs (qOfScaled c_i SF SF_pos) +
            qOfScaled 1 SF SF_pos * Q.ofNat (n + 1)) +
          (qOfScaled s_i SF SF_pos * Gp_im_n m + Q.abs (qOfScaled s_i SF SF_pos) +
            qOfScaled 1 SF SF_pos * Q.ofNat (n + 1))) ≈
          Q.ofNat (n * n) * qOfScaled 2 SF SF_pos +
          Q.ofNat n * (qOfScaled c_i SF SF_pos * Gp_re_n m + qOfScaled s_i SF SF_pos * Gp_im_n m) +
          Q.ofNat n * (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled c_i SF SF_pos) + Q.abs (qOfScaled s_i SF SF_pos)) := by
        have h2n1 : Q.ofNat n * (qOfScaled 1 SF SF_pos * Q.ofNat (n + 1) + qOfScaled 1 SF SF_pos * Q.ofNat (n + 1)) ≈
            Q.ofNat (n * n) * qOfScaled 2 SF SF_pos + Q.ofNat n * qOfScaled 2 SF SF_pos := by
          simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.eq]; push_cast; grind
        have hpoly : ∀ nQ cG aC sG aS r : Q,
            nQ * ((cG + aC + r) + (sG + aS + r)) ≈ nQ * (r + r) + nQ * (cG + sG) + nQ * (aC + aS) := fun nQ cG aC sG aS r => by
          have h1 : (cG + aC + r) + (sG + aS + r) ≈ (r + r) + (cG + sG) + (aC + aS) := by simp only [Q.add_def, Q.add, Q.eq]; grind
          exact Q.eq_trans (Q.mul_eq_mul (Q.eq_refl nQ) h1)
            (Q.eq_trans (Q.left_distrib nQ _ _) (Q.add_eq_add (Q.left_distrib nQ _ _) (Q.eq_refl _)))
        have hpoly2 : ∀ a b c d e : Q, (a + b) + c + (d + e) ≈ a + c + (b + d + e) := fun a b c d e => by
          simp only [Q.add_def, Q.add, Q.eq]; grind
        have h3 := Q.eq_trans (hpoly (Q.ofNat n)
            (qOfScaled c_i SF SF_pos * Gp_re_n m) (Q.abs (qOfScaled c_i SF SF_pos))
            (qOfScaled s_i SF SF_pos * Gp_im_n m) (Q.abs (qOfScaled s_i SF SF_pos))
            (qOfScaled 1 SF SF_pos * Q.ofNat (n + 1)))
          (Q.add_eq_add (Q.add_eq_add h2n1 (Q.eq_refl _)) (Q.left_distrib (Q.ofNat n) _ _))
        have h4 : ∀ nQ x y z : Q, nQ * x + nQ * y + nQ * z ≈ nQ * (x + y + z) := fun nQ x y z =>
          Q.eq_trans (Q.add_eq_add (Q.left_distrib nQ x y).symm (Q.eq_refl _)) (Q.left_distrib nQ (x + y) z).symm
        exact Q.eq_trans h3 (Q.eq_trans (hpoly2 _ _ _ _ _) (Q.add_eq_add (Q.eq_refl _) (h4 _ _ _ _)))
      exact Q.le_of_le_of_eq hmul hR_eq
    have hmerge : ∀ (dPSD dNeg dLam : Int),
        checkLeafAllCoeffsGo H lo hi lf (i + 1) rem (sPSD0 + dPSD) (sNeg0 + dNeg) (sLam0 + dLam) = some (sPSD1, sNeg1, sLam1) →
        -(Q.divPos (qOfScaled ap_m H.a_den hden) (Q.ofInt 2) (by decide)) * (Gp_re m * Gp_re m + Gp_im m * Gp_im m) +
          modePsdSlack H hden lf n i Gp_re Gp_im ≤q
          Q.ofNat (n * n) * (
            qOfScaled dPSD (2 * H.a_den * SA * SA) hD1 +
            qOfScaled dNeg (2 * H.a_den * SB * SB) hD2 +
            qOfScaled dLam (SA * SB) hD3 +
            qOfScaled 2 SF SF_pos) +
          Q.ofNat n * (qOfScaled c_i SF SF_pos * Gp_re_n m + qOfScaled s_i SF SF_pos * Gp_im_n m) +
          Q.ofNat n * (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled c_i SF SF_pos) + Q.abs (qOfScaled s_i SF SF_pos)) →
        Q.sumRange (fun j =>
          -(Q.divPos (qOfScaled (H.ap_nums.getD (i + j + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gp_re (i + j + 1) * Gp_re (i + j + 1) + Gp_im (i + j + 1) * Gp_im (i + j + 1)) +
          modePsdSlack H hden lf n (i + j) Gp_re Gp_im) (rem + 1) ≤q
        Q.ofNat (n * n) * (
          qOfScaled (sPSD1 - sPSD0) (2 * H.a_den * SA * SA) hD1 +
          qOfScaled (sNeg1 - sNeg0) (2 * H.a_den * SB * SB) hD2 +
          qOfScaled (sLam1 - sLam0) (SA * SB) hD3 +
          qOfScaled (2 * ((rem + 1 : Nat) : Int)) SF SF_pos) +
        Q.ofNat n * Q.sumRange (fun j =>
          qOfScaled (lf.kc.getD (i + j) 0) SF SF_pos * Gp_re_n (i + j + 1) +
          qOfScaled (lf.ks.getD (i + j) 0) SF SF_pos * Gp_im_n (i + j + 1)) (rem + 1) +
        Q.ofNat n * Q.sumRange (fun j =>
          qOfScaled 2 SF SF_pos +
          Q.abs (qOfScaled (lf.kc.getD (i + j) 0) SF SF_pos) +
          Q.abs (qOfScaled (lf.ks.getD (i + j) 0) SF SF_pos)) (rem + 1) := by
      intro dPSD dNeg dLam hrest hstep
      have hih := ih (i + 1) (sPSD0 + dPSD) (sNeg0 + dNeg) (sLam0 + dLam) sPSD1 sNeg1 sLam1 (by omega) hrest n zh hu T P hin
      have hshL := Q.sumRange_shift (fun j =>
        -(Q.divPos (qOfScaled (H.ap_nums.getD (i + j + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
          (Gp_re (i + j + 1) * Gp_re (i + j + 1) + Gp_im (i + j + 1) * Gp_im (i + j + 1)) +
        modePsdSlack H hden lf n (i + j) Gp_re Gp_im) rem
      have hsh1 := Q.sumRange_shift (fun j =>
        qOfScaled (lf.kc.getD (i + j) 0) SF SF_pos * Gp_re_n (i + j + 1) +
        qOfScaled (lf.ks.getD (i + j) 0) SF SF_pos * Gp_im_n (i + j + 1)) rem
      have hsh2 := Q.sumRange_shift (fun j =>
        qOfScaled 2 SF SF_pos +
        Q.abs (qOfScaled (lf.kc.getD (i + j) 0) SF SF_pos) +
        Q.abs (qOfScaled (lf.ks.getD (i + j) 0) SF SF_pos)) rem
      have hih' : Q.sumRange (fun j =>
            -(Q.divPos (qOfScaled (H.ap_nums.getD (i + (j + 1) + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
              (Gp_re (i + (j + 1) + 1) * Gp_re (i + (j + 1) + 1) + Gp_im (i + (j + 1) + 1) * Gp_im (i + (j + 1) + 1)) +
            modePsdSlack H hden lf n (i + (j + 1)) Gp_re Gp_im) rem ≤q
          Q.ofNat (n * n) * (
            qOfScaled (sPSD1 - (sPSD0 + dPSD)) (2 * H.a_den * SA * SA) hD1 +
            qOfScaled (sNeg1 - (sNeg0 + dNeg)) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled (sLam1 - (sLam0 + dLam)) (SA * SB) hD3 +
            qOfScaled (2 * (rem : Int)) SF SF_pos) +
          Q.ofNat n * Q.sumRange (fun j =>
            qOfScaled (lf.kc.getD (i + (j + 1)) 0) SF SF_pos * Gp_re_n (i + (j + 1) + 1) +
            qOfScaled (lf.ks.getD (i + (j + 1)) 0) SF SF_pos * Gp_im_n (i + (j + 1) + 1)) rem +
          Q.ofNat n * Q.sumRange (fun j =>
            qOfScaled 2 SF SF_pos +
            Q.abs (qOfScaled (lf.kc.getD (i + (j + 1)) 0) SF SF_pos) +
            Q.abs (qOfScaled (lf.ks.getD (i + (j + 1)) 0) SF SF_pos)) rem := by
        simpa only [show ∀ j, i + 1 + j = i + (j + 1) by intro j; omega] using hih
      have hadd := Q.add_le_add hstep hih'
      have hcomb_q : ∀ (a1 b1 c1 a2 b2 c2 : Q), (a1 + b1 + c1) + (a2 + b2 + c2) ≈ (a1 + a2) + (b1 + b2) + (c1 + c2) :=
        fun a1 b1 c1 a2 b2 c2 => by simp only [Q.add_def, Q.add, Q.eq]; grind
      have hqadd : ∀ (x y : Int) (D : Nat) (hD : 0 < D), qOfScaled x D hD + qOfScaled y D hD ≈ qOfScaled (x + y) D hD :=
        fun x y D hD => by simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; grind
      have hC1 : (qOfScaled dPSD (2 * H.a_den * SA * SA) hD1 + qOfScaled dNeg (2 * H.a_den * SB * SB) hD2 +
                  qOfScaled dLam (SA * SB) hD3 + qOfScaled 2 SF SF_pos) +
                 (qOfScaled (sPSD1 - (sPSD0 + dPSD)) (2 * H.a_den * SA * SA) hD1 +
                  qOfScaled (sNeg1 - (sNeg0 + dNeg)) (2 * H.a_den * SB * SB) hD2 +
                  qOfScaled (sLam1 - (sLam0 + dLam)) (SA * SB) hD3 + qOfScaled (2 * (rem : Int)) SF SF_pos) ≈
                 qOfScaled (sPSD1 - sPSD0) (2 * H.a_den * SA * SA) hD1 +
                 qOfScaled (sNeg1 - sNeg0) (2 * H.a_den * SB * SB) hD2 +
                 qOfScaled (sLam1 - sLam0) (SA * SB) hD3 + qOfScaled (2 * ((rem + 1 : Nat) : Int)) SF SF_pos := by
        have h4 : ∀ a1 b1 c1 d1 a2 b2 c2 d2 : Q,
            (a1 + b1 + c1 + d1) + (a2 + b2 + c2 + d2) ≈ (a1 + a2) + (b1 + b2) + (c1 + c2) + (d1 + d2) :=
          fun a1 b1 c1 d1 a2 b2 c2 d2 => by simp only [Q.add_def, Q.add, Q.eq]; grind
        have e1 : dPSD + (sPSD1 - (sPSD0 + dPSD)) = sPSD1 - sPSD0 := by omega
        have e2 : dNeg + (sNeg1 - (sNeg0 + dNeg)) = sNeg1 - sNeg0 := by omega
        have e3 : dLam + (sLam1 - (sLam0 + dLam)) = sLam1 - sLam0 := by omega
        have e4 : (2 : Int) + 2 * (rem : Int) = 2 * ((rem + 1 : Nat) : Int) := by push_cast; omega
        refine Q.eq_trans (h4 _ _ _ _ _ _ _ _) (Q.add_eq_add (Q.add_eq_add (Q.add_eq_add ?_ ?_) ?_) ?_)
        · rw [← e1]; exact hqadd _ _ _ _
        · rw [← e2]; exact hqadd _ _ _ _
        · rw [← e3]; exact hqadd _ _ _ _
        · rw [← e4]; exact hqadd _ _ _ _
      have hR1 : Q.ofNat (n * n) * _ + Q.ofNat (n * n) * _ ≈
          Q.ofNat (n * n) * (qOfScaled (sPSD1 - sPSD0) (2 * H.a_den * SA * SA) hD1 +
            qOfScaled (sNeg1 - sNeg0) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled (sLam1 - sLam0) (SA * SB) hD3 + qOfScaled (2 * ((rem + 1 : Nat) : Int)) SF SF_pos) :=
        Q.eq_trans (Q.left_distrib _ _ _).symm (Q.mul_eq_mul (Q.eq_refl _) hC1)
      have hR2 : Q.ofNat n * (qOfScaled c_i SF SF_pos * Gp_re_n m + qOfScaled s_i SF SF_pos * Gp_im_n m) +
          Q.ofNat n * Q.sumRange (fun j => qOfScaled (lf.kc.getD (i + (j + 1)) 0) SF SF_pos * Gp_re_n (i + (j + 1) + 1) +
            qOfScaled (lf.ks.getD (i + (j + 1)) 0) SF SF_pos * Gp_im_n (i + (j + 1) + 1)) rem ≈
          Q.ofNat n * Q.sumRange (fun j => qOfScaled (lf.kc.getD (i + j) 0) SF SF_pos * Gp_re_n (i + j + 1) +
            qOfScaled (lf.ks.getD (i + j) 0) SF SF_pos * Gp_im_n (i + j + 1)) (rem + 1) := by
        refine Q.eq_trans (Q.left_distrib _ _ _).symm (Q.mul_eq_mul (Q.eq_refl _) ?_)
        simpa only [c_i, s_i, m, Nat.add_zero] using Q.eq_symm hsh1
      have hR3 : Q.ofNat n * (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled c_i SF SF_pos) + Q.abs (qOfScaled s_i SF SF_pos)) +
          Q.ofNat n * Q.sumRange (fun j => qOfScaled 2 SF SF_pos + Q.abs (qOfScaled (lf.kc.getD (i + (j + 1)) 0) SF SF_pos) +
            Q.abs (qOfScaled (lf.ks.getD (i + (j + 1)) 0) SF SF_pos)) rem ≈
          Q.ofNat n * Q.sumRange (fun j => qOfScaled 2 SF SF_pos + Q.abs (qOfScaled (lf.kc.getD (i + j) 0) SF SF_pos) +
            Q.abs (qOfScaled (lf.ks.getD (i + j) 0) SF SF_pos)) (rem + 1) := by
        refine Q.eq_trans (Q.left_distrib _ _ _).symm (Q.mul_eq_mul (Q.eq_refl _) ?_)
        simpa only [c_i, s_i, m, Nat.add_zero] using Q.eq_symm hsh2
      have hL_eq : Q.sumRange (fun j =>
            -(Q.divPos (qOfScaled (H.ap_nums.getD (i + j + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
              (Gp_re (i + j + 1) * Gp_re (i + j + 1) + Gp_im (i + j + 1) * Gp_im (i + j + 1)) +
            modePsdSlack H hden lf n (i + j) Gp_re Gp_im) (rem + 1) ≈
          (-(Q.divPos (qOfScaled ap_m H.a_den hden) (Q.ofInt 2) (by decide)) * (Gp_re m * Gp_re m + Gp_im m * Gp_im m) +
            modePsdSlack H hden lf n i Gp_re Gp_im) +
          Q.sumRange (fun j =>
            -(Q.divPos (qOfScaled (H.ap_nums.getD (i + (j + 1) + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
              (Gp_re (i + (j + 1) + 1) * Gp_re (i + (j + 1) + 1) + Gp_im (i + (j + 1) + 1) * Gp_im (i + (j + 1) + 1)) +
            modePsdSlack H hden lf n (i + (j + 1)) Gp_re Gp_im) rem := by
        simpa only [ap_m, m, Nat.add_zero] using hshL
      exact Q.le_of_eq_of_le hL_eq (Q.le_of_le_of_eq hadd (Q.eq_trans (hcomb_q _ _ _ _ _ _) (Q.add_eq_add (Q.add_eq_add hR1 hR2) hR3)))
    unfold checkLeafAllCoeffsGo at h
    dsimp only at h
    cases hfn : findNegIdx H.neg_ms m 0 with
    | none =>
      rw [hfn] at h
      obtain ⟨hchk, h⟩ := ite_none_eq_some h
      have p3 := (Bool.and_eq_true _ _).mp hchk
      have p2 := (Bool.and_eq_true _ _).mp p3.1
      have p1 := (Bool.and_eq_true _ _).mp p2.1
      have hloC := decide_eq_true_eq.mp p1.1; have hhiC := decide_eq_true_eq.mp p1.2
      have hloS := decide_eq_true_eq.mp p2.2; have hhiS := decide_eq_true_eq.mp p3.2
      have hpsd_eq := psd_scaled_exact n (qOfScaled ap_m H.a_den hden) (Gp_re m) (Gp_im m)
        (qOfScaled (lf.al.getD i 0) SA SA_pos) (qOfScaled (lf.be.getD i 0) SA SA_pos)
      have hmode_eq : modePsdSlack H hden lf n i Gp_re Gp_im =
          Q.divPos (qOfScaled ap_m H.a_den hden) (Q.ofInt 2) (by decide) *
            ((Gp_re m - Q.ofNat n * qOfScaled (lf.al.getD i 0) SA SA_pos) *
             (Gp_re m - Q.ofNat n * qOfScaled (lf.al.getD i 0) SA SA_pos) +
             (Gp_im m - Q.ofNat n * qOfScaled (lf.be.getD i 0) SA SA_pos) *
             (Gp_im m - Q.ofNat n * qOfScaled (lf.be.getD i 0) SA SA_pos)) := by
        unfold modePsdSlack; dsimp only [m, ap_m]; rw [hfn]
      have hconst_eq := q_psd_const_scaled ap_m (lf.al.getD i 0) (lf.be.getD i 0) H.a_den hden
      have hlinC := q_neg_mul_scaled ap_m (lf.al.getD i 0) H.a_den hden
      have hlinS := q_neg_mul_scaled ap_m (lf.be.getD i 0) H.a_den hden
      have hdC : Q.abs (-(qOfScaled ap_m H.a_den hden * qOfScaled (lf.al.getD i 0) SA SA_pos) - qOfScaled c_i SF SF_pos) ≤q qOfScaled 1 SF SF_pos :=
        Q.le_of_eq_of_le (Q.abs_eq_of_eq (Q.sub_eq_sub hlinC (Q.eq_refl _)))
          (q_round_err_1 (-ap_m * lf.al.getD i 0) (H.a_den * SA) (Nat.mul_pos hden SA_pos) c_i (by push_cast; exact hloC) (by push_cast; exact hhiC))
      have hdS : Q.abs (-(qOfScaled ap_m H.a_den hden * qOfScaled (lf.be.getD i 0) SA SA_pos) - qOfScaled s_i SF SF_pos) ≤q qOfScaled 1 SF SF_pos :=
        Q.le_of_eq_of_le (Q.abs_eq_of_eq (Q.sub_eq_sub hlinS (Q.eq_refl _)))
          (q_round_err_1 (-ap_m * lf.be.getD i 0) (H.a_den * SA) (Nat.mul_pos hden SA_pos) s_i (by push_cast; exact hloS) (by push_cast; exact hhiS))
      have hlr := hlin_round _ _ hdC hdS
      have hpsd' : -(Q.divPos (qOfScaled ap_m H.a_den hden) (Q.ofInt 2) (by decide)) * (Gp_re m * Gp_re m + Gp_im m * Gp_im m) +
          modePsdSlack H hden lf n i Gp_re Gp_im ≈
          Q.ofNat (n * n) * (Q.divPos (qOfScaled ap_m H.a_den hden) (Q.ofInt 2) (by decide) *
            (qOfScaled (lf.al.getD i 0) SA SA_pos * qOfScaled (lf.al.getD i 0) SA SA_pos +
             qOfScaled (lf.be.getD i 0) SA SA_pos * qOfScaled (lf.be.getD i 0) SA SA_pos)) +
          Q.ofNat n * (-(qOfScaled ap_m H.a_den hden * qOfScaled (lf.al.getD i 0) SA SA_pos) * Gp_re m +
                       -(qOfScaled ap_m H.a_den hden * qOfScaled (lf.be.getD i 0) SA SA_pos) * Gp_im m) := by
        rw [hmode_eq]; exact hpsd_eq
      have hstep1 := Q.le_of_eq_of_le hpsd'
        (Q.add_le_add (Q.le_of_eq_of_le (Q.mul_eq_mul (Q.eq_refl _) hconst_eq) (Q.le_refl _)) hlr)
      have h0eq : qOfScaled (ap_m * (lf.al.getD i 0 * lf.al.getD i 0 + lf.be.getD i 0 * lf.be.getD i 0)) (2 * H.a_den * SA * SA) hD1 +
          qOfScaled 2 SF SF_pos ≈
          qOfScaled (ap_m * (lf.al.getD i 0 * lf.al.getD i 0 + lf.be.getD i 0 * lf.be.getD i 0)) (2 * H.a_den * SA * SA) hD1 +
          qOfScaled 0 (2 * H.a_den * SB * SB) hD2 + qOfScaled 0 (SA * SB) hD3 + qOfScaled 2 SF SF_pos := by
        have hz1 : qOfScaled 0 (2 * H.a_den * SB * SB) hD2 ≈ Q.zero := by simp only [qOfScaled, Q.zero, Q.ofInt, Q.eq]; grind
        have hz2 : qOfScaled 0 (SA * SB) hD3 ≈ Q.zero := by simp only [qOfScaled, Q.zero, Q.ofInt, Q.eq]; decide
        exact (Q.add_eq_add (Q.eq_trans (Q.add_eq_add (Q.eq_trans (Q.add_eq_add (Q.eq_refl _) hz1) (Q.add_zero _)) hz2) (Q.add_zero _)) (Q.eq_refl _)).symm
      have hre : Q.ofNat (n * n) * qOfScaled (ap_m * (lf.al.getD i 0 * lf.al.getD i 0 + lf.be.getD i 0 * lf.be.getD i 0)) (2 * H.a_den * SA * SA) hD1 +
          (Q.ofNat (n * n) * qOfScaled 2 SF SF_pos +
           Q.ofNat n * (qOfScaled c_i SF SF_pos * Gp_re_n m + qOfScaled s_i SF SF_pos * Gp_im_n m) +
           Q.ofNat n * (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled c_i SF SF_pos) + Q.abs (qOfScaled s_i SF SF_pos))) ≈
          Q.ofNat (n * n) * (qOfScaled (ap_m * (lf.al.getD i 0 * lf.al.getD i 0 + lf.be.getD i 0 * lf.be.getD i 0)) (2 * H.a_den * SA * SA) hD1 +
            qOfScaled 0 (2 * H.a_den * SB * SB) hD2 + qOfScaled 0 (SA * SB) hD3 + qOfScaled 2 SF SF_pos) +
          Q.ofNat n * (qOfScaled c_i SF SF_pos * Gp_re_n m + qOfScaled s_i SF SF_pos * Gp_im_n m) +
          Q.ofNat n * (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled c_i SF SF_pos) + Q.abs (qOfScaled s_i SF SF_pos)) := by
        have ha : ∀ a b c d : Q, a + (b + c + d) ≈ (a + b) + c + d := fun a b c d => by simp only [Q.add_def, Q.add, Q.eq]; grind
        exact Q.eq_trans (ha _ _ _ _) (Q.add_eq_add (Q.add_eq_add
          (Q.eq_trans (Q.left_distrib _ _ _).symm (Q.mul_eq_mul (Q.eq_refl _) h0eq)) (Q.eq_refl _)) (Q.eq_refl _))
      exact hmerge (ap_m * (lf.al.getD i 0 * lf.al.getD i 0 + lf.be.getD i 0 * lf.be.getD i 0)) 0 0
        (by simpa only [Int.add_zero] using h) (Q.le_of_le_of_eq hstep1 hre)
    | some ni =>
      rw [hfn] at h
      have hmode0 : modePsdSlack H hden lf n i Gp_re Gp_im = Q.zero := by
        unfold modePsdSlack; dsimp only [m] at hfn; rw [hfn]
      have hap_neg : ap_m < 0 := hms.2.1 (by change (findNegIdx H.neg_ms m 0).isSome = true; rw [hfn]; rfl)
      have hni := findNegIdx_some H.neg_ms m 0 ni hfn
      simp only [Nat.sub_zero] at hni
      let b_m := -ap_m
      let dc := 2 * ni; let ds := 2 * ni + 1
      let lC := lo.getD dc 0; let uC := hi.getD dc 0
      let lS := lo.getD ds 0; let uS := hi.getD ds 0
      let lamC := lf.lam.getD dc 0; let lamS := lf.lam.getD ds 0
      let numC := b_m * (lC + uC) * (SA : Int) - 2 * (H.a_den : Int) * lamC * (SB : Int)
      let numS := b_m * (lS + uS) * (SA : Int) - 2 * (H.a_den : Int) * lamS * (SB : Int)
      obtain ⟨hchk, h⟩ := ite_none_eq_some h
      have p3 := (Bool.and_eq_true _ _).mp hchk
      have p2 := (Bool.and_eq_true _ _).mp p3.1
      have p1 := (Bool.and_eq_true _ _).mp p2.1
      have hloC := decide_eq_true_eq.mp p1.1; have hhiC := decide_eq_true_eq.mp p1.2
      have hloS := decide_eq_true_eq.mp p2.2; have hhiS := decide_eq_true_eq.mp p3.2
      have hinC := hin dc (by omega); have hinS := hin ds (by omega)
      have hdc_mod : dc % 2 = 0 := by omega
      have hdc_div : dc / 2 = ni := by omega
      have hds_mod : ds % 2 = 1 := by omega
      have hds_div : ds / 2 = ni := by omega
      simp only [hdc_mod, hdc_div, ↓reduceIte, hni.2.2] at hinC
      simp only [hds_mod, hds_div, show (1 = 0) ↔ False by decide, ↓reduceIte, hni.2.2] at hinS
      have hbm_nn : Q.zero ≤q qOfScaled b_m H.a_den hden := by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le, b_m]; omega
      have hsecC := secant_scaled_bound n (qOfScaled b_m H.a_den hden) (Gp_re m)
        (qOfScaled lC SB SB_pos) (qOfScaled uC SB SB_pos) lamC hbm_nn hinC.1 hinC.2
      have hsecS := secant_scaled_bound n (qOfScaled b_m H.a_den hden) (Gp_im m)
        (qOfScaled lS SB SB_pos) (qOfScaled uS SB SB_pos) lamS hbm_nn hinS.1 hinS.2
      have hquad_eq : -(Q.divPos (qOfScaled ap_m H.a_den hden) (Q.ofInt 2) (by decide)) * (Gp_re m * Gp_re m + Gp_im m * Gp_im m) +
          modePsdSlack H hden lf n i Gp_re Gp_im ≈
          Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) * (Gp_re m * Gp_re m) +
          Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) * (Gp_im m * Gp_im m) := by
        rw [hmode0]
        have hneg_ap : -(Q.divPos (qOfScaled ap_m H.a_den hden) (Q.ofInt 2) (by decide)) ≈
            Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) := by
          simp only [b_m, qOfScaled, Q.divPos, Q.invPos, Q.neg_def, Q.ofInt, Q.neg, Q.mul, Q.eq]
          have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; grind
        exact Q.eq_trans (Q.add_zero _) (Q.eq_trans (Q.mul_eq_mul hneg_ap (Q.eq_refl _)) (Q.left_distrib _ _ _))
      have hlinC := q_secant_lin_scaled b_m lC uC lamC H.a_den hden
      have hlinS := q_secant_lin_scaled b_m lS uS lamS H.a_den hden
      have hD_lin : 0 < 2 * H.a_den * SA * SB := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SA_pos) SB_pos
      have hdC : Q.abs ((Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
          (qOfScaled lC SB SB_pos + qOfScaled uC SB SB_pos) - qOfScaled lamC SA SA_pos) - qOfScaled c_i SF SF_pos) ≤q
          qOfScaled 1 SF SF_pos :=
        Q.le_of_eq_of_le (Q.abs_eq_of_eq (Q.sub_eq_sub hlinC (Q.eq_refl _)))
          (q_round_err_1 numC (2 * H.a_den * SA * SB) hD_lin c_i (by push_cast; exact hloC) (by push_cast; exact hhiC))
      have hdS : Q.abs ((Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
          (qOfScaled lS SB SB_pos + qOfScaled uS SB SB_pos) - qOfScaled lamS SA SA_pos) - qOfScaled s_i SF SF_pos) ≤q
          qOfScaled 1 SF SF_pos :=
        Q.le_of_eq_of_le (Q.abs_eq_of_eq (Q.sub_eq_sub hlinS (Q.eq_refl _)))
          (q_round_err_1 numS (2 * H.a_den * SA * SB) hD_lin s_i (by push_cast; exact hloS) (by push_cast; exact hhiS))
      have hlr := hlin_round _ _ hdC hdS
      have hcomb_sec := Q.add_le_add hsecC hsecS
      have hsec_re : (Q.ofNat (n * n) * (Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
            (-(qOfScaled lC SB SB_pos * qOfScaled uC SB SB_pos)) +
            (if 0 ≤ lamC then qOfScaled lamC SA SA_pos * qOfScaled uC SB SB_pos else qOfScaled lamC SA SA_pos * qOfScaled lC SB SB_pos)) +
          Q.ofNat n * ((Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
            (qOfScaled lC SB SB_pos + qOfScaled uC SB SB_pos) - qOfScaled lamC SA SA_pos) * Gp_re m)) +
          (Q.ofNat (n * n) * (Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
            (-(qOfScaled lS SB SB_pos * qOfScaled uS SB SB_pos)) +
            (if 0 ≤ lamS then qOfScaled lamS SA SA_pos * qOfScaled uS SB SB_pos else qOfScaled lamS SA SA_pos * qOfScaled lS SB SB_pos)) +
          Q.ofNat n * ((Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
            (qOfScaled lS SB SB_pos + qOfScaled uS SB SB_pos) - qOfScaled lamS SA SA_pos) * Gp_im m)) ≈
          Q.ofNat (n * n) * (
            qOfScaled (b_m * (-lC * uC - lS * uS)) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) (SA * SB) hD3) +
          Q.ofNat n * ((Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
            (qOfScaled lC SB SB_pos + qOfScaled uC SB SB_pos) - qOfScaled lamC SA SA_pos) * Gp_re m +
            (Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
            (qOfScaled lS SB SB_pos + qOfScaled uS SB SB_pos) - qOfScaled lamS SA SA_pos) * Gp_im m) := by
        have ha : ∀ n2 n1 a1 b1 c1 a2 b2 c2 : Q,
            (n2 * (a1 + b1) + n1 * c1) + (n2 * (a2 + b2) + n1 * c2) ≈ n2 * ((a1 + a2) + (b1 + b2)) + n1 * (c1 + c2) := by
          intro n2 n1 a1 b1 c1 a2 b2 c2
          have h1 : (n2 * (a1 + b1) + n1 * c1) + (n2 * (a2 + b2) + n1 * c2) ≈
              (n2 * (a1 + b1) + n2 * (a2 + b2)) + (n1 * c1 + n1 * c2) := by simp only [Q.add_def, Q.add, Q.eq]; grind
          have h2 : (a1 + b1) + (a2 + b2) ≈ (a1 + a2) + (b1 + b2) := by simp only [Q.add_def, Q.add, Q.eq]; grind
          exact Q.eq_trans h1 (Q.add_eq_add (Q.eq_trans (Q.left_distrib n2 _ _).symm (Q.mul_eq_mul (Q.eq_refl n2) h2))
            (Q.left_distrib n1 _ _).symm)
        have hq_eq : Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) * (-(qOfScaled lC SB SB_pos * qOfScaled uC SB SB_pos)) +
            Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) * (-(qOfScaled lS SB SB_pos * qOfScaled uS SB SB_pos)) ≈
            qOfScaled (b_m * (-lC * uC - lS * uS)) (2 * H.a_den * SB * SB) hD2 := by
          refine Q.eq_trans (Q.add_eq_add (q_secant_const_scaled b_m lC uC H.a_den hden) (q_secant_const_scaled b_m lS uS H.a_den hden)) ?_
          simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; grind
        have hlam_eq : (if 0 ≤ lamC then qOfScaled lamC SA SA_pos * qOfScaled uC SB SB_pos else qOfScaled lamC SA SA_pos * qOfScaled lC SB SB_pos) +
            (if 0 ≤ lamS then qOfScaled lamS SA SA_pos * qOfScaled uS SB SB_pos else qOfScaled lamS SA SA_pos * qOfScaled lS SB SB_pos) ≈
            qOfScaled ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) (SA * SB) hD3 := by
          have h1 : (if 0 ≤ lamC then qOfScaled lamC SA SA_pos * qOfScaled uC SB SB_pos else qOfScaled lamC SA SA_pos * qOfScaled lC SB SB_pos) ≈
              qOfScaled (if 0 ≤ lamC then lamC * uC else lamC * lC) (SA * SB) hD3 := by split <;> exact q_lam_const_scaled _ _
          have h2 : (if 0 ≤ lamS then qOfScaled lamS SA SA_pos * qOfScaled uS SB SB_pos else qOfScaled lamS SA SA_pos * qOfScaled lS SB SB_pos) ≈
              qOfScaled (if 0 ≤ lamS then lamS * uS else lamS * lS) (SA * SB) hD3 := by split <;> exact q_lam_const_scaled _ _
          refine Q.eq_trans (Q.add_eq_add h1 h2) ?_; simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; grind
        exact Q.eq_trans (ha _ _ _ _ _ _ _ _) (Q.add_eq_add (Q.mul_eq_mul (Q.eq_refl _) (Q.add_eq_add hq_eq hlam_eq)) (Q.eq_refl _))
      have hstep1 := Q.le_trans (Q.le_of_eq_of_le hquad_eq (Q.le_of_le_of_eq hcomb_sec hsec_re)) (Q.add_le_add (Q.le_refl _) hlr)
      have hre : Q.ofNat (n * n) * (qOfScaled (b_m * (-lC * uC - lS * uS)) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) (SA * SB) hD3) +
          (Q.ofNat (n * n) * qOfScaled 2 SF SF_pos +
           Q.ofNat n * (qOfScaled c_i SF SF_pos * Gp_re_n m + qOfScaled s_i SF SF_pos * Gp_im_n m) +
           Q.ofNat n * (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled c_i SF SF_pos) + Q.abs (qOfScaled s_i SF SF_pos))) ≈
          Q.ofNat (n * n) * (qOfScaled 0 (2 * H.a_den * SA * SA) hD1 +
            qOfScaled (b_m * (-lC * uC - lS * uS)) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) (SA * SB) hD3 +
            qOfScaled 2 SF SF_pos) +
          Q.ofNat n * (qOfScaled c_i SF SF_pos * Gp_re_n m + qOfScaled s_i SF SF_pos * Gp_im_n m) +
          Q.ofNat n * (qOfScaled 2 SF SF_pos + Q.abs (qOfScaled c_i SF SF_pos) + Q.abs (qOfScaled s_i SF SF_pos)) := by
        have ha : ∀ a b c d : Q, a + (b + c + d) ≈ (a + b) + c + d := fun a b c d => by simp only [Q.add_def, Q.add, Q.eq]; grind
        have hz0 : qOfScaled 0 (2 * H.a_den * SA * SA) hD1 ≈ Q.zero := by simp only [qOfScaled, Q.zero, Q.ofInt, Q.eq]; grind
        have h0eq : (qOfScaled (b_m * (-lC * uC - lS * uS)) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) (SA * SB) hD3) +
            qOfScaled 2 SF SF_pos ≈
            qOfScaled 0 (2 * H.a_den * SA * SA) hD1 +
            qOfScaled (b_m * (-lC * uC - lS * uS)) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) (SA * SB) hD3 +
            qOfScaled 2 SF SF_pos :=
          Q.add_eq_add (Q.add_eq_add (Q.eq_trans (Q.zero_add _).symm (Q.add_eq_add hz0.symm (Q.eq_refl _))) (Q.eq_refl _)) (Q.eq_refl _)
        exact Q.eq_trans (ha _ _ _ _) (Q.add_eq_add (Q.add_eq_add
          (Q.eq_trans (Q.left_distrib _ _ _).symm (Q.mul_eq_mul (Q.eq_refl _) h0eq)) (Q.eq_refl _)) (Q.eq_refl _))
      exact hmerge 0 (b_m * (-lC * uC - lS * uS))
        ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS))
        (by simpa only [Int.add_zero] using h) (Q.le_of_le_of_eq hstep1 hre)

/-- Leaf soundness retaining BOTH `arithSlack` and `leafPsdSlack` — reuses `checkLeafAll = true`
    directly with ZERO re-verification of bin sums. -/
theorem leaf_all_with_slack (H : CertHeader) (hH : checkHeaderAll H = true)
    (lo hi : List Int) (lf : LeafAll)
    (hlf : checkLeafAll H H.natRows lo hi lf = true) :
    let hq : 0 < H.tab.tw_q := checkHeaderCore_twq false H hH
    let hden : 0 < H.a_den := checkHeaderCore_den false H hH
    let tw_sub : Q := ⟨(H.tab.tw_p : Int), H.tab.tw_q, hq⟩
    ∃ C_lf : Nat, ∀ (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hn : N0_tab H.tab ≤ n),
      let T := rangeSum π 0 n
      let B := T / (H.tab.S * H.tab.N)
      have hB : 0 < B := (N0_tab_props H.tab (checkHeaderCore_tab false H hH) n T hn (perm_total_eq n π hp)).1
      let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
      let Λ : Nat → Q := parityKernel H.a_den hden H.ap_nums H.am_nums (zh * zh)
      let Gp_re : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
      let Gp_im : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
      inBoxScaled n lo hi (fun d => if d % 2 = 0 then Gp_re (H.neg_ms.getD (d / 2) 0) else Gp_im (H.neg_ms.getD (d / 2) 0)) →
      Q.ofNat (distinctSumCount n π) + arithSlack n π Λ + leafPsdSlack H hden lf n Gp_re Gp_im ≤q
        Q.ofNat (n * n) * qOfScaled (H.U_num : Int) SU SU_pos + Q.ofNat (C_lf * n) := by
  intro hq hden tw_sub
  have hf := checkHeaderCore_facts false H hH
  have htab_ok := hf.htab
  unfold checkLeafAll at hlf; dsimp only at hlf
  by_cases hpre : (decide (lf.lvl < H.errW_lvls.length) && (lo.length == 2 * H.neg_ms.length) && (hi.length == 2 * H.neg_ms.length)) = true
  · simp only [hpre, ↓reduceIte] at hlf
    have pp2 := (Bool.and_eq_true _ _).mp hpre
    have pp1 := (Bool.and_eq_true _ _).mp pp2.1
    have hlvl_lt : lf.lvl < H.errW_lvls.length := decide_eq_true_eq.mp pp1.1
    have hlo_len : lo.length = 2 * H.neg_ms.length := beq_iff_eq.mp pp1.2
    cases hco : checkLeafAllCoeffsGo H lo hi lf 0 H.tab.K 0 0 0 with
    | none => rw [hco] at hlf; simp at hlf
    | some trip =>
      rcases trip with ⟨sPSD, sNeg, sLam⟩
      rw [hco] at hlf; dsimp only at hlf
      by_cases hcst : (sPSD * (E34EndToEnd.SB : Int) * (E34EndToEnd.SB : Int) + sNeg * (E34EndToEnd.SA : Int) * (E34EndToEnd.SA : Int) +
          sLam * (2 * (H.a_den : Int) * (E34EndToEnd.SA : Int) * (E34EndToEnd.SB : Int))) * (SF : Int) ≤
          (lf.cstSF - 2 * (H.tab.K : Int)) * (2 * (H.a_den : Int) * (E34EndToEnd.SA : Int) * (E34EndToEnd.SA : Int) * (E34EndToEnd.SB : Int) * (E34EndToEnd.SB : Int))
      · simp only [hcst, ↓reduceIte] at hlf
        by_cases hhqsp : (checkHypAndQErr H.tab.K lf.kc lf.ks lf.hyp (H.errW_lvls.getD lf.lvl []) lf.qErrSF &&
            checkSplitCoeffs H.tab.K lf.kc lf.ks lf.sc) = true
        · simp only [hhqsp, ↓reduceIte] at hlf
          have ⟨hhq, hsp⟩ := (Bool.and_eq_true _ _).mp hhqsp
          cases hpt : checkPhiAux 2 lf.t0 lf.tMax 0 1 0 lf.pt with
          | none => rw [hpt] at hlf; simp at hlf
          | some res =>
            rcases res with ⟨phiHi, sHi, dualEnd⟩
            rw [hpt] at hlf
            cases hbins : sumBinsAllPhi (H.natRows.getD lf.lvl []) lf.sc lf.t0 lf.tMax lf.pt with
            | none => rw [hbins] at hlf; simp at hlf
            | some phiSum =>
              rw [hbins] at hlf
              have hbud_int := decide_eq_true_eq.mp hlf
              have herrW := checkErrWLvlsGo_sound H.tab 0 H.errW_lvls hf.herr lf.lvl hlvl_lt
              simp only [Nat.zero_add] at herrW
              have hshift := checkStridedNatRowsGo_sound H.tab.rows 0 H.natRows hf.hnat lf.lvl (by rw [hf.hnat_len]; exact hlvl_lt)
              simp only [Nat.zero_add] at hshift
              obtain ⟨C_ker, hC_ker⟩ := kernel_to_fourier_all_with_slack H hH
              obtain ⟨C_lin, hC_lin⟩ := kantorovich_phi_all H.tab htab_ok lf.lvl (H.errW_lvls.getD lf.lvl [])
                lf.kc lf.ks lf.hyp lf.qErrSF lf.sc (H.natRows.getD lf.lvl [])
                lf.t0 lf.tMax phiHi sHi dualEnd phiSum lf.pt herrW hhq hshift hsp hpt hbins
              let C_rnd_q : Q := Q.sumRange (fun j =>
                qOfScaled 2 SF SF_pos + Q.abs (qOfScaled (lf.kc.getD j 0) SF SF_pos) + Q.abs (qOfScaled (lf.ks.getD j 0) SF SF_pos)) H.tab.K
              obtain ⟨C_rnd, hC_rnd⟩ := q_exists_nat_bound C_rnd_q
              let N_leaf : Nat := H.tab.N / 2 ^ lf.lvl
              have hN_pos : 0 < N_leaf := by
                unfold checkErrWeightsRow at herrW; simp only [Bool.and_eq_true, decide_eq_true_eq] at herrW
                have hlvl := herrW.1.1
                have hpow : 2 ^ H.tab.kN = 2 ^ lf.lvl * 2 ^ (H.tab.kN - lf.lvl) := by rw [← Nat.pow_add]; congr 1; omega
                dsimp [N_leaf]; unfold TrigTable.N; rw [hpow, Nat.mul_div_cancel_left _ (two_pow_pos lf.lvl)]
                exact two_pow_pos _
              have hD1 : 0 < 2 * N_leaf * SSL * SF := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hN_pos) SSL_pos) SF_pos
              let shiftSum : Int := (lf.t0 : Int) - ((YSHIFT * SF : Nat) : Int) + (dualEnd : Int) + lf.qErrSF
              have hbud_q := q_leaf_budget_all N_leaf H.U_num hN_pos H.baseSF lf.cstSF (phiSum : Int) shiftSum hD1 hbud_int
              have hD_c1 : 0 < 2 * H.a_den * SA * SA := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SA_pos) SA_pos
              have hD_c2 : 0 < 2 * H.a_den * SB * SB := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SB_pos) SB_pos
              have hD_c3 : 0 < SA * SB := Nat.mul_pos SA_pos SB_pos
              have hcst_q := q_cst_bound H.a_den H.tab.K hden sPSD sNeg sLam lf.cstSF hD_c1 hD_c2 hD_c3 hcst
              refine ⟨C_ker + C_lin + C_rnd, fun n π hp hn => ?_⟩
              intro T B hB zh Λ Gp_re Gp_im hin
              have hf_ker := hC_ker n π hp hn
              have hf_kant := hC_lin n π hp hn
              have hf_co := checkLeafAllCoeffsGo_with_slack H hH lo hi hlo_len lf 0 H.tab.K 0 0 0 sPSD sNeg sLam (by omega) hco
                n zh (normSq_psi _) T (rangeSum π 0) hin
              simp only [Nat.zero_add, Int.sub_zero] at hf_co
              have hcst_n2 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (n * n)) hcst_q
              have hswap : Q.sumRange (fun j =>
                    qOfScaled (lf.kc.getD j 0) SF SF_pos * Q.sumRange (fun i => (zetaPhase zh T (j + 1) (rangeSum π 0 i)).re) n +
                    qOfScaled (lf.ks.getD j 0) SF SF_pos * Q.sumRange (fun i => (zetaPhase zh T (j + 1) (rangeSum π 0 i)).im) n) H.tab.K ≈
                  Q.sumRange (fun i => Q.sumRange (fun m0 =>
                    qOfScaled (lf.kc.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).re +
                    qOfScaled (lf.ks.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).im) H.tab.K) n := by
                have h1 : Q.sumRange (fun j =>
                      qOfScaled (lf.kc.getD j 0) SF SF_pos * Q.sumRange (fun i => (zetaPhase zh T (j + 1) (rangeSum π 0 i)).re) n +
                      qOfScaled (lf.ks.getD j 0) SF SF_pos * Q.sumRange (fun i => (zetaPhase zh T (j + 1) (rangeSum π 0 i)).im) n) H.tab.K ≈
                    Q.sumRange (fun j => Q.sumRange (fun i =>
                      qOfScaled (lf.kc.getD j 0) SF SF_pos * (zetaPhase zh T (j + 1) (rangeSum π 0 i)).re +
                      qOfScaled (lf.ks.getD j 0) SF SF_pos * (zetaPhase zh T (j + 1) (rangeSum π 0 i)).im) n) H.tab.K := by
                  apply Q.sumRange_eq; intro j _
                  exact Q.eq_trans (Q.add_eq_add (Q.sumRange_mul_left _ _ n).symm (Q.sumRange_mul_left _ _ n).symm)
                    (Q.sumRange_add _ _ n).symm
                exact Q.eq_trans h1 (Q.sumRange_swap _ H.tab.K n)
              have hkant' := Q.le_of_eq_of_le (Q.mul_eq_mul (Q.eq_refl (Q.ofNat n)) hswap) hf_kant
              have hrnd_n : Q.ofNat n * C_rnd_q ≤q Q.ofNat (C_rnd * n) := by
                have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hC_rnd
                exact Q.le_of_le_of_eq hm (by simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind)
              have hco_bd := Q.le_trans hf_co (Q.add_le_add (Q.add_le_add hcst_n2 hkant') hrnd_n)
              -- Add leafPsdSlack to both sides of hf_ker!
              have hf_ker_psd := Q.add_le_add hf_ker (Q.le_refl (leafPsdSlack H hden lf n Gp_re Gp_im))
              have hmerge_psd : Q.ofNat (n * n) * qOfScaled H.baseSF SF SF_pos +
                  Q.sumRange (fun i =>
                    -(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
                      (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1))) H.tab.K +
                  Q.ofNat (C_ker * n) + leafPsdSlack H hden lf n Gp_re Gp_im ≈
                  Q.ofNat (n * n) * qOfScaled H.baseSF SF SF_pos +
                  Q.sumRange (fun i =>
                    -(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
                      (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1)) +
                    modePsdSlack H hden lf n i Gp_re Gp_im) H.tab.K +
                  Q.ofNat (C_ker * n) := by
                unfold leafPsdSlack
                have ha : ∀ a b c d : Q, a + b + c + d ≈ a + (b + d) + c := fun a b c d => by
                  simp only [Q.add_def, Q.add, Q.eq]; grind
                exact Q.eq_trans (ha _ _ _ _) (Q.add_eq_add (Q.add_eq_add (Q.eq_refl _) (Q.sumRange_add _ _ H.tab.K).symm) (Q.eq_refl _))
              have htot := Q.le_trans (Q.le_of_le_of_eq hf_ker_psd hmerge_psd)
                (Q.add_le_add (Q.add_le_add (Q.le_refl _) hco_bd) (Q.le_refl _))
              have hbud_n2 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (n * n)) hbud_q
              have hre : Q.ofNat (n * n) * qOfScaled H.baseSF SF SF_pos +
                  (Q.ofNat (n * n) * qOfScaled lf.cstSF SF SF_pos +
                    (Q.ofNat (n * n) * (qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum SF SF_pos) +
                      Q.ofNat (C_lin * n)) + Q.ofNat (C_rnd * n)) + Q.ofNat (C_ker * n) ≈
                  Q.ofNat (n * n) * (qOfScaled H.baseSF SF SF_pos + qOfScaled lf.cstSF SF SF_pos +
                    (qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum SF SF_pos)) +
                  Q.ofNat ((C_ker + C_lin + C_rnd) * n) := by
                have ha : ∀ n2 b c k l r ck : Q, n2 * b + (n2 * c + (n2 * k + l) + r) + ck ≈ n2 * (b + c + k) + (ck + l + r) :=
                  fun n2 b c k l r ck => by
                    have h1 : n2 * b + (n2 * c + (n2 * k + l) + r) + ck ≈ ((n2 * b + n2 * c) + n2 * k) + (ck + l + r) := by
                      simp only [Q.add_def, Q.add, Q.eq]; grind
                    exact Q.eq_trans h1 (Q.add_eq_add
                      (Q.eq_trans (Q.add_eq_add (Q.left_distrib n2 b c).symm (Q.eq_refl _)) (Q.left_distrib n2 (b + c) k).symm)
                      (Q.eq_refl _))
                have hCeq : Q.ofNat (C_ker * n) + Q.ofNat (C_lin * n) + Q.ofNat (C_rnd * n) ≈ Q.ofNat ((C_ker + C_lin + C_rnd) * n) := by
                  simp only [Q.add_def, Q.ofNat, Q.add, Q.eq]; push_cast; grind
                exact Q.eq_trans (ha _ _ _ _ _ _ _) (Q.add_eq_add (Q.eq_refl _) hCeq)
              exact Q.le_trans (Q.le_of_le_of_eq htot hre) (Q.add_le_add hbud_n2 (Q.le_refl _))
        · simp only [hhqsp] at hlf; simp at hlf
      · simp only [hcst, ↓reduceIte] at hlf; simp at hlf
  · simp only [hpre] at hlf; simp at hlf

/-- Global mode bounding-box check across all 367 leaves of `E34AllUpper.allChunks`. -/
def checkAllLeafModeBoxes (chunks : List (List (List Int × List Int × LeafAll))) : Bool :=
  chunks.all fun ch => ch.all fun item =>
    let lf := item.2.2
    let al1 := lf.al.getD 0 0
    let be1 := lf.be.getD 0 0
    let al2 := lf.al.getD 1 0
    decide (182200 ≤ al1 ∧ al1 ≤ 257504 ∧ -80000 ≤ be1 ∧ be1 ≤ 69747 ∧ -467187 ≤ al2 ∧ al2 ≤ -315900)

theorem h_all_mode_boxes : checkAllLeafModeBoxes E34AllUpper.allChunks = true := by
  decide +kernel

/-- Centered Fourier modes parameterized over an arbitrary certified header `H`. -/
noncomputable def certPhase (H : CertHeader) (hH : checkHeaderAll H = true) (n : Nat) (π : Nat → Nat) : QC :=
  let hq : 0 < H.tab.tw_q := checkHeaderCore_twq false H hH
  let tw_sub : Q := ⟨(H.tab.tw_p : Int), H.tab.tw_q, hq⟩
  let B := rangeSum π 0 n / (H.tab.S * H.tab.N)
  if hB : 0 < B then psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)) else QC.one

noncomputable def certGpRe (H : CertHeader) (hH : checkHeaderAll H = true) (n : Nat) (π : Nat → Nat) (m : Nat) : Q :=
  let zh := certPhase H hH n π
  let T := rangeSum π 0 n
  Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)

noncomputable def certGpIm (H : CertHeader) (hH : checkHeaderAll H = true) (n : Nat) (π : Nat → Nat) (m : Nat) : Q :=
  let zh := certPhase H hH n π
  let T := rangeSum π 0 n
  Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)

noncomputable def certLambda (H : CertHeader) (hH : checkHeaderAll H = true) (n : Nat) (π : Nat → Nat) : Nat → Q :=
  let hden : 0 < H.a_den := checkHeaderCore_den false H hH
  let zh := certPhase H hH n π
  parityKernel H.a_den hden H.ap_nums H.am_nums (zh * zh)

private theorem certLambda_eq_of_pos (H : CertHeader) (hH : checkHeaderAll H = true)
    (n : Nat) (π : Nat → Nat) (hB : 0 < rangeSum π 0 n / (H.tab.S * H.tab.N)) :
    let hq : 0 < H.tab.tw_q := checkHeaderCore_twq false H hH
    let hden : 0 < H.a_den := checkHeaderCore_den false H hH
    let tw_sub : Q := ⟨(H.tab.tw_p : Int), H.tab.tw_q, hq⟩
    let B := rangeSum π 0 n / (H.tab.S * H.tab.N)
    let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
    certLambda H hH n π = parityKernel H.a_den hden H.ap_nums H.am_nums (zh * zh) := by
  intro hq hden tw_sub B zh
  have hph : certPhase H hH n π = zh := by
    dsimp only [zh, B, tw_sub, hq]
    unfold certPhase
    simp only [hB, ↓reduceDIte]
  unfold certLambda
  rw [hph]

private theorem certPhase_rev (H : CertHeader) (hH : checkHeaderAll H = true) (n : Nat) (π : Nat → Nat) :
    certPhase H hH n (revPerm n π) = certPhase H hH n π := by
  let hq : 0 < H.tab.tw_q := checkHeaderCore_twq false H hH
  let tw_sub : Q := ⟨(H.tab.tw_p : Int), H.tab.tw_q, hq⟩
  let f : Nat → QC := fun T =>
    let B := T / (H.tab.S * H.tab.N)
    if hB : 0 < B then psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)) else QC.one
  change f (rangeSum (revPerm n π) 0 n) = f (rangeSum π 0 n)
  exact congrArg f (rangeSum_rev_full π n)

private theorem certGpRe_rev (H : CertHeader) (hH : checkHeaderAll H = true) (n : Nat) (π : Nat → Nat) (m : Nat) :
    certGpRe H hH n (revPerm n π) m ≈ certGpRe H hH n π m := by
  unfold certGpRe
  rw [certPhase_rev H hH n π]
  exact (revPerm_fourier_plus (certPhase H hH n π) n m π).1

private theorem certGpIm_rev (H : CertHeader) (hH : checkHeaderAll H = true) (n : Nat) (π : Nat → Nat) (m : Nat) :
    certGpIm H hH n (revPerm n π) m ≈ -certGpIm H hH n π m := by
  unfold certGpIm
  rw [certPhase_rev H hH n π]
  exact (revPerm_fourier_plus (certPhase H hH n π) n m π).2

def CurvedMacroShapeFor (H : CertHeader) (hH : checkHeaderAll H = true) (n : Nat) (π : Nat → Nat) : Prop :=
  Q.ofNat n * qOfScaled 145 1000 (by decide) ≤q certGpRe H hH n π 1 ∧
  certGpRe H hH n π 1 ≤q Q.ofNat n * qOfScaled 295 1000 (by decide) ∧
  Q.abs (certGpIm H hH n π 1) ≤q Q.ofNat n * qOfScaled 117 1000 (by decide) ∧
  Q.ofNat n * qOfScaled (-597) 1000 (by decide) ≤q certGpRe H hH n π 2 ∧
  certGpRe H hH n π 2 ≤q Q.ofNat n * qOfScaled (-186) 1000 (by decide)

private theorem curvedMacroShapeFor_rev (H : CertHeader) (hH : checkHeaderAll H = true) (n : Nat) (π : Nat → Nat) :
    CurvedMacroShapeFor H hH n (revPerm n π) ↔ CurvedMacroShapeFor H hH n π := by
  have hr1 := certGpRe_rev H hH n π 1
  have hi1 := certGpIm_rev H hH n π 1
  have hr2 := certGpRe_rev H hH n π 2
  have habs : Q.abs (certGpIm H hH n (revPerm n π) 1) ≈ Q.abs (certGpIm H hH n π 1) :=
    Q.eq_trans (Q.abs_eq_of_eq hi1) (Q.abs_neg _)
  unfold CurvedMacroShapeFor
  constructor
  · intro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨Q.le_of_le_of_eq h1 hr1, Q.le_of_eq_of_le hr1.symm h2,
           Q.le_of_eq_of_le habs.symm h3, Q.le_of_le_of_eq h4 hr2, Q.le_of_eq_of_le hr2.symm h5⟩
  · intro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨Q.le_of_le_of_eq h1 hr1.symm, Q.le_of_eq_of_le hr1 h2,
           Q.le_of_eq_of_le habs h3, Q.le_of_le_of_eq h4 hr2.symm, Q.le_of_eq_of_le hr2 h5⟩

/-- Centered Fourier modes (`E34AllUpper.certTab`) of `π` at mode `m` (real and imaginary). -/
noncomputable def allUpperPhase (n : Nat) (π : Nat → Nat) : QC :=
  certPhase E34AllUpper.certHeader E34AllUpper.h_header n π

noncomputable def allUpperGpRe (n : Nat) (π : Nat → Nat) (m : Nat) : Q :=
  certGpRe E34AllUpper.certHeader E34AllUpper.h_header n π m

noncomputable def allUpperGpIm (n : Nat) (π : Nat → Nat) (m : Nat) : Q :=
  certGpIm E34AllUpper.certHeader E34AllUpper.h_header n π m

noncomputable def allUpperLambda (n : Nat) (π : Nat → Nat) : Nat → Q :=
  certLambda E34AllUpper.certHeader E34AllUpper.h_header n π

theorem allUpperPhase_rev (n : Nat) (π : Nat → Nat) :
    allUpperPhase n (revPerm n π) = allUpperPhase n π :=
  certPhase_rev E34AllUpper.certHeader E34AllUpper.h_header n π

theorem allUpperGpRe_rev (n : Nat) (π : Nat → Nat) (m : Nat) :
    allUpperGpRe n (revPerm n π) m ≈ allUpperGpRe n π m :=
  certGpRe_rev E34AllUpper.certHeader E34AllUpper.h_header n π m

theorem allUpperGpIm_rev (n : Nat) (π : Nat → Nat) (m : Nat) :
    allUpperGpIm n (revPerm n π) m ≈ -allUpperGpIm n π m :=
  certGpIm_rev E34AllUpper.certHeader E34AllUpper.h_header n π m

/-- Reversal-invariant curved macroscopic shape window around Konieczny's `f*` profile
    (`Gp_re(1)/n ∈ [0.145, 0.295]`, `|Gp_im(1)|/n ≤ 0.117`, `Gp_re(2)/n ∈ [-0.597, -0.186]`).
    Unconditionally excludes flat / near-flat shapes (flat sits at `Gp_re(1)/n ≈ +0.4542`). -/
def CurvedMacroShape (n : Nat) (π : Nat → Nat) : Prop :=
  CurvedMacroShapeFor E34AllUpper.certHeader E34AllUpper.h_header n π

theorem curvedMacroShape_rev (n : Nat) (π : Nat → Nat) :
    CurvedMacroShape n (revPerm n π) ↔ CurvedMacroShape n π :=
  curvedMacroShapeFor_rev E34AllUpper.certHeader E34AllUpper.h_header n π

private theorem allUpper_upperHalf_excess_le_slack_lambda (n : Nat) (π : Nat → Nat)
    (hp : IsPerm n π) (hn : N0_tab E34AllUpper.certTab ≤ n) :
    qOfScaled 19 20 (by decide) * Q.ofNat (upperHalfExcessCollisions n π) ≤q
      arithSlack n π (allUpperLambda n π) := by
  have hB : 0 < rangeSum π 0 n / (E34AllUpper.certHeader.tab.S * E34AllUpper.certHeader.tab.N) :=
    (N0_tab_props E34AllUpper.certHeader.tab (checkHeaderCore_tab false E34AllUpper.certHeader E34AllUpper.h_header) n (rangeSum π 0 n) hn (perm_total_eq n π hp)).1
  have hL := certLambda_eq_of_pos E34AllUpper.certHeader E34AllUpper.h_header n π hB
  dsimp only at hL
  change qOfScaled 19 20 (by decide) * Q.ofNat (upperHalfExcessCollisions n π) ≤q
    arithSlack n π (certLambda E34AllUpper.certHeader E34AllUpper.h_header n π)
  rw [hL]
  exact allUpper_upperHalf_excess_le_slack n π hp hn

private theorem sq_ge_of_abs_ge (n : Nat) (x y d : Q) (hd : Q.zero ≤q d)
    (hdist : Q.ofNat n * d ≤q Q.abs (x - y)) :
    Q.ofNat (n * n) * (d * d) ≤q (x - y) * (x - y) := by
  have hnn : Q.zero ≤q Q.ofNat n * d :=
    Q.le_of_eq_of_le (Q.mul_zero _).symm (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) hd)
  have hsq1 := Q.le_trans (Q.mul_le_mul_of_nonneg_right hnn hdist)
    (Q.mul_le_mul_of_nonneg_left (Q.le_trans hnn hdist) hdist)
  have hL : Q.ofNat (n * n) * (d * d) ≈ (Q.ofNat n * d) * (Q.ofNat n * d) := by
    simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind
  have hR : Q.abs (x - y) * Q.abs (x - y) ≈ (x - y) * (x - y) := (q_sq_eq_abs_sq (x - y)).symm
  exact Q.le_of_eq_of_le hL (Q.le_of_le_of_eq hsq1 hR)

private theorem outside_curved_psd_ge_gen (H : CertHeader) (hH : checkHeaderAll H = true)
    (hK : H.tab.K = 12)
    (hfn1 : findNegIdx H.neg_ms 1 0 = none) (hfn2 : findNegIdx H.neg_ms 2 0 = none)
    (hap1 : H.ap_nums.getD 1 0 = 58923) (hap2 : H.ap_nums.getD 2 0 = 4797)
    (had : H.a_den = 100000)
    (n : Nat) (π : Nat → Nat) (lf : LeafAll)
    (hbox : 182200 ≤ lf.al.getD 0 0 ∧ lf.al.getD 0 0 ≤ 257504 ∧
            -80000 ≤ lf.be.getD 0 0 ∧ lf.be.getD 0 0 ≤ 69747 ∧
            -467187 ≤ lf.al.getD 1 0 ∧ lf.al.getD 1 0 ≤ -315900)
    (hnot : ¬ CurvedMacroShapeFor H hH n π) :
    let hden : 0 < H.a_den := checkHeaderCore_den false H hH
    Q.ofNat (n * n) * qOfScaled 4000 SU SU_pos ≤q
      leafPsdSlack H hden lf n (certGpRe H hH n π) (certGpIm H hH n π) := by
  intro hden
  obtain ⟨hal1_lo, hal1_hi, hbe1_lo, hbe1_hi, hal2_lo, hal2_hi⟩ := hbox
  have hm1_le := modePsdSlack_le_leafPsdSlack H hH lf n 0 (by rw [hK]; decide) (certGpRe H hH n π) (certGpIm H hH n π)
  have hm2_le := modePsdSlack_le_leafPsdSlack H hH lf n 1 (by rw [hK]; decide) (certGpRe H hH n π) (certGpIm H hH n π)
  -- Helper: given a single coordinate deviation `(Gr - n*al)^2 ≥ n^2 * d^2` on mode 1 or 2, deduce `4000/SU * n^2 ≤ leafPsdSlack`.
  have hfrom1_re : ∀ d : Q, Q.zero ≤q d →
      Q.ofNat n * d ≤q Q.abs (certGpRe H hH n π 1 - Q.ofNat n * qOfScaled (lf.al.getD 0 0) SA SA_pos) →
      qOfScaled 4000 SU SU_pos ≤q Q.divPos (qOfScaled 58923 100000 (by decide)) (Q.ofInt 2) (by decide) * (d * d) →
      Q.ofNat (n * n) * qOfScaled 4000 SU SU_pos ≤q leafPsdSlack H hden lf n (certGpRe H hH n π) (certGpIm H hH n π) := by
    intro d hd hdist hcoef
    have hsq := sq_ge_of_abs_ge n _ _ d hd hdist
    have hsum : (certGpRe H hH n π 1 - Q.ofNat n * qOfScaled (lf.al.getD 0 0) SA SA_pos) *
                (certGpRe H hH n π 1 - Q.ofNat n * qOfScaled (lf.al.getD 0 0) SA SA_pos) ≤q
                (certGpRe H hH n π 1 - Q.ofNat n * qOfScaled (lf.al.getD 0 0) SA SA_pos) *
                (certGpRe H hH n π 1 - Q.ofNat n * qOfScaled (lf.al.getD 0 0) SA SA_pos) +
                (certGpIm H hH n π 1 - Q.ofNat n * qOfScaled (lf.be.getD 0 0) SA SA_pos) *
                (certGpIm H hH n π 1 - Q.ofNat n * qOfScaled (lf.be.getD 0 0) SA SA_pos) :=
      Q.le_of_eq_of_le (Q.add_zero _).symm (Q.add_le_add (Q.le_refl _) (Q.sq_nonneg _))
    have ha_nn : Q.zero ≤q Q.divPos (qOfScaled 58923 100000 (by decide)) (Q.ofInt 2) (by decide) := by
      simp only [qOfScaled, Q.divPos, Q.invPos, Q.zero, Q.ofInt, Q.mul, Q.le]; decide
    have h1 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (n * n)) hcoef
    have h2 : Q.ofNat (n * n) * (Q.divPos (qOfScaled 58923 100000 (by decide)) (Q.ofInt 2) (by decide) * (d * d)) ≈
        Q.divPos (qOfScaled 58923 100000 (by decide)) (Q.ofInt 2) (by decide) * (Q.ofNat (n * n) * (d * d)) := by
      simp only [Q.mul_def, Q.mul, Q.eq]; grind
    have h3 := Q.mul_le_mul_of_nonneg_left ha_nn (Q.le_trans hsq hsum)
    have hmode_eq : modePsdSlack H hden lf n 0 (certGpRe H hH n π) (certGpIm H hH n π) ≈
        Q.divPos (qOfScaled 58923 100000 (by decide)) (Q.ofInt 2) (by decide) *
          ((certGpRe H hH n π 1 - Q.ofNat n * qOfScaled (lf.al.getD 0 0) SA SA_pos) *
           (certGpRe H hH n π 1 - Q.ofNat n * qOfScaled (lf.al.getD 0 0) SA SA_pos) +
           (certGpIm H hH n π 1 - Q.ofNat n * qOfScaled (lf.be.getD 0 0) SA SA_pos) *
           (certGpIm H hH n π 1 - Q.ofNat n * qOfScaled (lf.be.getD 0 0) SA SA_pos)) := by
      unfold modePsdSlack; simp only [Nat.zero_add, hfn1, hap1]
      apply Q.mul_eq_mul _ (Q.eq_refl _)
      simp only [qOfScaled, Q.divPos, Q.invPos, Q.ofInt, Q.mul, Q.eq, had]
    exact Q.le_trans (Q.le_of_le_of_eq (Q.le_trans (Q.le_of_le_of_eq h1 h2) h3) hmode_eq.symm) hm1_le
  have hfrom1_im : ∀ d : Q, Q.zero ≤q d →
      Q.ofNat n * d ≤q Q.abs (certGpIm H hH n π 1 - Q.ofNat n * qOfScaled (lf.be.getD 0 0) SA SA_pos) →
      qOfScaled 4000 SU SU_pos ≤q Q.divPos (qOfScaled 58923 100000 (by decide)) (Q.ofInt 2) (by decide) * (d * d) →
      Q.ofNat (n * n) * qOfScaled 4000 SU SU_pos ≤q leafPsdSlack H hden lf n (certGpRe H hH n π) (certGpIm H hH n π) := by
    intro d hd hdist hcoef
    have hsq := sq_ge_of_abs_ge n _ _ d hd hdist
    have hsum : (certGpIm H hH n π 1 - Q.ofNat n * qOfScaled (lf.be.getD 0 0) SA SA_pos) *
                (certGpIm H hH n π 1 - Q.ofNat n * qOfScaled (lf.be.getD 0 0) SA SA_pos) ≤q
                (certGpRe H hH n π 1 - Q.ofNat n * qOfScaled (lf.al.getD 0 0) SA SA_pos) *
                (certGpRe H hH n π 1 - Q.ofNat n * qOfScaled (lf.al.getD 0 0) SA SA_pos) +
                (certGpIm H hH n π 1 - Q.ofNat n * qOfScaled (lf.be.getD 0 0) SA SA_pos) *
                (certGpIm H hH n π 1 - Q.ofNat n * qOfScaled (lf.be.getD 0 0) SA SA_pos) :=
      Q.le_of_eq_of_le (Q.zero_add _).symm (Q.add_le_add (Q.sq_nonneg _) (Q.le_refl _))
    have ha_nn : Q.zero ≤q Q.divPos (qOfScaled 58923 100000 (by decide)) (Q.ofInt 2) (by decide) := by
      simp only [qOfScaled, Q.divPos, Q.invPos, Q.zero, Q.ofInt, Q.mul, Q.le]; decide
    have h1 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (n * n)) hcoef
    have h2 : Q.ofNat (n * n) * (Q.divPos (qOfScaled 58923 100000 (by decide)) (Q.ofInt 2) (by decide) * (d * d)) ≈
        Q.divPos (qOfScaled 58923 100000 (by decide)) (Q.ofInt 2) (by decide) * (Q.ofNat (n * n) * (d * d)) := by
      simp only [Q.mul_def, Q.mul, Q.eq]; grind
    have h3 := Q.mul_le_mul_of_nonneg_left ha_nn (Q.le_trans hsq hsum)
    have hmode_eq : modePsdSlack H hden lf n 0 (certGpRe H hH n π) (certGpIm H hH n π) ≈
        Q.divPos (qOfScaled 58923 100000 (by decide)) (Q.ofInt 2) (by decide) *
          ((certGpRe H hH n π 1 - Q.ofNat n * qOfScaled (lf.al.getD 0 0) SA SA_pos) *
           (certGpRe H hH n π 1 - Q.ofNat n * qOfScaled (lf.al.getD 0 0) SA SA_pos) +
           (certGpIm H hH n π 1 - Q.ofNat n * qOfScaled (lf.be.getD 0 0) SA SA_pos) *
           (certGpIm H hH n π 1 - Q.ofNat n * qOfScaled (lf.be.getD 0 0) SA SA_pos)) := by
      unfold modePsdSlack; simp only [Nat.zero_add, hfn1, hap1]
      apply Q.mul_eq_mul _ (Q.eq_refl _)
      simp only [qOfScaled, Q.divPos, Q.invPos, Q.ofInt, Q.mul, Q.eq, had]
    exact Q.le_trans (Q.le_of_le_of_eq (Q.le_trans (Q.le_of_le_of_eq h1 h2) h3) hmode_eq.symm) hm1_le
  have hfrom2_re : ∀ d : Q, Q.zero ≤q d →
      Q.ofNat n * d ≤q Q.abs (certGpRe H hH n π 2 - Q.ofNat n * qOfScaled (lf.al.getD 1 0) SA SA_pos) →
      qOfScaled 4000 SU SU_pos ≤q Q.divPos (qOfScaled 4797 100000 (by decide)) (Q.ofInt 2) (by decide) * (d * d) →
      Q.ofNat (n * n) * qOfScaled 4000 SU SU_pos ≤q leafPsdSlack H hden lf n (certGpRe H hH n π) (certGpIm H hH n π) := by
    intro d hd hdist hcoef
    have hsq := sq_ge_of_abs_ge n _ _ d hd hdist
    have hsum : (certGpRe H hH n π 2 - Q.ofNat n * qOfScaled (lf.al.getD 1 0) SA SA_pos) *
                (certGpRe H hH n π 2 - Q.ofNat n * qOfScaled (lf.al.getD 1 0) SA SA_pos) ≤q
                (certGpRe H hH n π 2 - Q.ofNat n * qOfScaled (lf.al.getD 1 0) SA SA_pos) *
                (certGpRe H hH n π 2 - Q.ofNat n * qOfScaled (lf.al.getD 1 0) SA SA_pos) +
                (certGpIm H hH n π 2 - Q.ofNat n * qOfScaled (lf.be.getD 1 0) SA SA_pos) *
                (certGpIm H hH n π 2 - Q.ofNat n * qOfScaled (lf.be.getD 1 0) SA SA_pos) :=
      Q.le_of_eq_of_le (Q.add_zero _).symm (Q.add_le_add (Q.le_refl _) (Q.sq_nonneg _))
    have ha_nn : Q.zero ≤q Q.divPos (qOfScaled 4797 100000 (by decide)) (Q.ofInt 2) (by decide) := by
      simp only [qOfScaled, Q.divPos, Q.invPos, Q.zero, Q.ofInt, Q.mul, Q.le]; decide
    have h1 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (n * n)) hcoef
    have h2 : Q.ofNat (n * n) * (Q.divPos (qOfScaled 4797 100000 (by decide)) (Q.ofInt 2) (by decide) * (d * d)) ≈
        Q.divPos (qOfScaled 4797 100000 (by decide)) (Q.ofInt 2) (by decide) * (Q.ofNat (n * n) * (d * d)) := by
      simp only [Q.mul_def, Q.mul, Q.eq]; grind
    have h3 := Q.mul_le_mul_of_nonneg_left ha_nn (Q.le_trans hsq hsum)
    have hmode_eq : modePsdSlack H hden lf n 1 (certGpRe H hH n π) (certGpIm H hH n π) ≈
        Q.divPos (qOfScaled 4797 100000 (by decide)) (Q.ofInt 2) (by decide) *
          ((certGpRe H hH n π 2 - Q.ofNat n * qOfScaled (lf.al.getD 1 0) SA SA_pos) *
           (certGpRe H hH n π 2 - Q.ofNat n * qOfScaled (lf.al.getD 1 0) SA SA_pos) +
           (certGpIm H hH n π 2 - Q.ofNat n * qOfScaled (lf.be.getD 1 0) SA SA_pos) *
           (certGpIm H hH n π 2 - Q.ofNat n * qOfScaled (lf.be.getD 1 0) SA SA_pos)) := by
      unfold modePsdSlack; simp only [hfn2, hap2]
      apply Q.mul_eq_mul _ (Q.eq_refl _)
      simp only [qOfScaled, Q.divPos, Q.invPos, Q.ofInt, Q.mul, Q.eq, had]
    exact Q.le_trans (Q.le_of_le_of_eq (Q.le_trans (Q.le_of_le_of_eq h1 h2) h3) hmode_eq.symm) hm2_le
  -- Helper: if x ≤ n * c1 and c2 ≤ al (scaled), then n * (c2 - c1) ≤ |x - n * al|!
  have hdist_lo : ∀ (x c1 c2 al : Q), x ≤q Q.ofNat n * c1 → c2 ≤q al →
      Q.ofNat n * (c2 - c1) ≤q Q.abs (x - Q.ofNat n * al) := by
    intro x c1 c2 al hx hal
    have h1 : Q.ofNat n * c2 - Q.ofNat n * c1 ≤q Q.ofNat n * al - x := by
      have hmul := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hal
      exact Q.sub_le_sub hmul hx
    have hL : Q.ofNat n * (c2 - c1) ≈ Q.ofNat n * c2 - Q.ofNat n * c1 := by
      simp only [Q.sub_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]; grind
    have hR : Q.ofNat n * al - x ≤q Q.abs (x - Q.ofNat n * al) := by
      have hneg : Q.ofNat n * al - x ≈ -(x - Q.ofNat n * al) := by
        simp only [Q.sub_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
      exact Q.le_of_eq_of_le hneg (Q.le_of_le_of_eq (Q.le_abs_self _) (Q.abs_neg _))
    exact Q.le_trans (Q.le_of_eq_of_le hL h1) hR
  have hdist_hi : ∀ (x c1 c2 al : Q), Q.ofNat n * c1 ≤q x → al ≤q c2 →
      Q.ofNat n * (c1 - c2) ≤q Q.abs (x - Q.ofNat n * al) := by
    intro x c1 c2 al hx hal
    have h1 : Q.ofNat n * c1 - Q.ofNat n * c2 ≤q x - Q.ofNat n * al := by
      have hmul := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hal
      exact Q.sub_le_sub hx hmul
    have hL : Q.ofNat n * (c1 - c2) ≈ Q.ofNat n * c1 - Q.ofNat n * c2 := by
      simp only [Q.sub_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]; grind
    exact Q.le_trans (Q.le_of_eq_of_le hL h1) (Q.le_abs_self _)
  -- Case split on which inequality of `CurvedMacroShapeFor` fails!
  have hqSA : ∀ a b : Int, a ≤ b → qOfScaled a SA SA_pos ≤q qOfScaled b SA SA_pos :=
    fun a b hab => by simp only [qOfScaled, Q.le]; exact Int.mul_le_mul_of_nonneg_right hab (by decide)
  unfold CurvedMacroShapeFor at hnot
  by_cases h1 : Q.ofNat n * qOfScaled 145 1000 (by decide) ≤q certGpRe H hH n π 1
  · by_cases h2 : certGpRe H hH n π 1 ≤q Q.ofNat n * qOfScaled 295 1000 (by decide)
    · by_cases h3 : Q.abs (certGpIm H hH n π 1) ≤q Q.ofNat n * qOfScaled 117 1000 (by decide)
      · by_cases h4 : Q.ofNat n * qOfScaled (-597) 1000 (by decide) ≤q certGpRe H hH n π 2
        · have h5 : ¬ (certGpRe H hH n π 2 ≤q Q.ofNat n * qOfScaled (-186) 1000 (by decide)) :=
            fun h5 => hnot ⟨h1, h2, h3, h4, h5⟩
          have hgt : Q.ofNat n * qOfScaled (-186) 1000 (by decide) ≤q certGpRe H hH n π 2 :=
            (Q.le_total _ _).resolve_left h5
          refine hfrom2_re (qOfScaled (-186) 1000 (by decide) - qOfScaled (-315900) SA SA_pos)
            (by simp only [qOfScaled, Q.sub_def, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg, Q.le]; decide)
            (hdist_hi _ _ _ _ hgt (hqSA _ _ (by omega)))
            (by simp only [qOfScaled, Q.divPos, Q.invPos, Q.sub_def, Q.mul_def, Q.ofInt, Q.sub, Q.add, Q.neg, Q.mul, Q.le]; decide)
        · have hlt : certGpRe H hH n π 2 ≤q Q.ofNat n * qOfScaled (-597) 1000 (by decide) :=
            (Q.le_total _ _).resolve_left h4
          refine hfrom2_re (qOfScaled (-467187) SA SA_pos - qOfScaled (-597) 1000 (by decide))
            (by simp only [qOfScaled, Q.sub_def, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg, Q.le]; decide)
            (hdist_lo _ _ _ _ hlt (hqSA _ _ (by omega)))
            (by simp only [qOfScaled, Q.divPos, Q.invPos, Q.sub_def, Q.mul_def, Q.ofInt, Q.sub, Q.add, Q.neg, Q.mul, Q.le]; decide)
      · have hgt_abs : Q.ofNat n * qOfScaled 117 1000 (by decide) ≤q Q.abs (certGpIm H hH n π 1) :=
          (Q.le_total _ _).resolve_left h3
        rcases Q.le_total Q.zero (certGpIm H hH n π 1) with him_pos | him_neg
        · have hpos : Q.ofNat n * qOfScaled 117 1000 (by decide) ≤q certGpIm H hH n π 1 :=
            Q.le_of_le_of_eq hgt_abs (Q.abs_of_nonneg him_pos)
          refine hfrom1_im (qOfScaled 117 1000 (by decide) - qOfScaled 69747 SA SA_pos)
            (by simp only [qOfScaled, Q.sub_def, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg, Q.le]; decide)
            (hdist_hi _ _ _ _ hpos (hqSA _ _ (by omega)))
            (by simp only [qOfScaled, Q.divPos, Q.invPos, Q.sub_def, Q.mul_def, Q.ofInt, Q.sub, Q.add, Q.neg, Q.mul, Q.le]; decide)
        · have hneg_abs : Q.abs (certGpIm H hH n π 1) ≈ -certGpIm H hH n π 1 := by
            have hnn : Q.zero ≤q -certGpIm H hH n π 1 := by
              have := Q.neg_le_neg him_neg
              exact Q.le_of_eq_of_le (by simp only [Q.neg_def, Q.zero, Q.ofInt, Q.neg, Q.eq]; decide) this
            exact Q.eq_trans (Q.abs_neg _).symm (Q.abs_of_nonneg hnn)
          have hlo : certGpIm H hH n π 1 ≤q Q.ofNat n * qOfScaled (-117) 1000 (by decide) := by
            have h1' := Q.neg_le_neg (Q.le_of_le_of_eq hgt_abs hneg_abs)
            have hL : -(-certGpIm H hH n π 1) ≈ certGpIm H hH n π 1 :=
              (show ∀ a : Q, -(-a) ≈ a from fun a => by simp only [Q.neg_def, Q.neg, Q.eq]; grind) _
            have hR : -(Q.ofNat n * qOfScaled 117 1000 (by decide)) ≈ Q.ofNat n * qOfScaled (-117) 1000 (by decide) := by
              simp only [qOfScaled, Q.neg_def, Q.mul_def, Q.ofNat, Q.neg, Q.mul, Q.eq]; grind
            exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq h1' hR)
          refine hfrom1_im (qOfScaled (-80000) SA SA_pos - qOfScaled (-117) 1000 (by decide))
            (by simp only [qOfScaled, Q.sub_def, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg, Q.le]; decide)
            (hdist_lo _ _ _ _ hlo (hqSA _ _ (by omega)))
            (by simp only [qOfScaled, Q.divPos, Q.invPos, Q.sub_def, Q.mul_def, Q.ofInt, Q.sub, Q.add, Q.neg, Q.mul, Q.le]; decide)
    · have hgt : Q.ofNat n * qOfScaled 295 1000 (by decide) ≤q certGpRe H hH n π 1 :=
        (Q.le_total _ _).resolve_left h2
      refine hfrom1_re (qOfScaled 295 1000 (by decide) - qOfScaled 257504 SA SA_pos)
        (by simp only [qOfScaled, Q.sub_def, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg, Q.le]; decide)
        (hdist_hi _ _ _ _ hgt (hqSA _ _ (by omega)))
        (by simp only [qOfScaled, Q.divPos, Q.invPos, Q.sub_def, Q.mul_def, Q.ofInt, Q.sub, Q.add, Q.neg, Q.mul, Q.le]; decide)
  · have hlt : certGpRe H hH n π 1 ≤q Q.ofNat n * qOfScaled 145 1000 (by decide) :=
      (Q.le_total _ _).resolve_left h1
    refine hfrom1_re (qOfScaled 182200 SA SA_pos - qOfScaled 145 1000 (by decide))
      (by simp only [qOfScaled, Q.sub_def, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg, Q.le]; decide)
      (hdist_lo _ _ _ _ hlt (hqSA _ _ (by omega)))
      (by simp only [qOfScaled, Q.divPos, Q.invPos, Q.sub_def, Q.mul_def, Q.ofInt, Q.sub, Q.add, Q.neg, Q.mul, Q.le]; decide)

private theorem all_upper_with_slack_and_shape_gen
    (H : CertHeader) (roots : List (RootWitAll × RootWitAll × RootWitAll))
    (tree : DyadicTree) (chunks : List (List (List Int × List Int × LeafAll)))
    (hH : checkHeaderAll H = true) (hR : checkRootsAll H roots = true)
    (hCov : treeMatchesBoxes tree H.root_lo H.root_hi (chunks.flatten.map fun x => (x.1, x.2.1)) = some [])
    (hCh : ∀ ch ∈ chunks, checkChunkAll H ch = true)
    (hBoxes : checkAllLeafModeBoxes chunks = true)
    (hU : H.U_num = 4378500) (hK : H.tab.K = 12)
    (hfn1 : findNegIdx H.neg_ms 1 0 = none) (hfn2 : findNegIdx H.neg_ms 2 0 = none)
    (hap1 : H.ap_nums.getD 1 0 = 58923) (hap2 : H.ap_nums.getD 2 0 = 4797)
    (had : H.a_den = 100000) :
    ∃ N_all C_all : Nat, N0_tab H.tab ≤ N_all ∧
      ∀ (n : Nat) (π : Nat → Nat), IsPerm n π → N_all ≤ n →
        (Q.ofNat (distinctSumCount n π) + arithSlack n π (certLambda H hH n π) ≤q
          Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (C_all * n)) ∧
        (¬ CurvedMacroShapeFor H hH n π →
          Q.ofNat (distinctSumCount n π) + arithSlack n π (certLambda H hH n π) ≤q
          Q.ofNat (n * n) * qOfScaled 4374500 SU SU_pos + Q.ofNat (C_all * n)) := by
  have hden : 0 < H.a_den := checkHeaderCore_den false H hH
  have hall_items : ∀ item ∈ chunks.flatten, checkLeafAll H H.natRows item.1 item.2.1 item.2.2 = true := by
    intro item hmem
    obtain ⟨ch, hch_mem, hitem_ch⟩ := List.mem_flatten.mp hmem
    exact checkChunkAllGo_mem H H.natRows ch (hCh ch hch_mem) item hitem_ch
  have hall_boxes : ∀ item ∈ chunks.flatten,
      let lf := item.2.2
      182200 ≤ lf.al.getD 0 0 ∧ lf.al.getD 0 0 ≤ 257504 ∧
      -80000 ≤ lf.be.getD 0 0 ∧ lf.be.getD 0 0 ≤ 69747 ∧
      -467187 ≤ lf.al.getD 1 0 ∧ lf.al.getD 1 0 ≤ -315900 := by
    intro item hmem
    obtain ⟨ch, hch_mem, hitem_ch⟩ := List.mem_flatten.mp hmem
    have hb := hBoxes
    unfold checkAllLeafModeBoxes at hb
    rw [List.all_eq_true] at hb
    have hch_ok := hb ch hch_mem
    rw [List.all_eq_true] at hch_ok
    exact decide_eq_true_eq.mp (hch_ok item hitem_ch)
  have hunif : ∀ (items : List (List Int × List Int × LeafAll)),
      (∀ item ∈ items, checkLeafAll H H.natRows item.1 item.2.1 item.2.2 = true) →
      ∃ C_u : Nat, ∀ item ∈ items, ∀ (n : Nat) (π : Nat → Nat), IsPerm n π → N0_tab H.tab ≤ n →
        inBoxScaled n item.1 item.2.1 (fun d => if d % 2 = 0 then certGpRe H hH n π (H.neg_ms.getD (d / 2) 0) else certGpIm H hH n π (H.neg_ms.getD (d / 2) 0)) →
        Q.ofNat (distinctSumCount n π) + arithSlack n π (certLambda H hH n π) +
          leafPsdSlack H hden item.2.2 n (certGpRe H hH n π) (certGpIm H hH n π) ≤q
        Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (C_u * n) := by
    intro items
    induction items with
    | nil => intro _; exact ⟨0, fun _ h => by simp at h⟩
    | cons it rest ih =>
      intro hok
      obtain ⟨C1, hC1⟩ := leaf_all_with_slack H hH it.1 it.2.1 it.2.2 (hok it List.mem_cons_self)
      obtain ⟨C2, hC2⟩ := ih (fun x hx => hok x (List.mem_cons_of_mem it hx))
      refine ⟨max C1 C2, fun x hx n π hp hn hin => ?_⟩
      have hB : 0 < rangeSum π 0 n / (H.tab.S * H.tab.N) :=
        (N0_tab_props H.tab (checkHeaderCore_tab false H hH) n (rangeSum π 0 n) hn (perm_total_eq n π hp)).1
      have hph : certPhase H hH n π = psi (Q.divPos ⟨(H.tab.tw_p : Int), H.tab.tw_q, checkHeaderCore_twq false H hH⟩
          (Q.ofNat (rangeSum π 0 n / (H.tab.S * H.tab.N))) (by simp only [Q.ofNat]; omega)) := by
        unfold certPhase; simp only [hB, ↓reduceDIte]
      rcases List.mem_cons.mp hx with rfl | hr
      · have hb := hC1 n π hp hn
        rw [hU] at hb
        have hb' : Q.ofNat (distinctSumCount n π) + arithSlack n π (certLambda H hH n π) +
            leafPsdSlack H hden x.2.2 n (certGpRe H hH n π) (certGpIm H hH n π) ≤q
            Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (C1 * n) := by
          unfold certLambda certGpRe certGpIm at hin ⊢
          rw [hph] at hin ⊢
          exact hb hin
        have hmax : Q.ofNat (C1 * n) ≤q Q.ofNat (max C1 C2 * n) := by
          have := Nat.mul_le_mul_right n (Nat.le_max_left C1 C2); simp only [Q.ofNat, Q.le]; omega
        exact Q.le_trans hb' (Q.add_le_add (Q.le_refl _) hmax)
      · have hb := hC2 x hr n π hp hn hin
        have hmax : Q.ofNat (C2 * n) ≤q Q.ofNat (max C1 C2 * n) := by
          have := Nat.mul_le_mul_right n (Nat.le_max_right C1 C2); simp only [Q.ofNat, Q.le]; omega
        exact Q.le_trans hb (Q.add_le_add (Q.le_refl _) hmax)
  obtain ⟨N_root, hNr, hroots⟩ := roots_enclose_all H roots hH hR
  obtain ⟨C_all, hC_all⟩ := hunif chunks.flatten hall_items
  refine ⟨N_root, C_all, hNr, fun n π hp hn => ?_⟩
  have hn0 : N0_tab H.tab ≤ n := Nat.le_trans hNr hn
  have hsolve : ∀ (π' : Nat → Nat), IsPerm n π' →
      distinctSumCount n π' = distinctSumCount n π →
      arithSlack n π' (certLambda H hH n π') ≈ arithSlack n π (certLambda H hH n π) →
      (CurvedMacroShapeFor H hH n π' ↔ CurvedMacroShapeFor H hH n π) →
      (0 < H.neg_ms.length → Q.zero ≤q certGpIm H hH n π' (H.neg_ms.getD 0 0)) →
      (Q.ofNat (distinctSumCount n π) + arithSlack n π (certLambda H hH n π) ≤q
        Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (C_all * n)) ∧
      (¬ CurvedMacroShapeFor H hH n π →
        Q.ofNat (distinctSumCount n π) + arithSlack n π (certLambda H hH n π) ≤q
        Q.ofNat (n * n) * qOfScaled 4374500 SU SU_pos + Q.ofNat (C_all * n)) := by
    intro π' hp' hcnt hsl hsh hpos0
    have hB' : 0 < rangeSum π' 0 n / (H.tab.S * H.tab.N) :=
      (N0_tab_props H.tab (checkHeaderCore_tab false H hH) n (rangeSum π' 0 n) hn0 (perm_total_eq n π' hp')).1
    have hph' : certPhase H hH n π' = psi (Q.divPos ⟨(H.tab.tw_p : Int), H.tab.tw_q, checkHeaderCore_twq false H hH⟩
        (Q.ofNat (rangeSum π' 0 n / (H.tab.S * H.tab.N))) (by simp only [Q.ofNat]; omega)) := by
      unfold certPhase; simp only [hB', ↓reduceDIte]
    have hinRoot : inBoxScaled n H.root_lo H.root_hi
        (fun d => if d % 2 = 0 then certGpRe H hH n π' (H.neg_ms.getD (d / 2) 0) else certGpIm H hH n π' (H.neg_ms.getD (d / 2) 0)) := by
      unfold certGpRe certGpIm at hpos0 ⊢
      rw [hph'] at hpos0 ⊢
      exact hroots n π' hp' hn hpos0
    obtain ⟨b, hb_mem, hbin⟩ := treeMatchesBoxes_sound tree H.root_lo H.root_hi
      (chunks.flatten.map fun x => (x.1, x.2.1)) [] hCov n _ hinRoot
    obtain ⟨item, hitem_mem, hitem_eq⟩ := List.mem_map.mp hb_mem
    rw [← hitem_eq] at hbin
    have hleaf := hC_all item hitem_mem n π' hp' hn0 hbin
    have hpsd_nn : Q.zero ≤q leafPsdSlack H hden item.2.2 n (certGpRe H hH n π') (certGpIm H hH n π') := by
      unfold leafPsdSlack
      have h0 : Q.zero ≈ Q.sumRange (fun _ => Q.zero) H.tab.K := (Q.eq_trans (Q.sumRange_const Q.zero _) (Q.mul_zero _)).symm
      exact Q.le_of_eq_of_le h0 (Q.sumRange_add_le _ _ _ (fun j hj => modePsdSlack_nonneg H hH item.2.2 n j hj _ _))
    have hLHS_eq : Q.ofNat (distinctSumCount n π) + arithSlack n π (certLambda H hH n π) ≈
        Q.ofNat (distinctSumCount n π') + arithSlack n π' (certLambda H hH n π') := by
      rw [hcnt]; exact Q.add_eq_add (Q.eq_refl _) hsl.symm
    constructor
    · have hdrop : Q.ofNat (distinctSumCount n π') + arithSlack n π' (certLambda H hH n π') ≤q
          Q.ofNat (distinctSumCount n π') + arithSlack n π' (certLambda H hH n π') +
          leafPsdSlack H hden item.2.2 n (certGpRe H hH n π') (certGpIm H hH n π') :=
        Q.le_of_eq_of_le (Q.add_zero _).symm (Q.add_le_add (Q.le_refl _) hpsd_nn)
      exact Q.le_of_eq_of_le hLHS_eq (Q.le_trans hdrop hleaf)
    · intro hnot
      have hnot' : ¬ CurvedMacroShapeFor H hH n π' := fun hc => hnot (hsh.mp hc)
      have hpsd_ge := outside_curved_psd_ge_gen H hH hK hfn1 hfn2 hap1 hap2 had n π' item.2.2 (hall_boxes item hitem_mem) hnot'
      have h1 := Q.le_trans (Q.add_le_add (Q.le_refl _) hpsd_ge) hleaf
      have hsub : Q.ofNat (distinctSumCount n π') + arithSlack n π' (certLambda H hH n π') ≤q
          Q.ofNat (n * n) * qOfScaled 4374500 SU SU_pos + Q.ofNat (C_all * n) := by
        have hdiff : qOfScaled 4378500 SU SU_pos - qOfScaled 4000 SU SU_pos ≈ qOfScaled 4374500 SU SU_pos := by
          simp only [qOfScaled, Q.sub_def, Q.sub, Q.add, Q.neg, Q.eq]; decide
        have h2 := Q.sub_le_sub h1 (Q.le_refl (Q.ofNat (n * n) * qOfScaled 4000 SU SU_pos))
        have hL : (Q.ofNat (distinctSumCount n π') + arithSlack n π' (certLambda H hH n π') +
            Q.ofNat (n * n) * qOfScaled 4000 SU SU_pos) - Q.ofNat (n * n) * qOfScaled 4000 SU SU_pos ≈
            Q.ofNat (distinctSumCount n π') + arithSlack n π' (certLambda H hH n π') :=
          (show ∀ a b : Q, (a + b) - b ≈ a from fun a b => by simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind) _ _
        have hR : (Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (C_all * n)) -
            Q.ofNat (n * n) * qOfScaled 4000 SU SU_pos ≈
            Q.ofNat (n * n) * qOfScaled 4374500 SU SU_pos + Q.ofNat (C_all * n) := by
          have ha : ∀ a b c : Q, (a + b) - c ≈ (a - c) + b := fun a b c => by
            simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
          have hb : Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos - Q.ofNat (n * n) * qOfScaled 4000 SU SU_pos ≈
              Q.ofNat (n * n) * (qOfScaled 4378500 SU SU_pos - qOfScaled 4000 SU SU_pos) :=
            (show ∀ m a b : Q, m * a - m * b ≈ m * (a - b) from fun m a b => by simp only [Q.sub_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]; grind) _ _ _
          exact Q.eq_trans (ha _ _ _) (Q.add_eq_add (Q.eq_trans hb (Q.mul_eq_mul (Q.eq_refl _) hdiff)) (Q.eq_refl _))
        exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq h2 hR)
      exact Q.le_of_eq_of_le hLHS_eq hsub
  rcases Q.le_total Q.zero (certGpIm H hH n π (H.neg_ms.getD 0 0)) with hge | hle
  · exact hsolve π hp rfl (Q.eq_refl _) Iff.rfl (fun _ => hge)
  · refine hsolve (revPerm n π) (E34FK.isPerm_rev n π hp) (distinctSumCount_rev n π) ?_ (curvedMacroShapeFor_rev H hH n π) (fun _ => ?_)
    · have hL_rev : certLambda H hH n (revPerm n π) = certLambda H hH n π := by
        unfold certLambda; rw [certPhase_rev H hH n π]
      rw [hL_rev]; exact arithSlack_rev n π (certLambda H hH n π)
    · have h1 := Q.neg_le_neg hle
      have h2 := Q.le_of_eq_of_le (by simp only [Q.neg_def, Q.zero, Q.ofInt, Q.neg, Q.eq]; decide : Q.zero ≈ -Q.zero) h1
      exact Q.le_of_le_of_eq h2 (certGpIm_rev H hH n π (H.neg_ms.getD 0 0)).symm

/-- **Master `ALL` Bound with Arithmetic Slack and Macroscopic Curved-Shape Stability:**
    For all `n ≥ N_all` and every permutation `π ∈ S_n`:
    1. `distinctSumCount n π + arithSlack n π Λ_C ≤ 0.43785 n^2 + C_all n`, and
    2. If `¬ CurvedMacroShape n π`, then `distinctSumCount n π + arithSlack n π Λ_C ≤ 0.43745 n^2 + C_all n < (7/16) n^2 + C_all n`. -/
theorem all_upper_with_slack_and_shape :
    ∃ N_all C_all : Nat, N0_tab E34AllUpper.certTab ≤ N_all ∧
      ∀ (n : Nat) (π : Nat → Nat), IsPerm n π → N_all ≤ n →
        (Q.ofNat (distinctSumCount n π) + arithSlack n π (allUpperLambda n π) ≤q
          Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (C_all * n)) ∧
        (¬ CurvedMacroShape n π →
          Q.ofNat (distinctSumCount n π) + arithSlack n π (allUpperLambda n π) ≤q
          Q.ofNat (n * n) * qOfScaled 4374500 SU SU_pos + Q.ofNat (C_all * n)) :=
  all_upper_with_slack_and_shape_gen E34AllUpper.certHeader E34AllUpper.certRoots
    E34AllUpper.certTree E34AllUpper.allChunks
    E34AllUpper.h_header E34AllUpper.h_roots E34AllUpper.h_cover
    E34AllUpper.h_all_chunks h_all_mode_boxes
    rfl rfl (by decide) (by decide) rfl rfl rfl

private theorem certLambda_nonneg_slack (H : CertHeader) (hH : checkHeaderAll H = true)
    (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hn : N0_tab H.tab ≤ n) :
    Q.zero ≤q arithSlack n π (certLambda H hH n π) := by
  have hf := checkHeaderCore_facts false H hH
  have hker := checkKernelCerts_sound H.a_den (checkHeaderCore_den false H hH) H.ap_nums H.am_nums H.bcE0 H.bcE1 H.bcO0 H.bcO1 hf.hker
  have hB : 0 < rangeSum π 0 n / (H.tab.S * H.tab.N) :=
    (N0_tab_props H.tab (checkHeaderCore_tab false H hH) n (rangeSum π 0 n) hn (perm_total_eq n π hp)).1
  have hu : normSq (certPhase H hH n π * certPhase H hH n π) ≈ Q.one := by
    have hph : normSq (certPhase H hH n π) ≈ Q.one := by
      unfold certPhase; simp only [hB, ↓reduceDIte]; exact normSq_psi _
    exact Q.eq_trans (normSq_mul _ _) (Q.eq_trans (Q.mul_eq_mul hph hph) (Q.one_mul _))
  have hbd := hker.2 _ hu
  exact arithSlack_nonneg n π _ (fun s _ _ => (hbd s).1) (fun s _ _ => (hbd s).2)

/-- **Unconditional Flat / Near-Flat Exclusion (`< 7/16`):**
    Any permutation whose 1st cosine mode lies outside `[0.145, 0.295]` (including every flat /
    near-flat permutation, since flat sits at `+0.4542`) unconditionally satisfies
    `10^7 * distinctSumCount n π ≤ 4374500 * n^2 + C * n`. -/
theorem outside_curved_shape_below_7_16 :
    ∃ C : Nat, ∀ (n : Nat) (π : Nat → Nat),
      IsPerm n π → ¬ CurvedMacroShape n π →
      10000000 * distinctSumCount n π ≤ 4374500 * (n * n) + C * n := by
  obtain ⟨N_all, C_all, hN0, hall⟩ := all_upper_with_slack_and_shape
  have hbig : ∀ n π, IsPerm n π → ¬ CurvedMacroShape n π → N_all ≤ n →
      Q.ofNat (distinctSumCount n π) ≤q Q.ofNat (n * n) * qOfScaled 4374500 SU SU_pos + Q.ofNat (C_all * n) := by
    intro n π hp hnot hn
    have h2 := (hall n π hp hn).2 hnot
    have hnn := certLambda_nonneg_slack E34AllUpper.certHeader E34AllUpper.h_header n π hp (Nat.le_trans hN0 hn)
    exact Q.le_trans (Q.le_of_eq_of_le (Q.add_zero _).symm (Q.add_le_add (Q.le_refl _) hnn)) h2
  exact nat_bound_from_q_threshold 4374500 N_all C_all (fun n π => ¬ CurvedMacroShape n π) hbig

/-! ## Section 4: Universal Odd-Step Cancellation & Near-`5:3` Exclusion (`parityDefect ≤ n / 500`) -/

/-- Exact parity defect of `π` relative to minor parity class `c ∈ {0, 1}`:
    number of even entries `π(i)` sitting at a prefix sum `P(i) ≡ c (mod 2)`.
    Vanishes identically iff `π` satisfies `FixedParity` for class `c`. -/
def parityDefect (n c : Nat) (π : Nat → Nat) : Nat :=
  sumTo (fun i => if π i % 2 = 0 ∧ rangeSum π 0 i % 2 = c then 1 else 0) n

theorem parityDefect_eq_zero_of_fixedParity (n c : Nat) (π : Nat → Nat) (hc : c < 2)
    (hfix : ∀ i, i < n → π i % 2 = 0 → oddPos π i % 2 = 1 - c) :
    parityDefect n c π = 0 := by
  unfold parityDefect
  have hz : sumTo (fun _ => 0) n = 0 := by
    clear hfix; induction n with | zero => rfl | succ k ih => simp only [sumTo, ih, Nat.add_zero]
  refine Eq.trans (sumTo_ext _ (fun _ => 0) n fun i hi => ?_) hz
  by_cases h : π i % 2 = 0 ∧ rangeSum π 0 i % 2 = c
  · have hpar := pre_parity_gen π i
    have hf := hfix i hi h.1
    omega
  · simp only [h, ↓reduceIte]

/-- Exact reversal invariance of `parityDefect` under the natural class flip `c ↦ (c + oddPos π n) % 2`. -/
theorem parityDefect_rev (n c : Nat) (π : Nat → Nat) (hc : c < 2) :
    parityDefect n ((c + oddPos π n) % 2) (revPerm n π) = parityDefect n c π := by
  unfold parityDefect
  rw [← sumTo_rev (fun i => if π i % 2 = 0 ∧ rangeSum π 0 i % 2 = c then 1 else 0) n]
  apply sumTo_ext; intro i hi
  have hpi : revPerm n π i = π (n - 1 - i) := rfl
  have hP_rev : rangeSum (revPerm n π) 0 i + rangeSum π 0 (n - i) = rangeSum π 0 n := by
    have h1 := rangeSum_rev π n 0 i (by omega)
    have h2 := rangeSum_add π 0 (n - i) i
    have e1 : n - 0 - i = n - i := by omega
    have e2 : n - i + i = n := by omega
    rw [e1] at h1; rw [e2] at h2; simp only [Nat.zero_add] at h2; omega
  have hP_succ : rangeSum π 0 (n - i) = rangeSum π 0 (n - 1 - i) + π (n - 1 - i) := by
    have e : n - i = (n - 1 - i) + 1 := by omega
    rw [e]; simp [rangeSum]
  have hT_par := pre_parity_gen π n
  rw [hpi]
  by_cases hev : π (n - 1 - i) % 2 = 0
  · have hiff : rangeSum (revPerm n π) 0 i % 2 = (c + oddPos π n) % 2 ↔ rangeSum π 0 (n - 1 - i) % 2 = c := by omega
    by_cases hpc : rangeSum π 0 (n - 1 - i) % 2 = c
    · have hpc' : rangeSum (revPerm n π) 0 i % 2 = (c + oddPos π n) % 2 := hiff.mpr hpc
      simp [hev, hpc, hpc']
    · have hpc' : ¬ (rangeSum (revPerm n π) 0 i % 2 = (c + oddPos π n) % 2) := fun h => hpc (hiff.mp h)
      simp [hev, hpc, hpc']
  · simp [hev]

/-- **Universal Odd-Step Cancellation Theorem (ALL `π`, ZERO `FixedParity` assumption):**
    For EVERY `t_half ≥ 0`, `n`, `c < 2`, `m`, and arbitrary `π : Nat → Nat`:
      `|G_m^-(π).re - F_m^E(π).re| ≤ 2 * parityDefect n c π + 2 + 4 * m * T * t_half`
      `|G_m^-(π).im - F_m^E(π).im| ≤ 2 * parityDefect n c π + 2 + 4 * m * T * t_half`. -/
theorem universal_odd_cancel (t_half : Q) (ht : Q.zero ≤q t_half) (n c m : Nat) (π : Nat → Nat)
    (hc : c < 2) :
    let zh := psi t_half
    let T := rangeSum π 0 n
    let Gm_re := Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
    let Gm_im := Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
    let FE_re := Q.sumRange (fun i => if π i % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 i)).re else Q.zero) n
    let FE_im := Q.sumRange (fun i => if π i % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 i)).im else Q.zero) n
    Q.abs (Gm_re - FE_re) ≤q Q.ofNat (2 * parityDefect n c π + 2) + Q.ofNat (4 * m * T) * t_half ∧
    Q.abs (Gm_im - FE_im) ≤q Q.ofNat (2 * parityDefect n c π + 2) + Q.ofNat (4 * m * T) * t_half := by
  intro zh T Gm_re Gm_im FE_re FE_im
  have hu : normSq zh ≈ Q.one := normSq_psi t_half
  have hcoord : ∀ (coord : QC → Q),
      (∀ z, normSq z ≈ Q.one → Q.abs (coord z) ≤q Q.one) →
      (∀ k d, Q.abs (coord (zetaPhase zh T m (k + d)) - coord (zetaPhase zh T m k)) ≤q Q.ofNat (4 * m * d) * t_half) →
      Q.abs (Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * coord (zetaPhase zh T m (rangeSum π 0 j))) (n + 1) -
             Q.sumRange (fun i => if π i % 2 = 0 then coord (zetaPhase zh T m (rangeSum π 0 i)) else Q.zero) n) ≤q
        Q.ofNat (2 * parityDefect n c π + 2) + Q.ofNat (4 * m * T) * t_half := by
    intro coord hbdd hsh
    let pend : Nat → Q := fun j =>
      if rangeSum π 0 j % 2 = c then -coord (zetaPhase zh T m (rangeSum π 0 j)) else Q.zero
    let Δ : Nat → Q := fun j =>
      Q.sumRange (fun i => paritySign (1 - c) * paritySign (rangeSum π 0 i) * coord (zetaPhase zh T m (rangeSum π 0 i))) j -
      Q.sumRange (fun i => if π i % 2 = 0 then coord (zetaPhase zh T m (rangeSum π 0 i)) else Q.zero) j +
      pend j
    have hstep : ∀ j, j ≤ n →
        Q.abs (Δ j - Δ 0) ≤q Q.ofNat (2 * parityDefect j c π) + Q.ofNat (4 * m * rangeSum π 0 j) * t_half := by
      intro j
      induction j with
      | zero =>
        intro _
        have h0 : Δ 0 - Δ 0 ≈ Q.zero := Q.sub_self _
        have habs0 : Q.abs (Δ 0 - Δ 0) ≈ Q.zero := Q.eq_trans (Q.abs_eq_of_eq h0) (by simp only [Q.abs, Q.zero, Q.ofInt, Q.eq]; decide)
        have hr0 : Q.ofNat (2 * parityDefect 0 c π) + Q.ofNat (4 * m * rangeSum π 0 0) * t_half ≈ Q.zero := by
          simp only [parityDefect, sumTo, rangeSum, Nat.mul_zero]
          exact Q.eq_trans (Q.add_eq_add (Q.eq_refl _) (Q.zero_mul _)) (Q.add_zero _)
        exact Q.le_of_eq (Q.eq_trans habs0 hr0.symm)
      | succ j ih =>
        intro hj
        have ih' := ih (by omega)
        have hPsucc : rangeSum π 0 (j + 1) = rangeSum π 0 j + π j := by simp [rangeSum]
        let dj : Nat := if π j % 2 = 0 ∧ rangeSum π 0 j % 2 = c then 1 else 0
        have hdef_succ : parityDefect (j + 1) c π = parityDefect j c π + dj := rfl
        have hdiff_step : Q.abs (Δ (j + 1) - Δ j) ≤q Q.ofNat (2 * dj) + Q.ofNat (4 * m * π j) * t_half := by
          rcases Nat.mod_two_eq_zero_or_one (π j) with hev | hodd
          · rcases (by omega : rangeSum π 0 j % 2 = c ∨ rangeSum π 0 j % 2 = 1 - c) with hPc | hP1c
            · -- Case 1b (DEFECT STEP!): π(j) even ∧ P(j) % 2 = c ⇒ |Δ(j+1) - Δ(j)| ≤ 2 + 4 m π(j) t_half!
              have hdj1 : dj = 1 := by dsimp [dj]; simp [hev, hPc]
              have hPj1 : rangeSum π 0 (j + 1) % 2 = c := by omega
              have hsgn : paritySign (1 - c) * paritySign (rangeSum π 0 j) ≈ -Q.one := by
                unfold paritySign; rw [hPc]
                rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
                (simp only [show (1 - 0) % 2 = 1 by decide, show (1 - 1) % 2 = 0 by decide, ↓reduceIte, show 1 = 0 ↔ False by decide, Q.mul_def, Q.neg_def, Q.one, Q.ofInt, Q.mul, Q.neg, Q.eq]; decide)
              have hstep_eq : Δ (j + 1) - Δ j ≈
                  -(Q.ofInt 2 * coord (zetaPhase zh T m (rangeSum π 0 j))) +
                  -(coord (zetaPhase zh T m (rangeSum π 0 j + π j)) - coord (zetaPhase zh T m (rangeSum π 0 j))) := by
                simp only [Δ, pend, Q.sumRange, hev, ↓reduceIte, hPc, hPj1]
                rw [hPsucc]
                have hm : paritySign (1 - c) * paritySign (rangeSum π 0 j) * coord (zetaPhase zh T m (rangeSum π 0 j)) ≈
                    -coord (zetaPhase zh T m (rangeSum π 0 j)) :=
                  Q.eq_trans (Q.mul_eq_mul hsgn (Q.eq_refl _)) (Q.eq_trans (Q.neg_mul Q.one _) (Q.neg_eq_neg (Q.one_mul _)))
                generalize Q.sumRange (fun i => paritySign (1 - c) * paritySign (rangeSum π 0 i) * coord (zetaPhase zh T m (rangeSum π 0 i))) j = S1
                generalize Q.sumRange (fun i => if π i % 2 = 0 then coord (zetaPhase zh T m (rangeSum π 0 i)) else Q.zero) j = S2
                generalize coord (zetaPhase zh T m (rangeSum π 0 j)) = v at hm ⊢
                generalize coord (zetaPhase zh T m (rangeSum π 0 j + π j)) = v1
                generalize paritySign (1 - c) * paritySign (rangeSum π 0 j) * v = w at hm ⊢
                have hre1 : ((S1 + w) - (S2 + v) + -v1) - (S1 - S2 + -v) ≈ w - v1 := by
                  simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.eq, Q.add, Q.sub, Q.neg]; grind
                have hre2 : -v - v1 ≈ -(Q.ofInt 2 * v) + -(v1 - v) := by
                  simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.mul_def, Q.ofInt, Q.eq, Q.add, Q.sub, Q.neg, Q.mul]; grind
                exact Q.eq_trans hre1 (Q.eq_trans (Q.sub_eq_sub hm (Q.eq_refl v1)) hre2)
              have hb1 : Q.abs (-(Q.ofInt 2 * coord (zetaPhase zh T m (rangeSum π 0 j)))) ≤q Q.ofNat 2 := by
                have h1 : Q.abs (-(Q.ofInt 2 * coord (zetaPhase zh T m (rangeSum π 0 j)))) ≈
                    Q.abs (Q.ofInt 2) * Q.abs (coord (zetaPhase zh T m (rangeSum π 0 j))) :=
                  Q.eq_trans (Q.abs_neg _) (Q.abs_mul (Q.ofInt 2) _)
                have h2 := Q.mul_le_mul_of_nonneg_left
                  (by simp only [Q.abs, Q.zero, Q.ofInt, Q.le]; decide : Q.zero ≤q Q.abs (Q.ofInt 2))
                  (hbdd (zetaPhase zh T m (rangeSum π 0 j)) (normSq_zetaPhase zh hu T m (rangeSum π 0 j)))
                exact Q.le_of_eq_of_le h1 (Q.le_of_le_of_eq h2 (by simp only [Q.abs, Q.mul_def, Q.one, Q.ofInt, Q.ofNat, Q.mul, Q.eq]; decide))
              have hb2 : Q.abs (-(coord (zetaPhase zh T m (rangeSum π 0 j + π j)) - coord (zetaPhase zh T m (rangeSum π 0 j)))) ≤q
                  Q.ofNat (4 * m * π j) * t_half :=
                Q.le_of_eq_of_le (Q.abs_neg _) (hsh (rangeSum π 0 j) (π j))
              rw [hdj1]
              exact Q.le_of_eq_of_le (Q.abs_eq_of_eq hstep_eq) (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add hb1 hb2))
            · -- Case 1a: π(j) even ∧ P(j) % 2 = 1 - c ⇒ Δ(j+1) - Δ(j) ≈ 0!
              have hne1 : rangeSum π 0 j % 2 ≠ c := by omega
              have hne2 : rangeSum π 0 (j + 1) % 2 ≠ c := by omega
              have hsgn : paritySign (1 - c) * paritySign (rangeSum π 0 j) ≈ Q.one := by
                rw [show paritySign (rangeSum π 0 j) = paritySign (1 - c) by unfold paritySign; rw [hP1c]; rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> rfl]
                exact paritySign_sq (1 - c)
              have hzero : Δ (j + 1) - Δ j ≈ Q.zero := by
                simp only [Δ, pend, Q.sumRange, hev, ↓reduceIte, hne1, hne2]
                have hm : paritySign (1 - c) * paritySign (rangeSum π 0 j) * coord (zetaPhase zh T m (rangeSum π 0 j)) ≈
                    coord (zetaPhase zh T m (rangeSum π 0 j)) :=
                  Q.eq_trans (Q.mul_eq_mul hsgn (Q.eq_refl _)) (Q.one_mul _)
                generalize Q.sumRange (fun i => paritySign (1 - c) * paritySign (rangeSum π 0 i) * coord (zetaPhase zh T m (rangeSum π 0 i))) j = S1
                generalize Q.sumRange (fun i => if π i % 2 = 0 then coord (zetaPhase zh T m (rangeSum π 0 i)) else Q.zero) j = S2
                generalize coord (zetaPhase zh T m (rangeSum π 0 j)) = v at hm ⊢
                generalize paritySign (1 - c) * paritySign (rangeSum π 0 j) * v = w at hm ⊢
                have hre : ((S1 + w) - (S2 + v) + Q.zero) - (S1 - S2 + Q.zero) ≈ w - v := by
                  simp only [Q.add_def, Q.sub_def, Q.zero, Q.ofInt, Q.eq, Q.add, Q.sub, Q.neg]; grind
                exact Q.eq_trans hre (Q.eq_trans (Q.sub_eq_sub hm (Q.eq_refl v)) (Q.sub_self v))
              have hnn : Q.zero ≤q Q.ofNat (2 * dj) + Q.ofNat (4 * m * π j) * t_half :=
                Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega)
                  (Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right ht (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))))
              exact Q.le_of_eq_of_le (Q.eq_trans (Q.abs_eq_of_eq hzero) (by simp only [Q.abs, Q.zero, Q.ofInt, Q.eq]; decide)) hnn
          · -- Case 2 & 3: π(j) odd
            rcases (by omega : rangeSum π 0 j % 2 = c ∨ rangeSum π 0 j % 2 = 1 - c) with hPc | hP1c
            · have hPj1 : rangeSum π 0 (j + 1) % 2 ≠ c := by omega
              have hsgn : paritySign (1 - c) * paritySign (rangeSum π 0 j) ≈ -Q.one := by
                unfold paritySign; rw [hPc]
                rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
                (simp only [show (1 - 0) % 2 = 1 by decide, show (1 - 1) % 2 = 0 by decide, ↓reduceIte, show 1 = 0 ↔ False by decide, Q.mul_def, Q.neg_def, Q.one, Q.ofInt, Q.mul, Q.neg, Q.eq]; decide)
              have hzero : Δ (j + 1) - Δ j ≈ Q.zero := by
                simp only [Δ, pend, Q.sumRange, hodd, show 1 = 0 ↔ False by decide, ↓reduceIte, hPc, hPj1]
                have hm : paritySign (1 - c) * paritySign (rangeSum π 0 j) * coord (zetaPhase zh T m (rangeSum π 0 j)) ≈
                    -coord (zetaPhase zh T m (rangeSum π 0 j)) :=
                  Q.eq_trans (Q.mul_eq_mul hsgn (Q.eq_refl _)) (Q.eq_trans (Q.neg_mul Q.one _) (Q.neg_eq_neg (Q.one_mul _)))
                generalize Q.sumRange (fun i => paritySign (1 - c) * paritySign (rangeSum π 0 i) * coord (zetaPhase zh T m (rangeSum π 0 i))) j = S1
                generalize Q.sumRange (fun i => if π i % 2 = 0 then coord (zetaPhase zh T m (rangeSum π 0 i)) else Q.zero) j = S2
                generalize coord (zetaPhase zh T m (rangeSum π 0 j)) = v at hm ⊢
                generalize paritySign (1 - c) * paritySign (rangeSum π 0 j) * v = w at hm ⊢
                have hre : ((S1 + w) - (S2 + Q.zero) + Q.zero) - (S1 - S2 + -v) ≈ w - (-v) := by
                  simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.zero, Q.ofInt, Q.eq, Q.add, Q.sub, Q.neg]; grind
                exact Q.eq_trans hre (Q.eq_trans (Q.sub_eq_sub hm (Q.eq_refl (-v))) (Q.sub_self (-v)))
              have hnn : Q.zero ≤q Q.ofNat (2 * dj) + Q.ofNat (4 * m * π j) * t_half :=
                Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega)
                  (Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right ht (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))))
              exact Q.le_of_eq_of_le (Q.eq_trans (Q.abs_eq_of_eq hzero) (by simp only [Q.abs, Q.zero, Q.ofInt, Q.eq]; decide)) hnn
            · have hne1 : rangeSum π 0 j % 2 ≠ c := by omega
              have hPj1 : rangeSum π 0 (j + 1) % 2 = c := by omega
              have hsgn : paritySign (1 - c) * paritySign (rangeSum π 0 j) ≈ Q.one := by
                rw [show paritySign (rangeSum π 0 j) = paritySign (1 - c) by unfold paritySign; rw [hP1c]; rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> rfl]
                exact paritySign_sq (1 - c)
              have hstep_eq : Δ (j + 1) - Δ j ≈
                  -(coord (zetaPhase zh T m (rangeSum π 0 j + π j)) - coord (zetaPhase zh T m (rangeSum π 0 j))) := by
                simp only [Δ, pend, Q.sumRange, hodd, show 1 = 0 ↔ False by decide, ↓reduceIte, hne1, hPj1]
                rw [hPsucc]
                have hm : paritySign (1 - c) * paritySign (rangeSum π 0 j) * coord (zetaPhase zh T m (rangeSum π 0 j)) ≈
                    coord (zetaPhase zh T m (rangeSum π 0 j)) :=
                  Q.eq_trans (Q.mul_eq_mul hsgn (Q.eq_refl _)) (Q.one_mul _)
                generalize Q.sumRange (fun i => paritySign (1 - c) * paritySign (rangeSum π 0 i) * coord (zetaPhase zh T m (rangeSum π 0 i))) j = S1
                generalize Q.sumRange (fun i => if π i % 2 = 0 then coord (zetaPhase zh T m (rangeSum π 0 i)) else Q.zero) j = S2
                generalize coord (zetaPhase zh T m (rangeSum π 0 j)) = v at hm ⊢
                generalize coord (zetaPhase zh T m (rangeSum π 0 j + π j)) = v1
                generalize paritySign (1 - c) * paritySign (rangeSum π 0 j) * v = w at hm ⊢
                have hre : ((S1 + w) - (S2 + Q.zero) + -v1) - (S1 - S2 + Q.zero) ≈ w - v1 := by
                  simp only [Q.add_def, Q.sub_def, Q.neg_def, Q.zero, Q.ofInt, Q.eq, Q.add, Q.sub, Q.neg]; grind
                have hre2 : v - v1 ≈ -(v1 - v) := by
                  simp only [Q.sub_def, Q.neg_def, Q.eq, Q.sub, Q.add, Q.neg]; grind
                exact Q.eq_trans hre (Q.eq_trans (Q.sub_eq_sub hm (Q.eq_refl v1)) hre2)
              have hle1 := Q.le_of_eq_of_le (Q.eq_trans (Q.abs_eq_of_eq hstep_eq) (Q.abs_neg _)) (hsh (rangeSum π 0 j) (π j))
              exact Q.le_trans hle1 (Q.le_of_eq_of_le (Q.zero_add _).symm
                (Q.add_le_add (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) (Q.le_refl _)))
        have htri : Δ (j + 1) - Δ 0 ≈ (Δ j - Δ 0) + (Δ (j + 1) - Δ j) := by
          simp only [Q.add_def, Q.sub_def, Q.eq, Q.add, Q.sub, Q.neg]; grind
        have hrhs : (Q.ofNat (2 * parityDefect j c π) + Q.ofNat (4 * m * rangeSum π 0 j) * t_half) +
            (Q.ofNat (2 * dj) + Q.ofNat (4 * m * π j) * t_half) ≈
            Q.ofNat (2 * parityDefect (j + 1) c π) + Q.ofNat (4 * m * rangeSum π 0 (j + 1)) * t_half := by
          rw [hdef_succ, hPsucc]
          simp only [Q.add_def, Q.mul_def, Q.ofNat, Q.eq, Q.add, Q.mul]; push_cast; grind
        exact Q.le_of_eq_of_le (Q.abs_eq_of_eq htri)
          (Q.le_trans (Q.abs_add_le _ _) (Q.le_of_le_of_eq (Q.add_le_add ih' hdiff_step) hrhs))
    have hpend0 : Q.abs (pend 0) ≤q Q.one := by
      simp only [pend]; split
      · exact Q.le_of_eq_of_le (Q.abs_neg _) (hbdd _ (normSq_zetaPhase zh hu T m _))
      · simp only [Q.abs, Q.zero, Q.one, Q.ofInt, Q.le]; decide
    have hlast : Q.abs (paritySign (1 - c) * paritySign (rangeSum π 0 n) * coord (zetaPhase zh T m (rangeSum π 0 n)) - pend n) ≤q Q.one := by
      simp only [pend]
      rcases (by omega : rangeSum π 0 n % 2 = c ∨ rangeSum π 0 n % 2 = 1 - c) with hPc | hP1c
      · simp only [hPc, ↓reduceIte]
        have hsgn : paritySign (1 - c) * paritySign (rangeSum π 0 n) ≈ -Q.one := by
          unfold paritySign; rw [hPc]
          rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
          (simp only [show (1 - 0) % 2 = 1 by decide, show (1 - 1) % 2 = 0 by decide, ↓reduceIte, show 1 = 0 ↔ False by decide, Q.mul_def, Q.neg_def, Q.one, Q.ofInt, Q.mul, Q.neg, Q.eq]; decide)
        have hzero : paritySign (1 - c) * paritySign (rangeSum π 0 n) * coord (zetaPhase zh T m (rangeSum π 0 n)) -
            -coord (zetaPhase zh T m (rangeSum π 0 n)) ≈ Q.zero := by
          have hm : paritySign (1 - c) * paritySign (rangeSum π 0 n) * coord (zetaPhase zh T m (rangeSum π 0 n)) ≈
              -coord (zetaPhase zh T m (rangeSum π 0 n)) :=
            Q.eq_trans (Q.mul_eq_mul hsgn (Q.eq_refl _)) (Q.eq_trans (Q.neg_mul Q.one _) (Q.neg_eq_neg (Q.one_mul _)))
          exact Q.eq_trans (Q.sub_eq_sub hm (Q.eq_refl _)) (Q.sub_self _)
        exact Q.le_of_eq_of_le (Q.eq_trans (Q.abs_eq_of_eq hzero) (by simp only [Q.abs, Q.zero, Q.ofInt, Q.eq]; decide : Q.abs Q.zero ≈ Q.zero))
          (by simp only [Q.zero, Q.one, Q.ofInt, Q.le]; decide)
      · have hne : rangeSum π 0 n % 2 ≠ c := by omega
        simp only [hne, ↓reduceIte]
        have hsgn : paritySign (1 - c) * paritySign (rangeSum π 0 n) ≈ Q.one := by
          rw [show paritySign (rangeSum π 0 n) = paritySign (1 - c) by unfold paritySign; rw [hP1c]; rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> rfl]
          exact paritySign_sq (1 - c)
        have heq : paritySign (1 - c) * paritySign (rangeSum π 0 n) * coord (zetaPhase zh T m (rangeSum π 0 n)) - Q.zero ≈
            coord (zetaPhase zh T m (rangeSum π 0 n)) := by
          have hm : paritySign (1 - c) * paritySign (rangeSum π 0 n) * coord (zetaPhase zh T m (rangeSum π 0 n)) ≈
              coord (zetaPhase zh T m (rangeSum π 0 n)) :=
            Q.eq_trans (Q.mul_eq_mul hsgn (Q.eq_refl _)) (Q.one_mul _)
          have hz : ∀ x : Q, x - Q.zero ≈ x := fun x => by
            simp only [Q.sub_def, Q.zero, Q.ofInt, Q.eq, Q.sub, Q.add, Q.neg]; grind
          exact Q.eq_trans (hz _) hm
        exact Q.le_of_eq_of_le (Q.abs_eq_of_eq heq) (hbdd _ (normSq_zetaPhase zh hu T m _))
    have hsplit : Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * coord (zetaPhase zh T m (rangeSum π 0 j))) (n + 1) -
        Q.sumRange (fun i => if π i % 2 = 0 then coord (zetaPhase zh T m (rangeSum π 0 i)) else Q.zero) n ≈
        (Δ n - Δ 0) + (pend 0 + (paritySign (1 - c) * paritySign (rangeSum π 0 n) * coord (zetaPhase zh T m (rangeSum π 0 n)) - pend n)) := by
      simp only [Δ, Q.sumRange]
      generalize Q.sumRange (fun i => paritySign (1 - c) * paritySign (rangeSum π 0 i) * coord (zetaPhase zh T m (rangeSum π 0 i))) n = S1
      generalize Q.sumRange (fun i => if π i % 2 = 0 then coord (zetaPhase zh T m (rangeSum π 0 i)) else Q.zero) n = S2
      generalize paritySign (1 - c) * paritySign (rangeSum π 0 n) * coord (zetaPhase zh T m (rangeSum π 0 n)) = last
      generalize pend 0 = p0; generalize pend n = pn
      simp only [Q.add_def, Q.sub_def, Q.zero, Q.ofInt, Q.eq, Q.add, Q.sub, Q.neg]; grind
    have h1 := Q.le_trans (Q.le_of_eq_of_le (Q.abs_eq_of_eq hsplit) (Q.abs_add_le _ _))
      (Q.add_le_add (hstep n (Nat.le_refl n)) (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add hpend0 hlast)))
    have hR : (Q.ofNat (2 * parityDefect n c π) + Q.ofNat (4 * m * T) * t_half) + (Q.one + Q.one) ≈
        Q.ofNat (2 * parityDefect n c π + 2) + Q.ofNat (4 * m * T) * t_half := by
      simp only [Q.add_def, Q.one, Q.ofInt, Q.ofNat, Q.add, Q.eq]; push_cast; grind
    exact Q.le_of_le_of_eq h1 hR
  exact ⟨hcoord (fun z => z.re) unit_abs_re_le_one (fun k d => (zetaPhase_shift_bound t_half ht T m k d).1),
         hcoord (fun z => z.im) unit_abs_im_le_one (fun k d => (zetaPhase_shift_bound t_half ht T m k d).2)⟩

/-- Universal `m = 0` cancellation: `|G_0^-(π) - evenCount(π)| ≤ 2 * parityDefect n c π + 2`. -/
theorem universal_m0_cancel (n c : Nat) (π : Nat → Nat) (hc : c < 2) :
    Q.abs (Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j)) (n + 1) -
           Q.ofNat (sumTo (fun i => if π i % 2 = 0 then 1 else 0) n)) ≤q
      Q.ofNat (2 * parityDefect n c π + 2) := by
  have h := (universal_odd_cancel Q.zero (Q.le_refl Q.zero) n c 0 π hc).1
  have hz0 : ∀ k, (zetaPhase (psi Q.zero) (rangeSum π 0 n) 0 k).re ≈ Q.one := fun k => by
    unfold zetaPhase; simp only [Int.ofNat_zero, Int.zero_mul, zpow, pow, QC.one]; exact Q.eq_refl _
  have hL : Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) *
      (zetaPhase (psi Q.zero) (rangeSum π 0 n) 0 (rangeSum π 0 j)).re) (n + 1) ≈
      Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j)) (n + 1) := by
    apply Q.sumRange_eq; intro j _; exact Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (hz0 _)) (Q.mul_one _)
  have hE : Q.sumRange (fun i => if π i % 2 = 0 then
      (zetaPhase (psi Q.zero) (rangeSum π 0 n) 0 (rangeSum π 0 i)).re else Q.zero) n ≈
      Q.ofNat (sumTo (fun i => if π i % 2 = 0 then 1 else 0) n) := by
    have h1 : Q.sumRange (fun i => if π i % 2 = 0 then
        (zetaPhase (psi Q.zero) (rangeSum π 0 n) 0 (rangeSum π 0 i)).re else Q.zero) n ≈
        Q.sumRange (fun i => Q.ofNat (if π i % 2 = 0 then 1 else 0)) n := by
      apply Q.sumRange_eq; intro i _; split
      · exact hz0 _
      · exact Q.eq_refl _
    exact Q.eq_trans h1 (Q.sumRange_ofNat _ n)
  have hR : Q.ofNat (2 * parityDefect n c π + 2) + Q.ofNat (4 * 0 * rangeSum π 0 n) * Q.zero ≈
      Q.ofNat (2 * parityDefect n c π + 2) := by
    simp only [Nat.mul_zero, Nat.zero_mul]; exact Q.eq_trans (Q.add_eq_add (Q.eq_refl _) (Q.mul_zero _)) (Q.add_zero _)
  exact Q.le_of_eq_of_le (Q.abs_eq_of_eq (Q.sub_eq_sub hL.symm hE.symm)) (Q.le_of_le_of_eq h hR)

/-- Tabulated universal odd-step cancellation on any `TrigTable`:
    `|Gm(m) - FE(m)| ≤ 2 * parityDefect n c π + C_c` with `C_c` independent of `n, π`. -/
theorem universal_odd_cancel_tab (Tab : TrigTable) (hok : checkTrigTable Tab = true) :
    let hq : 0 < Tab.tw_q := checkTrigTable_twq Tab hok
    let tw_sub : Q := ⟨(Tab.tw_p : Int), Tab.tw_q, hq⟩
    ∃ C_c : Nat, ∀ (m : Nat), m ≤ Tab.K → ∀ (n c : Nat) (π : Nat → Nat)
      (hp : IsPerm n π) (hc : c < 2) (hn : N0_tab Tab ≤ n),
      let T := rangeSum π 0 n
      let B := T / (Tab.S * Tab.N)
      have hB : 0 < B := (N0_tab_props Tab hok n T hn (perm_total_eq n π hp)).1
      let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
      let Gm_re := Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
      let Gm_im := Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
      let FE_re := Q.sumRange (fun i => if π i % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 i)).re else Q.zero) n
      let FE_im := Q.sumRange (fun i => if π i % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 i)).im else Q.zero) n
      Q.abs (Gm_re - FE_re) ≤q Q.ofNat (2 * parityDefect n c π + C_c) ∧
      Q.abs (Gm_im - FE_im) ≤q Q.ofNat (2 * parityDefect n c π + C_c) := by
  intro hq tw_sub
  let C_q : Q := Q.ofInt 2 + Q.ofNat (8 * Tab.K * Tab.S * Tab.N) * tw_sub
  obtain ⟨C_c, hCc⟩ := q_exists_nat_bound C_q
  refine ⟨C_c, fun m hm n c π hp hc hn => ?_⟩
  intro T B hB zh Gm_re Gm_im FE_re FE_im
  have hprops := N0_tab_props Tab hok n T hn (perm_total_eq n π hp)
  have hT_le := hprops.2.2.2.2.2
  have htw_nn : Q.zero ≤q tw_sub := by
    have htab := checkTrigTable_sound Tab hok
    have htwp := htab.2.2.1
    simp only [tw_sub, Q.zero, Q.ofInt, Q.le]; omega
  let t_half : Q := Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)
  have ht_nn : Q.zero ≤q t_half := by
    have htab := checkTrigTable_sound Tab hok
    have htwp := htab.2.2.1
    simp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]; omega
  have hcan := universal_odd_cancel t_half ht_nn n c m π hc
  have hmt : Q.ofNat (4 * m * T) * t_half ≤q Q.ofNat (8 * Tab.K * Tab.S * Tab.N) * tw_sub := by
    have h1 : 4 * m * T ≤ (8 * Tab.K * Tab.S * Tab.N) * B := by
      have hT' : T ≤ 2 * Tab.S * Tab.N * B := hT_le
      have hm1 := Nat.mul_le_mul_left 4 hm
      have hm2 := Nat.mul_le_mul hm1 hT'
      have e : 4 * Tab.K * (2 * Tab.S * Tab.N * B) = (8 * Tab.K * Tab.S * Tab.N) * B := by grind
      exact Nat.le_trans hm2 (Nat.le_of_eq e)
    have h2 := Q.mul_le_mul_of_nonneg_right ht_nn (by simp only [Q.ofNat, Q.le]; omega : Q.ofNat (4 * m * T) ≤q Q.ofNat ((8 * Tab.K * Tab.S * Tab.N) * B))
    have h3 : Q.ofNat ((8 * Tab.K * Tab.S * Tab.N) * B) * t_half ≈ Q.ofNat (8 * Tab.K * Tab.S * Tab.N) * tw_sub := by
      simp only [t_half, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.mul, Q.eq]
      have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
      push_cast; rw [hBn]; grind
    exact Q.le_of_le_of_eq h2 h3
  have hbd : Q.ofNat (2 * parityDefect n c π + 2) + Q.ofNat (4 * m * T) * t_half ≤q
      Q.ofNat (2 * parityDefect n c π + C_c) := by
    have h1 : Q.ofNat (2 * parityDefect n c π + 2) + Q.ofNat (4 * m * T) * t_half ≈
        Q.ofNat (2 * parityDefect n c π) + (Q.ofInt 2 + Q.ofNat (4 * m * T) * t_half) := by
      simp only [Q.add_def, Q.ofNat, Q.ofInt, Q.add, Q.eq]; push_cast; grind
    have h2 := Q.add_le_add (Q.le_refl (Q.ofNat (2 * parityDefect n c π))) (Q.le_trans (Q.add_le_add (Q.le_refl (Q.ofInt 2)) hmt) hCc)
    have h3 : Q.ofNat (2 * parityDefect n c π) + Q.ofNat C_c ≈ Q.ofNat (2 * parityDefect n c π + C_c) := by
      simp only [Q.add_def, Q.ofNat, Q.add, Q.eq]; push_cast; grind
    exact Q.le_of_eq_of_le h1 (Q.le_of_le_of_eq h2 h3)
  exact ⟨Q.le_trans hcan.1 hbd, Q.le_trans hcan.2 hbd⟩

/-- Reversal symmetry of the even-entry imaginary Fourier sum `FE_im` up to `4 m T t_half = O(1)`. -/
theorem revPerm_FE_im_approx (t_half : Q) (ht : Q.zero ≤q t_half) (n m : Nat) (π : Nat → Nat) :
    let zh := psi t_half
    let T := rangeSum π 0 n
    let FE_im := Q.sumRange (fun i => if π i % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 i)).im else Q.zero) n
    let FE_im_rev := Q.sumRange (fun i => if revPerm n π i % 2 = 0 then (zetaPhase zh (rangeSum (revPerm n π) 0 n) m (rangeSum (revPerm n π) 0 i)).im else Q.zero) n
    Q.abs (FE_im_rev + FE_im) ≤q Q.ofNat (4 * m * T) * t_half := by
  intro zh T FE_im FE_im_rev
  let f1 : Nat → Q := fun k => if π k % 2 = 0 then -(zetaPhase zh T m (rangeSum π 0 (k + 1))).im else Q.zero
  have hrev_eq : FE_im_rev ≈ Q.sumRange f1 n := by
    have h1 : FE_im_rev ≈ Q.sumRange (fun j => f1 (n - 1 - j)) n := by
      apply Q.sumRange_eq; intro j hj
      have hpi : revPerm n π j = π (n - 1 - j) := rfl
      have hconj := (revPerm_zeta_conj zh n m π j (by omega)).2
      have he : n - j = (n - 1 - j) + 1 := by omega
      rw [he] at hconj
      dsimp [f1]; rw [hpi]; split
      · exact hconj
      · exact Q.eq_refl _
    exact Q.eq_trans h1 (Q.sumRange_rev f1 n)
  have hsum_eq : FE_im_rev + FE_im ≈ Q.sumRange (fun k =>
      if π k % 2 = 0 then -((zetaPhase zh T m (rangeSum π 0 k + π k)).im - (zetaPhase zh T m (rangeSum π 0 k)).im) else Q.zero) n := by
    refine Q.eq_trans (Q.add_eq_add hrev_eq (Q.eq_refl _)) ?_
    refine Q.eq_trans (Q.sumRange_add _ _ n).symm ?_
    apply Q.sumRange_eq; intro k _
    have hPsucc : rangeSum π 0 (k + 1) = rangeSum π 0 k + π k := by simp [rangeSum]
    dsimp [f1]; rw [hPsucc]
    by_cases h : π k % 2 = 0
    · simp only [h, ↓reduceIte]
      exact (show ∀ a b : Q, -a + b ≈ -(a - b) from fun a b => by
        simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.eq]; grind) _ _
    · simp only [h, ↓reduceIte]; exact Q.add_zero Q.zero
  have htri := Q.le_of_eq_of_le (Q.abs_eq_of_eq hsum_eq) (Q.abs_sumRange_le _ n)
  have hpw := Q.sumRange_add_le
    (fun k => Q.abs (if π k % 2 = 0 then -((zetaPhase zh T m (rangeSum π 0 k + π k)).im - (zetaPhase zh T m (rangeSum π 0 k)).im) else Q.zero))
    (fun k => Q.ofNat (4 * m * π k) * t_half) n (fun k _ => by
      by_cases h : π k % 2 = 0
      · simp only [h, ↓reduceIte]
        exact Q.le_of_eq_of_le (Q.abs_neg _) (zetaPhase_shift_bound t_half ht T m (rangeSum π 0 k) (π k)).2
      · simp only [h, ↓reduceIte]
        exact Q.le_of_eq_of_le (by simp only [Q.abs, Q.zero, Q.ofInt, Q.eq]; decide : Q.abs Q.zero ≈ Q.zero)
          (Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right ht (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega))))
  have htot : Q.sumRange (fun k => Q.ofNat (4 * m * π k) * t_half) n ≈ Q.ofNat (4 * m * T) * t_half := by
    have h1 : Q.sumRange (fun k => Q.ofNat (4 * m * π k) * t_half) n ≈
        Q.sumRange (fun k => Q.ofNat (4 * m * π k)) n * t_half := by
      have ha := Q.sumRange_eq (fun k => Q.ofNat (4 * m * π k) * t_half) (fun k => t_half * Q.ofNat (4 * m * π k)) n (fun _ _ => Q.mul_comm _ _)
      exact Q.eq_trans ha (Q.eq_trans (Q.sumRange_mul_left _ _ n) (Q.mul_comm _ _))
    have h2 : Q.sumRange (fun k => Q.ofNat (4 * m * π k)) n ≈ Q.ofNat (4 * m * T) := by
      have ha := Q.sumRange_ofNat (fun k => 4 * m * π k) n
      have hb : sumTo (fun k => 4 * m * π k) n = 4 * m * T := by
        dsimp [T]; clear h1 ha hpw htri hsum_eq hrev_eq
        induction n with
        | zero => simp [sumTo, rangeSum]
        | succ k ih =>
          have hP : rangeSum π 0 (k + 1) = rangeSum π 0 k + π k := by simp [rangeSum]
          simp only [sumTo, hP, Nat.mul_add, ih]
      rw [hb] at ha; exact ha
    exact Q.eq_trans h1 (Q.mul_eq_mul h2 (Q.eq_refl _))
  exact Q.le_trans htri (Q.le_of_le_of_eq hpw htot)

private theorem checkRootDir53_FE_sound (H : CertHeader) (hH : checkHeader53 H = true)
    (m dir : Nat) (hm1 : 1 ≤ m) (hmK : m ≤ H.tab.K) (hdir : dir < 3)
    (boundSB : Int) (w : RootWit53)
    (hw : checkRootDir53 H H.natRows m dir boundSB w = true) :
    let hq : 0 < H.tab.tw_q := checkHeaderCore_twq true H hH
    let tw_sub : Q := ⟨(H.tab.tw_p : Int), H.tab.tw_q, hq⟩
    ∃ B_wit : Q, B_wit <q qOfScaled boundSB SB SB_pos ∧
    ∃ C_lin : Nat, ∀ (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hn : N0_tab H.tab ≤ n),
      let T := rangeSum π 0 n
      let B := T / (H.tab.S * H.tab.N)
      have hB : 0 < B := (N0_tab_props H.tab (checkHeaderCore_tab true H hH) n T hn (perm_total_eq n π hp)).1
      let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
      let FE_re := Q.sumRange (fun i => if π i % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 i)).re else Q.zero) n
      let FE_im := Q.sumRange (fun i => if π i % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 i)).im else Q.zero) n
      Q.ofNat n * (if dir = 0 then FE_re else if dir = 1 then -FE_re else FE_im) ≤q
        Q.ofNat (n * n) * B_wit + Q.ofNat (C_lin * n) := by
  intro hq tw_sub
  have hf := checkHeaderCore_facts true H hH
  have htab_ok := hf.htab
  unfold checkRootDir53 at hw
  by_cases hlvl_lt : w.lvl < H.errW_lvls.length
  · simp only [hlvl_lt, ↓reduceIte] at hw
    by_cases hhqspE : (checkHypAndQErr H.tab.K
        (oneHot H.tab.K (m - 1) (if dir == 0 then (SF : Int) else if dir == 1 then -(SF : Int) else 0))
        (oneHot H.tab.K (m - 1) (if dir == 2 then (SF : Int) else 0))
        (oneHot H.tab.K (m - 1) (SF : Int)) (H.errW_lvls.getD w.lvl []) w.qErrE_SF &&
      checkSplitCoeffs H.tab.K
        (oneHot H.tab.K (m - 1) (if dir == 0 then (SF : Int) else if dir == 1 then -(SF : Int) else 0))
        (oneHot H.tab.K (m - 1) (if dir == 2 then (SF : Int) else 0)) w.scE) = true
    · simp only [hhqspE, ↓reduceIte] at hw
      have ⟨hhqE, hspE⟩ := (Bool.and_eq_true _ _).mp hhqspE
      cases hptE : checkPhiAux 4 w.t0E w.tME 0 1 0 w.ptE with
      | none => rw [hptE] at hw; simp at hw
      | some resE =>
        rcases resE with ⟨phiHiE, sHiE, dualE⟩
        rw [hptE] at hw; dsimp only at hw
        have hw' : (match sumBins53Phi (H.natRows.getD w.lvl []) w.scE scZero w.t0E w.tME (YSHIFT * SF) (YSHIFT * SF + 1) w.ptE ptZero with
          | none => false
          | some phiSum =>
            decide (((phiSum : Int) +
                ((w.t0E : Int) + ((YSHIFT * SF : Nat) : Int) - 2 * ((YSHIFT * SF : Nat) : Int) +
                  2 * ((dualE : Int) + 1) + w.qErrE_SF + 0) *
                (((H.tab.N / 2 ^ w.lvl : Nat) : Int) * (SSL : Int))) * (SB : Int) <
              boundSB * (2 * ((H.tab.N / 2 ^ w.lvl : Nat) : Int) * (SSL : Int) * (SF : Int)))) = true := hw
        cases hbins : sumBins53Phi (H.natRows.getD w.lvl []) w.scE scZero w.t0E w.tME (YSHIFT * SF) (YSHIFT * SF + 1) w.ptE ptZero with
        | none => rw [hbins] at hw'; simp at hw'
        | some phiSum =>
          rw [hbins] at hw'; dsimp only at hw'
          have hlt_int := decide_eq_true_eq.mp hw'
          have herrW := checkErrWLvlsGo_sound H.tab 0 H.errW_lvls hf.herr w.lvl hlvl_lt
          simp only [Nat.zero_add] at herrW
          have hshift := checkStridedNatRowsGo_sound H.tab.rows 0 H.natRows hf.hnat w.lvl (by rw [hf.hnat_len]; exact hlvl_lt)
          simp only [Nat.zero_add] at hshift
          have hhqO : checkHypAndQErr H.tab.K [] [] [] (H.errW_lvls.getD w.lvl []) 0 = true := by
            unfold checkHypAndQErr; simp
          obtain ⟨C_lin, hC_lin⟩ := kantorovich_phi_53 H.tab htab_ok w.lvl (H.errW_lvls.getD w.lvl [])
            (oneHot H.tab.K (m - 1) (if dir == 0 then (SF : Int) else if dir == 1 then -(SF : Int) else 0))
            (oneHot H.tab.K (m - 1) (if dir == 2 then (SF : Int) else 0))
            (oneHot H.tab.K (m - 1) (SF : Int)) [] [] [] w.qErrE_SF 0
            w.scE scZero (H.natRows.getD w.lvl [])
            w.t0E w.tME phiHiE sHiE dualE (YSHIFT * SF) (YSHIFT * SF + 1) 1000000000 1000000000 1 phiSum w.ptE ptZero
            herrW hhqE hhqO hshift hspE (checkSplitCoeffs_scZero H.tab.K) hptE checkPhiAux_ptZero hbins
          let N_leaf : Nat := H.tab.N / 2 ^ w.lvl
          have hN_pos : 0 < N_leaf := by
            unfold checkErrWeightsRow at herrW; simp only [Bool.and_eq_true, decide_eq_true_eq] at herrW
            have hlvl := herrW.1.1
            have hpow : 2 ^ H.tab.kN = 2 ^ w.lvl * 2 ^ (H.tab.kN - w.lvl) := by rw [← Nat.pow_add]; congr 1; omega
            dsimp [N_leaf]; unfold TrigTable.N; rw [hpow, Nat.mul_div_cancel_left _ (two_pow_pos w.lvl)]
            exact two_pow_pos _
          have hD1 : 0 < 2 * N_leaf * SSL * SF := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hN_pos) SSL_pos) SF_pos
          have hD2 : 0 < 2 * SF := by decide
          let shiftSum : Int := (w.t0E : Int) + ((YSHIFT * SF : Nat) : Int) - 2 * ((YSHIFT * SF : Nat) : Int) +
            2 * ((dualE : Int) + (1 : Int)) + w.qErrE_SF + 0
          let B_wit : Q := qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum (2 * SF) hD2
          have hlt_q : B_wit <q qOfScaled boundSB SB SB_pos :=
            q_root_lt_53 N_leaf hN_pos (phiSum : Int) shiftSum boundSB hD1 hD2 hlt_int
          refine ⟨B_wit, hlt_q, C_lin, fun n π hp hn => ?_⟩
          intro T B hB zh FE_re FE_im
          have hkb := hC_lin n π hp hn
          have hsum_eq : Q.sumRange (fun i =>
              if π i % 2 = 0 then
                Q.sumRange (fun m0 =>
                  qOfScaled ((oneHot H.tab.K (m - 1) (if dir == 0 then (SF : Int) else if dir == 1 then -(SF : Int) else 0)).getD m0 0) SF SF_pos *
                    (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).re +
                  qOfScaled ((oneHot H.tab.K (m - 1) (if dir == 2 then (SF : Int) else 0)).getD m0 0) SF SF_pos *
                    (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).im) H.tab.K
              else
                Q.sumRange (fun m0 =>
                  qOfScaled (([] : List Int).getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).re +
                  qOfScaled (([] : List Int).getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).im) H.tab.K) n ≈
              (if dir = 0 then FE_re else if dir = 1 then -FE_re else FE_im) := by
            have h0q : qOfScaled 0 SF SF_pos ≈ Q.zero := by simp only [qOfScaled, Q.zero, Q.ofInt, Q.eq]; decide
            have hFO0 : ∀ i, Q.sumRange (fun m0 =>
                qOfScaled (([] : List Int).getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).re +
                qOfScaled (([] : List Int).getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).im) H.tab.K ≈ Q.zero := fun i => by
              refine Q.eq_trans (Q.sumRange_eq _ (fun _ => Q.zero) H.tab.K fun m0 _ => ?_)
                (Q.eq_trans (Q.sumRange_const Q.zero H.tab.K) (Q.mul_zero _))
              simp only [List.getD_nil]
              exact Q.eq_trans (Q.add_eq_add (Q.eq_trans (Q.mul_eq_mul h0q (Q.eq_refl _)) (Q.zero_mul _))
                (Q.eq_trans (Q.mul_eq_mul h0q (Q.eq_refl _)) (Q.zero_mul _))) (Q.add_zero _)
            have hneg_sum : ∀ (f : Nat → Q) (k : Nat), Q.sumRange (fun i => -f i) k ≈ -Q.sumRange f k := by
              intro f k; induction k with
              | zero => simp only [Q.sumRange, Q.neg_def, Q.zero, Q.ofInt, Q.neg, Q.eq]; decide
              | succ k ih =>
                simp only [Q.sumRange]
                have hna : ∀ a b : Q, -(a + b) ≈ -a + -b := fun a b => by simp only [Q.add_def, Q.neg_def, Q.add, Q.neg, Q.eq]; grind
                exact Q.eq_trans (Q.add_eq_add ih (Q.eq_refl _)) (hna _ _).symm
            have hSF1 : qOfScaled (SF : Int) SF SF_pos ≈ Q.one := by simp only [qOfScaled, Q.one, Q.ofInt, Q.eq]; decide
            have hSFm1 : qOfScaled (-(SF : Int)) SF SF_pos ≈ -Q.one := by simp only [qOfScaled, Q.neg_def, Q.one, Q.ofInt, Q.neg, Q.eq]; decide
            have hneg1 : ∀ x : Q, (-Q.one) * x ≈ -x := fun x => by simp only [Q.mul_def, Q.neg_def, Q.one, Q.ofInt, Q.mul, Q.neg, Q.eq]; grind
            have hm_eq : m - 1 + 1 = m := by omega
            rcases (by omega : dir = 0 ∨ dir = 1 ∨ dir = 2) with rfl | rfl | rfl
            · simp only [beq_self_eq_true, ↓reduceIte, show (0 == 2) = false by decide]
              apply Q.sumRange_eq; intro i _; split
              · have hoh := sumRange_oneHot_re_im H.tab.K (m - 1) (by omega) (SF : Int) 0
                  (fun m0 => (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).re)
                  (fun m0 => (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).im)
                rw [hm_eq] at hoh
                exact Q.eq_trans hoh (Q.eq_trans (Q.add_eq_add (Q.eq_trans (Q.mul_eq_mul hSF1 (Q.eq_refl _)) (Q.one_mul _))
                  (Q.eq_trans (Q.mul_eq_mul h0q (Q.eq_refl _)) (Q.zero_mul _))) (Q.add_zero _))
              · exact hFO0 i
            · simp only [show (1 == 0) = false by decide, beq_self_eq_true, show (1 == 2) = false by decide,
                show (1 = 0) ↔ False by decide, ↓reduceIte]
              refine Q.eq_trans ?_ (hneg_sum _ n)
              apply Q.sumRange_eq; intro i _; split
              · have hoh := sumRange_oneHot_re_im H.tab.K (m - 1) (by omega) (-(SF : Int)) 0
                  (fun m0 => (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).re)
                  (fun m0 => (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).im)
                rw [hm_eq] at hoh
                exact Q.eq_trans hoh (Q.eq_trans (Q.add_eq_add (Q.eq_trans (Q.mul_eq_mul hSFm1 (Q.eq_refl _)) (hneg1 _))
                  (Q.eq_trans (Q.mul_eq_mul h0q (Q.eq_refl _)) (Q.zero_mul _))) (Q.add_zero _))
              · exact Q.eq_trans (hFO0 i) (by simp only [Q.neg_def, Q.zero, Q.ofInt, Q.neg, Q.eq]; decide)
            · simp only [show (2 == 0) = false by decide, show (2 == 1) = false by decide, beq_self_eq_true,
                show (2 = 0) ↔ False by decide, show (2 = 1) ↔ False by decide, ↓reduceIte]
              apply Q.sumRange_eq; intro i _; split
              · have hoh := sumRange_oneHot_re_im H.tab.K (m - 1) (by omega) 0 (SF : Int)
                  (fun m0 => (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).re)
                  (fun m0 => (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).im)
                rw [hm_eq] at hoh
                exact Q.eq_trans hoh (Q.eq_trans (Q.add_eq_add (Q.eq_trans (Q.mul_eq_mul h0q (Q.eq_refl _)) (Q.zero_mul _))
                  (Q.eq_trans (Q.mul_eq_mul hSF1 (Q.eq_refl _)) (Q.one_mul _))) (Q.zero_add _))
              · exact hFO0 i
          exact Q.le_of_eq_of_le (Q.mul_eq_mul (Q.eq_refl (Q.ofNat n)) hsum_eq).symm hkb
    · simp only [hhqspE] at hw; simp at hw
  · simp only [hlvl_lt, ↓reduceIte] at hw; simp at hw

/-- **Unconditional `FE` Root-Box Enclosure (ALL `π ∈ S_n`, ZERO `FixedParity`!):**
    Reuses `checkRoots53 H wits = true` directly (`E34FiveThreeUpper.h_roots`).
    Whenever `FE_im(m_0) ≥ -C_rev` (which holds for either `π` or `revPerm n π`),
    clamping ONLY coordinate `d = 1` (`FE_im(m_0)`) to `≥ 0` lands inside `[H.root_lo, H.root_hi]`
    with `|FE_box d - FE d| ≤ C_rev = O(1)`. -/
theorem roots_enclose_53_FE (H : CertHeader) (wits : List (RootWit53 × RootWit53 × RootWit53))
    (hH : checkHeader53 H = true) (hR : checkRoots53 H wits = true) :
    let hq : 0 < H.tab.tw_q := checkHeaderCore_twq true H hH
    let tw_sub : Q := ⟨(H.tab.tw_p : Int), H.tab.tw_q, hq⟩
    ∃ C_rev N_root : Nat, ∃ hNr : N0_tab H.tab ≤ N_root,
      (∀ (m : Nat), m ≤ H.tab.K → ∀ (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hn : N0_tab H.tab ≤ n),
        let T := rangeSum π 0 n
        let B := T / (H.tab.S * H.tab.N)
        have hB : 0 < B := (N0_tab_props H.tab (checkHeaderCore_tab true H hH) n T hn (perm_total_eq n π hp)).1
        let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
        let FE_im := Q.sumRange (fun i => if π i % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 i)).im else Q.zero) n
        let FE_im_rev := Q.sumRange (fun i => if revPerm n π i % 2 = 0 then (zetaPhase zh (rangeSum (revPerm n π) 0 n) m (rangeSum (revPerm n π) 0 i)).im else Q.zero) n
        Q.abs (FE_im_rev + FE_im) ≤q Q.ofNat C_rev) ∧
      (∀ (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hn : N_root ≤ n),
        let T := rangeSum π 0 n
        let B := T / (H.tab.S * H.tab.N)
        have hB : 0 < B := (N0_tab_props H.tab (checkHeaderCore_tab true H hH) n T (Nat.le_trans hNr hn) (perm_total_eq n π hp)).1
        let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
        let FE_re : Nat → Q := fun m => Q.sumRange (fun i => if π i % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 i)).re else Q.zero) n
        let FE_im : Nat → Q := fun m => Q.sumRange (fun i => if π i % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 i)).im else Q.zero) n
        let FE_box : Nat → Q := fun d =>
          if d = 1 then (if Q.zero ≤q FE_im (H.neg_ms.getD 0 0) then FE_im (H.neg_ms.getD 0 0) else Q.zero)
          else if d % 2 = 0 then FE_re (H.neg_ms.getD (d / 2) 0) else FE_im (H.neg_ms.getD (d / 2) 0)
        (0 < H.neg_ms.length → -Q.ofNat C_rev ≤q FE_im (H.neg_ms.getD 0 0)) →
        inBoxScaled n H.root_lo H.root_hi FE_box ∧
        (∀ d, Q.abs (FE_box d - (if d % 2 = 0 then FE_re (H.neg_ms.getD (d / 2) 0) else FE_im (H.neg_ms.getD (d / 2) 0))) ≤q Q.ofNat C_rev)) := by
  intro hq tw_sub
  have hf := checkHeaderCore_facts true H hH
  have htab_ok := hf.htab
  have hstrict := checkStrictInc_sound 0 H.tab.K H.neg_ms hf.hneg
  let C_rev_q : Q := Q.ofNat (8 * H.tab.K * H.tab.S * H.tab.N) * tw_sub
  obtain ⟨C_rev, hCrev⟩ := q_exists_nat_bound C_rev_q
  have hrev_bd : ∀ (m : Nat), m ≤ H.tab.K → ∀ (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hn : N0_tab H.tab ≤ n),
      let T := rangeSum π 0 n
      let B := T / (H.tab.S * H.tab.N)
      have hB : 0 < B := (N0_tab_props H.tab htab_ok n T hn (perm_total_eq n π hp)).1
      let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
      let FE_im := Q.sumRange (fun i => if π i % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 i)).im else Q.zero) n
      let FE_im_rev := Q.sumRange (fun i => if revPerm n π i % 2 = 0 then (zetaPhase zh (rangeSum (revPerm n π) 0 n) m (rangeSum (revPerm n π) 0 i)).im else Q.zero) n
      Q.abs (FE_im_rev + FE_im) ≤q Q.ofNat C_rev := by
    intro m hm n π hp hn T B hB zh FE_im FE_im_rev
    have hprops := N0_tab_props H.tab htab_ok n T hn (perm_total_eq n π hp)
    have hT_le := hprops.2.2.2.2.2
    have htwp := (checkTrigTable_sound H.tab htab_ok).2.2.1
    let t_half : Q := Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)
    have ht_nn : Q.zero ≤q t_half := by
      simp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]; omega
    have h1 := revPerm_FE_im_approx t_half ht_nn n m π
    have h2 : Q.ofNat (4 * m * T) * t_half ≤q C_rev_q := by
      have hm1 : 4 * m * T ≤ (8 * H.tab.K * H.tab.S * H.tab.N) * B := by
        have hT' : T ≤ 2 * H.tab.S * H.tab.N * B := hT_le
        have hm2 := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hm) hT'
        have e : 4 * H.tab.K * (2 * H.tab.S * H.tab.N * B) = (8 * H.tab.K * H.tab.S * H.tab.N) * B := by grind
        exact Nat.le_trans hm2 (Nat.le_of_eq e)
      have ha := Q.mul_le_mul_of_nonneg_right ht_nn (by simp only [Q.ofNat, Q.le]; omega : Q.ofNat (4 * m * T) ≤q Q.ofNat ((8 * H.tab.K * H.tab.S * H.tab.N) * B))
      have hb : Q.ofNat ((8 * H.tab.K * H.tab.S * H.tab.N) * B) * t_half ≈ C_rev_q := by
        simp only [C_rev_q, t_half, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.mul, Q.eq]
        have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
        push_cast; rw [hBn]; grind
      exact Q.le_of_le_of_eq ha hb
    exact Q.le_trans h1 (Q.le_trans h2 hCrev)
  -- Walk the root witnesses for FE (NO hfix!)
  have hgo : ∀ (ni : Nat) (ms : List Nat) (ws : List (RootWit53 × RootWit53 × RootWit53)),
      (∀ m ∈ ms, 0 < m ∧ m ≤ H.tab.K) →
      checkRoots53Go H H.natRows ni ms ws = true →
      ∃ N_r : Nat, ∃ hNra : N0_tab H.tab ≤ N_r, ∀ (n : Nat) (π : Nat → Nat)
        (hp : IsPerm n π) (hn : N_r ≤ n),
        let T := rangeSum π 0 n
        let B := T / (H.tab.S * H.tab.N)
        have hB : 0 < B := (N0_tab_props H.tab htab_ok n T (Nat.le_trans hNra hn) (perm_total_eq n π hp)).1
        let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
        let FE_re : Nat → Q := fun m => Q.sumRange (fun i => if π i % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 i)).re else Q.zero) n
        let FE_im : Nat → Q := fun m => Q.sumRange (fun i => if π i % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 i)).im else Q.zero) n
        ∀ k, k < ms.length →
          let dC := 2 * (ni + k)
          let dS := 2 * (ni + k) + 1
          let m := ms.getD k 0
          Q.ofNat n * qOfScaled (H.root_lo.getD dC 0) SB SB_pos ≤q FE_re m ∧
          FE_re m ≤q Q.ofNat n * qOfScaled (H.root_hi.getD dC 0) SB SB_pos ∧
          ((ni + k = 0 → H.root_lo.getD dS 0 = 0 ∧ 0 ≤ H.root_hi.getD dS 0) ∧
           (0 < ni + k → Q.ofNat n * qOfScaled (H.root_lo.getD dS 0) SB SB_pos ≤q FE_im m)) ∧
          FE_im m ≤q Q.ofNat n * qOfScaled (H.root_hi.getD dS 0) SB SB_pos := by
    intro ni ms ws
    induction ms generalizing ni ws with
    | nil =>
      intro _ h; cases ws with
      | nil => exact ⟨N0_tab H.tab, Nat.le_refl _, fun _ _ _ _ k hk => by simp at hk⟩
      | cons _ _ => simp [checkRoots53Go] at h
    | cons m ms ih =>
      intro hms h; cases ws with
      | nil => simp [checkRoots53Go] at h
      | cons w ws =>
        rcases w with ⟨w0, w1, w2⟩
        unfold checkRoots53Go at h; dsimp only at h
        have p4 := (Bool.and_eq_true _ _).mp h
        have p3 := (Bool.and_eq_true _ _).mp p4.1
        have p2 := (Bool.and_eq_true _ _).mp p3.1
        have p1 := (Bool.and_eq_true _ _).mp p2.1
        have hm_bd := hms m List.mem_cons_self
        obtain ⟨B0, hlt0, C0, h0⟩ := checkRootDir53_FE_sound H hH m 0 (by omega) hm_bd.2 (by omega) (H.root_hi.getD (2 * ni) 0) w0 p1.2
        obtain ⟨B1, hlt1, C1, h1⟩ := checkRootDir53_FE_sound H hH m 1 (by omega) hm_bd.2 (by omega) (-H.root_lo.getD (2 * ni) 0) w1 p2.2
        obtain ⟨B2, hlt2, C2, h2⟩ := checkRootDir53_FE_sound H hH m 2 (by omega) hm_bd.2 (by omega) (H.root_hi.getD (2 * ni + 1) 0) w2 p3.2
        obtain ⟨N0, hN0_1, hN0⟩ := strict_ineq_threshold B0 _ hlt0 C0
        obtain ⟨N1, hN1_1, hN1⟩ := strict_ineq_threshold B1 _ hlt1 C1
        obtain ⟨N2, hN2_1, hN2⟩ := strict_ineq_threshold B2 _ hlt2 (C2 + C_rev)
        obtain ⟨Nr, hNra, hr⟩ := ih (ni + 1) ws (fun x hx => hms x (List.mem_cons_of_mem m hx)) p4.2
        refine ⟨max (max (N0_tab H.tab) (max N0 N1)) (max N2 Nr), by omega, fun n π hp hn => ?_⟩
        intro T B hB zh FE_re FE_im k hk
        have hn0 : N0_tab H.tab ≤ n := by omega
        have hn_pos : 0 < n := by omega
        cases k with
        | zero =>
          simp only [Nat.add_zero, getD_cons_zero]
          have hdiv_n : ∀ (x bound : Q), Q.ofNat n * x ≤q Q.ofNat (n * n) * bound → x ≤q Q.ofNat n * bound := fun x bound hle => by
            have hR : Q.ofNat (n * n) * bound ≈ Q.ofNat n * (Q.ofNat n * bound) := by
              simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind
            exact Q.le_of_mul_le_mul_left_pos (c := Q.ofNat n) (by simp only [Q.ofNat]; omega) (Q.le_of_le_of_eq hle hR)
          have hc_hi : FE_re m ≤q Q.ofNat n * qOfScaled (H.root_hi.getD (2 * ni) 0) SB SB_pos := by
            have hb := h0 n π hp hn0; simp only [↓reduceIte] at hb
            exact hdiv_n _ _ (Q.le_trans hb (hN0 n (by omega)))
          have hc_lo : Q.ofNat n * qOfScaled (H.root_lo.getD (2 * ni) 0) SB SB_pos ≤q FE_re m := by
            have hb := h1 n π hp hn0; simp only [show (1 = 0) ↔ False by decide, ↓reduceIte] at hb
            have hneg := Q.neg_le_neg (hdiv_n _ _ (Q.le_trans hb (hN1 n (by omega))))
            have hL : -(Q.ofNat n * qOfScaled (-H.root_lo.getD (2 * ni) 0) SB SB_pos) ≈
                Q.ofNat n * qOfScaled (H.root_lo.getD (2 * ni) 0) SB SB_pos := by
              simp only [qOfScaled, Q.neg_def, Q.mul_def, Q.ofNat, Q.neg, Q.mul, Q.eq]; grind
            have hR : -(-FE_re m) ≈ FE_re m := by simp only [Q.neg_def, Q.neg, Q.eq]; grind
            exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq hneg hR)
          have hs_hi : FE_im m ≤q Q.ofNat n * qOfScaled (H.root_hi.getD (2 * ni + 1) 0) SB SB_pos := by
            have hb := h2 n π hp hn0; simp only [show (2 = 0) ↔ False by decide, show (2 = 1) ↔ False by decide, ↓reduceIte] at hb
            have hleC : Q.ofNat (C2 * n) ≤q Q.ofNat ((C2 + C_rev) * n) := by
              have := Nat.mul_le_mul_right n (Nat.le_add_right C2 C_rev); simp only [Q.ofNat, Q.le]; omega
            exact hdiv_n _ _ (Q.le_trans (Q.le_trans hb (Q.add_le_add (Q.le_refl _) hleC)) (hN2 n (by omega)))
          have hs_rev : -FE_im m ≤q Q.ofNat n * qOfScaled (H.root_hi.getD (2 * ni + 1) 0) SB SB_pos := by
            have hrev := h2 n (revPerm n π) (E34FK.isPerm_rev n π hp) hn0
            simp only [show (2 = 0) ↔ False by decide, show (2 = 1) ↔ False by decide, ↓reduceIte] at hrev
            have hTrev : rangeSum (revPerm n π) 0 n = T := rangeSum_rev_full π n
            have hrb := hrev_bd m hm_bd.2 n π hp hn0
            have hneg_le : -FE_im m ≤q
                Q.sumRange (fun i => if revPerm n π i % 2 = 0 then (zetaPhase zh (rangeSum (revPerm n π) 0 n) m (rangeSum (revPerm n π) 0 i)).im else Q.zero) n + Q.ofNat C_rev := by
              -- -(FE_im_rev + FE_im) ≤ C_rev ⇒ -FE_im ≤ FE_im_rev + C_rev
              have h2' := Q.le_trans (Q.le_abs_self _) (Q.le_of_eq_of_le (Q.abs_neg _) hrb)
              have h3' := Q.add_le_add (Q.le_refl (Q.sumRange (fun i => if revPerm n π i % 2 = 0 then (zetaPhase zh (rangeSum (revPerm n π) 0 n) m (rangeSum (revPerm n π) 0 i)).im else Q.zero) n)) h2'
              have hL : Q.sumRange (fun i => if revPerm n π i % 2 = 0 then (zetaPhase zh (rangeSum (revPerm n π) 0 n) m (rangeSum (revPerm n π) 0 i)).im else Q.zero) n +
                  -(Q.sumRange (fun i => if revPerm n π i % 2 = 0 then (zetaPhase zh (rangeSum (revPerm n π) 0 n) m (rangeSum (revPerm n π) 0 i)).im else Q.zero) n + FE_im m) ≈ -FE_im m := by
                simp only [Q.add_def, Q.neg_def, Q.add, Q.neg, Q.eq]; grind
              exact Q.le_of_eq_of_le hL.symm h3'
            have hmul := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hneg_le
            have hrev' : Q.ofNat n * Q.sumRange (fun i => if revPerm n π i % 2 = 0 then (zetaPhase zh (rangeSum (revPerm n π) 0 n) m (rangeSum (revPerm n π) 0 i)).im else Q.zero) n ≤q
                Q.ofNat (n * n) * B2 + Q.ofNat (C2 * n) := by
              simpa only [hTrev] using hrev
            have htot : Q.ofNat n * (-FE_im m) ≤q Q.ofNat (n * n) * B2 + Q.ofNat ((C2 + C_rev) * n) := by
              have hsp : Q.ofNat n * (Q.sumRange (fun i => if revPerm n π i % 2 = 0 then (zetaPhase zh (rangeSum (revPerm n π) 0 n) m (rangeSum (revPerm n π) 0 i)).im else Q.zero) n + Q.ofNat C_rev) ≈
                  Q.ofNat n * Q.sumRange (fun i => if revPerm n π i % 2 = 0 then (zetaPhase zh (rangeSum (revPerm n π) 0 n) m (rangeSum (revPerm n π) 0 i)).im else Q.zero) n + Q.ofNat (C_rev * n) := by
                refine Q.eq_trans (Q.left_distrib _ _ _) (Q.add_eq_add (Q.eq_refl _) ?_)
                simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind
              have hcomb := Q.le_trans (Q.le_of_le_of_eq hmul hsp) (Q.add_le_add hrev' (Q.le_refl _))
              have hre : (Q.ofNat (n * n) * B2 + Q.ofNat (C2 * n)) + Q.ofNat (C_rev * n) ≈
                  Q.ofNat (n * n) * B2 + Q.ofNat ((C2 + C_rev) * n) := by
                refine Q.eq_trans (Q.add_assoc _ _ _) (Q.add_eq_add (Q.eq_refl _) ?_)
                simp only [Q.add_def, Q.ofNat, Q.add, Q.eq]; push_cast; grind
              exact Q.le_of_le_of_eq hcomb hre
            exact hdiv_n _ _ (Q.le_trans htot (hN2 n (by omega)))
          refine ⟨hc_lo, hc_hi, ⟨?_, ?_⟩, hs_hi⟩
          · intro hni0; subst hni0
            have hsym := p1.1; simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hsym
            -- Also 0 ≤ H.root_hi[1] follows from FE_im m ≤ n * hi and -FE_im m ≤ n * hi ⇒ 0 ≤ 2 * n * hi!
            have hsum_hi := Q.add_le_add hs_hi hs_rev
            have h0le : Q.zero ≤q Q.ofNat n * qOfScaled (H.root_hi.getD 1 0) SB SB_pos + Q.ofNat n * qOfScaled (H.root_hi.getD 1 0) SB SB_pos :=
              Q.le_of_eq_of_le (by simp only [Q.add_def, Q.neg_def, Q.zero, Q.ofInt, Q.add, Q.neg, Q.eq]; grind) hsum_hi
            have hhi_nn : 0 ≤ H.root_hi.getD 1 0 := by
              simp only [qOfScaled, Q.add_def, Q.mul_def, Q.zero, Q.ofInt, Q.ofNat, Q.add, Q.mul, Q.le] at h0le
              push_cast at h0le
              have hn_i : (0 : Int) < (n : Int) := by omega
              have hsb : (0 : Int) < (SB : Int) := by decide
              exact Classical.byContradiction fun hlt => by
                have hneg : H.root_hi.getD 1 0 < 0 := by omega
                have h1 : (n : Int) * H.root_hi.getD 1 0 < 0 := Int.mul_neg_of_pos_of_neg hn_i hneg
                have h2 : (n : Int) * H.root_hi.getD 1 0 * (SB : Int) < 0 := Int.mul_neg_of_neg_of_pos h1 hsb
                grind
            exact ⟨hsym, hhi_nn⟩
          · intro hnip
            have hsym := p1.1
            have hne0 : (ni == 0) = false := beq_false_of_ne (by omega)
            simp only [hne0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hsym
            rw [hsym]
            have hn' := Q.neg_le_neg hs_rev
            have hL : -(Q.ofNat n * qOfScaled (H.root_hi.getD (2 * ni + 1) 0) SB SB_pos) ≈
                Q.ofNat n * qOfScaled (-H.root_hi.getD (2 * ni + 1) 0) SB SB_pos := by
              simp only [qOfScaled, Q.neg_def, Q.mul_def, Q.ofNat, Q.neg, Q.mul, Q.eq]; grind
            have hR : -(-FE_im m) ≈ FE_im m := by simp only [Q.neg_def, Q.neg, Q.eq]; grind
            exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq hn' hR)
        | succ k' =>
          have hsub := hr n π hp (by omega) k' (by simp at hk; omega)
          simpa only [show ni + 1 + k' = ni + (k' + 1) by omega, getD_cons_succ] using hsub
  obtain ⟨N_root, hNr, hall⟩ := hgo 0 H.neg_ms wits hstrict.1 hR
  refine ⟨C_rev, N_root, hNr, hrev_bd, fun n π hp hn => ?_⟩
  intro T B hB zh FE_re FE_im FE_box hge0
  constructor
  · intro d hd
    have hlo_len := hf.hlo_len
    have hdiv : d / 2 < H.neg_ms.length := by omega
    have hrow := hall n π hp hn (d / 2) hdiv
    simp only [Nat.zero_add] at hrow
    by_cases hd1 : d = 1
    · subst hd1
      have h0div : 1 / 2 = 0 := rfl
      rw [h0div] at hrow
      have hlo0 : H.root_lo.getD 1 0 = 0 := (hrow.2.2.1.1 rfl).1
      have hhi_nn : 0 ≤ H.root_hi.getD 1 0 := (hrow.2.2.1.1 rfl).2
      dsimp only [FE_box]; simp only [↓reduceIte]
      rw [hlo0]
      have hz : Q.ofNat n * qOfScaled 0 SB SB_pos ≈ Q.zero := by
        simp only [qOfScaled, Q.mul_def, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.eq]; grind
      by_cases hpos : Q.zero ≤q FE_im (H.neg_ms.getD 0 0)
      · simp only [hpos, ↓reduceIte]
        exact ⟨Q.le_of_eq_of_le hz hpos, hrow.2.2.2⟩
      · simp only [hpos, ↓reduceIte]
        have hhi_q : Q.zero ≤q Q.ofNat n * qOfScaled (H.root_hi.getD 1 0) SB SB_pos :=
          Q.le_of_eq_of_le (Q.mul_zero _).symm
            (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega)
              (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega))
        exact ⟨Q.le_of_eq hz, hhi_q⟩
    · dsimp only [FE_box]; simp only [hd1, ↓reduceIte]
      rcases Nat.mod_two_eq_zero_or_one d with hmod | hmod
      · have hd_eq : 2 * (d / 2) = d := by omega
        simp only [hmod, ↓reduceIte]; rw [hd_eq] at hrow
        exact ⟨hrow.1, hrow.2.1⟩
      · have hd_eq : 2 * (d / 2) + 1 = d := by omega
        have hpos_div : 0 < d / 2 := by omega
        simp only [hmod, show (1 = 0) ↔ False by decide, ↓reduceIte]; rw [hd_eq] at hrow
        exact ⟨hrow.2.2.1.2 hpos_div, hrow.2.2.2⟩
  · intro d
    by_cases hd1 : d = 1
    · subst hd1
      dsimp only [FE_box]; simp only [show (1 % 2 = 0) ↔ False by decide, ↓reduceIte]
      have h0div : 1 / 2 = 0 := rfl; rw [h0div]
      by_cases hne : 0 < H.neg_ms.length
      · have hge := hge0 hne
        by_cases hpos : Q.zero ≤q FE_im (H.neg_ms.getD 0 0)
        · simp only [hpos, ↓reduceIte]
          exact Q.le_of_eq_of_le (Q.eq_trans (Q.abs_eq_of_eq (Q.sub_self _))
              (by simp only [Q.abs, Q.zero, Q.ofInt, Q.eq]; decide : Q.abs Q.zero ≈ Q.zero))
            (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega)
        · simp only [hpos, ↓reduceIte]
          have hle0 : FE_im (H.neg_ms.getD 0 0) ≤q Q.zero := (Q.le_total _ _).resolve_left hpos
          have h1 : Q.zero - FE_im (H.neg_ms.getD 0 0) ≈ -FE_im (H.neg_ms.getD 0 0) := by
            simp only [Q.sub_def, Q.neg_def, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg, Q.eq]; grind
          have h2 : Q.zero ≤q -FE_im (H.neg_ms.getD 0 0) :=
            Q.le_of_eq_of_le (by simp only [Q.neg_def, Q.zero, Q.ofInt, Q.neg, Q.eq]; decide) (Q.neg_le_neg hle0)
          have h3 : -FE_im (H.neg_ms.getD 0 0) ≤q Q.ofNat C_rev := by
            have := Q.neg_le_neg hge
            exact Q.le_of_le_of_eq this (by simp only [Q.neg_def, Q.neg, Q.eq]; grind)
          exact Q.le_of_eq_of_le (Q.eq_trans (Q.abs_eq_of_eq h1) (Q.abs_of_nonneg h2)) h3
      · have hm0 : H.neg_ms.getD 0 0 = 0 := by
          cases hms : H.neg_ms with | nil => rfl | cons _ _ => simp [hms] at hne
        rw [hm0]
        have hfe0 : FE_im 0 ≈ Q.zero := by
          refine Q.eq_trans (Q.sumRange_eq _ (fun _ => Q.zero) n fun i _ => ?_)
            (Q.eq_trans (Q.sumRange_const Q.zero n) (Q.mul_zero _))
          split
          · unfold zetaPhase; simp only [Int.ofNat_zero, Int.zero_mul, zpow, pow, QC.one]; exact Q.eq_refl _
          · exact Q.eq_refl _
        by_cases hpos : Q.zero ≤q FE_im 0
        · simp only [hpos, ↓reduceIte]
          exact Q.le_of_eq_of_le (Q.eq_trans (Q.abs_eq_of_eq (Q.sub_self _))
              (by simp only [Q.abs, Q.zero, Q.ofInt, Q.eq]; decide : Q.abs Q.zero ≈ Q.zero))
            (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega)
        · simp only [hpos, ↓reduceIte]
          exact Q.le_of_eq_of_le (Q.eq_trans (Q.abs_eq_of_eq (Q.eq_trans (Q.sub_eq_sub (Q.eq_refl _) hfe0) (Q.sub_self _)))
              (by simp only [Q.abs, Q.zero, Q.ofInt, Q.eq]; decide : Q.abs Q.zero ≈ Q.zero))
            (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega)
    · dsimp only [FE_box]; simp only [hd1, ↓reduceIte]
      exact Q.le_of_eq_of_le (Q.eq_trans (Q.abs_eq_of_eq (Q.sub_self _))
          (by simp only [Q.abs, Q.zero, Q.ofInt, Q.eq]; decide : Q.abs Q.zero ≈ Q.zero))
        (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega)

/-- Generalized `kernel_to_fourier_53` for near-`5:3` permutations (`500 * parityDefect n c π ≤ n`). -/
theorem kernel_to_fourier_53_defect (H : CertHeader) (hH : checkHeader53 H = true) :
    let hq : 0 < H.tab.tw_q := checkHeaderCore_twq true H hH
    let hden : 0 < H.a_den := checkHeaderCore_den true H hH
    let tw_sub : Q := ⟨(H.tab.tw_p : Int), H.tab.tw_q, hq⟩
    let am0Q : Q := qOfScaled (H.am_nums.getD 0 0) H.a_den hden
    ∃ C_ker : Nat, ∀ (n c : Nat) (π : Nat → Nat) (hp : IsPerm n π), c < 2 →
      500 * parityDefect n c π ≤ n → ∀ (hn : N0_tab H.tab ≤ n),
      let T := rangeSum π 0 n
      let B := T / (H.tab.S * H.tab.N)
      have hB : 0 < B := (N0_tab_props H.tab (checkHeaderCore_tab true H hH) n T hn (perm_total_eq n π hp)).1
      let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
      let Gp_re : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
      let Gp_im : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
      let Gm_re : Nat → Q := fun m => Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
      let Gm_im : Nat → Q := fun m => Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
      Q.ofNat (distinctSumCount n π) ≤q
        Q.ofNat (n * n) * (qOfScaled H.baseSF SF SF_pos + Q.divPos am0Q (Q.ofInt 500) (by decide)) +
        Q.sumRange (fun i =>
          -(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1)) +
          -(Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1))) H.tab.K +
        Q.ofNat (C_ker * n) := by
  intro hq hden tw_sub am0Q
  have hf := checkHeaderCore_facts true H hH
  have htab_ok := hf.htab
  have hap_len := hf.hap_len
  have hker_ok := hf.hker
  have hint_ok := hf.hint
  have ham0 : 0 ≤ H.am_nums.getD 0 0 := by have h := hf.ham0; simp only [↓reduceIte, decide_eq_true_eq] at h; exact h
  have hbase := hf.hbase
  have htab := checkTrigTable_sound H.tab htab_ok
  have htwp : 0 < H.tab.tw_p := htab.2.2.1
  have hker := checkKernelCerts_sound H.a_den hden H.ap_nums H.am_nums H.bcE0 H.bcE1 H.bcO0 H.bcO1 hker_ok
  have hint := checkIntegTermsGo_sound H.tab htab_ok H.a_den hden H.ap_nums 0 H.integTermsSF hint_ok
  let per_mode_C : Nat → Q := fun i =>
    let m := i + 1
    let wN_im := ((H.tab.wN_chains.getD i []).getD H.tab.kN (0, 0)).2
    let den_m : Q := Q.ofNat (8 * m * H.tab.S * H.tab.N) * tw_sub
    have hdm_pos : 0 < den_m.p := by
      simp only [den_m, tw_sub, Q.mul_def, Q.ofNat, Q.mul]
      have h1 : 0 < 8 * m * H.tab.S * H.tab.N :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (two_pow_pos H.tab.kS)) (two_pow_pos H.tab.kN)
      exact Int.mul_pos (by exact_mod_cast h1) (by exact_mod_cast htwp)
    let δ_int_m : Q := Q.divPos
      (qOfScaled (H.tab.errWN m : Int) SC SC_pos + Q.ofNat (4 * m * H.tab.N * H.tab.S) * (tw_sub * (tw_sub * tw_sub)))
      den_m hdm_pos
    let C_int_m : Q := Q.ofNat (H.tab.S * H.tab.N + 4) + δ_int_m +
      Q.abs (qOfScaled wN_im SC SC_pos) * Q.divPos (Q.ofNat (1 + 2 * H.tab.S * H.tab.N)) den_m hdm_pos
    Q.abs (qOfScaled (H.ap_nums.getD m 0) H.a_den hden) * (C_int_m + Q.one) +
    Q.abs (qOfScaled (H.am_nums.getD m 0) H.a_den hden) * Q.ofInt 3
  let C_int_sum : Q := Q.sumRange per_mode_C H.tab.K
  let C_q : Q := Q.one + Q.ofInt 4 * Q.abs am0Q + C_int_sum
  obtain ⟨C_ker, hCker⟩ := q_exists_nat_bound C_q
  refine ⟨C_ker, fun n c π hp hc hdef hn => ?_⟩
  intro T B hB zh Gp_re Gp_im Gm_re Gm_im
  have h2T := perm_total_eq n π hp
  have hprops := N0_tab_props H.tab htab_ok n T hn h2T
  obtain ⟨_, hB_lo, hB_hi, hsmall, _, _⟩ := hprops
  have hn_pos : 0 < n := by unfold N0_tab at hn; omega
  have hn10 : 10 ≤ n := by
    unfold N0_tab at hn
    have h1 : 1 ≤ H.tab.S := two_pow_pos H.tab.kS
    have h2 : 1 ≤ H.tab.N := two_pow_pos H.tab.kN
    have h3 : 1 ≤ H.tab.K := htab.1
    have h4 : 1 ≤ H.tab.tw_p := htab.2.2.1
    have h5 : 2 ≤ 2 * H.tab.S * H.tab.N := by have := Nat.mul_le_mul (by omega : 2 ≤ 2 * H.tab.S) h2; omega
    have h6 : 21 ≤ 20 * H.tab.K * H.tab.tw_p + 1 := by have := Nat.mul_le_mul (by omega : 20 ≤ 20 * H.tab.K) h4; omega
    have h7 := Nat.mul_le_mul h5 h6
    omega
  let t_half : Q := Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)
  have ht_nn : Q.zero ≤q t_half := by
    simp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]; omega
  have hu_zh : normSq zh ≈ Q.one := normSq_psi _
  have hu_zn : normSq (zh * zh) ≈ Q.one :=
    Q.eq_trans (normSq_mul zh zh) (Q.eq_trans (Q.mul_eq_mul hu_zh hu_zh) (Q.one_mul _))
  let Λ : Nat → Q := parityKernel H.a_den hden H.ap_nums H.am_nums (zh * zh)
  have hΛ_bd := hker.2 (zh * zh) hu_zn
  have hind := indicator_to_kernel_bound n π hp Λ (fun s _ _ => (hΛ_bd s).1) (fun s _ _ => (hΛ_bd s).2)
  have hΛ_eq : ∀ s, Λ s ≈ Q.sumRange (fun m =>
      qOfScaled (H.ap_nums.getD m 0) H.a_den hden * (pow (zh * zh) (m * s)).re +
      qOfScaled (H.am_nums.getD m 0) H.a_den hden * (paritySign s * (pow (zh * zh) (m * s)).re)) (H.tab.K + 1) := by
    intro s
    have hsp := parityKernel_eq_split H.a_den hden H.ap_nums H.am_nums hker.1 (zh * zh) s
    rw [hap_len] at hsp
    have hmul_ps := (Q.sumRange_mul_left (paritySign s)
      (fun m => Q.divPos (Q.ofInt (H.am_nums.getD m 0)) (Q.ofNat H.a_den) (by simp only [Q.ofNat]; omega) *
        (pow (zh * zh) (m * s)).re) (H.tab.K + 1)).symm
    have hcomb := Q.sumRange_add
      (fun m => Q.divPos (Q.ofInt (H.ap_nums.getD m 0)) (Q.ofNat H.a_den) (by simp only [Q.ofNat]; omega) * (pow (zh * zh) (m * s)).re)
      (fun m => paritySign s * (Q.divPos (Q.ofInt (H.am_nums.getD m 0)) (Q.ofNat H.a_den) (by simp only [Q.ofNat]; omega) * (pow (zh * zh) (m * s)).re))
      (H.tab.K + 1)
    refine Q.eq_trans hsp (Q.eq_trans (Q.add_eq_add (Q.eq_refl _) hmul_ps) (Q.eq_trans hcomb.symm ?_))
    apply Q.sumRange_eq; intro m _
    have hdiv : ∀ v : Int, Q.divPos (Q.ofInt v) (Q.ofNat H.a_den) (by simp only [Q.ofNat]; omega) ≈ qOfScaled v H.a_den hden := fun v => by
      simp only [qOfScaled, Q.divPos, Q.invPos, Q.ofInt, Q.ofNat, Q.mul, Q.eq]
      have ha_nat : ((H.a_den : Int).toNat : Int) = (H.a_den : Int) := Int.toNat_of_nonneg (by omega)
      push_cast; rw [ha_nat]; grind
    have h1 := Q.mul_eq_mul (hdiv (H.ap_nums.getD m 0)) (Q.eq_refl ((pow (zh * zh) (m * s)).re))
    have h2 : paritySign s * (Q.divPos (Q.ofInt (H.am_nums.getD m 0)) (Q.ofNat H.a_den) (by simp only [Q.ofNat]; omega) * (pow (zh * zh) (m * s)).re) ≈
        qOfScaled (H.am_nums.getD m 0) H.a_den hden * (paritySign s * (pow (zh * zh) (m * s)).re) := by
      have ha := Q.mul_eq_mul (Q.eq_refl (paritySign s)) (Q.mul_eq_mul (hdiv (H.am_nums.getD m 0)) (Q.eq_refl ((pow (zh * zh) (m * s)).re)))
      refine Q.eq_trans ha ?_; simp only [Q.mul_def, Q.mul, Q.eq]; grind
    exact Q.add_eq_add h1 h2
  have hsingle : Q.sumRange (fun s => Λ (s + 1)) T ≈
      (qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * Q.ofNat T +
       am0Q * Q.sumRange (fun s => paritySign (s + 1)) T) +
      Q.sumRange (fun i =>
        qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (sumPow (pow (zh * zh) (i + 1)) T).re +
        qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden * (sumAltPow (pow (zh * zh) (i + 1)) T).re) H.tab.K := by
    have h1 := Q.sumRange_eq (fun s => Λ (s + 1)) _ T (fun s _ => hΛ_eq (s + 1))
    have h2 := Q.sumRange_swap (fun s m =>
      qOfScaled (H.ap_nums.getD m 0) H.a_den hden * (pow (zh * zh) (m * (s + 1))).re +
      qOfScaled (H.am_nums.getD m 0) H.a_den hden * (paritySign (s + 1) * (pow (zh * zh) (m * (s + 1))).re)) T (H.tab.K + 1)
    have hm0 : Q.sumRange (fun s =>
          qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * (pow (zh * zh) (0 * (s + 1))).re +
          am0Q * (paritySign (s + 1) * (pow (zh * zh) (0 * (s + 1))).re)) T ≈
        qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * Q.ofNat T +
        am0Q * Q.sumRange (fun s => paritySign (s + 1)) T := by
      have ha := Q.sumRange_add
        (fun s => qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * (pow (zh * zh) (0 * (s + 1))).re)
        (fun s => am0Q * (paritySign (s + 1) * (pow (zh * zh) (0 * (s + 1))).re)) T
      have hb : Q.sumRange (fun s => qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * (pow (zh * zh) (0 * (s + 1))).re) T ≈
          qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * Q.ofNat T :=
        Q.eq_trans (Q.sumRange_eq _ (fun _ => qOfScaled (H.ap_nums.getD 0 0) H.a_den hden) T (fun _ _ => by simp only [Nat.zero_mul, pow, QC.one]; exact Q.mul_one _))
          (Q.eq_trans (Q.sumRange_const _ T) (Q.mul_comm _ _))
      have hc : Q.sumRange (fun s => am0Q * (paritySign (s + 1) * (pow (zh * zh) (0 * (s + 1))).re)) T ≈
          am0Q * Q.sumRange (fun s => paritySign (s + 1)) T :=
        Q.eq_trans (Q.sumRange_eq _ (fun s => am0Q * paritySign (s + 1)) T
          (fun _ _ => by simp only [Nat.zero_mul, pow, QC.one]; exact Q.mul_eq_mul (Q.eq_refl _) (Q.mul_one _)))
          (Q.sumRange_mul_left _ _ T)
      exact Q.eq_trans ha (Q.add_eq_add hb hc)
    have hrest : Q.sumRange (fun i => Q.sumRange (fun s =>
          qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (pow (zh * zh) ((i + 1) * (s + 1))).re +
          qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden * (paritySign (s + 1) * (pow (zh * zh) ((i + 1) * (s + 1))).re)) T) H.tab.K ≈
        Q.sumRange (fun i =>
          qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (sumPow (pow (zh * zh) (i + 1)) T).re +
          qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden * (sumAltPow (pow (zh * zh) (i + 1)) T).re) H.tab.K := by
      apply Q.sumRange_eq; intro i _
      have ha := Q.sumRange_add
        (fun s => qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (pow (zh * zh) ((i + 1) * (s + 1))).re)
        (fun s => qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden * (paritySign (s + 1) * (pow (zh * zh) ((i + 1) * (s + 1))).re)) T
      have hb := Q.eq_trans (Q.sumRange_mul_left _ _ T) (Q.mul_eq_mul (Q.eq_refl (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden)) (sumRange_pow_re_eq_sumPow (zh * zh) (i + 1) T))
      have hc := Q.eq_trans (Q.sumRange_mul_left _ _ T) (Q.mul_eq_mul (Q.eq_refl (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden)) (sumRange_alt_pow_re_eq_sumAltPow (zh * zh) (i + 1) T))
      exact Q.eq_trans ha (Q.add_eq_add hb hc)
    exact Q.eq_trans h1 (Q.eq_trans h2 (Q.eq_trans (Q.sumRange_shift _ H.tab.K) (Q.add_eq_add hm0 hrest)))
  let σ : Nat → Q := fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j)
  have hσ_sq : ∀ j, σ j * σ j ≈ Q.one := fun j => by
    dsimp [σ]
    have h1 : (paritySign (1 - c) * paritySign (rangeSum π 0 j)) * (paritySign (1 - c) * paritySign (rangeSum π 0 j)) ≈
        (paritySign (1 - c) * paritySign (1 - c)) * (paritySign (rangeSum π 0 j) * paritySign (rangeSum π 0 j)) := by
      simp only [Q.mul_def, Q.mul, Q.eq]; grind
    have hps2 : ∀ k, paritySign k * paritySign k ≈ Q.one := fun k => by
      unfold paritySign; rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
        simp only [hk, ↓reduceIte, show 1 = 0 ↔ False by decide] <;>
        (simp only [Q.mul_def, Q.neg_def, Q.one, Q.ofInt, Q.mul, Q.neg, Q.eq]; decide)
    exact Q.eq_trans h1 (Q.eq_trans (Q.mul_eq_mul (hps2 _) (hps2 _)) (Q.one_mul _))
  have hσ_pair : ∀ i d, σ i * σ (i + d + 1) ≈ paritySign (rangeSum π 0 (i + d + 1) - rangeSum π 0 i) := fun i d => by
    dsimp [σ]
    have h1 : (paritySign (1 - c) * paritySign (rangeSum π 0 i)) * (paritySign (1 - c) * paritySign (rangeSum π 0 (i + d + 1))) ≈
        (paritySign (1 - c) * paritySign (1 - c)) * (paritySign (rangeSum π 0 i) * paritySign (rangeSum π 0 (i + d + 1))) := by
      simp only [Q.mul_def, Q.mul, Q.eq]; grind
    have hps2 : paritySign (1 - c) * paritySign (1 - c) ≈ Q.one := by
      unfold paritySign; rcases Nat.mod_two_eq_zero_or_one (1 - c) with hk | hk <;>
        simp only [hk, ↓reduceIte, show 1 = 0 ↔ False by decide] <;>
        (simp only [Q.mul_def, Q.neg_def, Q.one, Q.ofInt, Q.mul, Q.neg, Q.eq]; decide)
    have hsub := paritySign_sub (rangeSum π 0 i) (rangeSum π 0 (i + d + 1)) (rangeSum_mono π 0 i (i + d + 1) (by omega))
    exact Q.eq_trans h1 (Q.eq_trans (Q.mul_eq_mul hps2 hsub) (Q.one_mul _))
  let G0_m : Q := Q.sumRange (fun j => σ j) (n + 1)
  have hpair : pairSumQ n (rangeSum π 0) Λ ≈
      (qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * Q.ofNat T +
       Q.divPos am0Q (Q.ofInt 2) (by decide) * (G0_m * G0_m - Q.ofNat (n + 1))) +
      Q.sumRange (fun i =>
        Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
          (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1)) +
        Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
          (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1) - Q.ofNat (n + 1))) H.tab.K := by
    have hfactor_mode : ∀ (m : Nat) (wt : Nat → Q),
        (∀ j, wt j * wt j ≈ Q.one) →
        Q.ofInt 2 * Q.sumRange (fun i0 => Q.sumRange (fun d =>
          wt i0 * wt (i0 + d + 1) * (pow (zh * zh) (m * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re) (n - i0)) n ≈
        Q.sumRange (fun j => wt j * (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1) *
        Q.sumRange (fun j => wt j * (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1) +
        Q.sumRange (fun j => wt j * (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1) *
        Q.sumRange (fun j => wt j * (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1) - Q.ofNat (n + 1) := by
      intro m wt hwt
      have hf := (fourier_pair_factor zh hu_zh T m (rangeSum π 0) (rangeSum_mono π 0) wt n).2
      have hdiag : Q.sumRange (fun j => wt j * wt j) (n + 1) ≈ Q.ofNat (n + 1) :=
        Q.eq_trans (Q.sumRange_eq _ (fun _ => Q.one) (n + 1) (fun j _ => hwt j))
          (Q.eq_trans (Q.sumRange_const Q.one (n + 1)) (Q.mul_one _))
      exact Q.eq_trans hf (Q.sub_eq_sub (Q.eq_refl _) hdiag)
    unfold pairSumQ
    have h1 : Q.sumRange (fun i0 => Q.sumRange (fun d => Λ (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0)) (n - i0)) n ≈
        Q.sumRange (fun m =>
          qOfScaled (H.ap_nums.getD m 0) H.a_den hden *
            pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) (m * s)).re) +
          qOfScaled (H.am_nums.getD m 0) H.a_den hden *
            pairSumQ n (rangeSum π 0) (fun s => paritySign s * (pow (zh * zh) (m * s)).re)) (H.tab.K + 1) := by
      have ha : Q.sumRange (fun i0 => Q.sumRange (fun d => Λ (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0)) (n - i0)) n ≈
          Q.sumRange (fun i0 => Q.sumRange (fun m => Q.sumRange (fun d =>
            qOfScaled (H.ap_nums.getD m 0) H.a_den hden * (pow (zh * zh) (m * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re +
            qOfScaled (H.am_nums.getD m 0) H.a_den hden * (paritySign (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0) *
              (pow (zh * zh) (m * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re)) (n - i0)) (H.tab.K + 1)) n := by
        apply Q.sumRange_eq; intro i0 _
        exact Q.eq_trans (Q.sumRange_eq _ _ (n - i0) (fun d _ => hΛ_eq _)) (Q.sumRange_swap _ (n - i0) (H.tab.K + 1))
      have hb := Q.sumRange_swap (fun i0 m => Q.sumRange (fun d =>
        qOfScaled (H.ap_nums.getD m 0) H.a_den hden * (pow (zh * zh) (m * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re +
        qOfScaled (H.am_nums.getD m 0) H.a_den hden * (paritySign (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0) *
          (pow (zh * zh) (m * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re)) (n - i0)) n (H.tab.K + 1)
      refine Q.eq_trans ha (Q.eq_trans hb (Q.sumRange_eq _ _ (H.tab.K + 1) fun m _ => ?_))
      have hsp1 := Q.sumRange_eq
        (fun i0 => Q.sumRange (fun d =>
          qOfScaled (H.ap_nums.getD m 0) H.a_den hden * (pow (zh * zh) (m * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re +
          qOfScaled (H.am_nums.getD m 0) H.a_den hden * (paritySign (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0) *
            (pow (zh * zh) (m * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re)) (n - i0))
        (fun i0 =>
          qOfScaled (H.ap_nums.getD m 0) H.a_den hden * Q.sumRange (fun d => (pow (zh * zh) (m * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re) (n - i0) +
          qOfScaled (H.am_nums.getD m 0) H.a_den hden * Q.sumRange (fun d => paritySign (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0) *
            (pow (zh * zh) (m * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re) (n - i0))
        n (fun i0 _ => Q.eq_trans (Q.sumRange_add _ _ (n - i0))
          (Q.add_eq_add (Q.sumRange_mul_left _ _ (n - i0)) (Q.sumRange_mul_left _ _ (n - i0))))
      exact Q.eq_trans hsp1 (Q.eq_trans (Q.sumRange_add _ _ n)
        (Q.add_eq_add (Q.sumRange_mul_left _ _ n) (Q.sumRange_mul_left _ _ n)))
    have hsh := Q.sumRange_shift (fun m =>
      qOfScaled (H.ap_nums.getD m 0) H.a_den hden * pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) (m * s)).re) +
      qOfScaled (H.am_nums.getD m 0) H.a_den hden * pairSumQ n (rangeSum π 0) (fun s => paritySign s * (pow (zh * zh) (m * s)).re)) H.tab.K
    have hm0 : qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) (0 * s)).re) +
        am0Q * pairSumQ n (rangeSum π 0) (fun s => paritySign s * (pow (zh * zh) (0 * s)).re) ≈
        qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * Q.ofNat T +
        Q.divPos am0Q (Q.ofInt 2) (by decide) * (G0_m * G0_m - Q.ofNat (n + 1)) := by
      have hp0 : pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) (0 * s)).re) ≈ Q.ofNat T := by
        refine Q.eq_trans ?_ (pairSumQ_const_one n T (rangeSum π 0) h2T)
        unfold pairSumQ; apply Q.sumRange_eq; intro i0 _; apply Q.sumRange_eq; intro d _
        simp only [Nat.zero_mul, pow, QC.one]; exact Q.eq_refl _
      have hm0' : am0Q * pairSumQ n (rangeSum π 0) (fun s => paritySign s * (pow (zh * zh) (0 * s)).re) ≈
          Q.divPos am0Q (Q.ofInt 2) (by decide) * (G0_m * G0_m - Q.ofNat (n + 1)) := by
        have hps : pairSumQ n (rangeSum π 0) (fun s => paritySign s * (pow (zh * zh) (0 * s)).re) ≈
            Q.sumRange (fun i0 => Q.sumRange (fun d =>
              σ i0 * σ (i0 + d + 1) * (pow (zh * zh) (0 * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re) (n - i0)) n := by
          unfold pairSumQ; apply Q.sumRange_eq; intro i0 _; apply Q.sumRange_eq; intro d _
          exact Q.mul_eq_mul (hσ_pair i0 d).symm (Q.eq_refl _)
        have hf0 := hfactor_mode 0 σ hσ_sq
        have hre0 : Q.sumRange (fun j => σ j * (zetaPhase zh T 0 (rangeSum π 0 j)).re) (n + 1) ≈ G0_m :=
          Q.sumRange_eq _ _ (n + 1) (fun j _ => by unfold zetaPhase; simp only [Int.ofNat_zero, Int.zero_mul, zpow, pow, QC.one]; exact Q.mul_one _)
        have him0 : Q.sumRange (fun j => σ j * (zetaPhase zh T 0 (rangeSum π 0 j)).im) (n + 1) ≈ Q.zero :=
          Q.eq_trans (Q.sumRange_eq _ (fun _ => Q.zero) (n + 1) (fun j _ => by
            unfold zetaPhase; simp only [Int.ofNat_zero, Int.zero_mul, zpow, pow, QC.one]; exact Q.mul_zero _))
            (Q.eq_trans (Q.sumRange_const Q.zero (n + 1)) (Q.mul_zero _))
        have h2m : Q.ofInt 2 * pairSumQ n (rangeSum π 0) (fun s => paritySign s * (pow (zh * zh) (0 * s)).re) ≈
            G0_m * G0_m - Q.ofNat (n + 1) := by
          refine Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) hps) (Q.eq_trans hf0 (Q.sub_eq_sub ?_ (Q.eq_refl _)))
          exact Q.eq_trans (Q.add_eq_add (Q.mul_eq_mul hre0 hre0) (Q.eq_trans (Q.mul_eq_mul him0 him0) (Q.zero_mul _))) (Q.add_zero _)
        have ha2 : am0Q ≈ Q.divPos am0Q (Q.ofInt 2) (by decide) * Q.ofInt 2 := by
          simp only [Q.divPos, Q.invPos, Q.mul_def, Q.ofInt, Q.mul, Q.eq]
          have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; grind
        exact Q.eq_trans (Q.mul_eq_mul ha2 (Q.eq_refl _)) (Q.eq_trans (Q.mul_assoc _ _ _) (Q.mul_eq_mul (Q.eq_refl _) h2m))
      exact Q.add_eq_add (Q.mul_eq_mul (Q.eq_refl _) hp0) hm0'
    have hrest : Q.sumRange (fun i =>
          qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) ((i + 1) * s)).re) +
          qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden * pairSumQ n (rangeSum π 0) (fun s => paritySign s * (pow (zh * zh) ((i + 1) * s)).re)) H.tab.K ≈
        Q.sumRange (fun i =>
          Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
            (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1)) +
          Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
            (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1) - Q.ofNat (n + 1))) H.tab.K := by
      apply Q.sumRange_eq; intro i _
      have ha2 : ∀ v : Int, qOfScaled v H.a_den hden ≈ Q.divPos (qOfScaled v H.a_den hden) (Q.ofInt 2) (by decide) * Q.ofInt 2 := fun v => by
        simp only [Q.divPos, Q.invPos, Q.mul_def, Q.ofInt, Q.mul, Q.eq]
        have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; grind
      have hplus : qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden *
          pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) ((i + 1) * s)).re) ≈
          Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
            (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1)) := by
        have hps : pairSumQ n (rangeSum π 0) (fun s => (pow (zh * zh) ((i + 1) * s)).re) ≈
            Q.sumRange (fun i0 => Q.sumRange (fun d =>
              Q.one * Q.one * (pow (zh * zh) ((i + 1) * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re) (n - i0)) n := by
          unfold pairSumQ; apply Q.sumRange_eq; intro i0 _; apply Q.sumRange_eq; intro d _
          exact (Q.eq_trans (Q.mul_eq_mul (Q.one_mul Q.one) (Q.eq_refl _)) (Q.one_mul _)).symm
        have hf := hfactor_mode (i + 1) (fun _ => Q.one) (fun _ => Q.one_mul Q.one)
        have hC := Q.sumRange_eq (fun j => Q.one * (zetaPhase zh T (i + 1) (rangeSum π 0 j)).re)
          (fun j => (zetaPhase zh T (i + 1) (rangeSum π 0 j)).re) (n + 1) (fun _ _ => Q.one_mul _)
        have hS := Q.sumRange_eq (fun j => Q.one * (zetaPhase zh T (i + 1) (rangeSum π 0 j)).im)
          (fun j => (zetaPhase zh T (i + 1) (rangeSum π 0 j)).im) (n + 1) (fun _ _ => Q.one_mul _)
        have h2p := Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) hps)
          (Q.eq_trans hf (Q.sub_eq_sub (Q.add_eq_add (Q.mul_eq_mul hC hC) (Q.mul_eq_mul hS hS)) (Q.eq_refl _)))
        exact Q.eq_trans (Q.mul_eq_mul (ha2 _) (Q.eq_refl _)) (Q.eq_trans (Q.mul_assoc _ _ _) (Q.mul_eq_mul (Q.eq_refl _) h2p))
      have hminus : qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden *
          pairSumQ n (rangeSum π 0) (fun s => paritySign s * (pow (zh * zh) ((i + 1) * s)).re) ≈
          Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
            (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1) - Q.ofNat (n + 1)) := by
        have hps : pairSumQ n (rangeSum π 0) (fun s => paritySign s * (pow (zh * zh) ((i + 1) * s)).re) ≈
            Q.sumRange (fun i0 => Q.sumRange (fun d =>
              σ i0 * σ (i0 + d + 1) * (pow (zh * zh) ((i + 1) * (rangeSum π 0 (i0 + d + 1) - rangeSum π 0 i0))).re) (n - i0)) n := by
          unfold pairSumQ; apply Q.sumRange_eq; intro i0 _; apply Q.sumRange_eq; intro d _
          exact Q.mul_eq_mul (hσ_pair i0 d).symm (Q.eq_refl _)
        have hf := hfactor_mode (i + 1) σ hσ_sq
        have h2m := Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) hps) hf
        exact Q.eq_trans (Q.mul_eq_mul (ha2 _) (Q.eq_refl _)) (Q.eq_trans (Q.mul_assoc _ _ _) (Q.mul_eq_mul (Q.eq_refl _) h2m))
      exact Q.add_eq_add hplus hminus
    exact Q.eq_trans h1 (Q.eq_trans hsh (Q.add_eq_add hm0 hrest))
  -- Generalized m = 0 bound with parityDefect D (500 * D ≤ n)!
  let D := parityDefect n c π
  have ham0_nn : Q.zero ≤q am0Q := by simp only [am0Q, qOfScaled, Q.zero, Q.ofInt, Q.le]; omega
  have hm0_bd : am0Q * Q.sumRange (fun s => paritySign (s + 1)) T -
      Q.divPos am0Q (Q.ofInt 2) (by decide) * (G0_m * G0_m - Q.ofNat (n + 1)) ≤q
      Q.ofNat (n * n) * (-(Q.divPos am0Q (Q.ofInt 8) (by decide)) + Q.divPos am0Q (Q.ofInt 500) (by decide)) +
      Q.ofNat n * (Q.ofInt 4 * Q.abs am0Q) := by
    have hm0_c := universal_m0_cancel n c π hc
    rw [perm_even_count n π hp] at hm0_c
    have hlo : Q.ofNat (n / 2) - Q.ofNat (2 * D + 2) ≤q G0_m := by
      have h1 := (Q.abs_le_iff.mp hm0_c).1
      simp only [Q.sub_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.le] at h1 ⊢; grind
    have h4D5 : 4 * D + 5 ≤ n := by omega
    have h2G : Q.ofNat (n - (4 * D + 5)) ≤q Q.ofInt 2 * G0_m := by
      have h1 : Q.ofNat (n - (4 * D + 5)) ≤q Q.ofInt 2 * (Q.ofNat (n / 2) - Q.ofNat (2 * D + 2)) := by
        simp only [Q.sub_def, Q.mul_def, Q.ofNat, Q.ofInt, Q.sub, Q.add, Q.neg, Q.mul, Q.le]
        omega
      exact Q.le_trans h1 (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.le]; decide) hlo)
    have hG_sq : Q.ofNat (n * n) - Q.ofNat (8 * D * n) - Q.ofNat (10 * n) ≤q Q.ofInt 4 * (G0_m * G0_m) := by
      have hnn_d : Q.zero ≤q Q.ofNat (n - (4 * D + 5)) := by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega
      have hsq1 : Q.ofNat (n - (4 * D + 5)) * Q.ofNat (n - (4 * D + 5)) ≤q (Q.ofInt 2 * G0_m) * (Q.ofInt 2 * G0_m) :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_right hnn_d h2G)
          (Q.mul_le_mul_of_nonneg_left (Q.le_trans hnn_d h2G) h2G)
      have hsq2 : Q.ofNat (n * n) - Q.ofNat (8 * D * n) - Q.ofNat (10 * n) ≤q
          Q.ofNat (n - (4 * D + 5)) * Q.ofNat (n - (4 * D + 5)) := by
        simp only [Q.sub_def, Q.mul_def, Q.ofNat, Q.sub, Q.add, Q.neg, Q.mul, Q.le]
        have hsub : ((n - (4 * D + 5) : Nat) : Int) = (n : Int) - (4 * (D : Int) + 5) := by omega
        push_cast; rw [hsub]
        have hsq_nn : (0 : Int) ≤ (4 * (D : Int) + 5) * (4 * (D : Int) + 5) :=
          Int.mul_nonneg (by omega) (by omega)
        have hexp : ((n : Int) - (4 * (D : Int) + 5)) * ((n : Int) - (4 * (D : Int) + 5)) =
            (n : Int) * (n : Int) - 8 * (D : Int) * (n : Int) - 10 * (n : Int) +
              (4 * (D : Int) + 5) * (4 * (D : Int) + 5) := by grind
        omega
      have h4 : (Q.ofInt 2 * G0_m) * (Q.ofInt 2 * G0_m) ≈ Q.ofInt 4 * (G0_m * G0_m) := by
        simp only [Q.mul_def, Q.ofInt, Q.mul, Q.eq]; grind
      exact Q.le_trans hsq2 (Q.le_of_le_of_eq hsq1 h4)
    have h1 : am0Q * Q.sumRange (fun s => paritySign (s + 1)) T ≤q Q.ofNat n * Q.abs am0Q := by
      have ha := Q.le_trans (Q.le_of_le_of_eq (Q.le_abs_self _) (Q.abs_mul _ _))
        (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg am0Q) (abs_sumAltOne_le_one T))
      have hb : Q.abs am0Q * Q.one ≤q Q.ofNat n * Q.abs am0Q :=
        Q.le_of_eq_of_le (Q.mul_comm _ _) (Q.mul_le_mul_of_nonneg_right (Q.abs_nonneg am0Q) (by simp only [Q.one, Q.ofInt, Q.ofNat, Q.le]; omega))
      exact Q.le_trans ha hb
    have h2 : Q.divPos am0Q (Q.ofInt 2) (by decide) * Q.ofNat (n + 1) ≤q Q.ofNat n * Q.abs am0Q := by
      have ha := Q.mul_le_mul_of_nonneg_left (Q.divPos_nonneg (c := Q.ofInt 2) (by decide) ham0_nn)
        (by simp only [Q.ofNat, Q.le]; omega : Q.ofNat (n + 1) ≤q Q.ofNat (2 * n))
      have hb : Q.divPos am0Q (Q.ofInt 2) (by decide) * Q.ofNat (2 * n) ≈ Q.ofNat n * Q.abs am0Q := by
        refine Q.eq_trans ?_ (Q.mul_eq_mul (Q.eq_refl _) (Q.abs_of_nonneg ham0_nn).symm)
        simp only [Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.ofInt, Q.mul, Q.eq]
        have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; push_cast; grind
      exact Q.le_of_le_of_eq ha hb
    have h3 : -(Q.divPos am0Q (Q.ofInt 2) (by decide) * (G0_m * G0_m)) ≤q
        Q.ofNat (n * n) * (-(Q.divPos am0Q (Q.ofInt 8) (by decide)) + Q.divPos am0Q (Q.ofInt 500) (by decide)) +
        Q.ofNat n * (Q.ofInt 2 * Q.abs am0Q) := by
      have hmul := Q.mul_le_mul_of_nonneg_left (Q.divPos_nonneg (c := Q.ofInt 8) (by decide) ham0_nn) hG_sq
      have hneg := Q.neg_le_neg hmul
      have hL : -(Q.divPos am0Q (Q.ofInt 8) (by decide) * (Q.ofInt 4 * (G0_m * G0_m))) ≈
          -(Q.divPos am0Q (Q.ofInt 2) (by decide) * (G0_m * G0_m)) := by
        simp only [Q.divPos, Q.invPos, Q.neg_def, Q.mul_def, Q.ofInt, Q.neg, Q.mul, Q.eq]
        have h2' : Int.toNat 2 = 2 := rfl; have h8' : Int.toNat 8 = 8 := rfl; rw [h2', h8']; grind
      have hD_term : Q.divPos am0Q (Q.ofInt 8) (by decide) * Q.ofNat (8 * D * n) ≤q
          Q.ofNat (n * n) * Q.divPos am0Q (Q.ofInt 500) (by decide) := by
        have h8Dn : Q.divPos am0Q (Q.ofInt 8) (by decide) * Q.ofNat (8 * D * n) ≈ Q.ofNat (D * n) * am0Q := by
          simp only [Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.ofInt, Q.mul, Q.eq]
          have h8' : Int.toNat 8 = 8 := rfl; rw [h8']; push_cast; grind
        have hle_dn : Q.ofNat (D * n) ≤q Q.divPos (Q.ofNat (n * n)) (Q.ofInt 500) (by decide) := by
          simp only [Q.divPos, Q.invPos, Q.ofNat, Q.ofInt, Q.mul, Q.le]
          have h500 : Int.toNat 500 = 500 := rfl; rw [h500]
          have h500D : 500 * D * n ≤ n * n := Nat.mul_le_mul_right n hdef
          push_cast; have : ((500 * D * n : Nat) : Int) ≤ ((n * n : Nat) : Int) := by exact_mod_cast h500D
          push_cast at this; grind
        have hR' : Q.divPos (Q.ofNat (n * n)) (Q.ofInt 500) (by decide) * am0Q ≈
            Q.ofNat (n * n) * Q.divPos am0Q (Q.ofInt 500) (by decide) := by
          simp only [Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.ofInt, Q.mul, Q.eq]; grind
        exact Q.le_of_eq_of_le h8Dn (Q.le_of_le_of_eq (Q.mul_le_mul_of_nonneg_right ham0_nn hle_dn) hR')
      have h10 : Q.divPos am0Q (Q.ofInt 8) (by decide) * Q.ofNat (10 * n) ≤q Q.ofNat n * (Q.ofInt 2 * Q.abs am0Q) := by
        refine Q.le_of_le_of_eq ?_ (Q.mul_eq_mul (Q.eq_refl _) (Q.mul_eq_mul (Q.eq_refl _) (Q.abs_of_nonneg ham0_nn).symm))
        simp only [Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.ofInt, Q.mul, Q.le]
        have h8' : Int.toNat 8 = 8 := rfl; rw [h8']; push_cast
        have h0p : 0 ≤ am0Q.p := by simp only [Q.zero, Q.ofInt, Q.le] at ham0_nn; omega
        have h0q : (0 : Int) ≤ (am0Q.q : Int) := Int.le_of_lt (Q.q_pos_int am0Q)
        have hpn : 0 ≤ am0Q.p * (n : Int) := Int.mul_nonneg h0p (Int.natCast_nonneg n)
        have hmulq := Int.mul_le_mul_of_nonneg_right (by omega : 10 * (am0Q.p * (n : Int)) ≤ 16 * (am0Q.p * (n : Int))) h0q
        have hL' : am0Q.p * 1 * (10 * (n : Int)) * (1 * (1 * (am0Q.q : Int))) = 10 * (am0Q.p * (n : Int)) * (am0Q.q : Int) := by
          simp only [Int.one_mul, Int.mul_one]; ac_rfl
        have hR' : (n : Int) * (2 * am0Q.p) * ((am0Q.q : Int) * 8 * 1) = 16 * (am0Q.p * (n : Int)) * (am0Q.q : Int) := by
          simp only [Int.mul_one]; have h16 : (16 : Int) = 2 * 8 := rfl; rw [h16]; ac_rfl
        rw [hL', hR']; exact hmulq
      have hsp : -(Q.divPos am0Q (Q.ofInt 8) (by decide) * (Q.ofNat (n * n) - Q.ofNat (8 * D * n) - Q.ofNat (10 * n))) ≈
          (Q.ofNat (n * n) * (-(Q.divPos am0Q (Q.ofInt 8) (by decide))) +
           Q.divPos am0Q (Q.ofInt 8) (by decide) * Q.ofNat (8 * D * n)) +
          Q.divPos am0Q (Q.ofInt 8) (by decide) * Q.ofNat (10 * n) :=
        (fun a x y z => by simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]; grind)
          (Q.divPos am0Q (Q.ofInt 8) (by decide)) (Q.ofNat (n * n)) (Q.ofNat (8 * D * n)) (Q.ofNat (10 * n))
      have hR_le := Q.add_le_add (Q.add_le_add (Q.le_refl (Q.ofNat (n * n) * (-(Q.divPos am0Q (Q.ofInt 8) (by decide))))) hD_term) h10
      have hR_eq : (Q.ofNat (n * n) * (-(Q.divPos am0Q (Q.ofInt 8) (by decide))) +
          Q.ofNat (n * n) * Q.divPos am0Q (Q.ofInt 500) (by decide)) + Q.ofNat n * (Q.ofInt 2 * Q.abs am0Q) ≈
          Q.ofNat (n * n) * (-(Q.divPos am0Q (Q.ofInt 8) (by decide)) + Q.divPos am0Q (Q.ofInt 500) (by decide)) +
          Q.ofNat n * (Q.ofInt 2 * Q.abs am0Q) :=
        Q.add_eq_add (Q.left_distrib _ _ _).symm (Q.eq_refl _)
      exact Q.le_of_eq_of_le hL.symm (Q.le_trans hneg (Q.le_of_eq_of_le hsp (Q.le_of_le_of_eq hR_le hR_eq)))
    have hcomb := Q.add_le_add (Q.add_le_add h1 h2) h3
    have hL : am0Q * Q.sumRange (fun s => paritySign (s + 1)) T -
        Q.divPos am0Q (Q.ofInt 2) (by decide) * (G0_m * G0_m - Q.ofNat (n + 1)) ≈
        am0Q * Q.sumRange (fun s => paritySign (s + 1)) T +
        Q.divPos am0Q (Q.ofInt 2) (by decide) * Q.ofNat (n + 1) +
        -(Q.divPos am0Q (Q.ofInt 2) (by decide) * (G0_m * G0_m)) :=
      (fun u a g v => by simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]; grind)
        (am0Q * Q.sumRange (fun s => paritySign (s + 1)) T)
        (Q.divPos am0Q (Q.ofInt 2) (by decide)) (G0_m * G0_m) (Q.ofNat (n + 1))
    have hR' : Q.ofNat n * Q.abs am0Q + Q.ofNat n * Q.abs am0Q +
        (Q.ofNat (n * n) * (-(Q.divPos am0Q (Q.ofInt 8) (by decide)) + Q.divPos am0Q (Q.ofInt 500) (by decide)) +
         Q.ofNat n * (Q.ofInt 2 * Q.abs am0Q)) ≈
        Q.ofNat (n * n) * (-(Q.divPos am0Q (Q.ofInt 8) (by decide)) + Q.divPos am0Q (Q.ofInt 500) (by decide)) +
        Q.ofNat n * (Q.ofInt 4 * Q.abs am0Q) := by
      have ha : Q.ofNat n * (Q.ofInt 2 * Q.abs am0Q) ≈ Q.ofInt 2 * (Q.ofNat n * Q.abs am0Q) := by simp only [Q.mul_def, Q.mul, Q.eq]; grind
      have hb : Q.ofInt 4 * (Q.ofNat n * Q.abs am0Q) ≈ Q.ofNat n * (Q.ofInt 4 * Q.abs am0Q) := by simp only [Q.mul_def, Q.mul, Q.eq]; grind
      have hc : ∀ x z : Q, x + x + (z + Q.ofInt 2 * x) ≈ z + Q.ofInt 4 * x := fun x z => by
        simp only [Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.eq]; grind
      exact Q.eq_trans (Q.add_eq_add (Q.eq_refl _) (Q.add_eq_add (Q.eq_refl _) ha))
        (Q.eq_trans (hc _ _) (Q.add_eq_add (Q.eq_refl _) hb))
    exact Q.le_of_eq_of_le hL (Q.le_of_le_of_eq hcomb hR')
  -- Modes 1..K (identical to kernel_to_fourier_53, no hfix!)
  have hmodes : Q.sumRange (fun i =>
        (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (sumPow (pow (zh * zh) (i + 1)) T).re +
         qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden * (sumAltPow (pow (zh * zh) (i + 1)) T).re) -
        (Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
           (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1)) +
         Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
           (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1) - Q.ofNat (n + 1)))) H.tab.K ≤q
      Q.ofNat (n * n) * Q.sumRange (fun i => qOfScaled (H.integTermsSF.getD i 0) SF SF_pos) H.tab.K +
      Q.sumRange (fun i =>
        -(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
          (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1)) +
        -(Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
          (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1))) H.tab.K +
      Q.ofNat n * C_int_sum := by
    have hpw : ∀ i, i < H.tab.K →
        (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (sumPow (pow (zh * zh) (i + 1)) T).re +
         qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden * (sumAltPow (pow (zh * zh) (i + 1)) T).re) -
        (Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
           (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1)) +
         Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
           (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1) - Q.ofNat (n + 1))) ≤q
        Q.ofNat (n * n) * qOfScaled (H.integTermsSF.getD i 0) SF SF_pos +
        (-(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
          (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1)) +
         -(Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
          (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1))) +
        Q.ofNat n * per_mode_C i := by
      intro i hi
      let m := i + 1
      have hgeom := geomSum_approx H.tab htab_ok n T B m hn_pos h2T hB hB_lo hB_hi (by omega) (by omega) (hsmall m (by omega))
      have hit := hint.2 i (by omega); simp only [Nat.zero_add] at hit
      have hmt : Q.ofNat (2 * m) * t_half ≤q ⟨1, 10, by decide⟩ := by
        simp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.mul, Q.le]
        have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
        push_cast; rw [hBn]
        have hs : ((20 * m * H.tab.tw_p : Nat) : Int) ≤ ((B * H.tab.tw_q : Nat) : Int) := by exact_mod_cast hsmall m (by omega)
        push_cast at hs; grind
      have halt := altSum_approx t_half ht_nn m T hmt
      let apQ := qOfScaled (H.ap_nums.getD m 0) H.a_den hden
      let amQ := qOfScaled (H.am_nums.getD m 0) H.a_den hden
      let wN_im := ((H.tab.wN_chains.getD i []).getD H.tab.kN (0, 0)).2
      let den_m : Q := Q.ofNat (8 * m * H.tab.S * H.tab.N) * tw_sub
      have hdm_pos : 0 < den_m.p := by
        simp only [den_m, tw_sub, Q.mul_def, Q.ofNat, Q.mul]
        have h1 : 0 < 8 * m * H.tab.S * H.tab.N :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (two_pow_pos H.tab.kS)) (two_pow_pos H.tab.kN)
        exact Int.mul_pos (by exact_mod_cast h1) (by exact_mod_cast htwp)
      let I_m : Q := Q.divPos (qOfScaled wN_im SC SC_pos) den_m hdm_pos
      let δ_int_m : Q := Q.divPos
        (qOfScaled (H.tab.errWN m : Int) SC SC_pos + Q.ofNat (4 * m * H.tab.N * H.tab.S) * (tw_sub * (tw_sub * tw_sub)))
        den_m hdm_pos
      let C_int_m : Q := Q.ofNat (H.tab.S * H.tab.N + 4) + δ_int_m +
        Q.abs (qOfScaled wN_im SC SC_pos) * Q.divPos (Q.ofNat (1 + 2 * H.tab.S * H.tab.N)) den_m hdm_pos
      have hpart1 : apQ * (sumPow (pow (zh * zh) m) T).re ≤q
          Q.ofNat (n * n) * qOfScaled (H.integTermsSF.getD i 0) SF SF_pos + Q.ofNat n * (Q.abs apQ * C_int_m) := by
        have hdiff_le : apQ * ((sumPow (pow (zh * zh) m) T).re - Q.ofNat (n * n) * I_m) ≤q
            Q.abs apQ * (Q.ofNat (n * n) * δ_int_m + Q.ofNat n * C_int_m) := by
          have h1 := Q.le_of_le_of_eq (Q.le_abs_self (apQ * ((sumPow (pow (zh * zh) m) T).re - Q.ofNat (n * n) * I_m))) (Q.abs_mul _ _)
          exact Q.le_trans h1 (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg apQ) hgeom)
        have hadd := Q.add_le_add (Q.le_refl (apQ * (Q.ofNat (n * n) * I_m))) hdiff_le
        have hL := q_part1_L apQ (Q.ofNat (n * n)) I_m (sumPow (pow (zh * zh) m) T).re
        have hR := q_part1_R apQ (Q.abs apQ) (Q.ofNat (n * n)) (Q.ofNat n) I_m δ_int_m C_int_m
        have hit_m := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (n * n)) hit
        exact Q.le_trans (Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq hadd hR)) (Q.add_le_add hit_m (Q.le_refl _))
      have hdiag_bd : ∀ aQ : Q, Q.divPos aQ (Q.ofInt 2) (by decide) * Q.ofNat (n + 1) ≤q Q.ofNat n * (Q.abs aQ * Q.one) := fun aQ => by
        have h1 := Q.mul_le_mul_of_nonneg_right (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (n + 1))
          (Q.divPos_le_divPos_of_le (c := Q.ofInt 2) (by decide) (Q.le_abs_self aQ))
        have h2 := Q.mul_le_mul_of_nonneg_left (Q.divPos_nonneg (c := Q.ofInt 2) (by decide) (Q.abs_nonneg aQ))
          (by simp only [Q.ofNat, Q.le]; omega : Q.ofNat (n + 1) ≤q Q.ofNat (2 * n))
        have h3 : Q.divPos (Q.abs aQ) (Q.ofInt 2) (by decide) * Q.ofNat (2 * n) ≈ Q.ofNat n * (Q.abs aQ * Q.one) := by
          simp only [Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.one, Q.ofInt, Q.mul, Q.eq]
          have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; push_cast; grind
        exact Q.le_of_le_of_eq (Q.le_trans h1 h2) h3
      have halt_bd : amQ * (sumAltPow (pow (zh * zh) m) T).re ≤q Q.ofNat n * (Q.abs amQ * Q.ofInt 2) := by
        have h1 := Q.le_trans (Q.le_of_le_of_eq (Q.le_abs_self _) (Q.abs_mul _ _))
          (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg amQ) halt)
        have h2 : Q.abs amQ * Q.ofInt 2 ≤q Q.ofNat n * (Q.abs amQ * Q.ofInt 2) :=
          Q.le_of_eq_of_le (Q.one_mul _).symm (Q.mul_le_mul_of_nonneg_right
            (Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right (by simp only [Q.zero, Q.ofInt, Q.le]; decide) (Q.abs_nonneg amQ)))
            (by simp only [Q.one, Q.ofInt, Q.ofNat, Q.le]; omega))
        exact Q.le_trans h1 h2
      have hcomb := Q.add_le_add (Q.add_le_add (Q.add_le_add hpart1 (hdiag_bd apQ)) (Q.add_le_add halt_bd (hdiag_bd amQ)))
        (Q.le_refl (-(Q.divPos apQ (Q.ofInt 2) (by decide)) * (Gp_re m * Gp_re m + Gp_im m * Gp_im m) +
                    -(Q.divPos amQ (Q.ofInt 2) (by decide)) * (Gm_re m * Gm_re m + Gm_im m * Gm_im m)))
      have hL := q_mode_L apQ (sumPow (pow (zh * zh) m) T).re amQ (sumAltPow (pow (zh * zh) m) T).re
        (Q.divPos apQ (Q.ofInt 2) (by decide)) (Gp_re m * Gp_re m + Gp_im m * Gp_im m)
        (Q.divPos amQ (Q.ofInt 2) (by decide)) (Gm_re m * Gm_re m + Gm_im m * Gm_im m) (Q.ofNat (n + 1))
      have hR := q_mode_R (Q.ofNat (n * n)) (qOfScaled (H.integTermsSF.getD i 0) SF SF_pos) (Q.ofNat n)
        (Q.abs apQ) C_int_m (Q.abs amQ)
        (-(Q.divPos apQ (Q.ofInt 2) (by decide)) * (Gp_re m * Gp_re m + Gp_im m * Gp_im m) +
         -(Q.divPos amQ (Q.ofInt 2) (by decide)) * (Gm_re m * Gm_re m + Gm_im m * Gm_im m))
      exact Q.le_of_eq_of_le hL (Q.le_of_le_of_eq hcomb hR)
    have hsum := Q.sumRange_add_le _ _ H.tab.K hpw
    have hR : Q.sumRange (fun i =>
          Q.ofNat (n * n) * qOfScaled (H.integTermsSF.getD i 0) SF SF_pos +
          (-(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1)) +
           -(Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1))) +
          Q.ofNat n * per_mode_C i) H.tab.K ≈
        Q.ofNat (n * n) * Q.sumRange (fun i => qOfScaled (H.integTermsSF.getD i 0) SF SF_pos) H.tab.K +
        Q.sumRange (fun i =>
          -(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1)) +
          -(Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1))) H.tab.K +
        Q.ofNat n * C_int_sum :=
      Q.eq_trans (Q.sumRange_add _ _ H.tab.K)
        (Q.add_eq_add (Q.eq_trans (Q.sumRange_add _ _ H.tab.K)
          (Q.add_eq_add (Q.sumRange_mul_left _ _ H.tab.K) (Q.eq_refl _)))
          (Q.sumRange_mul_left _ _ H.tab.K))
    exact Q.le_of_le_of_eq hsum hR
  have hT_bd : Q.ofNat T ≤q Q.ofNat (n * n) * ⟨1, 2, by decide⟩ + Q.ofNat n * Q.one := by
    simp only [Q.add_def, Q.mul_def, Q.ofNat, Q.one, Q.ofInt, Q.add, Q.mul, Q.le]
    have hnn1 : 2 * T = n * n + n := by rw [h2T, Nat.mul_add, Nat.mul_one]
    have : ((2 * T : Nat) : Int) = ((n * n + n : Nat) : Int) := by exact_mod_cast hnn1
    push_cast at this ⊢; omega
  have hbase_q : ⟨1, 2, by decide⟩ + (-(Q.divPos am0Q (Q.ofInt 8) (by decide)) + Q.divPos am0Q (Q.ofInt 500) (by decide)) +
      Q.sumRange (fun i => qOfScaled (H.integTermsSF.getD i 0) SF SF_pos) H.tab.K ≤q
      qOfScaled H.baseSF SF SF_pos + Q.divPos am0Q (Q.ofInt 500) (by decide) := by
    have hcore : ⟨1, 2, by decide⟩ + (-(Q.divPos am0Q (Q.ofInt 8) (by decide))) +
        Q.sumRange (fun i => qOfScaled (H.integTermsSF.getD i 0) SF SF_pos) H.tab.K ≤q
        qOfScaled H.baseSF SF SF_pos := by
      have hs := (sumInt_eq_sumRange (fun i => H.integTermsSF.getD i 0) SF SF_pos H.tab.K).symm
      refine Q.le_of_eq_of_le (Q.add_eq_add (Q.eq_refl _) hs) ?_
      simp only [am0Q, qOfScaled, Q.divPos, Q.invPos, Q.add_def, Q.neg_def, Q.ofInt, Q.add, Q.neg, Q.mul, Q.le]
      have h8' : Int.toNat 8 = 8 := rfl; rw [h8']
      have hm := Int.mul_le_mul_of_nonneg_right hbase (by decide : (0 : Int) ≤ 2 * (SF : Int))
      push_cast at hm ⊢; grind
    have hre : ⟨1, 2, by decide⟩ + (-(Q.divPos am0Q (Q.ofInt 8) (by decide)) + Q.divPos am0Q (Q.ofInt 500) (by decide)) +
        Q.sumRange (fun i => qOfScaled (H.integTermsSF.getD i 0) SF SF_pos) H.tab.K ≈
        (⟨1, 2, by decide⟩ + (-(Q.divPos am0Q (Q.ofInt 8) (by decide))) +
          Q.sumRange (fun i => qOfScaled (H.integTermsSF.getD i 0) SF SF_pos) H.tab.K) +
        Q.divPos am0Q (Q.ofInt 500) (by decide) := by
      simp only [Q.add_def, Q.add, Q.eq]; grind
    exact Q.le_of_eq_of_le hre (Q.add_le_add hcore (Q.le_refl _))
  have hbase_n2 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (n * n)) hbase_q
  have hC_step : Q.ofNat n * C_q ≤q Q.ofNat (C_ker * n) := by
    have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hCker
    exact Q.le_of_le_of_eq hm (by simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind)
  have hrhs_eq : Q.ofNat T + Q.sumRange (fun s => Λ (s + 1)) T - pairSumQ n (rangeSum π 0) Λ ≈
      Q.ofNat T + (am0Q * Q.sumRange (fun s => paritySign (s + 1)) T -
        Q.divPos am0Q (Q.ofInt 2) (by decide) * (G0_m * G0_m - Q.ofNat (n + 1))) +
      Q.sumRange (fun i =>
        (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (sumPow (pow (zh * zh) (i + 1)) T).re +
         qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden * (sumAltPow (pow (zh * zh) (i + 1)) T).re) -
        (Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
           (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1)) +
         Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
           (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1) - Q.ofNat (n + 1)))) H.tab.K := by
    have hsub := Q.sub_eq_sub (Q.add_eq_add (Q.eq_refl (Q.ofNat T)) hsingle) hpair
    have hcancel := q_cancel_2 (Q.ofNat T) (qOfScaled (H.ap_nums.getD 0 0) H.a_den hden * Q.ofNat T)
      (am0Q * Q.sumRange (fun s => paritySign (s + 1)) T)
      (Q.sumRange (fun i =>
        qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden * (sumPow (pow (zh * zh) (i + 1)) T).re +
        qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden * (sumAltPow (pow (zh * zh) (i + 1)) T).re) H.tab.K)
      (Q.divPos am0Q (Q.ofInt 2) (by decide) * (G0_m * G0_m - Q.ofNat (n + 1)))
      (Q.sumRange (fun i =>
        Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
          (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1) - Q.ofNat (n + 1)) +
        Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide) *
          (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1) - Q.ofNat (n + 1))) H.tab.K)
    exact Q.eq_trans hsub (Q.eq_trans hcancel (Q.add_eq_add (Q.eq_refl _) (Q.sumRange_sub_fn _ _ H.tab.K).symm))
  have hstep1 := Q.le_trans (Q.le_of_le_of_eq hind hrhs_eq) (Q.add_le_add (Q.add_le_add hT_bd hm0_bd) hmodes)
  have hre := q_rearr_53 (Q.ofNat (n * n)) (Q.ofNat n) ⟨1, 2, by decide⟩
    (-(Q.divPos am0Q (Q.ofInt 8) (by decide)) + Q.divPos am0Q (Q.ofInt 500) (by decide))
    (Q.sumRange (fun i => qOfScaled (H.integTermsSF.getD i 0) SF SF_pos) H.tab.K)
    (Q.sumRange (fun i =>
      -(Q.divPos (qOfScaled (H.ap_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
        (Gp_re (i + 1) * Gp_re (i + 1) + Gp_im (i + 1) * Gp_im (i + 1)) +
      -(Q.divPos (qOfScaled (H.am_nums.getD (i + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
        (Gm_re (i + 1) * Gm_re (i + 1) + Gm_im (i + 1) * Gm_im (i + 1))) H.tab.K)
    Q.one (Q.ofInt 4 * Q.abs am0Q) C_int_sum
  exact Q.le_trans (Q.le_of_le_of_eq hstep1 hre)
    (Q.add_le_add (Q.add_le_add hbase_n2 (Q.le_refl _)) hC_step)

/-- Positive-mode `L^1` defect weight across all 280 leaves of `E34FiveThreeUpper.allChunks`:
    for every leaf `lf`, `∑_{m∈{1,4}} am_m * (|alm_m| + |bem_m|) ≤ 2700000000` (`= 0.027 * a_den * SA`). -/
def checkLeaf53PosKmBound (chunks : List (List (List Int × List Int × Leaf53))) : Bool :=
  chunks.all fun ch => ch.all fun item =>
    let lf := item.2.2
    let w := 9862 * ((lf.alm.getD 0 0).natAbs + (lf.bem.getD 0 0).natAbs) +
             149  * ((lf.alm.getD 3 0).natAbs + (lf.bem.getD 3 0).natAbs)
    decide (w ≤ 2700000000)

theorem h_53_pos_km : checkLeaf53PosKmBound E34FiveThreeUpper.allChunks = true := by
  decide +kernel

/-- Per-mode excess weight on `E34FiveThreeUpper` when `500 * parityDefect n c π ≤ n` and `FE_box ∈ [lo, hi]`. -/
def mode53DefectWeight (H : CertHeader) (hden : 0 < H.a_den) (lf : Leaf53) (i : Nat) : Q :=
  let m := i + 1
  let am_m := H.am_nums.getD m 0
  match findNegIdx H.neg_ms m 0 with
  | none =>
    qOfScaled (am_m * ((lf.alm.getD i 0).natAbs + (lf.bem.getD i 0).natAbs : Int)) (250 * H.a_den * SA)
      (Nat.mul_pos (Nat.mul_pos (by decide) hden) SA_pos)
  | some _ =>
    qOfScaled ((-am_m) * 1004) (250000 * H.a_den) (Nat.mul_pos (by decide) hden)

private theorem lin_53_defect_coord (n : Nat) (kp km kE_r kO_r Gp X FE FO end_v err_X : Q)
    (hGp : Gp ≈ FE + FO + end_v) (hend : Q.abs end_v ≤q Q.one)
    (hX : Q.abs (X - FE) ≤q err_X) (_ : Q.zero ≤q err_X)
    (hdE : Q.abs ((kp + km) - kE_r) ≤q qOfScaled 1 SF SF_pos)
    (hdO : Q.abs (kp - kO_r) ≤q qOfScaled 1 SF SF_pos)
    (hFEFO : Q.abs FE + Q.abs FO ≤q Q.ofNat n) :
    kp * Gp + km * X ≤q
      (kE_r * FE + kO_r * FO) + qOfScaled 1 SF SF_pos * Q.ofNat n +
      (qOfScaled 1 SF SF_pos + Q.abs kO_r) + Q.abs km * err_X := by
  have hkp_bd : Q.abs kp ≤q qOfScaled 1 SF SF_pos + Q.abs kO_r := by
    have hsp : kp ≈ (kp - kO_r) + kO_r := by simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
    exact Q.le_trans (Q.le_of_eq_of_le (Q.abs_eq_of_eq hsp) (Q.abs_add_le _ _)) (Q.add_le_add hdO (Q.le_refl _))
  have h1 : kp * Gp ≤q kp * FE + kp * FO + Q.abs kp := by
    have heq : kp * Gp ≈ (kp * FE + kp * FO) + kp * end_v :=
      Q.eq_trans (Q.mul_eq_mul (Q.eq_refl kp) hGp)
        (Q.eq_trans (Q.left_distrib kp (FE + FO) end_v) (Q.add_eq_add (Q.left_distrib kp FE FO) (Q.eq_refl _)))
    have he : kp * end_v ≤q Q.abs kp :=
      Q.le_of_le_of_eq (Q.le_trans (Q.le_of_le_of_eq (Q.le_abs_self _) (Q.abs_mul _ _))
        (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg kp) hend)) (Q.mul_one _)
    exact Q.le_of_eq_of_le heq (Q.add_le_add (Q.le_refl _) he)
  have h2 : km * X ≤q km * FE + Q.abs km * err_X := by
    have heq : km * X ≈ km * FE + km * (X - FE) := by
      simp only [Q.sub_def, Q.add_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]; grind
    have he : km * (X - FE) ≤q Q.abs km * err_X :=
      Q.le_trans (Q.le_of_le_of_eq (Q.le_abs_self _) (Q.abs_mul _ _))
        (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg km) hX)
    exact Q.le_of_eq_of_le heq (Q.add_le_add (Q.le_refl _) he)
  have hE_rnd := linear_round_bound (kp + km) kE_r FE (Q.abs FE) hdE (Q.le_refl _)
  have hO_rnd := linear_round_bound kp kO_r FO (Q.abs FO) hdO (Q.le_refl _)
  have hEO_rnd : (kp + km) * FE + kp * FO ≤q (kE_r * FE + kO_r * FO) + qOfScaled 1 SF SF_pos * Q.ofNat n := by
    have ha := Q.add_le_add hE_rnd hO_rnd
    have hre : (kE_r * FE + qOfScaled 1 SF SF_pos * Q.abs FE) + (kO_r * FO + qOfScaled 1 SF SF_pos * Q.abs FO) ≈
        (kE_r * FE + kO_r * FO) + qOfScaled 1 SF SF_pos * (Q.abs FE + Q.abs FO) := by
      have h1' : ∀ a b c d : Q, (a + b) + (c + d) ≈ (a + c) + (b + d) := fun a b c d => by simp only [Q.add_def, Q.add, Q.eq]; grind
      exact Q.eq_trans (h1' _ _ _ _) (Q.add_eq_add (Q.eq_refl _) (Q.left_distrib _ _ _).symm)
    have hff := Q.mul_le_mul_of_nonneg_left (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; decide : Q.zero ≤q qOfScaled 1 SF SF_pos) hFEFO
    exact Q.le_trans (Q.le_of_le_of_eq ha hre) (Q.add_le_add (Q.le_refl _) hff)
  have hcomb := Q.add_le_add h1 h2
  have hre1 : (kp * FE + kp * FO + Q.abs kp) + (km * FE + Q.abs km * err_X) ≈
      ((kp + km) * FE + kp * FO) + Q.abs kp + Q.abs km * err_X := by
    have h1' : (kp * FE + kp * FO + Q.abs kp) + (km * FE + Q.abs km * err_X) ≈
        ((kp * FE + km * FE) + kp * FO) + Q.abs kp + Q.abs km * err_X := by simp only [Q.add_def, Q.add, Q.eq]; grind
    have h2' : kp * FE + km * FE ≈ (kp + km) * FE := by simp only [Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; grind
    exact Q.eq_trans h1' (Q.add_eq_add (Q.add_eq_add (Q.add_eq_add h2' (Q.eq_refl _)) (Q.eq_refl _)) (Q.eq_refl _))
  exact Q.le_trans (Q.le_of_le_of_eq hcomb hre1) (Q.add_le_add (Q.add_le_add hEO_rnd hkp_bd) (Q.le_refl _))

/-- Quadratic difference bound on negative `5:3` modes when `FE_box` sits in the box instead of `Gm`:
    for `|FE| ≤ n/2`, `|Gm - FE| ≤ 2*D + C_c`, `|FE_box - FE| ≤ C_rev`, `500*D ≤ n`, `b ≥ 0`:
    `(b/2) * Gm^2 - (b/2) * FE_box^2 ≤ n^2 * b * (502 / 250000) + n * C_quad`. -/
private theorem neg_mode_sq_defect_bound (n D C_c C_rev : Nat) (b Gm FE FE_box : Q)
    (hb : Q.zero ≤q b) (hdef : 500 * D ≤ n) (hn1 : 1 ≤ n)
    (hFE : Q.abs FE ≤q Q.divPos (Q.ofNat n) (Q.ofInt 2) (by decide))
    (hGm : Q.abs (Gm - FE) ≤q Q.ofNat (2 * D + C_c))
    (hBox : Q.abs (FE_box - FE) ≤q Q.ofNat C_rev) :
    Q.divPos b (Q.ofInt 2) (by decide) * (Gm * Gm) ≤q
      Q.divPos b (Q.ofInt 2) (by decide) * (FE_box * FE_box) +
      Q.ofNat (n * n) * (b * qOfScaled 502 250000 (by decide)) +
      Q.ofNat n * (b * Q.ofNat (C_c + C_rev + (C_c + C_rev) * (C_c + C_rev) + 2 * C_c + 2 * C_rev)) := by
  have hdiff_abs : Q.abs (Gm - FE_box) ≤q Q.ofNat (2 * D + (C_c + C_rev)) := by
    have hsp : Gm - FE_box ≈ (Gm - FE) + -(FE_box - FE) := by
      simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
    have h1 := Q.le_trans (Q.le_of_eq_of_le (Q.abs_eq_of_eq hsp) (Q.abs_add_le _ _))
      (Q.add_le_add hGm (Q.le_of_eq_of_le (Q.abs_neg _) hBox))
    exact Q.le_of_le_of_eq h1 (by simp only [Q.add_def, Q.ofNat, Q.add, Q.eq]; push_cast; grind)
  have hsum_abs : Q.abs (Gm + FE_box) ≤q Q.ofNat (n + 2 * D + (C_c + C_rev)) := by
    have hsp : Gm + FE_box ≈ (FE + FE) + ((Gm - FE) + (FE_box - FE)) := by
      simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
    have h2FE : Q.abs (FE + FE) ≤q Q.ofNat n := by
      have h1 := Q.le_trans (Q.abs_add_le FE FE) (Q.add_le_add hFE hFE)
      have h2 : Q.divPos (Q.ofNat n) (Q.ofInt 2) (by decide) + Q.divPos (Q.ofNat n) (Q.ofInt 2) (by decide) ≈ Q.ofNat n := by
        simp only [Q.divPos, Q.invPos, Q.add_def, Q.ofNat, Q.ofInt, Q.add, Q.mul, Q.eq]
        have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; push_cast; grind
      exact Q.le_of_le_of_eq h1 h2
    have h1 := Q.le_trans (Q.le_of_eq_of_le (Q.abs_eq_of_eq hsp) (Q.abs_add_le _ _))
      (Q.add_le_add h2FE (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add hGm hBox)))
    exact Q.le_of_le_of_eq h1 (by simp only [Q.add_def, Q.ofNat, Q.add, Q.eq]; push_cast; grind)
  have hprod : Gm * Gm - FE_box * FE_box ≤q
      Q.ofNat (n + 2 * D + (C_c + C_rev)) * Q.ofNat (2 * D + (C_c + C_rev)) := by
    have hfac : Gm * Gm - FE_box * FE_box ≈ (Gm + FE_box) * (Gm - FE_box) := by
      simp only [Q.sub_def, Q.add_def, Q.mul_def, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; grind
    have h1 := Q.le_of_le_of_eq (Q.le_abs_self _) (Q.abs_mul (Gm + FE_box) (Gm - FE_box))
    have h2 := Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.abs_nonneg _) hsum_abs)
      (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) hdiff_abs)
    exact Q.le_of_eq_of_le hfac (Q.le_trans h1 h2)
  -- Bound (n + 2D + E) * (2D + E) ≤ 2 * (502/250000) * n^2 + 2 * (E + E^2 + 2E) * n
  let E := C_c + C_rev
  have hnat_bd : Q.ofNat (n + 2 * D + E) * Q.ofNat (2 * D + E) ≤q
      Q.ofNat (n * n) * qOfScaled 1004 250000 (by decide) +
      Q.ofNat n * Q.ofNat (2 * (C_c + C_rev + (C_c + C_rev) * (C_c + C_rev) + 2 * C_c + 2 * C_rev)) := by
    simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le]
    have hD2 : 2 * D ≤ n := by omega
    have h1 : 250000 * (2 * n * D + 4 * D * D) ≤ 1004 * (n * n) := by
      have ha : 500 * D * n ≤ n * n := Nat.mul_le_mul_right n hdef
      have hb : 250000 * (D * D) ≤ n * n := by
        have := Nat.mul_le_mul hdef hdef
        have e : (500 * D) * (500 * D) = 250000 * (D * D) := by grind
        omega
      have e1 : 250000 * (2 * n * D + 4 * D * D) = 1000 * (500 * D * n) + 4 * (250000 * (D * D)) := by grind
      omega
    have h2 : (n + 2 * D + E) * (2 * D + E) ≤
        (2 * n * D + 4 * D * D) + n * (2 * (E + E * E + 2 * E)) := by
      have hE1 : E * E ≤ n * (E * E) := Nat.le_mul_of_pos_left _ hn1
      have hDE : 4 * D * E ≤ 2 * (n * E) := by
        have := Nat.mul_le_mul_right E hD2
        have e1 : 4 * D * E = 2 * (2 * D * E) := by grind
        omega
      have hexp : (n + 2 * D + E) * (2 * D + E) = (2 * n * D + 4 * D * D) + (n * E + 4 * D * E + E * E) := by grind
      have hexp2 : n * (2 * (E + E * E + 2 * E)) = 6 * (n * E) + 2 * (n * (E * E)) := by grind
      omega
    have h3 : 250000 * ((n + 2 * D + E) * (2 * D + E)) ≤
        1004 * (n * n) + 250000 * (n * (2 * (E + E * E + 2 * E))) := by
      have hm := Nat.mul_le_mul_left 250000 h2
      rw [Nat.mul_add] at hm; omega
    have h4 : (((250000 * ((n + 2 * D + E) * (2 * D + E)) : Nat) : Int)) ≤
        (((1004 * (n * n) + 250000 * (n * (2 * (E + E * E + 2 * E))) : Nat) : Int)) := by exact_mod_cast h3
    simp only [Int.natCast_mul, Int.natCast_add] at h4 ⊢
    dsimp [E] at h4; grind
  have hmul := Q.mul_le_mul_of_nonneg_left (Q.divPos_nonneg (c := Q.ofInt 2) (by decide) hb) (Q.le_trans hprod hnat_bd)
  have hL : Q.divPos b (Q.ofInt 2) (by decide) * (Gm * Gm) ≈
      Q.divPos b (Q.ofInt 2) (by decide) * (FE_box * FE_box) +
      Q.divPos b (Q.ofInt 2) (by decide) * (Gm * Gm - FE_box * FE_box) := by
    simp only [Q.sub_def, Q.add_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]; grind
  have hR : Q.divPos b (Q.ofInt 2) (by decide) *
      (Q.ofNat (n * n) * qOfScaled 1004 250000 (by decide) +
       Q.ofNat n * Q.ofNat (2 * (C_c + C_rev + (C_c + C_rev) * (C_c + C_rev) + 2 * C_c + 2 * C_rev))) ≈
      Q.ofNat (n * n) * (b * qOfScaled 502 250000 (by decide)) +
      Q.ofNat n * (b * Q.ofNat (C_c + C_rev + (C_c + C_rev) * (C_c + C_rev) + 2 * C_c + 2 * C_rev)) := by
    have ha := Q.left_distrib (Q.divPos b (Q.ofInt 2) (by decide))
      (Q.ofNat (n * n) * qOfScaled 1004 250000 (by decide))
      (Q.ofNat n * Q.ofNat (2 * (C_c + C_rev + (C_c + C_rev) * (C_c + C_rev) + 2 * C_c + 2 * C_rev)))
    have h1 : Q.divPos b (Q.ofInt 2) (by decide) * (Q.ofNat (n * n) * qOfScaled 1004 250000 (by decide)) ≈
        Q.ofNat (n * n) * (b * qOfScaled 502 250000 (by decide)) := by
      simp only [qOfScaled, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.ofInt, Q.mul, Q.eq]
      have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; simp only [Int.natCast_mul]; grind
    have h2 : Q.divPos b (Q.ofInt 2) (by decide) * (Q.ofNat n * Q.ofNat (2 * (C_c + C_rev + (C_c + C_rev) * (C_c + C_rev) + 2 * C_c + 2 * C_rev))) ≈
        Q.ofNat n * (b * Q.ofNat (C_c + C_rev + (C_c + C_rev) * (C_c + C_rev) + 2 * C_c + 2 * C_rev)) := by
      simp only [Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.ofInt, Q.mul, Q.eq]
      have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; simp only [Int.natCast_mul, Int.natCast_add]; grind
    exact Q.eq_trans ha (Q.add_eq_add h1 h2)
  exact Q.le_of_eq_of_le hL (Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.le_of_le_of_eq hmul hR))
    (Q.le_of_eq (Q.add_assoc _ _ _).symm))

private theorem fe_abs_le_half_n (n : Nat) (π : Nat → Nat) (hp : IsPerm n π) (f : Nat → Q)
    (hf : ∀ i, i < n → Q.abs (f i) ≤q Q.one) :
    Q.abs (Q.sumRange (fun i => if π i % 2 = 0 then f i else Q.zero) n) ≤q
      Q.divPos (Q.ofNat n) (Q.ofInt 2) (by decide) := by
  have h1 := Q.abs_sumRange_le (fun i => if π i % 2 = 0 then f i else Q.zero) n
  have h2 := Q.sumRange_add_le (fun i => Q.abs (if π i % 2 = 0 then f i else Q.zero))
    (fun i => Q.ofNat (if π i % 2 = 0 then 1 else 0)) n (fun i hi => by
      split
      · exact hf i hi
      · exact Q.le_of_eq (by simp only [Q.abs, Q.zero, Q.ofInt, Q.ofNat, Q.eq]; decide))
  have h3 := Q.sumRange_ofNat (fun i => if π i % 2 = 0 then 1 else 0) n
  rw [perm_even_count n π hp] at h3
  have h4 : Q.ofNat (n / 2) ≤q Q.divPos (Q.ofNat n) (Q.ofInt 2) (by decide) := by
    simp only [Q.divPos, Q.invPos, Q.ofNat, Q.ofInt, Q.mul, Q.le]
    have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; omega
  exact Q.le_trans h1 (Q.le_trans (Q.le_of_le_of_eq h2 h3) h4)

private theorem checkLeaf53CoeffsGo_defect_sound (H : CertHeader) (hH : checkHeader53 H = true)
    (lo hi : List Int) (hlo : lo.length = 2 * H.neg_ms.length) (lf : Leaf53) (C_c C_rev : Nat) :
    let hden : 0 < H.a_den := checkHeaderCore_den true H hH
    let hD1 : 0 < 2 * H.a_den * SA * SA := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SA_pos) SA_pos
    let hD2 : 0 < 2 * H.a_den * SB * SB := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SB_pos) SB_pos
    let hD3 : 0 < SA * SB := Nat.mul_pos SA_pos SB_pos
    ∀ (i rem : Nat) (sPSD0 sNeg0 sLam0 sPSD1 sNeg1 sLam1 : Int),
      i + rem ≤ H.tab.K →
      checkLeaf53CoeffsGo H lo hi lf i rem sPSD0 sNeg0 sLam0 = some (sPSD1, sNeg1, sLam1) →
      ∃ C_rem : Q, ∀ (n c : Nat) (π : Nat → Nat), IsPerm n π → ∀ (zh : QC), normSq zh ≈ Q.one → ∀ (T : Nat),
        1 ≤ n → 500 * parityDefect n c π ≤ n → ∀ (FE_box : Nat → Q),
        let Gp_re : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
        let Gp_im : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
        let Gm_re : Nat → Q := fun m => Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
        let Gm_im : Nat → Q := fun m => Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
        let FE_re : Nat → Q := fun m => Q.sumRange (fun j => if π j % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 j)).re else Q.zero) n
        let FE_im : Nat → Q := fun m => Q.sumRange (fun j => if π j % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 j)).im else Q.zero) n
        let FO_re : Nat → Q := fun m => Q.sumRange (fun j => if π j % 2 = 0 then Q.zero else (zetaPhase zh T m (rangeSum π 0 j)).re) n
        let FO_im : Nat → Q := fun m => Q.sumRange (fun j => if π j % 2 = 0 then Q.zero else (zetaPhase zh T m (rangeSum π 0 j)).im) n
        (∀ m, m ≤ H.tab.K →
          Q.abs (Gm_re m - FE_re m) ≤q Q.ofNat (2 * parityDefect n c π + C_c) ∧
          Q.abs (Gm_im m - FE_im m) ≤q Q.ofNat (2 * parityDefect n c π + C_c)) →
        inBoxScaled n lo hi FE_box →
        (∀ d, Q.abs (FE_box d - (if d % 2 = 0 then FE_re (H.neg_ms.getD (d / 2) 0) else FE_im (H.neg_ms.getD (d / 2) 0))) ≤q Q.ofNat C_rev) →
        Q.sumRange (fun j =>
          -(Q.divPos (qOfScaled (H.ap_nums.getD (i + j + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gp_re (i + j + 1) * Gp_re (i + j + 1) + Gp_im (i + j + 1) * Gp_im (i + j + 1)) +
          -(Q.divPos (qOfScaled (H.am_nums.getD (i + j + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
            (Gm_re (i + j + 1) * Gm_re (i + j + 1) + Gm_im (i + j + 1) * Gm_im (i + j + 1))) rem ≤q
        Q.ofNat (n * n) * (
          qOfScaled (sPSD1 - sPSD0) (2 * H.a_den * SA * SA) hD1 +
          qOfScaled (sNeg1 - sNeg0) (2 * H.a_den * SB * SB) hD2 +
          qOfScaled (sLam1 - sLam0) (SA * SB) hD3 +
          qOfScaled (2 * (rem : Int)) SF SF_pos +
          Q.sumRange (fun j => mode53DefectWeight H hden lf (i + j)) rem) +
        Q.ofNat n * Q.sumRange (fun j =>
          (qOfScaled (lf.kcE.getD (i + j) 0) SF SF_pos * FE_re (i + j + 1) +
           qOfScaled (lf.ksE.getD (i + j) 0) SF SF_pos * FE_im (i + j + 1)) +
          (qOfScaled (lf.kcO.getD (i + j) 0) SF SF_pos * FO_re (i + j + 1) +
           qOfScaled (lf.ksO.getD (i + j) 0) SF SF_pos * FO_im (i + j + 1))) rem +
        Q.ofNat n * C_rem := by
  intro hden hD1 hD2 hD3 i rem
  induction rem generalizing i with
  | zero =>
    intro sPSD0 sNeg0 sLam0 sPSD1 sNeg1 sLam1 _ h
    simp only [checkLeaf53CoeffsGo, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨Q.zero, ?_⟩
    intro n c π _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    simp only [Q.sumRange, Int.sub_self, Int.ofNat_zero, Int.mul_zero]
    simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.zero, Q.ofInt, Q.add, Q.mul, Q.le]; grind
  | succ rem ih =>
    intro sPSD0 sNeg0 sLam0 sPSD1 sNeg1 sLam1 hleK h
    have hf := checkHeaderCore_facts true H hH
    have hms := checkModeSignsGo_sound true H.tab.K H.ap_nums H.am_nums H.neg_ms 0 H.tab.K hf.hsigns i (by omega)
    simp only [Nat.zero_add, ↓reduceIte] at hms
    let m := i + 1
    let ap_m := H.ap_nums.getD m 0; let am_m := H.am_nums.getD m 0
    let alp_i := lf.alp.getD i 0; let bep_i := lf.bep.getD i 0
    let cE_i := lf.kcE.getD i 0; let sE_i := lf.ksE.getD i 0
    let cO_i := lf.kcO.getD i 0; let sO_i := lf.ksO.getD i 0
    have hap_nn : 0 ≤ ap_m := hms.1
    unfold checkLeaf53CoeffsGo at h; dsimp only at h
    obtain ⟨hchkO, h⟩ := ite_none_eq_some h
    have p3O := (Bool.and_eq_true _ _).mp hchkO
    have p2O := (Bool.and_eq_true _ _).mp p3O.1
    have p1O := (Bool.and_eq_true _ _).mp p2O.1
    have hloCO := decide_eq_true_eq.mp p1O.1; have hhiCO := decide_eq_true_eq.mp p1O.2
    have hloSO := decide_eq_true_eq.mp p2O.2; have hhiSO := decide_eq_true_eq.mp p3O.2
    have hdCO : Q.abs (-(qOfScaled ap_m H.a_den hden * qOfScaled alp_i SA SA_pos) - qOfScaled cO_i SF SF_pos) ≤q qOfScaled 1 SF SF_pos :=
      Q.le_of_eq_of_le (Q.abs_eq_of_eq (Q.sub_eq_sub (q_neg_mul_scaled ap_m alp_i H.a_den hden) (Q.eq_refl _)))
        (q_round_err_1 (-ap_m * alp_i) (H.a_den * SA) (Nat.mul_pos hden SA_pos) cO_i (by push_cast; exact hloCO) (by push_cast; exact hhiCO))
    have hdSO : Q.abs (-(qOfScaled ap_m H.a_den hden * qOfScaled bep_i SA SA_pos) - qOfScaled sO_i SF SF_pos) ≤q qOfScaled 1 SF SF_pos :=
      Q.le_of_eq_of_le (Q.abs_eq_of_eq (Q.sub_eq_sub (q_neg_mul_scaled ap_m bep_i H.a_den hden) (Q.eq_refl _)))
        (q_round_err_1 (-ap_m * bep_i) (H.a_den * SA) (Nat.mul_pos hden SA_pos) sO_i (by push_cast; exact hloSO) (by push_cast; exact hhiSO))
    -- Helper to merge single mode step with `ih`
    have hmerge : ∀ (dPSD dNeg dLam : Int) (C_mode : Q),
        checkLeaf53CoeffsGo H lo hi lf (i + 1) rem (sPSD0 + dPSD) (sNeg0 + dNeg) (sLam0 + dLam) = some (sPSD1, sNeg1, sLam1) →
        (∀ (n c : Nat) (π : Nat → Nat), IsPerm n π → ∀ (zh : QC), normSq zh ≈ Q.one → ∀ (T : Nat),
          1 ≤ n → 500 * parityDefect n c π ≤ n → ∀ (FE_box : Nat → Q),
          let Gp_re : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
          let Gp_im : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
          let Gm_re : Nat → Q := fun m => Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
          let Gm_im : Nat → Q := fun m => Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
          let FE_re : Nat → Q := fun m => Q.sumRange (fun j => if π j % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 j)).re else Q.zero) n
          let FE_im : Nat → Q := fun m => Q.sumRange (fun j => if π j % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 j)).im else Q.zero) n
          let FO_re : Nat → Q := fun m => Q.sumRange (fun j => if π j % 2 = 0 then Q.zero else (zetaPhase zh T m (rangeSum π 0 j)).re) n
          let FO_im : Nat → Q := fun m => Q.sumRange (fun j => if π j % 2 = 0 then Q.zero else (zetaPhase zh T m (rangeSum π 0 j)).im) n
          (∀ m, m ≤ H.tab.K →
            Q.abs (Gm_re m - FE_re m) ≤q Q.ofNat (2 * parityDefect n c π + C_c) ∧
            Q.abs (Gm_im m - FE_im m) ≤q Q.ofNat (2 * parityDefect n c π + C_c)) →
          inBoxScaled n lo hi FE_box →
          (∀ d, Q.abs (FE_box d - (if d % 2 = 0 then FE_re (H.neg_ms.getD (d / 2) 0) else FE_im (H.neg_ms.getD (d / 2) 0))) ≤q Q.ofNat C_rev) →
          -(Q.divPos (qOfScaled ap_m H.a_den hden) (Q.ofInt 2) (by decide)) * (Gp_re m * Gp_re m + Gp_im m * Gp_im m) +
          -(Q.divPos (qOfScaled am_m H.a_den hden) (Q.ofInt 2) (by decide)) * (Gm_re m * Gm_re m + Gm_im m * Gm_im m) ≤q
          Q.ofNat (n * n) * (
            qOfScaled dPSD (2 * H.a_den * SA * SA) hD1 +
            qOfScaled dNeg (2 * H.a_den * SB * SB) hD2 +
            qOfScaled dLam (SA * SB) hD3 +
            qOfScaled 2 SF SF_pos +
            mode53DefectWeight H hden lf i) +
          Q.ofNat n * ((qOfScaled cE_i SF SF_pos * FE_re m + qOfScaled sE_i SF SF_pos * FE_im m) +
                       (qOfScaled cO_i SF SF_pos * FO_re m + qOfScaled sO_i SF SF_pos * FO_im m)) +
          Q.ofNat n * C_mode) →
        ∃ C_rem : Q, ∀ (n c : Nat) (π : Nat → Nat), IsPerm n π → ∀ (zh : QC), normSq zh ≈ Q.one → ∀ (T : Nat),
          1 ≤ n → 500 * parityDefect n c π ≤ n → ∀ (FE_box : Nat → Q),
          let Gp_re : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
          let Gp_im : Nat → Q := fun m => Q.sumRange (fun j => (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
          let Gm_re : Nat → Q := fun m => Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).re) (n + 1)
          let Gm_im : Nat → Q := fun m => Q.sumRange (fun j => paritySign (1 - c) * paritySign (rangeSum π 0 j) * (zetaPhase zh T m (rangeSum π 0 j)).im) (n + 1)
          let FE_re : Nat → Q := fun m => Q.sumRange (fun j => if π j % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 j)).re else Q.zero) n
          let FE_im : Nat → Q := fun m => Q.sumRange (fun j => if π j % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 j)).im else Q.zero) n
          let FO_re : Nat → Q := fun m => Q.sumRange (fun j => if π j % 2 = 0 then Q.zero else (zetaPhase zh T m (rangeSum π 0 j)).re) n
          let FO_im : Nat → Q := fun m => Q.sumRange (fun j => if π j % 2 = 0 then Q.zero else (zetaPhase zh T m (rangeSum π 0 j)).im) n
          (∀ m, m ≤ H.tab.K →
            Q.abs (Gm_re m - FE_re m) ≤q Q.ofNat (2 * parityDefect n c π + C_c) ∧
            Q.abs (Gm_im m - FE_im m) ≤q Q.ofNat (2 * parityDefect n c π + C_c)) →
          inBoxScaled n lo hi FE_box →
          (∀ d, Q.abs (FE_box d - (if d % 2 = 0 then FE_re (H.neg_ms.getD (d / 2) 0) else FE_im (H.neg_ms.getD (d / 2) 0))) ≤q Q.ofNat C_rev) →
          Q.sumRange (fun j =>
            -(Q.divPos (qOfScaled (H.ap_nums.getD (i + j + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
              (Gp_re (i + j + 1) * Gp_re (i + j + 1) + Gp_im (i + j + 1) * Gp_im (i + j + 1)) +
            -(Q.divPos (qOfScaled (H.am_nums.getD (i + j + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
              (Gm_re (i + j + 1) * Gm_re (i + j + 1) + Gm_im (i + j + 1) * Gm_im (i + j + 1))) (rem + 1) ≤q
          Q.ofNat (n * n) * (
            qOfScaled (sPSD1 - sPSD0) (2 * H.a_den * SA * SA) hD1 +
            qOfScaled (sNeg1 - sNeg0) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled (sLam1 - sLam0) (SA * SB) hD3 +
            qOfScaled (2 * ((rem + 1 : Nat) : Int)) SF SF_pos +
            Q.sumRange (fun j => mode53DefectWeight H hden lf (i + j)) (rem + 1)) +
          Q.ofNat n * Q.sumRange (fun j =>
            (qOfScaled (lf.kcE.getD (i + j) 0) SF SF_pos * FE_re (i + j + 1) +
             qOfScaled (lf.ksE.getD (i + j) 0) SF SF_pos * FE_im (i + j + 1)) +
            (qOfScaled (lf.kcO.getD (i + j) 0) SF SF_pos * FO_re (i + j + 1) +
             qOfScaled (lf.ksO.getD (i + j) 0) SF SF_pos * FO_im (i + j + 1))) (rem + 1) +
          Q.ofNat n * C_rem := by
      intro dPSD dNeg dLam C_mode hrest hstep
      obtain ⟨C_ih, hih⟩ := ih (i + 1) (sPSD0 + dPSD) (sNeg0 + dNeg) (sLam0 + dLam) sPSD1 sNeg1 sLam1 (by omega) hrest
      refine ⟨C_mode + C_ih, fun n c π hp zh hu T hn1 hdef FE_box => ?_⟩
      intro Gp_re Gp_im Gm_re Gm_im FE_re FE_im FO_re FO_im hcan hin hbox_err
      have hs := hstep n c π hp zh hu T hn1 hdef FE_box hcan hin hbox_err
      have hi' := hih n c π hp zh hu T hn1 hdef FE_box hcan hin hbox_err
      have hshL := Q.sumRange_shift (fun j =>
        -(Q.divPos (qOfScaled (H.ap_nums.getD (i + j + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
          (Gp_re (i + j + 1) * Gp_re (i + j + 1) + Gp_im (i + j + 1) * Gp_im (i + j + 1)) +
        -(Q.divPos (qOfScaled (H.am_nums.getD (i + j + 1) 0) H.a_den hden) (Q.ofInt 2) (by decide)) *
          (Gm_re (i + j + 1) * Gm_re (i + j + 1) + Gm_im (i + j + 1) * Gm_im (i + j + 1))) rem
      have hsh1 := Q.sumRange_shift (fun j =>
        (qOfScaled (lf.kcE.getD (i + j) 0) SF SF_pos * FE_re (i + j + 1) +
         qOfScaled (lf.ksE.getD (i + j) 0) SF SF_pos * FE_im (i + j + 1)) +
        (qOfScaled (lf.kcO.getD (i + j) 0) SF SF_pos * FO_re (i + j + 1) +
         qOfScaled (lf.ksO.getD (i + j) 0) SF SF_pos * FO_im (i + j + 1))) rem
      have hshW := Q.sumRange_shift (fun j => mode53DefectWeight H hden lf (i + j)) rem
      have hadd := Q.add_le_add hs (by simpa only [show ∀ j, i + 1 + j = i + (j + 1) by intro j; omega] using hi')
      have hcomb_q : ∀ (a1 b1 c1 a2 b2 c2 : Q), (a1 + b1 + c1) + (a2 + b2 + c2) ≈ (a1 + a2) + (b1 + b2) + (c1 + c2) :=
        fun a1 b1 c1 a2 b2 c2 => by simp only [Q.add_def, Q.add, Q.eq]; grind
      have hqadd : ∀ (x y : Int) (D : Nat) (hD : 0 < D), qOfScaled x D hD + qOfScaled y D hD ≈ qOfScaled (x + y) D hD :=
        fun x y D hD => by simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; grind
      have hC1 : (qOfScaled dPSD (2 * H.a_den * SA * SA) hD1 + qOfScaled dNeg (2 * H.a_den * SB * SB) hD2 +
                  qOfScaled dLam (SA * SB) hD3 + qOfScaled 2 SF SF_pos + mode53DefectWeight H hden lf i) +
                 (qOfScaled (sPSD1 - (sPSD0 + dPSD)) (2 * H.a_den * SA * SA) hD1 +
                  qOfScaled (sNeg1 - (sNeg0 + dNeg)) (2 * H.a_den * SB * SB) hD2 +
                  qOfScaled (sLam1 - (sLam0 + dLam)) (SA * SB) hD3 + qOfScaled (2 * (rem : Int)) SF SF_pos +
                  Q.sumRange (fun j => mode53DefectWeight H hden lf (i + (j + 1))) rem) ≈
                 qOfScaled (sPSD1 - sPSD0) (2 * H.a_den * SA * SA) hD1 +
                 qOfScaled (sNeg1 - sNeg0) (2 * H.a_den * SB * SB) hD2 +
                 qOfScaled (sLam1 - sLam0) (SA * SB) hD3 + qOfScaled (2 * ((rem + 1 : Nat) : Int)) SF SF_pos +
                 Q.sumRange (fun j => mode53DefectWeight H hden lf (i + j)) (rem + 1) := by
        have h5 : ∀ a1 b1 c1 d1 e1 a2 b2 c2 d2 e2 : Q,
            (a1 + b1 + c1 + d1 + e1) + (a2 + b2 + c2 + d2 + e2) ≈
            (a1 + a2) + (b1 + b2) + (c1 + c2) + (d1 + d2) + (e1 + e2) :=
          fun a1 b1 c1 d1 e1 a2 b2 c2 d2 e2 => by simp only [Q.add_def, Q.add, Q.eq]; grind
        have e1 : dPSD + (sPSD1 - (sPSD0 + dPSD)) = sPSD1 - sPSD0 := by omega
        have e2 : dNeg + (sNeg1 - (sNeg0 + dNeg)) = sNeg1 - sNeg0 := by omega
        have e3 : dLam + (sLam1 - (sLam0 + dLam)) = sLam1 - sLam0 := by omega
        have e4 : (2 : Int) + 2 * (rem : Int) = 2 * ((rem + 1 : Nat) : Int) := by push_cast; omega
        refine Q.eq_trans (h5 _ _ _ _ _ _ _ _ _ _) (Q.add_eq_add (Q.add_eq_add (Q.add_eq_add (Q.add_eq_add ?_ ?_) ?_) ?_) ?_)
        · rw [← e1]; exact hqadd _ _ _ _
        · rw [← e2]; exact hqadd _ _ _ _
        · rw [← e3]; exact hqadd _ _ _ _
        · rw [← e4]; exact hqadd _ _ _ _
        · have h0 : i + 0 = i := Nat.add_zero i; rw [h0] at hshW; exact hshW.symm
      have hR1 := Q.eq_trans (Q.left_distrib (Q.ofNat (n * n)) _ _).symm (Q.mul_eq_mul (Q.eq_refl _) hC1)
      have hR2 : Q.ofNat n * ((qOfScaled cE_i SF SF_pos * FE_re m + qOfScaled sE_i SF SF_pos * FE_im m) +
            (qOfScaled cO_i SF SF_pos * FO_re m + qOfScaled sO_i SF SF_pos * FO_im m)) +
          Q.ofNat n * Q.sumRange (fun j =>
            (qOfScaled (lf.kcE.getD (i + (j + 1)) 0) SF SF_pos * FE_re (i + (j + 1) + 1) +
             qOfScaled (lf.ksE.getD (i + (j + 1)) 0) SF SF_pos * FE_im (i + (j + 1) + 1)) +
            (qOfScaled (lf.kcO.getD (i + (j + 1)) 0) SF SF_pos * FO_re (i + (j + 1) + 1) +
             qOfScaled (lf.ksO.getD (i + (j + 1)) 0) SF SF_pos * FO_im (i + (j + 1) + 1))) rem ≈
          Q.ofNat n * Q.sumRange (fun j =>
            (qOfScaled (lf.kcE.getD (i + j) 0) SF SF_pos * FE_re (i + j + 1) +
             qOfScaled (lf.ksE.getD (i + j) 0) SF SF_pos * FE_im (i + j + 1)) +
            (qOfScaled (lf.kcO.getD (i + j) 0) SF SF_pos * FO_re (i + j + 1) +
             qOfScaled (lf.ksO.getD (i + j) 0) SF SF_pos * FO_im (i + j + 1))) (rem + 1) := by
        refine Q.eq_trans (Q.left_distrib _ _ _).symm (Q.mul_eq_mul (Q.eq_refl _) ?_)
        have h0 : i + 0 = i := Nat.add_zero i
        dsimp only [cE_i, sE_i, cO_i, sO_i, m]; rw [h0] at hsh1; exact hsh1.symm
      have hR3 := (Q.left_distrib (Q.ofNat n) C_mode C_ih).symm
      have h0L : i + 0 = i := Nat.add_zero i
      rw [h0L] at hshL
      exact Q.le_of_eq_of_le hshL (Q.le_of_le_of_eq hadd (Q.eq_trans (hcomb_q _ _ _ _ _ _) (Q.add_eq_add (Q.add_eq_add hR1 hR2) hR3)))
    cases hfn : findNegIdx H.neg_ms m 0 with
    | none =>
      rw [hfn] at h
      have ham_nn : 0 ≤ am_m := hms.2.2 (by change (findNegIdx H.neg_ms m 0).isSome = false; rw [hfn]; rfl)
      obtain ⟨hchkE, h⟩ := ite_none_eq_some h
      have p3E := (Bool.and_eq_true _ _).mp hchkE
      have p2E := (Bool.and_eq_true _ _).mp p3E.1
      have p1E := (Bool.and_eq_true _ _).mp p2E.1
      have hloCE := decide_eq_true_eq.mp p1E.1; have hhiCE := decide_eq_true_eq.mp p1E.2
      have hloSE := decide_eq_true_eq.mp p2E.2; have hhiSE := decide_eq_true_eq.mp p3E.2
      let alm_i := lf.alm.getD i 0; let bem_i := lf.bem.getD i 0
      let kpC := -(qOfScaled ap_m H.a_den hden * qOfScaled alp_i SA SA_pos)
      let kpS := -(qOfScaled ap_m H.a_den hden * qOfScaled bep_i SA SA_pos)
      let kmC := -(qOfScaled am_m H.a_den hden * qOfScaled alm_i SA SA_pos)
      let kmS := -(qOfScaled am_m H.a_den hden * qOfScaled bem_i SA SA_pos)
      have hdCE : Q.abs ((kpC + kmC) - qOfScaled cE_i SF SF_pos) ≤q qOfScaled 1 SF SF_pos :=
        Q.le_of_eq_of_le (Q.abs_eq_of_eq (Q.sub_eq_sub (q_53_pos_lin_scaled ap_m alp_i am_m alm_i H.a_den hden) (Q.eq_refl _)))
          (q_round_err_1 (-ap_m * alp_i - am_m * alm_i) (H.a_den * SA) (Nat.mul_pos hden SA_pos) cE_i (by push_cast; exact hloCE) (by push_cast; exact hhiCE))
      have hdSE : Q.abs ((kpS + kmS) - qOfScaled sE_i SF SF_pos) ≤q qOfScaled 1 SF SF_pos :=
        Q.le_of_eq_of_le (Q.abs_eq_of_eq (Q.sub_eq_sub (q_53_pos_lin_scaled ap_m bep_i am_m bem_i H.a_den hden) (Q.eq_refl _)))
          (q_round_err_1 (-ap_m * bep_i - am_m * bem_i) (H.a_den * SA) (Nat.mul_pos hden SA_pos) sE_i (by push_cast; exact hloSE) (by push_cast; exact hhiSE))
      let C_mode : Q :=
        (qOfScaled 1 SF SF_pos + Q.abs (qOfScaled cO_i SF SF_pos)) +
        (qOfScaled 1 SF SF_pos + Q.abs (qOfScaled sO_i SF SF_pos)) +
        (Q.abs kmC + Q.abs kmS) * Q.ofNat C_c
      refine hmerge (ap_m * (alp_i * alp_i + bep_i * bep_i) + am_m * (alm_i * alm_i + bem_i * bem_i)) 0 0 C_mode
        (by simpa only [Int.add_zero, Int.add_assoc] using h) (fun n c π hp zh hu T hn1 hdef FE_box => ?_)
      intro Gp_re Gp_im Gm_re Gm_im FE_re FE_im FO_re FO_im hcan hin hbox_err
      have hpsd_p := psd_scaled_bound' n (qOfScaled ap_m H.a_den hden) (Gp_re m) (Gp_im m)
        (qOfScaled alp_i SA SA_pos) (qOfScaled bep_i SA SA_pos) (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega)
      have hpsd_m := psd_scaled_bound' n (qOfScaled am_m H.a_den hden) (Gm_re m) (Gm_im m)
        (qOfScaled alm_i SA SA_pos) (qOfScaled bem_i SA SA_pos) (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega)
      have hGp_re_eq := gp_eq_fe_fo_plus_end π (fun j => (zetaPhase zh T m (rangeSum π 0 j)).re) n
      have hGp_im_eq := gp_eq_fe_fo_plus_end π (fun j => (zetaPhase zh T m (rangeSum π 0 j)).im) n
      have hFEFO_re := fe_plus_fo_abs_le_n π (fun j => (zetaPhase zh T m (rangeSum π 0 j)).re) n (fun j _ => unit_abs_re_le_one _ (normSq_zetaPhase zh hu T m _))
      have hFEFO_im := fe_plus_fo_abs_le_n π (fun j => (zetaPhase zh T m (rangeSum π 0 j)).im) n (fun j _ => unit_abs_im_le_one _ (normSq_zetaPhase zh hu T m _))
      have hcm := hcan m (by omega)
      have hlC := lin_53_defect_coord n kpC kmC (qOfScaled cE_i SF SF_pos) (qOfScaled cO_i SF SF_pos)
        (Gp_re m) (Gm_re m) (FE_re m) (FO_re m) (zetaPhase zh T m (rangeSum π 0 n)).re (Q.ofNat (2 * parityDefect n c π + C_c))
        hGp_re_eq (unit_abs_re_le_one _ (normSq_zetaPhase zh hu T m _)) hcm.1
        (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) hdCE hdCO hFEFO_re
      have hlS := lin_53_defect_coord n kpS kmS (qOfScaled sE_i SF SF_pos) (qOfScaled sO_i SF SF_pos)
        (Gp_im m) (Gm_im m) (FE_im m) (FO_im m) (zetaPhase zh T m (rangeSum π 0 n)).im (Q.ofNat (2 * parityDefect n c π + C_c))
        hGp_im_eq (unit_abs_im_le_one _ (normSq_zetaPhase zh hu T m _)) hcm.2
        (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) hdSE hdSO hFEFO_im
      -- Bound n * (|kmC| + |kmS|) * (2 * D) ≤ n^2 * mode53DefectWeight
      have hkm_abs : Q.abs kmC + Q.abs kmS ≈
          qOfScaled (am_m * ((alm_i.natAbs + bem_i.natAbs : Nat) : Int)) (H.a_den * SA) (Nat.mul_pos hden SA_pos) := by
        have h1 : Q.abs kmC ≈ qOfScaled (am_m * (alm_i.natAbs : Int)) (H.a_den * SA) (Nat.mul_pos hden SA_pos) := by
          have ha : Q.abs (qOfScaled (-am_m * alm_i) (H.a_den * SA) (Nat.mul_pos hden SA_pos)) ≈
              qOfScaled (am_m * (alm_i.natAbs : Int)) (H.a_den * SA) (Nat.mul_pos hden SA_pos) := by
            simp only [qOfScaled, Q.abs, Q.eq, Int.ofNat_eq_natCast]
            have hnat : (-am_m * alm_i).natAbs = am_m.natAbs * alm_i.natAbs := by
              rw [Int.natAbs_mul, Int.natAbs_neg]
            have ham_abs : (am_m.natAbs : Int) = am_m := Int.natAbs_of_nonneg ham_nn
            rw [hnat]; simp only [Int.natCast_mul]; rw [ham_abs]
          exact Q.eq_trans (Q.abs_eq_of_eq (q_neg_mul_scaled am_m alm_i H.a_den hden)) ha
        have h2 : Q.abs kmS ≈ qOfScaled (am_m * (bem_i.natAbs : Int)) (H.a_den * SA) (Nat.mul_pos hden SA_pos) := by
          have ha : Q.abs (qOfScaled (-am_m * bem_i) (H.a_den * SA) (Nat.mul_pos hden SA_pos)) ≈
              qOfScaled (am_m * (bem_i.natAbs : Int)) (H.a_den * SA) (Nat.mul_pos hden SA_pos) := by
            simp only [qOfScaled, Q.abs, Q.eq, Int.ofNat_eq_natCast]
            have hnat : (-am_m * bem_i).natAbs = am_m.natAbs * bem_i.natAbs := by
              rw [Int.natAbs_mul, Int.natAbs_neg]
            have ham_abs : (am_m.natAbs : Int) = am_m := Int.natAbs_of_nonneg ham_nn
            rw [hnat]; simp only [Int.natCast_mul]; rw [ham_abs]
          exact Q.eq_trans (Q.abs_eq_of_eq (q_neg_mul_scaled am_m bem_i H.a_den hden)) ha
        refine Q.eq_trans (Q.add_eq_add h1 h2) ?_
        simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; push_cast; grind
      have hD_bd : Q.ofNat n * ((Q.abs kmC + Q.abs kmS) * Q.ofNat (2 * parityDefect n c π)) ≤q
          Q.ofNat (n * n) * mode53DefectWeight H hden lf i := by
        have hmw : mode53DefectWeight H hden lf i =
            qOfScaled (am_m * ((alm_i.natAbs + bem_i.natAbs : Nat) : Int)) (250 * H.a_den * SA)
              (Nat.mul_pos (Nat.mul_pos (by decide) hden) SA_pos) := by
          unfold mode53DefectWeight; dsimp only [m, am_m, alm_i, bem_i]; rw [hfn]; push_cast; rfl
        rw [hmw]
        have hL := Q.mul_eq_mul (Q.eq_refl (Q.ofNat n)) (Q.mul_eq_mul hkm_abs (Q.eq_refl (Q.ofNat (2 * parityDefect n c π))))
        refine Q.le_of_eq_of_le hL ?_
        simp only [qOfScaled, Q.mul_def, Q.ofNat, Q.mul, Q.le]
        have h500 : (500 : Int) * (parityDefect n c π : Int) ≤ (n : Int) := by exact_mod_cast hdef
        have hnn_w : (0 : Int) ≤ am_m * ((alm_i.natAbs : Int) + (bem_i.natAbs : Int)) :=
          Int.mul_nonneg ham_nn (by omega)
        have hnn_f : (0 : Int) ≤ (n : Int) * (am_m * ((alm_i.natAbs : Int) + (bem_i.natAbs : Int))) * ((H.a_den : Int) * (SA : Int)) :=
          Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg n) hnn_w) (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        have hm := Int.mul_le_mul_of_nonneg_left h500 hnn_f
        simp only [Int.natCast_mul, Int.natCast_add]; grind
      -- Combine PSD constants and linear bounds
      have hlin_sum : Q.ofNat n * (kpC * Gp_re m + kpS * Gp_im m) + Q.ofNat n * (kmC * Gm_re m + kmS * Gm_im m) ≤q
          Q.ofNat (n * n) * (qOfScaled 2 SF SF_pos + mode53DefectWeight H hden lf i) +
          Q.ofNat n * ((qOfScaled cE_i SF SF_pos * FE_re m + qOfScaled sE_i SF SF_pos * FE_im m) +
                       (qOfScaled cO_i SF SF_pos * FO_re m + qOfScaled sO_i SF SF_pos * FO_im m)) +
          Q.ofNat n * C_mode := by
        have h1 := Q.add_le_add hlC hlS
        have hmul := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) h1
        have hL_eq : Q.ofNat n * (kpC * Gp_re m + kpS * Gp_im m) + Q.ofNat n * (kmC * Gm_re m + kmS * Gm_im m) ≈
            Q.ofNat n * ((kpC * Gp_re m + kmC * Gm_re m) + (kpS * Gp_im m + kmS * Gm_im m)) := by
          have ha : (kpC * Gp_re m + kpS * Gp_im m) + (kmC * Gm_re m + kmS * Gm_im m) ≈
              (kpC * Gp_re m + kmC * Gm_re m) + (kpS * Gp_im m + kmS * Gm_im m) := by simp only [Q.add_def, Q.add, Q.eq]; grind
          exact Q.eq_trans (Q.left_distrib _ _ _).symm (Q.mul_eq_mul (Q.eq_refl _) ha)
        have hR_eq : Q.ofNat n * (((qOfScaled cE_i SF SF_pos * FE_re m + qOfScaled cO_i SF SF_pos * FO_re m) +
              qOfScaled 1 SF SF_pos * Q.ofNat n + (qOfScaled 1 SF SF_pos + Q.abs (qOfScaled cO_i SF SF_pos)) +
              Q.abs kmC * Q.ofNat (2 * parityDefect n c π + C_c)) +
            ((qOfScaled sE_i SF SF_pos * FE_im m + qOfScaled sO_i SF SF_pos * FO_im m) +
              qOfScaled 1 SF SF_pos * Q.ofNat n + (qOfScaled 1 SF SF_pos + Q.abs (qOfScaled sO_i SF SF_pos)) +
              Q.abs kmS * Q.ofNat (2 * parityDefect n c π + C_c))) ≈
            (Q.ofNat (n * n) * qOfScaled 2 SF SF_pos +
             Q.ofNat n * ((Q.abs kmC + Q.abs kmS) * Q.ofNat (2 * parityDefect n c π))) +
            Q.ofNat n * ((qOfScaled cE_i SF SF_pos * FE_re m + qOfScaled sE_i SF SF_pos * FE_im m) +
                         (qOfScaled cO_i SF SF_pos * FO_re m + qOfScaled sO_i SF SF_pos * FO_im m)) +
            Q.ofNat n * C_mode := by
          have h2n : Q.ofNat n * (qOfScaled 1 SF SF_pos * Q.ofNat n + qOfScaled 1 SF SF_pos * Q.ofNat n) ≈
              Q.ofNat (n * n) * qOfScaled 2 SF SF_pos := by
            simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.eq]; push_cast; grind
          have hkm_sp : Q.abs kmC * Q.ofNat (2 * parityDefect n c π + C_c) + Q.abs kmS * Q.ofNat (2 * parityDefect n c π + C_c) ≈
              (Q.abs kmC + Q.abs kmS) * Q.ofNat (2 * parityDefect n c π) + (Q.abs kmC + Q.abs kmS) * Q.ofNat C_c := by
            have hadd_n : Q.ofNat (2 * parityDefect n c π + C_c) ≈ Q.ofNat (2 * parityDefect n c π) + Q.ofNat C_c := by
              simp only [Q.add_def, Q.ofNat, Q.add, Q.eq]; push_cast; grind
            have h1' : (Q.abs kmC + Q.abs kmS) * Q.ofNat (2 * parityDefect n c π + C_c) ≈
                (Q.abs kmC + Q.abs kmS) * Q.ofNat (2 * parityDefect n c π) + (Q.abs kmC + Q.abs kmS) * Q.ofNat C_c :=
              Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) hadd_n) (Q.left_distrib _ _ _)
            have h2' : Q.abs kmC * Q.ofNat (2 * parityDefect n c π + C_c) + Q.abs kmS * Q.ofNat (2 * parityDefect n c π + C_c) ≈
                (Q.abs kmC + Q.abs kmS) * Q.ofNat (2 * parityDefect n c π + C_c) := by
              simp only [Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; grind
            exact Q.eq_trans h2' h1'
          have hinner : ((qOfScaled cE_i SF SF_pos * FE_re m + qOfScaled cO_i SF SF_pos * FO_re m) +
              qOfScaled 1 SF SF_pos * Q.ofNat n + (qOfScaled 1 SF SF_pos + Q.abs (qOfScaled cO_i SF SF_pos)) +
              Q.abs kmC * Q.ofNat (2 * parityDefect n c π + C_c)) +
            ((qOfScaled sE_i SF SF_pos * FE_im m + qOfScaled sO_i SF SF_pos * FO_im m) +
              qOfScaled 1 SF SF_pos * Q.ofNat n + (qOfScaled 1 SF SF_pos + Q.abs (qOfScaled sO_i SF SF_pos)) +
              Q.abs kmS * Q.ofNat (2 * parityDefect n c π + C_c)) ≈
            ((qOfScaled 1 SF SF_pos * Q.ofNat n + qOfScaled 1 SF SF_pos * Q.ofNat n) +
             (Q.abs kmC + Q.abs kmS) * Q.ofNat (2 * parityDefect n c π)) +
            ((qOfScaled cE_i SF SF_pos * FE_re m + qOfScaled sE_i SF SF_pos * FE_im m) +
             (qOfScaled cO_i SF SF_pos * FO_re m + qOfScaled sO_i SF SF_pos * FO_im m)) + C_mode := by
            have ha : ∀ a1 a2 r1 b1 k1 c1 c2 r2 b2 k2 : Q,
                ((a1 + a2) + r1 + b1 + k1) + ((c1 + c2) + r2 + b2 + k2) ≈
                (r1 + r2) + ((a1 + c1) + (a2 + c2)) + (b1 + b2) + (k1 + k2) :=
              fun a1 a2 r1 b1 k1 c1 c2 r2 b2 k2 => by simp only [Q.add_def, Q.add, Q.eq]; grind
            have hb : ∀ r eo b d1 d2 : Q, r + eo + b + (d1 + d2) ≈ (r + d1) + eo + (b + d2) :=
              fun r eo b d1 d2 => by simp only [Q.add_def, Q.add, Q.eq]; grind
            exact Q.eq_trans (ha _ _ _ _ _ _ _ _ _ _) (Q.eq_trans (Q.add_eq_add (Q.eq_refl _) hkm_sp) (hb _ _ _ _ _))
          refine Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) hinner) ?_
          exact Q.eq_trans (Q.left_distrib _ _ _)
            (Q.add_eq_add (Q.eq_trans (Q.left_distrib _ _ _)
              (Q.add_eq_add (Q.eq_trans (Q.left_distrib _ _ _) (Q.add_eq_add h2n (Q.eq_refl _))) (Q.eq_refl _))) (Q.eq_refl _))
        have hle1 := Q.le_of_eq_of_le hL_eq (Q.le_of_le_of_eq hmul hR_eq)
        exact Q.le_of_le_of_eq
          (Q.le_trans hle1 (Q.add_le_add (Q.add_le_add (Q.add_le_add (Q.le_refl _) hD_bd) (Q.le_refl _)) (Q.le_refl _)))
          (Q.add_eq_add (Q.add_eq_add (Q.left_distrib _ _ _).symm (Q.eq_refl _)) (Q.eq_refl _))
      have hcomb := Q.add_le_add hpsd_p hpsd_m
      have hcst_eq : Q.divPos (qOfScaled ap_m H.a_den hden) (Q.ofInt 2) (by decide) *
            (qOfScaled alp_i SA SA_pos * qOfScaled alp_i SA SA_pos + qOfScaled bep_i SA SA_pos * qOfScaled bep_i SA SA_pos) +
          Q.divPos (qOfScaled am_m H.a_den hden) (Q.ofInt 2) (by decide) *
            (qOfScaled alm_i SA SA_pos * qOfScaled alm_i SA SA_pos + qOfScaled bem_i SA SA_pos * qOfScaled bem_i SA SA_pos) ≈
          qOfScaled (ap_m * (alp_i * alp_i + bep_i * bep_i) + am_m * (alm_i * alm_i + bem_i * bem_i)) (2 * H.a_den * SA * SA) hD1 := by
        refine Q.eq_trans (Q.add_eq_add (q_psd_const_scaled ap_m alp_i bep_i H.a_den hden) (q_psd_const_scaled am_m alm_i bem_i H.a_den hden)) ?_
        simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; grind
      have hre1 : (Q.ofNat (n * n) * (Q.divPos (qOfScaled ap_m H.a_den hden) (Q.ofInt 2) (by decide) *
              (qOfScaled alp_i SA SA_pos * qOfScaled alp_i SA SA_pos + qOfScaled bep_i SA SA_pos * qOfScaled bep_i SA SA_pos)) +
            Q.ofNat n * (kpC * Gp_re m + kpS * Gp_im m)) +
          (Q.ofNat (n * n) * (Q.divPos (qOfScaled am_m H.a_den hden) (Q.ofInt 2) (by decide) *
              (qOfScaled alm_i SA SA_pos * qOfScaled alm_i SA SA_pos + qOfScaled bem_i SA SA_pos * qOfScaled bem_i SA SA_pos)) +
            Q.ofNat n * (kmC * Gm_re m + kmS * Gm_im m)) ≈
          Q.ofNat (n * n) * qOfScaled (ap_m * (alp_i * alp_i + bep_i * bep_i) + am_m * (alm_i * alm_i + bem_i * bem_i)) (2 * H.a_den * SA * SA) hD1 +
          (Q.ofNat n * (kpC * Gp_re m + kpS * Gp_im m) + Q.ofNat n * (kmC * Gm_re m + kmS * Gm_im m)) := by
        have ha : ∀ a b c d : Q, (a + b) + (c + d) ≈ (a + c) + (b + d) := fun a b c d => by simp only [Q.add_def, Q.add, Q.eq]; grind
        exact Q.eq_trans (ha _ _ _ _) (Q.add_eq_add (Q.eq_trans (Q.left_distrib _ _ _).symm (Q.mul_eq_mul (Q.eq_refl _) hcst_eq)) (Q.eq_refl _))
      have htot := Q.le_trans (Q.le_of_le_of_eq hcomb hre1) (Q.add_le_add (Q.le_refl _) hlin_sum)
      have hfin : Q.ofNat (n * n) * qOfScaled (ap_m * (alp_i * alp_i + bep_i * bep_i) + am_m * (alm_i * alm_i + bem_i * bem_i)) (2 * H.a_den * SA * SA) hD1 +
          (Q.ofNat (n * n) * (qOfScaled 2 SF SF_pos + mode53DefectWeight H hden lf i) +
           Q.ofNat n * ((qOfScaled cE_i SF SF_pos * FE_re m + qOfScaled sE_i SF SF_pos * FE_im m) +
                        (qOfScaled cO_i SF SF_pos * FO_re m + qOfScaled sO_i SF SF_pos * FO_im m)) +
           Q.ofNat n * C_mode) ≈
          Q.ofNat (n * n) * (
            qOfScaled (ap_m * (alp_i * alp_i + bep_i * bep_i) + am_m * (alm_i * alm_i + bem_i * bem_i)) (2 * H.a_den * SA * SA) hD1 +
            qOfScaled 0 (2 * H.a_den * SB * SB) hD2 + qOfScaled 0 (SA * SB) hD3 +
            qOfScaled 2 SF SF_pos + mode53DefectWeight H hden lf i) +
          Q.ofNat n * ((qOfScaled cE_i SF SF_pos * FE_re m + qOfScaled sE_i SF SF_pos * FE_im m) +
                       (qOfScaled cO_i SF SF_pos * FO_re m + qOfScaled sO_i SF SF_pos * FO_im m)) +
          Q.ofNat n * C_mode := by
        have hz1 : qOfScaled 0 (2 * H.a_den * SB * SB) hD2 ≈ Q.zero := by simp only [qOfScaled, Q.zero, Q.ofInt, Q.eq]; grind
        have hz2 : qOfScaled 0 (SA * SB) hD3 ≈ Q.zero := by simp only [qOfScaled, Q.zero, Q.ofInt, Q.eq]; decide
        have ha : ∀ n2 a b1 b2 c d : Q, n2 * a + (n2 * (b1 + b2) + c + d) ≈ n2 * (a + Q.zero + Q.zero + b1 + b2) + c + d :=
          fun n2 a b1 b2 c d => by
            have h1 : n2 * a + (n2 * (b1 + b2) + c + d) ≈ (n2 * a + n2 * (b1 + b2)) + c + d := by simp only [Q.add_def, Q.add, Q.eq]; grind
            have h2 : a + (b1 + b2) ≈ a + Q.zero + Q.zero + b1 + b2 := by simp only [Q.add_def, Q.zero, Q.ofInt, Q.add, Q.eq]; grind
            exact Q.eq_trans h1 (Q.add_eq_add (Q.add_eq_add (Q.eq_trans (Q.left_distrib n2 _ _).symm (Q.mul_eq_mul (Q.eq_refl n2) h2)) (Q.eq_refl c)) (Q.eq_refl d))
        exact Q.eq_trans (ha _ _ _ _ _ _) (Q.add_eq_add (Q.add_eq_add (Q.mul_eq_mul (Q.eq_refl _)
          (Q.add_eq_add (Q.add_eq_add (Q.add_eq_add (Q.add_eq_add (Q.eq_refl _) hz1.symm) hz2.symm) (Q.eq_refl _)) (Q.eq_refl _))) (Q.eq_refl _)) (Q.eq_refl _))
      exact Q.le_of_le_of_eq htot hfin
    | some ni =>
      rw [hfn] at h
      have ham_neg : am_m < 0 := hms.2.1 (by change (findNegIdx H.neg_ms m 0).isSome = true; rw [hfn]; rfl)
      have hni := findNegIdx_some H.neg_ms m 0 ni hfn
      simp only [Nat.sub_zero] at hni
      let b_m := -am_m
      let dc := 2 * ni; let ds := 2 * ni + 1
      let lC := lo.getD dc 0; let uC := hi.getD dc 0
      let lS := lo.getD ds 0; let uS := hi.getD ds 0
      let lamC := lf.lam.getD dc 0; let lamS := lf.lam.getD ds 0
      obtain ⟨hchkE, h⟩ := ite_none_eq_some h
      have p3E := (Bool.and_eq_true _ _).mp hchkE
      have p2E := (Bool.and_eq_true _ _).mp p3E.1
      have p1E := (Bool.and_eq_true _ _).mp p2E.1
      have hloCE := decide_eq_true_eq.mp p1E.1; have hhiCE := decide_eq_true_eq.mp p1E.2
      have hloSE := decide_eq_true_eq.mp p2E.2; have hhiSE := decide_eq_true_eq.mp p3E.2
      let kpC := -(qOfScaled ap_m H.a_den hden * qOfScaled alp_i SA SA_pos)
      let kpS := -(qOfScaled ap_m H.a_den hden * qOfScaled bep_i SA SA_pos)
      let kmC := Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
        (qOfScaled lC SB SB_pos + qOfScaled uC SB SB_pos) - qOfScaled lamC SA SA_pos
      let kmS := Q.divPos (qOfScaled b_m H.a_den hden) (Q.ofInt 2) (by decide) *
        (qOfScaled lS SB SB_pos + qOfScaled uS SB SB_pos) - qOfScaled lamS SA SA_pos
      have hD_lin : 0 < 2 * H.a_den * SA * SB := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SA_pos) SB_pos
      have hdCE : Q.abs ((kpC + kmC) - qOfScaled cE_i SF SF_pos) ≤q qOfScaled 1 SF SF_pos :=
        Q.le_of_eq_of_le (Q.abs_eq_of_eq (Q.sub_eq_sub (q_53_neg_lin_scaled ap_m alp_i b_m lC uC lamC H.a_den hden) (Q.eq_refl _)))
          (q_round_err_1 _ (2 * H.a_den * SA * SB) hD_lin cE_i (by push_cast; exact hloCE) (by push_cast; exact hhiCE))
      have hdSE : Q.abs ((kpS + kmS) - qOfScaled sE_i SF SF_pos) ≤q qOfScaled 1 SF SF_pos :=
        Q.le_of_eq_of_le (Q.abs_eq_of_eq (Q.sub_eq_sub (q_53_neg_lin_scaled ap_m bep_i b_m lS uS lamS H.a_den hden) (Q.eq_refl _)))
          (q_round_err_1 _ (2 * H.a_den * SA * SB) hD_lin sE_i (by push_cast; exact hloSE) (by push_cast; exact hhiSE))
      let bQ := qOfScaled b_m H.a_den hden
      let C_quad : Q := bQ * Q.ofNat (C_c + C_rev + (C_c + C_rev) * (C_c + C_rev) + 2 * C_c + 2 * C_rev)
      let C_mode : Q :=
        (qOfScaled 1 SF SF_pos + Q.abs (qOfScaled cO_i SF SF_pos) + Q.abs kmC * Q.ofNat C_rev) +
        (qOfScaled 1 SF SF_pos + Q.abs (qOfScaled sO_i SF SF_pos) + Q.abs kmS * Q.ofNat C_rev) +
        (C_quad + C_quad)
      refine hmerge (ap_m * (alp_i * alp_i + bep_i * bep_i)) (b_m * (-lC * uC - lS * uS))
        ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) C_mode h
        (fun n c π hp zh hu T hn1 hdef FE_box => ?_)
      intro Gp_re Gp_im Gm_re Gm_im FE_re FE_im FO_re FO_im hcan hin hbox_err
      have hbm_nn : Q.zero ≤q bQ := by simp only [bQ, b_m, qOfScaled, Q.zero, Q.ofInt, Q.le]; omega
      have hinC := hin dc (by omega); have hinS := hin ds (by omega)
      have herrC := hbox_err dc; have herrS := hbox_err ds
      have hdc_mod : dc % 2 = 0 := by omega
      have hdc_div : dc / 2 = ni := by omega
      have hds_mod : ds % 2 = 1 := by omega
      have hds_div : ds / 2 = ni := by omega
      simp only [hdc_mod, hdc_div, ↓reduceIte, hni.2.2] at herrC
      simp only [hds_mod, hds_div, show (1 = 0) ↔ False by decide, ↓reduceIte, hni.2.2] at herrS
      -- Step 1: (b/2) * Gm^2 ≤ (b/2) * FE_box^2 + n^2 * b * 502/250000 + n * C_quad (both re and im!)
      have hcm := hcan m (by omega)
      have hFE_re_bd := fe_abs_le_half_n n π hp (fun j => (zetaPhase zh T m (rangeSum π 0 j)).re)
        (fun j _ => unit_abs_re_le_one _ (normSq_zetaPhase zh hu T m _))
      have hFE_im_bd := fe_abs_le_half_n n π hp (fun j => (zetaPhase zh T m (rangeSum π 0 j)).im)
        (fun j _ => unit_abs_im_le_one _ (normSq_zetaPhase zh hu T m _))
      have hsqC := neg_mode_sq_defect_bound n (parityDefect n c π) C_c C_rev bQ (Gm_re m) (FE_re m) (FE_box dc)
        hbm_nn hdef hn1 hFE_re_bd hcm.1 herrC
      have hsqS := neg_mode_sq_defect_bound n (parityDefect n c π) C_c C_rev bQ (Gm_im m) (FE_im m) (FE_box ds)
        hbm_nn hdef hn1 hFE_im_bd hcm.2 herrS
      -- Step 2: secant_scaled_bound on FE_box dc and FE_box ds!
      have hsecC := secant_scaled_bound n bQ (FE_box dc) (qOfScaled lC SB SB_pos) (qOfScaled uC SB SB_pos) lamC hbm_nn hinC.1 hinC.2
      have hsecS := secant_scaled_bound n bQ (FE_box ds) (qOfScaled lS SB SB_pos) (qOfScaled uS SB SB_pos) lamS hbm_nn hinS.1 hinS.2
      -- Step 3: PSD on Gp!
      have hpsd_p := psd_scaled_bound' n (qOfScaled ap_m H.a_den hden) (Gp_re m) (Gp_im m)
        (qOfScaled alp_i SA SA_pos) (qOfScaled bep_i SA SA_pos) (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega)
      -- Step 4: linear combination kp * Gp + km * FE_box using |FE_box - FE| ≤ C_rev!
      have hGp_re_eq := gp_eq_fe_fo_plus_end π (fun j => (zetaPhase zh T m (rangeSum π 0 j)).re) n
      have hGp_im_eq := gp_eq_fe_fo_plus_end π (fun j => (zetaPhase zh T m (rangeSum π 0 j)).im) n
      have hFEFO_re := fe_plus_fo_abs_le_n π (fun j => (zetaPhase zh T m (rangeSum π 0 j)).re) n (fun j _ => unit_abs_re_le_one _ (normSq_zetaPhase zh hu T m _))
      have hFEFO_im := fe_plus_fo_abs_le_n π (fun j => (zetaPhase zh T m (rangeSum π 0 j)).im) n (fun j _ => unit_abs_im_le_one _ (normSq_zetaPhase zh hu T m _))
      have hlC := lin_53_defect_coord n kpC kmC (qOfScaled cE_i SF SF_pos) (qOfScaled cO_i SF SF_pos)
        (Gp_re m) (FE_box dc) (FE_re m) (FO_re m) (zetaPhase zh T m (rangeSum π 0 n)).re (Q.ofNat C_rev)
        hGp_re_eq (unit_abs_re_le_one _ (normSq_zetaPhase zh hu T m _)) herrC
        (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) hdCE hdCO hFEFO_re
      have hlS := lin_53_defect_coord n kpS kmS (qOfScaled sE_i SF SF_pos) (qOfScaled sO_i SF SF_pos)
        (Gp_im m) (FE_box ds) (FE_im m) (FO_im m) (zetaPhase zh T m (rangeSum π 0 n)).im (Q.ofNat C_rev)
        hGp_im_eq (unit_abs_im_le_one _ (normSq_zetaPhase zh hu T m _)) herrS
        (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) hdSE hdSO hFEFO_im
      -- Combine Steps 1, 2, 3, 4!
      have hquad_eq : -(Q.divPos (qOfScaled am_m H.a_den hden) (Q.ofInt 2) (by decide)) * (Gm_re m * Gm_re m + Gm_im m * Gm_im m) ≈
          Q.divPos bQ (Q.ofInt 2) (by decide) * (Gm_re m * Gm_re m) + Q.divPos bQ (Q.ofInt 2) (by decide) * (Gm_im m * Gm_im m) := by
        have hneg_am : -(Q.divPos (qOfScaled am_m H.a_den hden) (Q.ofInt 2) (by decide)) ≈ Q.divPos bQ (Q.ofInt 2) (by decide) := by
          simp only [bQ, b_m, qOfScaled, Q.divPos, Q.invPos, Q.neg_def, Q.ofInt, Q.neg, Q.mul, Q.eq]
          have h2' : Int.toNat 2 = 2 := rfl; rw [h2']; grind
        exact Q.eq_trans (Q.mul_eq_mul hneg_am (Q.eq_refl _)) (Q.left_distrib _ _ _)
      have hmw_eq : bQ * qOfScaled 502 250000 (by decide) + bQ * qOfScaled 502 250000 (by decide) ≈ mode53DefectWeight H hden lf i := by
        unfold mode53DefectWeight; dsimp only [m, am_m, bQ, b_m]; rw [hfn]
        simp only [qOfScaled, Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq, Int.natCast_mul]; grind
      have hgm_bd : -(Q.divPos (qOfScaled am_m H.a_den hden) (Q.ofInt 2) (by decide)) * (Gm_re m * Gm_re m + Gm_im m * Gm_im m) ≤q
          Q.ofNat (n * n) * (
            qOfScaled (b_m * (-lC * uC - lS * uS)) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) (SA * SB) hD3 +
            mode53DefectWeight H hden lf i) +
          Q.ofNat n * (kmC * FE_box dc + kmS * FE_box ds) +
          Q.ofNat n * (C_quad + C_quad) := by
        have hC_tot := Q.le_trans hsqC (Q.add_le_add (Q.add_le_add hsecC (Q.le_refl _)) (Q.le_refl _))
        have hS_tot := Q.le_trans hsqS (Q.add_le_add (Q.add_le_add hsecS (Q.le_refl _)) (Q.le_refl _))
        have hboth := Q.le_of_eq_of_le hquad_eq (Q.add_le_add hC_tot hS_tot)
        have hq_eq : Q.divPos bQ (Q.ofInt 2) (by decide) * (-(qOfScaled lC SB SB_pos * qOfScaled uC SB SB_pos)) +
            Q.divPos bQ (Q.ofInt 2) (by decide) * (-(qOfScaled lS SB SB_pos * qOfScaled uS SB SB_pos)) ≈
            qOfScaled (b_m * (-lC * uC - lS * uS)) (2 * H.a_den * SB * SB) hD2 := by
          refine Q.eq_trans (Q.add_eq_add (q_secant_const_scaled b_m lC uC H.a_den hden) (q_secant_const_scaled b_m lS uS H.a_den hden)) ?_
          simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; grind
        have hlam_eq : (if 0 ≤ lamC then qOfScaled lamC SA SA_pos * qOfScaled uC SB SB_pos else qOfScaled lamC SA SA_pos * qOfScaled lC SB SB_pos) +
            (if 0 ≤ lamS then qOfScaled lamS SA SA_pos * qOfScaled uS SB SB_pos else qOfScaled lamS SA SA_pos * qOfScaled lS SB SB_pos) ≈
            qOfScaled ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) (SA * SB) hD3 := by
          have h1 : (if 0 ≤ lamC then qOfScaled lamC SA SA_pos * qOfScaled uC SB SB_pos else qOfScaled lamC SA SA_pos * qOfScaled lC SB SB_pos) ≈
              qOfScaled (if 0 ≤ lamC then lamC * uC else lamC * lC) (SA * SB) hD3 := by split <;> exact q_lam_const_scaled _ _
          have h2 : (if 0 ≤ lamS then qOfScaled lamS SA SA_pos * qOfScaled uS SB SB_pos else qOfScaled lamS SA SA_pos * qOfScaled lS SB SB_pos) ≈
              qOfScaled (if 0 ≤ lamS then lamS * uS else lamS * lS) (SA * SB) hD3 := by split <;> exact q_lam_const_scaled _ _
          refine Q.eq_trans (Q.add_eq_add h1 h2) ?_; simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; grind
        have hre : ((Q.ofNat (n * n) * (Q.divPos bQ (Q.ofInt 2) (by decide) * (-(qOfScaled lC SB SB_pos * qOfScaled uC SB SB_pos)) +
              (if 0 ≤ lamC then qOfScaled lamC SA SA_pos * qOfScaled uC SB SB_pos else qOfScaled lamC SA SA_pos * qOfScaled lC SB SB_pos)) +
              Q.ofNat n * (kmC * FE_box dc)) + Q.ofNat (n * n) * (bQ * qOfScaled 502 250000 (by decide)) + Q.ofNat n * C_quad) +
            ((Q.ofNat (n * n) * (Q.divPos bQ (Q.ofInt 2) (by decide) * (-(qOfScaled lS SB SB_pos * qOfScaled uS SB SB_pos)) +
              (if 0 ≤ lamS then qOfScaled lamS SA SA_pos * qOfScaled uS SB SB_pos else qOfScaled lamS SA SA_pos * qOfScaled lS SB SB_pos)) +
              Q.ofNat n * (kmS * FE_box ds)) + Q.ofNat (n * n) * (bQ * qOfScaled 502 250000 (by decide)) + Q.ofNat n * C_quad) ≈
            Q.ofNat (n * n) * (
              qOfScaled (b_m * (-lC * uC - lS * uS)) (2 * H.a_den * SB * SB) hD2 +
              qOfScaled ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) (SA * SB) hD3 +
              mode53DefectWeight H hden lf i) +
            Q.ofNat n * (kmC * FE_box dc + kmS * FE_box ds) +
            Q.ofNat n * (C_quad + C_quad) := by
          have ha : ∀ n2 n1 q1 l1 k1 w1 e1 q2 l2 k2 w2 e2 : Q,
              ((n2 * (q1 + l1) + n1 * k1) + n2 * w1 + n1 * e1) + ((n2 * (q2 + l2) + n1 * k2) + n2 * w2 + n1 * e2) ≈
              n2 * ((q1 + q2) + (l1 + l2) + (w1 + w2)) + n1 * (k1 + k2) + n1 * (e1 + e2) := by
            intro n2 n1 q1 l1 k1 w1 e1 q2 l2 k2 w2 e2
            have h1 : ((n2 * (q1 + l1) + n1 * k1) + n2 * w1 + n1 * e1) + ((n2 * (q2 + l2) + n1 * k2) + n2 * w2 + n1 * e2) ≈
                ((n2 * (q1 + l1) + n2 * (q2 + l2)) + (n2 * w1 + n2 * w2)) + (n1 * k1 + n1 * k2) + (n1 * e1 + n1 * e2) := by
              simp only [Q.add_def, Q.add, Q.eq]; grind
            have h2 : ((q1 + l1) + (q2 + l2)) + (w1 + w2) ≈ (q1 + q2) + (l1 + l2) + (w1 + w2) := by simp only [Q.add_def, Q.add, Q.eq]; grind
            have h3 : (n2 * (q1 + l1) + n2 * (q2 + l2)) + (n2 * w1 + n2 * w2) ≈ n2 * ((q1 + q2) + (l1 + l2) + (w1 + w2)) :=
              Q.eq_trans (Q.add_eq_add (Q.left_distrib n2 _ _).symm (Q.left_distrib n2 _ _).symm)
                (Q.eq_trans (Q.left_distrib n2 _ _).symm (Q.mul_eq_mul (Q.eq_refl n2) h2))
            exact Q.eq_trans h1 (Q.add_eq_add (Q.add_eq_add h3 (Q.left_distrib n1 _ _).symm) (Q.left_distrib n1 _ _).symm)
          exact Q.eq_trans (ha _ _ _ _ _ _ _ _ _ _ _ _)
            (Q.add_eq_add (Q.add_eq_add (Q.mul_eq_mul (Q.eq_refl _) (Q.add_eq_add (Q.add_eq_add hq_eq hlam_eq) hmw_eq)) (Q.eq_refl _)) (Q.eq_refl _))
        exact Q.le_of_le_of_eq hboth hre
      have hlin_sum : Q.ofNat n * (kpC * Gp_re m + kpS * Gp_im m) + Q.ofNat n * (kmC * FE_box dc + kmS * FE_box ds) ≤q
          Q.ofNat (n * n) * qOfScaled 2 SF SF_pos +
          Q.ofNat n * ((qOfScaled cE_i SF SF_pos * FE_re m + qOfScaled sE_i SF SF_pos * FE_im m) +
                       (qOfScaled cO_i SF SF_pos * FO_re m + qOfScaled sO_i SF SF_pos * FO_im m)) +
          Q.ofNat n * ((qOfScaled 1 SF SF_pos + Q.abs (qOfScaled cO_i SF SF_pos) + Q.abs kmC * Q.ofNat C_rev) +
                       (qOfScaled 1 SF SF_pos + Q.abs (qOfScaled sO_i SF SF_pos) + Q.abs kmS * Q.ofNat C_rev)) := by
        have hmul := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) (Q.add_le_add hlC hlS)
        have hL_eq : Q.ofNat n * (kpC * Gp_re m + kpS * Gp_im m) + Q.ofNat n * (kmC * FE_box dc + kmS * FE_box ds) ≈
            Q.ofNat n * ((kpC * Gp_re m + kmC * FE_box dc) + (kpS * Gp_im m + kmS * FE_box ds)) := by
          have ha : (kpC * Gp_re m + kpS * Gp_im m) + (kmC * FE_box dc + kmS * FE_box ds) ≈
              (kpC * Gp_re m + kmC * FE_box dc) + (kpS * Gp_im m + kmS * FE_box ds) := by simp only [Q.add_def, Q.add, Q.eq]; grind
          exact Q.eq_trans (Q.left_distrib _ _ _).symm (Q.mul_eq_mul (Q.eq_refl _) ha)
        have hR_eq : Q.ofNat n * (((qOfScaled cE_i SF SF_pos * FE_re m + qOfScaled cO_i SF SF_pos * FO_re m) +
              qOfScaled 1 SF SF_pos * Q.ofNat n + (qOfScaled 1 SF SF_pos + Q.abs (qOfScaled cO_i SF SF_pos)) + Q.abs kmC * Q.ofNat C_rev) +
            ((qOfScaled sE_i SF SF_pos * FE_im m + qOfScaled sO_i SF SF_pos * FO_im m) +
              qOfScaled 1 SF SF_pos * Q.ofNat n + (qOfScaled 1 SF SF_pos + Q.abs (qOfScaled sO_i SF SF_pos)) + Q.abs kmS * Q.ofNat C_rev)) ≈
            Q.ofNat (n * n) * qOfScaled 2 SF SF_pos +
            Q.ofNat n * ((qOfScaled cE_i SF SF_pos * FE_re m + qOfScaled sE_i SF SF_pos * FE_im m) +
                         (qOfScaled cO_i SF SF_pos * FO_re m + qOfScaled sO_i SF SF_pos * FO_im m)) +
            Q.ofNat n * ((qOfScaled 1 SF SF_pos + Q.abs (qOfScaled cO_i SF SF_pos) + Q.abs kmC * Q.ofNat C_rev) +
                         (qOfScaled 1 SF SF_pos + Q.abs (qOfScaled sO_i SF SF_pos) + Q.abs kmS * Q.ofNat C_rev)) := by
          have h2n : Q.ofNat n * (qOfScaled 1 SF SF_pos * Q.ofNat n + qOfScaled 1 SF SF_pos * Q.ofNat n) ≈
              Q.ofNat (n * n) * qOfScaled 2 SF SF_pos := by
            simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.eq]; push_cast; grind
          have ha : ∀ a1 a2 r1 b1 k1 c1 c2 r2 b2 k2 : Q,
              ((a1 + a2) + r1 + b1 + k1) + ((c1 + c2) + r2 + b2 + k2) ≈
              (r1 + r2) + ((a1 + c1) + (a2 + c2)) + ((b1 + k1) + (b2 + k2)) :=
            fun a1 a2 r1 b1 k1 c1 c2 r2 b2 k2 => by simp only [Q.add_def, Q.add, Q.eq]; grind
          refine Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (ha _ _ _ _ _ _ _ _ _ _)) ?_
          exact Q.eq_trans (Q.left_distrib _ _ _)
            (Q.add_eq_add (Q.eq_trans (Q.left_distrib _ _ _) (Q.add_eq_add h2n (Q.eq_refl _))) (Q.eq_refl _))
        exact Q.le_of_eq_of_le hL_eq (Q.le_of_le_of_eq hmul hR_eq)
      have hcomb := Q.add_le_add hpsd_p hgm_bd
      have hcst_p := q_psd_const_scaled ap_m alp_i bep_i H.a_den hden
      have hre_mid : (Q.ofNat (n * n) * (Q.divPos (qOfScaled ap_m H.a_den hden) (Q.ofInt 2) (by decide) *
              (qOfScaled alp_i SA SA_pos * qOfScaled alp_i SA SA_pos + qOfScaled bep_i SA SA_pos * qOfScaled bep_i SA SA_pos)) +
            Q.ofNat n * (kpC * Gp_re m + kpS * Gp_im m)) +
          (Q.ofNat (n * n) * (qOfScaled (b_m * (-lC * uC - lS * uS)) (2 * H.a_den * SB * SB) hD2 +
              qOfScaled ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) (SA * SB) hD3 +
              mode53DefectWeight H hden lf i) +
            Q.ofNat n * (kmC * FE_box dc + kmS * FE_box ds) + Q.ofNat n * (C_quad + C_quad)) ≈
          Q.ofNat (n * n) * (
            qOfScaled (ap_m * (alp_i * alp_i + bep_i * bep_i)) (2 * H.a_den * SA * SA) hD1 +
            qOfScaled (b_m * (-lC * uC - lS * uS)) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) (SA * SB) hD3 +
            mode53DefectWeight H hden lf i) +
          (Q.ofNat n * (kpC * Gp_re m + kpS * Gp_im m) + Q.ofNat n * (kmC * FE_box dc + kmS * FE_box ds)) +
          Q.ofNat n * (C_quad + C_quad) := by
        have ha : ∀ n2 a lp b c w lm eq : Q, (n2 * a + lp) + (n2 * (b + c + w) + lm + eq) ≈
            n2 * (a + b + c + w) + (lp + lm) + eq := fun n2 a lp b c w lm eq => by
          have h1 : (n2 * a + lp) + (n2 * (b + c + w) + lm + eq) ≈ (n2 * a + n2 * (b + c + w)) + (lp + lm) + eq := by
            simp only [Q.add_def, Q.add, Q.eq]; grind
          have h2 : a + (b + c + w) ≈ a + b + c + w := by simp only [Q.add_def, Q.add, Q.eq]; grind
          exact Q.eq_trans h1 (Q.add_eq_add (Q.add_eq_add (Q.eq_trans (Q.left_distrib n2 _ _).symm (Q.mul_eq_mul (Q.eq_refl n2) h2)) (Q.eq_refl _)) (Q.eq_refl _))
        exact Q.eq_trans (ha _ _ _ _ _ _ _ _)
          (Q.add_eq_add (Q.add_eq_add (Q.mul_eq_mul (Q.eq_refl _) (Q.add_eq_add (Q.add_eq_add (Q.add_eq_add hcst_p (Q.eq_refl _)) (Q.eq_refl _)) (Q.eq_refl _))) (Q.eq_refl _)) (Q.eq_refl _))
      have htot := Q.le_trans (Q.le_of_le_of_eq hcomb hre_mid)
        (Q.add_le_add (Q.add_le_add (Q.le_refl _) hlin_sum) (Q.le_refl _))
      have hfin : Q.ofNat (n * n) * (
            qOfScaled (ap_m * (alp_i * alp_i + bep_i * bep_i)) (2 * H.a_den * SA * SA) hD1 +
            qOfScaled (b_m * (-lC * uC - lS * uS)) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) (SA * SB) hD3 +
            mode53DefectWeight H hden lf i) +
          (Q.ofNat (n * n) * qOfScaled 2 SF SF_pos +
           Q.ofNat n * ((qOfScaled cE_i SF SF_pos * FE_re m + qOfScaled sE_i SF SF_pos * FE_im m) +
                        (qOfScaled cO_i SF SF_pos * FO_re m + qOfScaled sO_i SF SF_pos * FO_im m)) +
           Q.ofNat n * ((qOfScaled 1 SF SF_pos + Q.abs (qOfScaled cO_i SF SF_pos) + Q.abs kmC * Q.ofNat C_rev) +
                        (qOfScaled 1 SF SF_pos + Q.abs (qOfScaled sO_i SF SF_pos) + Q.abs kmS * Q.ofNat C_rev))) +
          Q.ofNat n * (C_quad + C_quad) ≈
          Q.ofNat (n * n) * (
            qOfScaled (ap_m * (alp_i * alp_i + bep_i * bep_i)) (2 * H.a_den * SA * SA) hD1 +
            qOfScaled (b_m * (-lC * uC - lS * uS)) (2 * H.a_den * SB * SB) hD2 +
            qOfScaled ((if 0 ≤ lamC then lamC * uC else lamC * lC) + (if 0 ≤ lamS then lamS * uS else lamS * lS)) (SA * SB) hD3 +
            qOfScaled 2 SF SF_pos + mode53DefectWeight H hden lf i) +
          Q.ofNat n * ((qOfScaled cE_i SF SF_pos * FE_re m + qOfScaled sE_i SF SF_pos * FE_im m) +
                       (qOfScaled cO_i SF SF_pos * FO_re m + qOfScaled sO_i SF SF_pos * FO_im m)) +
          Q.ofNat n * C_mode := by
        have ha : ∀ n2 n1 a b c w d2 eo e1 e2 : Q,
            n2 * (a + b + c + w) + (n2 * d2 + eo + n1 * e1) + n1 * e2 ≈
            n2 * (a + b + c + d2 + w) + eo + n1 * (e1 + e2) := fun n2 n1 a b c w d2 eo e1 e2 => by
          have h1 : n2 * (a + b + c + w) + (n2 * d2 + eo + n1 * e1) + n1 * e2 ≈
              (n2 * (a + b + c + w) + n2 * d2) + eo + (n1 * e1 + n1 * e2) := by simp only [Q.add_def, Q.add, Q.eq]; grind
          have h2 : (a + b + c + w) + d2 ≈ a + b + c + d2 + w := by simp only [Q.add_def, Q.add, Q.eq]; grind
          exact Q.eq_trans h1 (Q.add_eq_add (Q.add_eq_add (Q.eq_trans (Q.left_distrib n2 _ _).symm (Q.mul_eq_mul (Q.eq_refl n2) h2)) (Q.eq_refl eo))
            (Q.left_distrib n1 e1 e2).symm)
        exact ha _ _ _ _ _ _ _ _ _ _
      exact Q.le_of_le_of_eq htot hfin

/-- Total `n^2` defect budget on every leaf of `E34FiveThreeUpper.allChunks`:
    `4358500 / 10^7 + am0 / (500 * a_den) + ∑ mode53DefectWeight ≤ 4373500 / 10^7 < 7/16`. -/
private theorem fiveThree_leaf_defect_budget_gen (H : CertHeader) (hH : checkHeader53 H = true) (lf : Leaf53)
    (hK : H.tab.K = 5) (had : H.a_den = 100000) (hneg : H.neg_ms = [2, 3])
    (ham0 : H.am_nums.getD 0 0 = 16268) (ham1 : H.am_nums.getD 1 0 = 9862)
    (ham2 : H.am_nums.getD 2 0 = -15088) (ham3 : H.am_nums.getD 3 0 = -11191)
    (ham4 : H.am_nums.getD 4 0 = 149) (ham5 : H.am_nums.getD 5 0 = 0)
    (hpos : 9862 * ((lf.alm.getD 0 0).natAbs + (lf.bem.getD 0 0).natAbs) +
            149 * ((lf.alm.getD 3 0).natAbs + (lf.bem.getD 3 0).natAbs) ≤ 2700000000) :
    let hden : 0 < H.a_den := checkHeaderCore_den true H hH
    let am0Q : Q := qOfScaled (H.am_nums.getD 0 0) H.a_den hden
    qOfScaled 4358500 SU SU_pos + Q.divPos am0Q (Q.ofInt 500) (by decide) +
      Q.sumRange (fun j => mode53DefectWeight H hden lf j) H.tab.K ≤q
    qOfScaled 4373500 SU SU_pos := by
  intro hden am0Q
  rw [hK]
  simp only [Q.sumRange]
  have hw0 : mode53DefectWeight H hden lf 0 ≈
      qOfScaled (9862 * ((lf.alm.getD 0 0).natAbs + (lf.bem.getD 0 0).natAbs : Int)) (250 * 100000 * SA)
        (Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) SA_pos) := by
    unfold mode53DefectWeight; simp only [Nat.zero_add, hneg, ham1]
    have hf0 : findNegIdx [2, 3] 1 0 = none := rfl; rw [hf0]
    simp only [qOfScaled, Q.eq, had]
  have hw1 : mode53DefectWeight H hden lf 1 ≈ qOfScaled (15088 * 1004) (250000 * 100000) (by decide) := by
    unfold mode53DefectWeight; simp only [hneg, ham2]
    have hf1 : findNegIdx [2, 3] 2 0 = some 0 := rfl; rw [hf1]
    simp only [qOfScaled, Q.eq, had]; decide
  have hw2 : mode53DefectWeight H hden lf 2 ≈ qOfScaled (11191 * 1004) (250000 * 100000) (by decide) := by
    unfold mode53DefectWeight; simp only [hneg, ham3]
    have hf2 : findNegIdx [2, 3] 3 0 = some 1 := rfl; rw [hf2]
    simp only [qOfScaled, Q.eq, had]; decide
  have hw3 : mode53DefectWeight H hden lf 3 ≈
      qOfScaled (149 * ((lf.alm.getD 3 0).natAbs + (lf.bem.getD 3 0).natAbs : Int)) (250 * 100000 * SA)
        (Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) SA_pos) := by
    unfold mode53DefectWeight; simp only [hneg, ham4]
    have hf3 : findNegIdx [2, 3] 4 0 = none := rfl; rw [hf3]
    simp only [qOfScaled, Q.eq, had]
  have hw4_zero : mode53DefectWeight H hden lf 4 ≈ Q.zero := by
    unfold mode53DefectWeight; simp only [hneg, ham5]
    have hf4 : findNegIdx [2, 3] 5 0 = none := rfl; rw [hf4]
    simp only [Int.zero_mul, qOfScaled, Q.zero, Q.ofInt, Q.eq]
  have hpos_sum : mode53DefectWeight H hden lf 0 + mode53DefectWeight H hden lf 3 ≤q qOfScaled 2700000000 (250 * 100000 * SA) (by decide) := by
    refine Q.le_of_eq_of_le (Q.add_eq_add hw0 hw3) ?_
    have hadd : qOfScaled (9862 * ((lf.alm.getD 0 0).natAbs + (lf.bem.getD 0 0).natAbs : Int)) (250 * 100000 * SA)
          (Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) SA_pos) +
        qOfScaled (149 * ((lf.alm.getD 3 0).natAbs + (lf.bem.getD 3 0).natAbs : Int)) (250 * 100000 * SA)
          (Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) SA_pos) ≈
        qOfScaled (9862 * ((lf.alm.getD 0 0).natAbs + (lf.bem.getD 0 0).natAbs : Int) +
                   149 * ((lf.alm.getD 3 0).natAbs + (lf.bem.getD 3 0).natAbs : Int)) (250 * 100000 * SA) (by decide) := by
      simp only [qOfScaled, Q.add_def, Q.add, Q.eq]; grind
    refine Q.le_of_eq_of_le hadd ?_
    simp only [qOfScaled, Q.le]
    have h1 : (9862 * ((lf.alm.getD 0 0).natAbs + (lf.bem.getD 0 0).natAbs : Int) +
               149 * ((lf.alm.getD 3 0).natAbs + (lf.bem.getD 3 0).natAbs : Int)) ≤ 2700000000 := by omega
    have hden_nn : (0 : Int) ≤ (250 * 100000 * SA : Nat) := by omega
    exact Int.mul_le_mul_of_nonneg_right h1 hden_nn
  have hsum5 : Q.zero + mode53DefectWeight H hden lf 0 + mode53DefectWeight H hden lf 1 +
      mode53DefectWeight H hden lf 2 + mode53DefectWeight H hden lf 3 + mode53DefectWeight H hden lf 4 ≤q
      qOfScaled 2700000000 (250 * 100000 * SA) (by decide) +
      qOfScaled (15088 * 1004) (250000 * 100000) (by decide) +
      qOfScaled (11191 * 1004) (250000 * 100000) (by decide) := by
    have hre : Q.zero + mode53DefectWeight H hden lf 0 + mode53DefectWeight H hden lf 1 +
        mode53DefectWeight H hden lf 2 + mode53DefectWeight H hden lf 3 + mode53DefectWeight H hden lf 4 ≈
        (mode53DefectWeight H hden lf 0 + mode53DefectWeight H hden lf 3) +
        mode53DefectWeight H hden lf 1 + mode53DefectWeight H hden lf 2 + mode53DefectWeight H hden lf 4 :=
      (show ∀ a b c d e : Q, Q.zero + a + b + c + d + e ≈ (a + d) + b + c + e from
        fun a b c d e => by simp only [Q.add_def, Q.zero, Q.ofInt, Q.add, Q.eq]; grind) _ _ _ _ _
    exact Q.le_of_eq_of_le hre (Q.le_of_le_of_eq
      (Q.add_le_add (Q.add_le_add (Q.add_le_add hpos_sum (Q.le_of_eq hw1)) (Q.le_of_eq hw2)) (Q.le_of_eq hw4_zero))
      (Q.add_zero _))
  have ham0_eq : Q.divPos am0Q (Q.ofInt 500) (by decide) ≈ Q.divPos (qOfScaled 16268 100000 (by decide)) (Q.ofInt 500) (by decide) := by
    dsimp [am0Q]; simp only [qOfScaled, Q.divPos, Q.invPos, Q.ofInt, Q.mul, Q.eq, ham0, had]
  have htot := Q.add_le_add (Q.le_of_eq (Q.add_eq_add (Q.eq_refl (qOfScaled 4358500 SU SU_pos)) ham0_eq)) hsum5
  refine Q.le_trans htot ?_
  simp only [qOfScaled, Q.divPos, Q.invPos, Q.add_def, Q.ofInt, Q.add, Q.mul, Q.le]; decide

private theorem near_five_three_below_7_16_gen
    (H : CertHeader) (roots : List (RootWit53 × RootWit53 × RootWit53))
    (tree : DyadicTree) (chunks : List (List (List Int × List Int × Leaf53)))
    (hH : checkHeader53 H = true) (hR : checkRoots53 H roots = true)
    (hCov : treeMatchesBoxes tree H.root_lo H.root_hi (chunks.flatten.map fun x => (x.1, x.2.1)) = some [])
    (hCh : ∀ ch ∈ chunks, checkChunk53 H ch = true)
    (hPosKm : checkLeaf53PosKmBound chunks = true)
    (hU : H.U_num = 4358500) (hK : H.tab.K = 5) (had : H.a_den = 100000) (hneg : H.neg_ms = [2, 3])
    (ham0 : H.am_nums.getD 0 0 = 16268) (ham1 : H.am_nums.getD 1 0 = 9862)
    (ham2 : H.am_nums.getD 2 0 = -15088) (ham3 : H.am_nums.getD 3 0 = -11191)
    (ham4 : H.am_nums.getD 4 0 = 149) (ham5 : H.am_nums.getD 5 0 = 0) :
    ∃ C : Nat, ∀ (n c : Nat) (π : Nat → Nat),
      IsPerm n π → c < 2 → 500 * parityDefect n c π ≤ n →
      10000000 * distinctSumCount n π ≤ 4373500 * (n * n) + C * n := by
  have hf := checkHeaderCore_facts true H hH
  have htab_ok := hf.htab
  have hden := hf.hden
  let hq : 0 < H.tab.tw_q := checkHeaderCore_twq true H hH
  let tw_sub : Q := ⟨(H.tab.tw_p : Int), H.tab.tw_q, hq⟩
  obtain ⟨C_ker, hC_ker⟩ := kernel_to_fourier_53_defect H hH
  obtain ⟨C_c, hC_c⟩ := universal_odd_cancel_tab H.tab htab_ok
  obtain ⟨C_rev, N_root, hNr, hrev_bd, hroots⟩ := roots_enclose_53_FE H roots hH hR
  have hall_items : ∀ item ∈ chunks.flatten,
      checkLeaf53 H H.natRows item.1 item.2.1 item.2.2 = true ∧
      9862 * ((item.2.2.alm.getD 0 0).natAbs + (item.2.2.bem.getD 0 0).natAbs) +
      149 * ((item.2.2.alm.getD 3 0).natAbs + (item.2.2.bem.getD 3 0).natAbs) ≤ 2700000000 := by
    intro item hmem
    obtain ⟨ch, hch_mem, hitem_ch⟩ := List.mem_flatten.mp hmem
    constructor
    · exact checkChunk53Go_mem H H.natRows ch (hCh ch hch_mem) item hitem_ch
    · have hb := hPosKm
      unfold checkLeaf53PosKmBound at hb
      rw [List.all_eq_true] at hb
      have hch_ok := hb ch hch_mem
      rw [List.all_eq_true] at hch_ok
      exact decide_eq_true_eq.mp (hch_ok item hitem_ch)
  -- Per-leaf soundness with defect bound
  have hleaf_def : ∀ (lo hi : List Int) (lf : Leaf53),
      checkLeaf53 H H.natRows lo hi lf = true →
      9862 * ((lf.alm.getD 0 0).natAbs + (lf.bem.getD 0 0).natAbs) +
      149 * ((lf.alm.getD 3 0).natAbs + (lf.bem.getD 3 0).natAbs) ≤ 2700000000 →
      ∃ C_lf : Nat, ∀ (n c : Nat) (π : Nat → Nat) (hp : IsPerm n π), c < 2 →
        500 * parityDefect n c π ≤ n → ∀ (hn : N0_tab H.tab ≤ n) (FE_box : Nat → Q),
        let T := rangeSum π 0 n
        let B := T / (H.tab.S * H.tab.N)
        have hB : 0 < B := (N0_tab_props H.tab htab_ok n T hn (perm_total_eq n π hp)).1
        let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
        let FE_re : Nat → Q := fun m => Q.sumRange (fun j => if π j % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 j)).re else Q.zero) n
        let FE_im : Nat → Q := fun m => Q.sumRange (fun j => if π j % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 j)).im else Q.zero) n
        inBoxScaled n lo hi FE_box →
        (∀ d, Q.abs (FE_box d - (if d % 2 = 0 then FE_re (H.neg_ms.getD (d / 2) 0) else FE_im (H.neg_ms.getD (d / 2) 0))) ≤q Q.ofNat C_rev) →
        Q.ofNat (distinctSumCount n π) ≤q Q.ofNat (n * n) * qOfScaled 4373500 SU SU_pos + Q.ofNat (C_lf * n) := by
    intro lo hi lf hlf hpos
    unfold checkLeaf53 at hlf; dsimp only at hlf
    by_cases hpre : (decide (lf.lvl < H.errW_lvls.length) && (lo.length == 2 * H.neg_ms.length) && (hi.length == 2 * H.neg_ms.length)) = true
    · simp only [hpre, ↓reduceIte] at hlf
      have pp2 := (Bool.and_eq_true _ _).mp hpre
      have pp1 := (Bool.and_eq_true _ _).mp pp2.1
      have hlvl_lt : lf.lvl < H.errW_lvls.length := decide_eq_true_eq.mp pp1.1
      have hlo_len : lo.length = 2 * H.neg_ms.length := beq_iff_eq.mp pp1.2
      cases hco : checkLeaf53CoeffsGo H lo hi lf 0 H.tab.K 0 0 0 with
      | none => rw [hco] at hlf; simp at hlf
      | some trip =>
        rcases trip with ⟨sPSD, sNeg, sLam⟩
        rw [hco] at hlf; dsimp only at hlf
        by_cases hcst : (sPSD * (E34EndToEnd.SB : Int) * (E34EndToEnd.SB : Int) + sNeg * (E34EndToEnd.SA : Int) * (E34EndToEnd.SA : Int) +
            sLam * (2 * (H.a_den : Int) * (E34EndToEnd.SA : Int) * (E34EndToEnd.SB : Int))) * (SF : Int) ≤
            (lf.cstSF - 2 * (H.tab.K : Int)) * (2 * (H.a_den : Int) * (E34EndToEnd.SA : Int) * (E34EndToEnd.SA : Int) * (E34EndToEnd.SB : Int) * (E34EndToEnd.SB : Int))
        · simp only [hcst, ↓reduceIte] at hlf
          by_cases hhq : (checkHypAndQErr H.tab.K lf.kcE lf.ksE lf.hypE (H.errW_lvls.getD lf.lvl []) lf.qErrE_SF &&
              checkHypAndQErr H.tab.K lf.kcO lf.ksO lf.hypO (H.errW_lvls.getD lf.lvl []) lf.qErrO_SF &&
              checkSplitCoeffs H.tab.K lf.kcE lf.ksE lf.scE &&
              checkSplitCoeffs H.tab.K lf.kcO lf.ksO lf.scO) = true
          · simp only [hhq, ↓reduceIte] at hlf
            have h3 := (Bool.and_eq_true _ _).mp hhq
            have h2 := (Bool.and_eq_true _ _).mp h3.1
            have h1 := (Bool.and_eq_true _ _).mp h2.1
            have hhqE := h1.1; have hhqO := h1.2; have hspE := h2.2; have hspO := h3.2
            cases hptE : checkPhiAux 4 lf.t0E lf.tME 0 1 0 lf.ptE with
            | none => rw [hptE] at hlf; simp at hlf
            | some resE =>
              rcases resE with ⟨phiHiE, sHiE, dualE⟩
              rw [hptE] at hlf
              cases hptO : checkPhiAux 4 lf.t0O lf.tMO 0 1 0 lf.ptO with
              | none => rw [hptO] at hlf; simp at hlf
              | some resO =>
                rcases resO with ⟨phiHiO, sHiO, dualO⟩
                rw [hptO] at hlf
                cases hbins : sumBins53Phi (H.natRows.getD lf.lvl []) lf.scE lf.scO lf.t0E lf.tME lf.t0O lf.tMO lf.ptE lf.ptO with
                | none => rw [hbins] at hlf; simp at hlf
                | some phiSum =>
                  rw [hbins] at hlf
                  have hbud_int := decide_eq_true_eq.mp hlf
                  have herrW := checkErrWLvlsGo_sound H.tab 0 H.errW_lvls hf.herr lf.lvl hlvl_lt
                  simp only [Nat.zero_add] at herrW
                  have hshift := checkStridedNatRowsGo_sound H.tab.rows 0 H.natRows hf.hnat lf.lvl (by rw [hf.hnat_len]; exact hlvl_lt)
                  simp only [Nat.zero_add] at hshift
                  obtain ⟨C_lin, hC_lin⟩ := kantorovich_phi_53 H.tab htab_ok lf.lvl (H.errW_lvls.getD lf.lvl [])
                    lf.kcE lf.ksE lf.hypE lf.kcO lf.ksO lf.hypO lf.qErrE_SF lf.qErrO_SF
                    lf.scE lf.scO (H.natRows.getD lf.lvl [])
                    lf.t0E lf.tME phiHiE sHiE dualE lf.t0O lf.tMO phiHiO sHiO dualO phiSum lf.ptE lf.ptO
                    herrW hhqE hhqO hshift hspE hspO hptE hptO hbins
                  obtain ⟨C_rem_q, hC_rem_go⟩ := checkLeaf53CoeffsGo_defect_sound H hH lo hi hlo_len lf C_c C_rev
                    0 H.tab.K 0 0 0 sPSD sNeg sLam (by omega) hco
                  obtain ⟨C_rnd, hC_rnd⟩ := q_exists_nat_bound C_rem_q
                  let N_leaf : Nat := H.tab.N / 2 ^ lf.lvl
                  have hN_pos : 0 < N_leaf := by
                    unfold checkErrWeightsRow at herrW; simp only [Bool.and_eq_true, decide_eq_true_eq] at herrW
                    have hlvl := herrW.1.1
                    have hpow : 2 ^ H.tab.kN = 2 ^ lf.lvl * 2 ^ (H.tab.kN - lf.lvl) := by rw [← Nat.pow_add]; congr 1; omega
                    dsimp [N_leaf]; unfold TrigTable.N; rw [hpow, Nat.mul_div_cancel_left _ (two_pow_pos lf.lvl)]
                    exact two_pow_pos _
                  have hD1 : 0 < 2 * N_leaf * SSL * SF := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hN_pos) SSL_pos) SF_pos
                  have hD2 : 0 < 2 * SF := by decide
                  let shiftSum : Int := (lf.t0E : Int) + (lf.t0O : Int) - 2 * ((YSHIFT * SF : Nat) : Int) +
                    2 * ((dualE : Int) + (dualO : Int)) + lf.qErrE_SF + lf.qErrO_SF
                  have hbud_q := q_leaf_budget_53 N_leaf H.U_num hN_pos H.baseSF lf.cstSF (phiSum : Int) shiftSum hD1 hD2 hbud_int
                  rw [hU] at hbud_q
                  have hD_c1 : 0 < 2 * H.a_den * SA * SA := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SA_pos) SA_pos
                  have hD_c2 : 0 < 2 * H.a_den * SB * SB := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hden) SB_pos) SB_pos
                  have hD_c3 : 0 < SA * SB := Nat.mul_pos SA_pos SB_pos
                  have hcst_q := q_cst_bound H.a_den H.tab.K hden sPSD sNeg sLam lf.cstSF hD_c1 hD_c2 hD_c3 hcst
                  have hdef_bud := fiveThree_leaf_defect_budget_gen H hH lf hK had hneg ham0 ham1 ham2 ham3 ham4 ham5 hpos
                  refine ⟨C_ker + C_lin + C_rnd, fun n c π hp hc hdef hn FE_box => ?_⟩
                  intro T B hB zh FE_re FE_im hin hbox_err
                  have hn1 : 1 ≤ n := by unfold N0_tab at hn; omega
                  have hf_ker := hC_ker n c π hp hc hdef hn
                  have hf_kant := hC_lin n π hp hn
                  have hf_co := hC_rem_go n c π hp zh (normSq_psi _) T hn1 hdef FE_box
                    (fun m hm => hC_c m hm n c π hp hc hn) hin hbox_err
                  simp only [Nat.zero_add, Int.sub_zero] at hf_co
                  have hcst_n2 : Q.ofNat (n * n) * (
                      qOfScaled sPSD (2 * H.a_den * SA * SA) hD_c1 + qOfScaled sNeg (2 * H.a_den * SB * SB) hD_c2 +
                      qOfScaled sLam (SA * SB) hD_c3 + qOfScaled (2 * (H.tab.K : Int)) SF SF_pos +
                      Q.sumRange (fun j => mode53DefectWeight H hden lf j) H.tab.K) ≤q
                      Q.ofNat (n * n) * (qOfScaled lf.cstSF SF SF_pos + Q.sumRange (fun j => mode53DefectWeight H hden lf j) H.tab.K) :=
                    Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) (Q.add_le_add hcst_q (Q.le_refl _))
                  have hswap : Q.sumRange (fun j =>
                        (qOfScaled (lf.kcE.getD j 0) SF SF_pos * FE_re (j + 1) +
                         qOfScaled (lf.ksE.getD j 0) SF SF_pos * FE_im (j + 1)) +
                        (qOfScaled (lf.kcO.getD j 0) SF SF_pos * Q.sumRange (fun i => if π i % 2 = 0 then Q.zero else (zetaPhase zh T (j + 1) (rangeSum π 0 i)).re) n +
                         qOfScaled (lf.ksO.getD j 0) SF SF_pos * Q.sumRange (fun i => if π i % 2 = 0 then Q.zero else (zetaPhase zh T (j + 1) (rangeSum π 0 i)).im) n)) H.tab.K ≈
                      Q.sumRange (fun i =>
                        if π i % 2 = 0 then
                          Q.sumRange (fun m0 => qOfScaled (lf.kcE.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).re +
                            qOfScaled (lf.ksE.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).im) H.tab.K
                        else
                          Q.sumRange (fun m0 => qOfScaled (lf.kcO.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).re +
                            qOfScaled (lf.ksO.getD m0 0) SF SF_pos * (zetaPhase zh T (m0 + 1) (rangeSum π 0 i)).im) H.tab.K) n := by
                    have h1 : Q.sumRange (fun j =>
                          (qOfScaled (lf.kcE.getD j 0) SF SF_pos * FE_re (j + 1) +
                           qOfScaled (lf.ksE.getD j 0) SF SF_pos * FE_im (j + 1)) +
                          (qOfScaled (lf.kcO.getD j 0) SF SF_pos * Q.sumRange (fun i => if π i % 2 = 0 then Q.zero else (zetaPhase zh T (j + 1) (rangeSum π 0 i)).re) n +
                           qOfScaled (lf.ksO.getD j 0) SF SF_pos * Q.sumRange (fun i => if π i % 2 = 0 then Q.zero else (zetaPhase zh T (j + 1) (rangeSum π 0 i)).im) n)) H.tab.K ≈
                        Q.sumRange (fun j => Q.sumRange (fun i =>
                          if π i % 2 = 0 then
                            qOfScaled (lf.kcE.getD j 0) SF SF_pos * (zetaPhase zh T (j + 1) (rangeSum π 0 i)).re +
                            qOfScaled (lf.ksE.getD j 0) SF SF_pos * (zetaPhase zh T (j + 1) (rangeSum π 0 i)).im
                          else
                            qOfScaled (lf.kcO.getD j 0) SF SF_pos * (zetaPhase zh T (j + 1) (rangeSum π 0 i)).re +
                            qOfScaled (lf.ksO.getD j 0) SF SF_pos * (zetaPhase zh T (j + 1) (rangeSum π 0 i)).im) n) H.tab.K := by
                      apply Q.sumRange_eq; intro j _
                      have hE : qOfScaled (lf.kcE.getD j 0) SF SF_pos * FE_re (j + 1) +
                          qOfScaled (lf.ksE.getD j 0) SF SF_pos * FE_im (j + 1) ≈
                          Q.sumRange (fun i =>
                            qOfScaled (lf.kcE.getD j 0) SF SF_pos * (if π i % 2 = 0 then (zetaPhase zh T (j + 1) (rangeSum π 0 i)).re else Q.zero) +
                            qOfScaled (lf.ksE.getD j 0) SF SF_pos * (if π i % 2 = 0 then (zetaPhase zh T (j + 1) (rangeSum π 0 i)).im else Q.zero)) n :=
                        Q.eq_trans
                          (Q.add_eq_add (Q.sumRange_mul_left _ _ n).symm (Q.sumRange_mul_left _ _ n).symm)
                          (Q.sumRange_add _ _ n).symm
                      have hO : qOfScaled (lf.kcO.getD j 0) SF SF_pos * Q.sumRange (fun i => if π i % 2 = 0 then Q.zero else (zetaPhase zh T (j + 1) (rangeSum π 0 i)).re) n +
                          qOfScaled (lf.ksO.getD j 0) SF SF_pos * Q.sumRange (fun i => if π i % 2 = 0 then Q.zero else (zetaPhase zh T (j + 1) (rangeSum π 0 i)).im) n ≈
                          Q.sumRange (fun i =>
                            qOfScaled (lf.kcO.getD j 0) SF SF_pos * (if π i % 2 = 0 then Q.zero else (zetaPhase zh T (j + 1) (rangeSum π 0 i)).re) +
                            qOfScaled (lf.ksO.getD j 0) SF SF_pos * (if π i % 2 = 0 then Q.zero else (zetaPhase zh T (j + 1) (rangeSum π 0 i)).im)) n :=
                        Q.eq_trans
                          (Q.add_eq_add (Q.sumRange_mul_left _ _ n).symm (Q.sumRange_mul_left _ _ n).symm)
                          (Q.sumRange_add _ _ n).symm
                      refine Q.eq_trans (Q.eq_trans (Q.add_eq_add hE hO) (Q.sumRange_add _ _ n).symm) ?_
                      apply Q.sumRange_eq; intro i _; split
                      · exact Q.eq_trans (Q.add_eq_add (Q.eq_refl _) (Q.eq_trans (Q.add_eq_add (Q.mul_zero _) (Q.mul_zero _)) (Q.add_zero _))) (Q.add_zero _)
                      · exact Q.eq_trans (Q.add_eq_add (Q.eq_trans (Q.add_eq_add (Q.mul_zero _) (Q.mul_zero _)) (Q.add_zero _)) (Q.eq_refl _)) (Q.zero_add _)
                    refine Q.eq_trans h1 (Q.eq_trans (Q.sumRange_swap _ H.tab.K n) ?_)
                    apply Q.sumRange_eq; intro i _; split <;> exact Q.eq_refl _
                  have hkant' := Q.le_of_eq_of_le (Q.mul_eq_mul (Q.eq_refl (Q.ofNat n)) hswap) hf_kant
                  have hrnd_n : Q.ofNat n * C_rem_q ≤q Q.ofNat (C_rnd * n) := by
                    have hm := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat n) hC_rnd
                    exact Q.le_of_le_of_eq hm (by simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq]; push_cast; grind)
                  have hco_bd := Q.le_trans hf_co (Q.add_le_add (Q.add_le_add hcst_n2 hkant') hrnd_n)
                  have htot := Q.le_trans hf_ker (Q.add_le_add (Q.add_le_add (Q.le_refl _) hco_bd) (Q.le_refl _))
                  have hbud_all : (qOfScaled H.baseSF SF SF_pos + Q.divPos (qOfScaled (H.am_nums.getD 0 0) H.a_den hden) (Q.ofInt 500) (by decide)) +
                      (qOfScaled lf.cstSF SF SF_pos + Q.sumRange (fun j => mode53DefectWeight H hden lf j) H.tab.K) +
                      (qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum (2 * SF) hD2) ≤q
                      qOfScaled 4373500 SU SU_pos := by
                    have hre_b : (qOfScaled H.baseSF SF SF_pos + Q.divPos (qOfScaled (H.am_nums.getD 0 0) H.a_den hden) (Q.ofInt 500) (by decide)) +
                        (qOfScaled lf.cstSF SF SF_pos + Q.sumRange (fun j => mode53DefectWeight H hden lf j) H.tab.K) +
                        (qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum (2 * SF) hD2) ≈
                        (qOfScaled H.baseSF SF SF_pos + qOfScaled lf.cstSF SF SF_pos +
                          (qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum (2 * SF) hD2)) +
                        Q.divPos (qOfScaled (H.am_nums.getD 0 0) H.a_den hden) (Q.ofInt 500) (by decide) +
                        Q.sumRange (fun j => mode53DefectWeight H hden lf j) H.tab.K := by
                      simp only [Q.add_def, Q.add, Q.eq]; grind
                    exact Q.le_trans (Q.le_of_eq_of_le hre_b (Q.add_le_add (Q.add_le_add hbud_q (Q.le_refl _)) (Q.le_refl _))) hdef_bud
                  have hbud_n2 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (n * n)) hbud_all
                  have hre : Q.ofNat (n * n) * (qOfScaled H.baseSF SF SF_pos + Q.divPos (qOfScaled (H.am_nums.getD 0 0) H.a_den hden) (Q.ofInt 500) (by decide)) +
                      (Q.ofNat (n * n) * (qOfScaled lf.cstSF SF SF_pos + Q.sumRange (fun j => mode53DefectWeight H hden lf j) H.tab.K) +
                        (Q.ofNat (n * n) * (qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum (2 * SF) hD2) +
                          Q.ofNat (C_lin * n)) + Q.ofNat (C_rnd * n)) + Q.ofNat (C_ker * n) ≈
                      Q.ofNat (n * n) * ((qOfScaled H.baseSF SF SF_pos + Q.divPos (qOfScaled (H.am_nums.getD 0 0) H.a_den hden) (Q.ofInt 500) (by decide)) +
                        (qOfScaled lf.cstSF SF SF_pos + Q.sumRange (fun j => mode53DefectWeight H hden lf j) H.tab.K) +
                        (qOfScaled (phiSum : Int) (2 * N_leaf * SSL * SF) hD1 + qOfScaled shiftSum (2 * SF) hD2)) +
                      Q.ofNat ((C_ker + C_lin + C_rnd) * n) := by
                    have ha : ∀ n2 b c k l r ck : Q, n2 * b + (n2 * c + (n2 * k + l) + r) + ck ≈ n2 * (b + c + k) + (ck + l + r) :=
                      fun n2 b c k l r ck => by
                        have h1 : n2 * b + (n2 * c + (n2 * k + l) + r) + ck ≈ ((n2 * b + n2 * c) + n2 * k) + (ck + l + r) := by
                          simp only [Q.add_def, Q.add, Q.eq]; grind
                        exact Q.eq_trans h1 (Q.add_eq_add
                          (Q.eq_trans (Q.add_eq_add (Q.left_distrib n2 b c).symm (Q.eq_refl _)) (Q.left_distrib n2 (b + c) k).symm) (Q.eq_refl _))
                    have hCeq : Q.ofNat (C_ker * n) + Q.ofNat (C_lin * n) + Q.ofNat (C_rnd * n) ≈ Q.ofNat ((C_ker + C_lin + C_rnd) * n) := by
                      simp only [Q.add_def, Q.ofNat, Q.add, Q.eq]; push_cast; grind
                    exact Q.eq_trans (ha _ _ _ _ _ _ _) (Q.add_eq_add (Q.eq_refl _) hCeq)
                  exact Q.le_trans (Q.le_of_le_of_eq htot hre) (Q.add_le_add hbud_n2 (Q.le_refl _))
          · simp only [hhq] at hlf; simp at hlf
        · simp only [hcst, ↓reduceIte] at hlf; simp at hlf
    · simp only [hpre] at hlf; simp at hlf
  -- Take uniform constant across all 280 leaves
  have hunif : ∀ (items : List (List Int × List Int × Leaf53)),
      (∀ item ∈ items, checkLeaf53 H H.natRows item.1 item.2.1 item.2.2 = true ∧
        9862 * ((item.2.2.alm.getD 0 0).natAbs + (item.2.2.bem.getD 0 0).natAbs) +
        149 * ((item.2.2.alm.getD 3 0).natAbs + (item.2.2.bem.getD 3 0).natAbs) ≤ 2700000000) →
      ∃ C_u : Nat, ∀ item ∈ items, ∀ (n c : Nat) (π : Nat → Nat) (hp : IsPerm n π), c < 2 →
        500 * parityDefect n c π ≤ n → ∀ (hn : N0_tab H.tab ≤ n) (FE_box : Nat → Q),
        let T := rangeSum π 0 n
        let B := T / (H.tab.S * H.tab.N)
        have hB : 0 < B := (N0_tab_props H.tab htab_ok n T hn (perm_total_eq n π hp)).1
        let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
        let FE_re : Nat → Q := fun m => Q.sumRange (fun j => if π j % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 j)).re else Q.zero) n
        let FE_im : Nat → Q := fun m => Q.sumRange (fun j => if π j % 2 = 0 then (zetaPhase zh T m (rangeSum π 0 j)).im else Q.zero) n
        inBoxScaled n item.1 item.2.1 FE_box →
        (∀ d, Q.abs (FE_box d - (if d % 2 = 0 then FE_re (H.neg_ms.getD (d / 2) 0) else FE_im (H.neg_ms.getD (d / 2) 0))) ≤q Q.ofNat C_rev) →
        Q.ofNat (distinctSumCount n π) ≤q Q.ofNat (n * n) * qOfScaled 4373500 SU SU_pos + Q.ofNat (C_u * n) := by
    intro items
    induction items with
    | nil => intro _; exact ⟨0, fun _ h => by simp at h⟩
    | cons it rest ih =>
      intro hok
      have h1 := hok it List.mem_cons_self
      obtain ⟨C1, hC1⟩ := hleaf_def it.1 it.2.1 it.2.2 h1.1 h1.2
      obtain ⟨C2, hC2⟩ := ih (fun x hx => hok x (List.mem_cons_of_mem it hx))
      refine ⟨max C1 C2, fun x hx n c π hp hc hdef hn FE_box hin herr => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hr
      · have hmax : Q.ofNat (C1 * n) ≤q Q.ofNat (max C1 C2 * n) := by
          have := Nat.mul_le_mul_right n (Nat.le_max_left C1 C2); simp only [Q.ofNat, Q.le]; omega
        exact Q.le_trans (hC1 n c π hp hc hdef hn FE_box hin herr) (Q.add_le_add (Q.le_refl _) hmax)
      · have hmax : Q.ofNat (C2 * n) ≤q Q.ofNat (max C1 C2 * n) := by
          have := Nat.mul_le_mul_right n (Nat.le_max_right C1 C2); simp only [Q.ofNat, Q.le]; omega
        exact Q.le_trans (hC2 x hr n c π hp hc hdef hn FE_box hin herr) (Q.add_le_add (Q.le_refl _) hmax)
  obtain ⟨C_all, hC_all⟩ := hunif chunks.flatten hall_items
  have hbig : ∀ n π, IsPerm n π → (∃ c, c < 2 ∧ 500 * parityDefect n c π ≤ n) → N_root ≤ n →
      Q.ofNat (distinctSumCount n π) ≤q Q.ofNat (n * n) * qOfScaled 4373500 SU SU_pos + Q.ofNat (C_all * n) := by
    intro n π hp ⟨c, hc, hdef⟩ hn
    have hn0 : N0_tab H.tab ≤ n := Nat.le_trans hNr hn
    let T := rangeSum π 0 n
    let B := T / (H.tab.S * H.tab.N)
    have hB : 0 < B := (N0_tab_props H.tab htab_ok n T hn0 (perm_total_eq n π hp)).1
    let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
    have hsolve : ∀ (c' : Nat) (π' : Nat → Nat) (hp' : IsPerm n π'), c' < 2 →
        500 * parityDefect n c' π' ≤ n →
        distinctSumCount n π' = distinctSumCount n π →
        (let T' := rangeSum π' 0 n
         let B' := T' / (H.tab.S * H.tab.N)
         have hB' : 0 < B' := (N0_tab_props H.tab htab_ok n T' hn0 (perm_total_eq n π' hp')).1
         let zh' : QC := psi (Q.divPos tw_sub (Q.ofNat B') (by simp only [Q.ofNat]; omega))
         0 < H.neg_ms.length →
           -Q.ofNat C_rev ≤q Q.sumRange (fun i => if π' i % 2 = 0 then (zetaPhase zh' T' (H.neg_ms.getD 0 0) (rangeSum π' 0 i)).im else Q.zero) n) →
        Q.ofNat (distinctSumCount n π) ≤q Q.ofNat (n * n) * qOfScaled 4373500 SU SU_pos + Q.ofNat (C_all * n) := by
      intro c' π' hp' hc' hdef' hcnt hge
      rw [← hcnt]
      have ⟨hinRoot, herrRoot⟩ := hroots n π' hp' hn hge
      obtain ⟨b, hb_mem, hbin⟩ := treeMatchesBoxes_sound tree H.root_lo H.root_hi
        (chunks.flatten.map fun x => (x.1, x.2.1)) [] hCov n _ hinRoot
      obtain ⟨item, hitem_mem, hitem_eq⟩ := List.mem_map.mp hb_mem
      rw [← hitem_eq] at hbin
      exact hC_all item hitem_mem n c' π' hp' hc' hdef' hn0 _ hbin herrRoot
    let m0 := H.neg_ms.getD 0 0
    have hm0_le : m0 ≤ H.tab.K := by dsimp [m0]; rw [hneg, hK]; decide
    let FE_im0 := Q.sumRange (fun i => if π i % 2 = 0 then (zetaPhase zh T m0 (rangeSum π 0 i)).im else Q.zero) n
    rcases Q.le_total (-Q.ofNat C_rev) FE_im0 with hge | hle
    · exact hsolve c π hp hc hdef rfl (fun _ => hge)
    · have hc' : (c + oddPos π n) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hdef' : 500 * parityDefect n ((c + oddPos π n) % 2) (revPerm n π) ≤ n := by
        rw [parityDefect_rev n c π hc]; exact hdef
      refine hsolve ((c + oddPos π n) % 2) (revPerm n π) (E34FK.isPerm_rev n π hp) hc' hdef' (distinctSumCount_rev n π) (fun _ => ?_)
      have hTrev : rangeSum (revPerm n π) 0 n = T := rangeSum_rev_full π n
      have hrb := hrev_bd m0 hm0_le n π hp hn0
      -- Since FE_im0 ≤ -C_rev and |FE_im_rev + FE_im0| ≤ C_rev, we have FE_im_rev ≥ -FE_im0 - C_rev ≥ 0 ≥ -C_rev!
      have hlo : -Q.ofNat C_rev ≤q Q.sumRange (fun i => if revPerm n π i % 2 = 0 then
          (zetaPhase zh (rangeSum (revPerm n π) 0 n) m0 (rangeSum (revPerm n π) 0 i)).im else Q.zero) n + FE_im0 :=
        (Q.abs_le_iff.mp hrb).1
      have h0le : Q.zero ≤q Q.sumRange (fun i => if revPerm n π i % 2 = 0 then
          (zetaPhase zh (rangeSum (revPerm n π) 0 n) m0 (rangeSum (revPerm n π) 0 i)).im else Q.zero) n := by
        have h1 := Q.sub_le_sub hlo hle
        have hL : -Q.ofNat C_rev - -Q.ofNat C_rev ≈ Q.zero := Q.sub_self _
        have hR : (Q.sumRange (fun i => if revPerm n π i % 2 = 0 then
            (zetaPhase zh (rangeSum (revPerm n π) 0 n) m0 (rangeSum (revPerm n π) 0 i)).im else Q.zero) n + FE_im0) - FE_im0 ≈
            Q.sumRange (fun i => if revPerm n π i % 2 = 0 then
              (zetaPhase zh (rangeSum (revPerm n π) 0 n) m0 (rangeSum (revPerm n π) 0 i)).im else Q.zero) n :=
          (show ∀ a b : Q, (a + b) - b ≈ a from fun a b => by simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind) _ _
        exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq h1 hR)
      have hneg_le : -Q.ofNat C_rev ≤q Q.zero := by
        simp only [Q.neg_def, Q.zero, Q.ofInt, Q.ofNat, Q.neg, Q.le]; omega
      have hfin := Q.le_trans hneg_le h0le
      simpa only [hTrev] using hfin
  obtain ⟨C, hC⟩ := nat_bound_from_q_threshold 4373500 N_root C_all (fun n π => ∃ c, c < 2 ∧ 500 * parityDefect n c π ≤ n) hbig
  exact ⟨C, fun n c π hp hc hdef => hC n π hp ⟨c, hc, hdef⟩⟩

/-- **Near-`5:3` Exclusion Theorem (`< 7/16`, ZERO `FixedParity`):**
    EVERY permutation `π ∈ S_n` lying within `parityDefect n c π ≤ n / 500` of a `5:3` parity
    configuration unconditionally satisfies
      `10000000 * distinctSumCount n π ≤ 4373500 * n^2 + C * n` (`0.43735 < 7/16`). -/
theorem near_five_three_below_7_16 :
    ∃ C : Nat, ∀ (n c : Nat) (π : Nat → Nat),
      IsPerm n π → c < 2 → 500 * parityDefect n c π ≤ n →
      10000000 * distinctSumCount n π ≤ 4373500 * (n * n) + C * n :=
  near_five_three_below_7_16_gen E34FiveThreeUpper.certHeader E34FiveThreeUpper.certRoots
    E34FiveThreeUpper.certTree E34FiveThreeUpper.allChunks
    E34FiveThreeUpper.h_header E34FiveThreeUpper.h_roots E34FiveThreeUpper.h_cover
    E34FiveThreeUpper.h_all_chunks h_53_pos_km
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-! ## Section 5: Unconditional Corner Dichotomy & Clean Zero-Axiom Conditional `< 7/16` Reductions -/

/-- **The Curved Non-`5:3` Corner (`InCurvedNon53Corner n π`):**
    1. Macroscopic Fourier modes lie in the curved `$f^*$` window `CurvedMacroShape n π`
       (`Gp_re(1)/n ∈ [0.145, 0.295]`, `|Gp_im(1)|/n ≤ 0.117`, `Gp_re(2)/n ∈ [-0.597, -0.186]`,
       strictly excluding flat/near-flat shapes where `Gp_re(1)/n ≈ +0.4542`).
    2. Parity defect exceeds `n / 500` in BOTH parity classes `c ∈ {0, 1}` (excluding all `5:3`
       permutations and an explicit `L^1` neighborhood around them).
    100% reversal-invariant! -/
def InCurvedNon53Corner (n : Nat) (π : Nat → Nat) : Prop :=
  CurvedMacroShape n π ∧ ∀ c, c < 2 → n < 500 * parityDefect n c π

theorem inCurvedNon53Corner_rev (n : Nat) (π : Nat → Nat) :
    InCurvedNon53Corner n (revPerm n π) ↔ InCurvedNon53Corner n π := by
  unfold InCurvedNon53Corner
  constructor
  · intro ⟨hsh, hdef⟩
    refine ⟨(curvedMacroShape_rev n π).mp hsh, fun c hc => ?_⟩
    have hc' : (c + oddPos π n) % 2 < 2 := Nat.mod_lt _ (by decide)
    have h := hdef ((c + oddPos π n) % 2) hc'
    rwa [parityDefect_rev n c π hc] at h
  · intro ⟨hsh, hdef⟩
    refine ⟨(curvedMacroShape_rev n π).mpr hsh, fun c hc => ?_⟩
    let c0 := (c + oddPos π n) % 2
    have hc0 : c0 < 2 := Nat.mod_lt _ (by decide)
    have hback : (c0 + oddPos π n) % 2 = c := by dsimp [c0]; omega
    have h := hdef c0 hc0
    have hr := parityDefect_rev n c0 π hc0
    rw [hback] at hr; rw [hr]; exact h

/-- **Unconditional Step-1 Stability / Corner Dichotomy:**
    There exist explicit constants `N_st, C_st` such that for EVERY `n ≥ N_st` and EVERY
    permutation `π ∈ S_n`, EITHER:
    - `10^7 * distinctSumCount n π ≤ 4374500 * n^2 + C_st * n` (strictly below `7/16 = 0.4375`), OR
    - `π` is forced into the razor-thin curved non-`5:3` corner `InCurvedNon53Corner n π`
      AND its upper-half excess collisions are tiny:
      `190000000 * upperHalfExcessCollisions n π < 80000 * n^2 + 20 * C_st * n`
      (asymptotically `< 4 / 9500 ≈ 0.00042105 n^2`). -/
theorem above_7_16_forced_into_curved_non53_corner :
    ∃ N_st C_st : Nat, N0_tab E34AllUpper.certTab ≤ N_st ∧
      ∀ (n : Nat) (π : Nat → Nat), IsPerm n π → N_st ≤ n →
        10000000 * distinctSumCount n π ≤ 4374500 * (n * n) + C_st * n ∨
        (InCurvedNon53Corner n π ∧
         190000000 * upperHalfExcessCollisions n π < 80000 * (n * n) + 20 * C_st * n) := by
  obtain ⟨N_all, C_all, hN0, hall⟩ := all_upper_with_slack_and_shape
  obtain ⟨C_53, h53⟩ := near_five_three_below_7_16
  let C_st := max (SU * C_all) C_53
  refine ⟨N_all, C_st, hN0, fun n π hp hn => ?_⟩
  by_cases hbelow : 10000000 * distinctSumCount n π ≤ 4374500 * (n * n) + C_st * n
  · exact Or.inl hbelow
  · right
    have hgt : 4374500 * (n * n) + C_st * n < 10000000 * distinctSumCount n π := by omega
    -- 1. Must satisfy CurvedMacroShape n π!
    have hcurved : CurvedMacroShape n π := Classical.byContradiction fun hnot => by
      have h2 := (hall n π hp hn).2 hnot
      have hnn := certLambda_nonneg_slack E34AllUpper.certHeader E34AllUpper.h_header n π hp (Nat.le_trans hN0 hn)
      have hS := Q.le_trans (Q.le_of_eq_of_le (Q.add_zero _).symm (Q.add_le_add (Q.le_refl _) hnn)) h2
      simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le] at hS
      have hSU : SU = 10000000 := rfl
      have hle_nat : 10000000 * distinctSumCount n π ≤ 4374500 * (n * n) + (SU * C_all) * n := by
        rw [hSU] at hS ⊢
        have hca : (10000000 * C_all) * n = 10000000 * (C_all * n) := by grind
        omega
      have hCm : (SU * C_all) * n ≤ C_st * n := Nat.mul_le_mul_right n (Nat.le_max_left _ _)
      omega
    -- 2. Must violate 500 * parityDefect n c π ≤ n for BOTH c < 2!
    have hnon53 : ∀ c, c < 2 → n < 500 * parityDefect n c π := fun c hc =>
      Classical.byContradiction fun hle => by
        have hdef : 500 * parityDefect n c π ≤ n := by omega
        have hb53 := h53 n c π hp hc hdef
        have hCm : C_53 * n ≤ C_st * n := Nat.mul_le_mul_right n (Nat.le_max_right _ _)
        have h43 : 4373500 * (n * n) ≤ 4374500 * (n * n) := Nat.mul_le_mul_right _ (by decide)
        omega
    -- 3. Upper-half excess collisions are tiny!
    have hcoll : 190000000 * upperHalfExcessCollisions n π < 80000 * (n * n) + 20 * C_st * n := by
      have h1 := (hall n π hp hn).1
      have htail := allUpper_upperHalf_excess_le_slack_lambda n π hp (Nat.le_trans hN0 hn)
      have hcomb := Q.le_trans (Q.add_le_add (Q.le_refl (Q.ofNat (distinctSumCount n π))) htail) h1
      simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le] at hcomb
      have hSU : SU = 10000000 := rfl
      rw [hSU] at hcomb
      have hCm : (SU * C_all) * n ≤ C_st * n := Nat.mul_le_mul_right n (Nat.le_max_left _ _)
      rw [hSU] at hCm
      have hca : (10000000 * C_all) * n = 10000000 * (C_all * n) := by grind
      have hcs : 20 * C_st * n = 20 * (C_st * n) := by grind
      omega
    exact ⟨⟨hcurved, hnon53⟩, hcoll⟩

/-- **The Curved-Shape Anti-Tiling Bolt (`Prop`, ZERO custom `axiom`!):**
    Upper-half `L^1` excess collisions on the curved non-`5:3` corner are at least `(eps_num / eps_den) n^2 - O(n)`. -/
def CurvedShapeAntiTiling (eps_num eps_den : Nat) : Prop :=
  ∃ N_b C_b : Nat, ∀ (n : Nat) (π : Nat → Nat),
    IsPerm n π → N_b ≤ n → InCurvedNon53Corner n π →
    eps_num * (n * n) ≤ eps_den * upperHalfExcessCollisions n π + C_b * n

/-- **Bounded-Multiplicity Upper-Half `L^2` Additive-Energy Bolt (`Prop`, ZERO custom `axiom`!):**
    On the curved non-`5:3` corner, upper-half multiplicities are bounded by `M` and upper-half
    `L^2` excess `∑_{s ∈ [T/2, T]} r(r - 1)` is at least `(M * eps_num / eps_den) n^2 - O(n)`. -/
def CurvedShapeBoundedL2Energy (M eps_num eps_den : Nat) : Prop :=
  ∃ N_b C_b : Nat, ∀ (n : Nat) (π : Nat → Nat),
    IsPerm n π → N_b ≤ n → InCurvedNon53Corner n π →
    (∀ s, rangeSum π 0 n ≤ 2 * s → runMult n π s ≤ M) ∧
    (M * eps_num) * (n * n) ≤ eps_den * upperHalfL2Excess n π + (M * C_b) * n

/-- **Exact Kernel-Weighted Arithmetic-Slack Bolt (`Prop`, ZERO custom `axiom`!):**
    On the curved non-`5:3` corner, `arithSlack n π Λ_C ≥ (eps_num / eps_den) n^2 - O(n)`. -/
def CurvedShapeArithSlack (eps_num eps_den : Nat) (hden : 0 < eps_den) : Prop :=
  ∃ N_b C_b : Nat, ∀ (n : Nat) (π : Nat → Nat),
    IsPerm n π → N_b ≤ n → InCurvedNon53Corner n π →
    Q.ofNat (n * n) * qOfScaled (eps_num : Int) eps_den hden ≤q
      arithSlack n π (allUpperLambda n π) + Q.ofNat (C_b * n)

/-- **Master Conditional `< 7/16` Reduction (Primary Bolt `ε = 4 / 10000`):**
    Assuming ONLY `CurvedShapeAntiTiling 4 10000` as a hypothesis (ZERO custom `axiom`),
    EVERY permutation `π ∈ S_n` satisfies
      `10000000 * distinctSumCount n π ≤ 4374700 * n^2 + C * n` (`0.43747 < 7/16 = 0.4375`),
    strictly breaking `7/16` and piercing the `DiscreteMetaBarrier` linear-certificate wall `0.4375029`. -/
theorem curved_anti_tiling_implies_below_7_16
    (hBolt : CurvedShapeAntiTiling 4 10000) :
    ∃ C : Nat, ∀ (n : Nat) (π : Nat → Nat),
      IsPerm n π →
      10000000 * distinctSumCount n π ≤ 4374700 * (n * n) + C * n := by
  obtain ⟨N_all, C_all, hN0, hall⟩ := all_upper_with_slack_and_shape
  obtain ⟨C_53, h53⟩ := near_five_three_below_7_16
  obtain ⟨N_b, C_b, hB_ok⟩ := hBolt
  let N_th := max N_all N_b
  let C_big := max (max (10000000 * C_all + 950 * C_b) C_53) (10000000 * (N_th + 1))
  refine ⟨C_big, fun n π hp => ?_⟩
  by_cases hn : N_th ≤ n
  · have hn_all : N_all ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hn_b : N_b ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    by_cases hcor : InCurvedNon53Corner n π
    · -- Inside the corner: apply the Curved-Shape Anti-Tiling Bolt!
      have hbolt_n := hB_ok n π hp hn_b hcor
      have h1 := (hall n π hp hn_all).1
      have htail := allUpper_upperHalf_excess_le_slack_lambda n π hp (Nat.le_trans hN0 hn_all)
      have hcomb := Q.le_trans (Q.add_le_add (Q.le_refl (Q.ofNat (distinctSumCount n π))) htail) h1
      simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le] at hcomb
      have hSU : SU = 10000000 := rfl
      rw [hSU] at hcomb
      -- hcomb: 200000000 * S + 190000000 * coll ≤ 20 * 4378500 * n^2 + 200000000 * C_all * n
      -- hbolt_n: 4 * n^2 ≤ 10000 * coll + C_b * n ⇒ 19000 * 4 * n^2 ≤ 190000000 * coll + 19000 * C_b * n
      -- Dividing by 20: 10000000 * S + 3800 * n^2 ≤ 4378500 * n^2 + (10000000 * C_all + 950 * C_b) * n!
      have hC1 : (10000000 * C_all + 950 * C_b) * n ≤ C_big * n :=
        Nat.mul_le_mul_right n (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
      have hca : (10000000 * C_all + 950 * C_b) * n = 10000000 * (C_all * n) + 950 * (C_b * n) := by grind
      omega
    · -- Outside the corner: either not curved (`≤ 4374500`) OR near-5:3 (`≤ 4373500`)!
      by_cases hsh : CurvedMacroShape n π
      · have hex : ∃ c, c < 2 ∧ 500 * parityDefect n c π ≤ n :=
          Classical.byContradiction fun hall_gt => hcor
            ⟨hsh, fun c hc => Classical.byContradiction fun hle => hall_gt ⟨c, hc, by omega⟩⟩
        obtain ⟨c, hc, hdef⟩ := hex
        have hb := h53 n c π hp hc hdef
        have hC2 : C_53 * n ≤ C_big * n :=
          Nat.mul_le_mul_right n (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
        have h43 : 4373500 * (n * n) ≤ 4374700 * (n * n) := Nat.mul_le_mul_right _ (by decide)
        omega
      · have h2 := (hall n π hp hn_all).2 hsh
        have hnn := certLambda_nonneg_slack E34AllUpper.certHeader E34AllUpper.h_header n π hp (Nat.le_trans hN0 hn_all)
        have hS := Q.le_trans (Q.le_of_eq_of_le (Q.add_zero _).symm (Q.add_le_add (Q.le_refl _) hnn)) h2
        simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le] at hS
        have hSU : SU = 10000000 := rfl
        rw [hSU] at hS
        have hC1 : (10000000 * C_all) * n ≤ C_big * n :=
          Nat.mul_le_mul_right n (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
        have h45 : 4374500 * (n * n) ≤ 4374700 * (n * n) := Nat.mul_le_mul_right _ (by decide)
        have hca : (10000000 * C_all) * n = 10000000 * (C_all * n) := by grind
        omega
  · -- Small n < N_th: trivial bound distinctSumCount n π ≤ T ≤ n * (N_th + 1)!
    have hT := distinctSumCount_le_total n π hp
    have h2T := perm_total_eq n π hp
    have hle : rangeSum π 0 n ≤ (N_th + 1) * n := by
      have h1 : n + 1 ≤ 2 * (N_th + 1) := by omega
      have h2 := Nat.mul_le_mul_left n h1
      have e : n * (2 * (N_th + 1)) = 2 * ((N_th + 1) * n) := by grind
      omega
    have hmul := Nat.mul_le_mul_left 10000000 (Nat.le_trans hT hle)
    have hC3 : (10000000 * (N_th + 1)) * n ≤ C_big * n := Nat.mul_le_mul_right n (Nat.le_max_right _ _)
    have e : 10000000 * ((N_th + 1) * n) = (10000000 * (N_th + 1)) * n := by grind
    omega

/-- **General-`ε` Conditional `< 7/16` Reduction:**
    ANY `CurvedShapeAntiTiling eps_num eps_den` with `ε = eps_num / eps_den > 7 / 19000 ≈ 0.00036843`
    (i.e. `7 * eps_den < 19000 * eps_num`) strictly breaks `7/16` for all permutations `π ∈ S_n`
    (with explicit rational upper constant `U / D < 7 / 16`, i.e., `16 * U < 7 * D`). -/
theorem curved_anti_tiling_implies_below_7_16_general
    (eps_num eps_den : Nat) (hden : 0 < eps_den)
    (hgt : 7 * eps_den < 19000 * eps_num)
    (hBolt : CurvedShapeAntiTiling eps_num eps_den) :
    ∃ U D C : Nat, 0 < D ∧ 16 * U < 7 * D ∧ ∀ (n : Nat) (π : Nat → Nat),
      IsPerm n π →
      D * distinctSumCount n π ≤ U * (n * n) + C * n := by
  obtain ⟨N_all, C_all, hN0, hall⟩ := all_upper_with_slack_and_shape
  obtain ⟨C_53, h53⟩ := near_five_three_below_7_16
  obtain ⟨N_b, C_b, hB_ok⟩ := hBolt
  let N_th := max N_all N_b
  let D : Nat := 20 * 10000000 * eps_den
  let sav : Nat := min (19 * 10000000 * eps_num) (20 * 4000 * eps_den)
  let U : Nat := 20 * 4378500 * eps_den - sav
  let C_cor : Nat := 20 * 10000000 * eps_den * C_all + 19 * 10000000 * C_b
  let C_big : Nat := max (max C_cor (20 * eps_den * C_53)) (D * (N_th + 1))
  have hD_pos : 0 < D := by dsimp [D]; omega
  have hsav_gt : 20 * 3500 * eps_den < sav := by
    dsimp [sav]
    have h1 : 20 * 3500 * eps_den < 19 * 10000000 * eps_num := by omega
    have h2 : 20 * 3500 * eps_den < 20 * 4000 * eps_den := by omega
    omega
  have hsav_le : sav ≤ 20 * 4000 * eps_den := Nat.min_le_right _ _
  have hU_lt : 16 * U < 7 * D := by dsimp [U, D]; omega
  have hU_ge45 : 20 * 4374500 * eps_den ≤ U := by dsimp [U]; omega
  refine ⟨U, D, C_big, hD_pos, hU_lt, fun n π hp => ?_⟩
  by_cases hn : N_th ≤ n
  · have hn_all : N_all ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hn_b : N_b ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    by_cases hcor : InCurvedNon53Corner n π
    · have hbolt_n := hB_ok n π hp hn_b hcor
      have h1 := (hall n π hp hn_all).1
      have htail := allUpper_upperHalf_excess_le_slack_lambda n π hp (Nat.le_trans hN0 hn_all)
      have hcomb := Q.le_trans (Q.add_le_add (Q.le_refl (Q.ofNat (distinctSumCount n π))) htail) h1
      simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le] at hcomb
      have hSU : SU = 10000000 := rfl
      rw [hSU] at hcomb
      have hca : (200000000 * C_all) * n = 200000000 * (C_all * n) := by grind
      have hcomb_nat : 200000000 * distinctSumCount n π + 190000000 * upperHalfExcessCollisions n π ≤
          (20 * 4378500) * (n * n) + (200000000 * C_all) * n := by omega
      have hm1 := Nat.mul_le_mul_left eps_den hcomb_nat
      have hm2 := Nat.mul_le_mul_left (19 * 10000000) hbolt_n
      have hsav1 : sav * (n * n) ≤ (19 * 10000000 * eps_num) * (n * n) :=
        Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
      have hC1 : C_cor * n ≤ C_big * n :=
        Nat.mul_le_mul_right n (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
      have e1 : eps_den * (200000000 * distinctSumCount n π + 190000000 * upperHalfExcessCollisions n π) =
          D * distinctSumCount n π + 19 * 10000000 * (eps_den * upperHalfExcessCollisions n π) := by
        dsimp [D]; grind
      have e2 : eps_den * ((20 * 4378500) * (n * n) + (200000000 * C_all) * n) =
          (20 * 4378500 * eps_den) * (n * n) + (20 * 10000000 * eps_den * C_all) * n := by grind
      have e3 : 19 * 10000000 * (eps_num * (n * n)) = (19 * 10000000 * eps_num) * (n * n) := by grind
      have e4 : 19 * 10000000 * (eps_den * upperHalfExcessCollisions n π + C_b * n) =
          19 * 10000000 * (eps_den * upperHalfExcessCollisions n π) + (19 * 10000000 * C_b) * n := by grind
      have e5 : (20 * 4378500 * eps_den) * (n * n) = U * (n * n) + sav * (n * n) := by
        have hsum : 20 * 4378500 * eps_den = U + sav := by dsimp [U]; omega
        rw [hsum, Nat.add_mul]
      have e6 : (20 * 10000000 * eps_den * C_all) * n + (19 * 10000000 * C_b) * n = C_cor * n := by
        dsimp [C_cor]; rw [← Nat.add_mul]
      omega
    · by_cases hsh : CurvedMacroShape n π
      · have hex : ∃ c, c < 2 ∧ 500 * parityDefect n c π ≤ n :=
          Classical.byContradiction fun hall_gt => hcor
            ⟨hsh, fun c hc => Classical.byContradiction fun hle => hall_gt ⟨c, hc, by omega⟩⟩
        obtain ⟨c, hc, hdef⟩ := hex
        have hb := Nat.mul_le_mul_left (20 * eps_den) (h53 n c π hp hc hdef)
        have hC2 : (20 * eps_den * C_53) * n ≤ C_big * n :=
          Nat.mul_le_mul_right n (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
        have h43 : (20 * 4373500 * eps_den) * (n * n) ≤ U * (n * n) :=
          Nat.mul_le_mul_right _ (by omega)
        have e1 : 20 * eps_den * (10000000 * distinctSumCount n π) = D * distinctSumCount n π := by dsimp [D]; grind
        have e2 : 20 * eps_den * (4373500 * (n * n) + C_53 * n) =
            (20 * 4373500 * eps_den) * (n * n) + (20 * eps_den * C_53) * n := by grind
        omega
      · have h2 := (hall n π hp hn_all).2 hsh
        have hnn := certLambda_nonneg_slack E34AllUpper.certHeader E34AllUpper.h_header n π hp (Nat.le_trans hN0 hn_all)
        have hS := Q.le_trans (Q.le_of_eq_of_le (Q.add_zero _).symm (Q.add_le_add (Q.le_refl _) hnn)) h2
        simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le] at hS
        have hSU : SU = 10000000 := rfl; rw [hSU] at hS
        have hca : (10000000 * C_all) * n = 10000000 * (C_all * n) := by grind
        have hS_nat : 10000000 * distinctSumCount n π ≤ 4374500 * (n * n) + (10000000 * C_all) * n := by omega
        have hm := Nat.mul_le_mul_left (20 * eps_den) hS_nat
        have hC1 : (20 * 10000000 * eps_den * C_all) * n ≤ C_big * n :=
          Nat.mul_le_mul_right n (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
        have h45 : (20 * 4374500 * eps_den) * (n * n) ≤ U * (n * n) := Nat.mul_le_mul_right _ hU_ge45
        have e1 : 20 * eps_den * (10000000 * distinctSumCount n π) = D * distinctSumCount n π := by dsimp [D]; grind
        have e2 : 20 * eps_den * (4374500 * (n * n) + (10000000 * C_all) * n) =
            (20 * 4374500 * eps_den) * (n * n) + (20 * 10000000 * eps_den * C_all) * n := by grind
        omega
  · have hT := distinctSumCount_le_total n π hp
    have h2T := perm_total_eq n π hp
    have hle : rangeSum π 0 n ≤ (N_th + 1) * n := by
      have h1 : n + 1 ≤ 2 * (N_th + 1) := by omega
      have h2 := Nat.mul_le_mul_left n h1
      have e : n * (2 * (N_th + 1)) = 2 * ((N_th + 1) * n) := by grind
      omega
    have hmul := Nat.mul_le_mul_left D (Nat.le_trans hT hle)
    have hC3 : (D * (N_th + 1)) * n ≤ C_big * n := Nat.mul_le_mul_right n (Nat.le_max_right _ _)
    have e : D * ((N_th + 1) * n) = (D * (N_th + 1)) * n := by grind
    omega

/-- **Bounded-Multiplicity `L^2` Additive-Energy Reduction (`< 7/16`, ZERO `axiom`):**
    If upper-half multiplicities are bounded by `M ≥ 1` and upper-half `L^2` additive energy
    excess satisfies `∑_{s ∈ [T/2, T]} r(r - 1) ≥ (4 M / 10000) n^2 - O(n)` on `InCurvedNon53Corner n π`,
    then EVERY permutation `π ∈ S_n` satisfies `10^7 * distinctSumCount n π ≤ 4374700 * n^2 + C * n < (7/16) * 10^7 * n^2`. -/
theorem bounded_L2_energy_implies_below_7_16 (M : Nat) (hM : 0 < M)
    (hL2 : CurvedShapeBoundedL2Energy M 4 10000) :
    ∃ C : Nat, ∀ (n : Nat) (π : Nat → Nat),
      IsPerm n π →
      10000000 * distinctSumCount n π ≤ 4374700 * (n * n) + C * n := by
  apply curved_anti_tiling_implies_below_7_16
  obtain ⟨N_b, C_b, hok⟩ := hL2
  refine ⟨N_b, C_b, fun n π hp hn hcor => ?_⟩
  obtain ⟨hbdd, henergy⟩ := hok n π hp hn hcor
  have hle := upperHalfL2Excess_le_mul_excess n M π hbdd
  have hmul : M * (4 * (n * n)) ≤ M * (10000 * upperHalfExcessCollisions n π + C_b * n) := by
    have h1 : 10000 * upperHalfL2Excess n π ≤ 10000 * (M * upperHalfExcessCollisions n π) := Nat.mul_le_mul_left 10000 hle
    have e1 : M * (4 * (n * n)) = (M * 4) * (n * n) := by grind
    have e2 : M * (10000 * upperHalfExcessCollisions n π + C_b * n) =
        10000 * (M * upperHalfExcessCollisions n π) + (M * C_b) * n := by grind
    omega
  exact Nat.le_of_mul_le_mul_left hmul hM

/-- **Exact Kernel-Weighted Arithmetic-Slack Reduction (`< 7/16`, ZERO `axiom`):**
    If `arithSlack n π Λ_C ≥ (36 / 100000) n^2 - O(n)` on `InCurvedNon53Corner n π`,
    then EVERY permutation `π ∈ S_n` satisfies `10^7 * distinctSumCount n π ≤ 4374900 * n^2 + C * n < (7/16) * 10^7 * n^2`. -/
theorem arith_slack_implies_below_7_16
    (hSlack : CurvedShapeArithSlack 36 100000 (by decide)) :
    ∃ C : Nat, ∀ (n : Nat) (π : Nat → Nat),
      IsPerm n π →
      10000000 * distinctSumCount n π ≤ 4374900 * (n * n) + C * n := by
  obtain ⟨N_all, C_all, hN0, hall⟩ := all_upper_with_slack_and_shape
  obtain ⟨C_53, h53⟩ := near_five_three_below_7_16
  obtain ⟨N_b, C_b, hB_ok⟩ := hSlack
  let N_th := max N_all N_b
  let C_big := max (max (10000000 * (C_all + C_b)) C_53) (10000000 * (N_th + 1))
  refine ⟨C_big, fun n π hp => ?_⟩
  by_cases hn : N_th ≤ n
  · have hn_all : N_all ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hn_b : N_b ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    by_cases hcor : InCurvedNon53Corner n π
    · have hs := hB_ok n π hp hn_b hcor
      have h1 := (hall n π hp hn_all).1
      -- S + (36/100000) n^2 ≤ S + arithSlack + C_b * n ≤ (4378500/10^7) n^2 + (C_all + C_b) * n
      have h2 := Q.le_trans (Q.add_le_add (Q.le_refl (Q.ofNat (distinctSumCount n π))) hs)
        (Q.le_of_eq_of_le (Q.add_assoc _ _ _).symm
          (Q.add_le_add h1 (Q.le_refl (Q.ofNat (C_b * n)))))
      simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le] at h2
      have hSU : SU = 10000000 := rfl
      rw [hSU] at h2
      have hC1 : (10000000 * (C_all + C_b)) * n ≤ C_big * n :=
        Nat.mul_le_mul_right n (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
      have hmul : 10000000 * (C_all * n) + 10000000 * (C_b * n) = (10000000 * (C_all + C_b)) * n := by grind
      omega
    · by_cases hsh : CurvedMacroShape n π
      · have hex : ∃ c, c < 2 ∧ 500 * parityDefect n c π ≤ n :=
          Classical.byContradiction fun hall_gt => hcor
            ⟨hsh, fun c hc => Classical.byContradiction fun hle => hall_gt ⟨c, hc, by omega⟩⟩
        obtain ⟨c, hc, hdef⟩ := hex
        have hb := h53 n c π hp hc hdef
        have hC2 : C_53 * n ≤ C_big * n :=
          Nat.mul_le_mul_right n (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
        have h43 : 4373500 * (n * n) ≤ 4374900 * (n * n) := Nat.mul_le_mul_right _ (by decide)
        omega
      · have h2 := (hall n π hp hn_all).2 hsh
        have hnn := certLambda_nonneg_slack E34AllUpper.certHeader E34AllUpper.h_header n π hp (Nat.le_trans hN0 hn_all)
        have hS := Q.le_trans (Q.le_of_eq_of_le (Q.add_zero _).symm (Q.add_le_add (Q.le_refl _) hnn)) h2
        simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le] at hS
        have hSU : SU = 10000000 := rfl; rw [hSU] at hS
        have hC1 : (10000000 * C_all) * n ≤ C_big * n := by
          have : 10000000 * C_all ≤ 10000000 * (C_all + C_b) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
          exact Nat.mul_le_mul_right n (Nat.le_trans this (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
        have h45 : 4374500 * (n * n) ≤ 4374900 * (n * n) := Nat.mul_le_mul_right _ (by decide)
        have hca : (10000000 * C_all) * n = 10000000 * (C_all * n) := by grind
        omega
  · have hT := distinctSumCount_le_total n π hp
    have h2T := perm_total_eq n π hp
    have hle : rangeSum π 0 n ≤ (N_th + 1) * n := by
      have h1 : n + 1 ≤ 2 * (N_th + 1) := by omega
      have h2 := Nat.mul_le_mul_left n h1
      have e : n * (2 * (N_th + 1)) = 2 * ((N_th + 1) * n) := by grind
      omega
    have hmul := Nat.mul_le_mul_left 10000000 (Nat.le_trans hT hle)
    have hC3 : (10000000 * (N_th + 1)) * n ≤ C_big * n := Nat.mul_le_mul_right n (Nat.le_max_right _ _)
    have e : 10000000 * ((N_th + 1) * n) = (10000000 * (N_th + 1)) * n := by grind
    omega

/-- **Why Uncapped `L^2` Additive Energy Is Insufficient (`uncapped_L2_energy_insufficient`):**
    A multiplicity vector `r` with a single bucket of multiplicity `m` and `k` singleton buckets
    satisfies:
    - Total runs `∑ r = m + k`,
    - Uncapped `L^2` additive energy `∑ r^2 = m^2 + k` (excess `∑ r(r - 1) = m (m - 1) = Θ(m^2)`!),
    - Distinct sums `= 1 + k = (∑ r) - (m - 1)` (only `m - 1 = O(m)` collisions, NOT `Θ(m^2)`!).
    In particular, for `m = n` and `k = T - n` (`T = n(n+1)/2`), `∑ r^2 ≥ 2 ∑ r` (i.e. `ε = 1`!)
    while `L^1` excess collisions are only `n - 1 = O(n)` (zero asymptotic density loss!). -/
theorem uncapped_L2_energy_insufficient (n : Nat) (hn : 4 ≤ n) :
    let T := n * (n + 1) / 2
    let r : Nat → Nat := fun s => if s = 0 then n else if s ≤ T - n then 1 else 0
    sumTo r (T + 1) = T ∧
    sumTo (fun s => if 1 ≤ r s then 1 else 0) (T + 1) = T + 1 - n ∧
    sumTo (fun s => r s - 1) (T + 1) = n - 1 ∧
    2 * sumTo r (T + 1) ≤ sumTo (fun s => r s * r s) (T + 1) := by
  intro T r
  have hTn : n ≤ T := by
    dsimp [T]
    have h1 : 2 * n ≤ n * (n + 1) := by
      have := Nat.mul_le_mul_left n (by omega : 2 ≤ n + 1); omega
    omega
  have hsum_step : ∀ (f : Nat → Nat) (a b : Nat),
      (∀ s, 1 ≤ s → s ≤ a → f s = b) →
      sumTo f (a + 1) = f 0 + a * b := by
    intro f a b h1
    have hgen : ∀ k, k ≤ a → sumTo f (k + 1) = f 0 + k * b := by
      intro k
      induction k with
      | zero => intro _; simp [sumTo]
      | succ k ih =>
        intro hk
        have ih' := ih (by omega)
        simp only [sumTo] at ih' ⊢
        rw [ih', h1 (k + 1) (by omega) hk]
        have : (k + 1) * b = k * b + b := by rw [Nat.add_mul, Nat.one_mul]
        omega
    exact hgen a (Nat.le_refl a)
  have htail_zero : ∀ (f : Nat → Nat) (a c : Nat), a ≤ c → (∀ s, a < s → f s = 0) →
      sumTo f (c + 1) = sumTo f (a + 1) := by
    intro f a c hac h0
    induction hac with
    | refl => rfl
    | @step m hm ih =>
      have hle : a ≤ m := hm
      simp only [sumTo, h0 (m + 1) (by omega), Nat.add_zero]
      exact ih
  have hr0 : r 0 = n := rfl
  have hr1 : ∀ s, 1 ≤ s → s ≤ T - n → r s = 1 := fun s hs1 hs2 => by
    dsimp only [r]; simp only [show s ≠ 0 by omega, hs2, ↓reduceIte]
  have hr2 : ∀ s, T - n < s → r s = 0 := fun s hs => by
    dsimp only [r]; simp only [show s ≠ 0 by omega, show ¬ s ≤ T - n by omega, ↓reduceIte]
  have hr_sum : sumTo r (T + 1) = T := by
    rw [htail_zero r (T - n) T (by omega) hr2, hsum_step r (T - n) 1 hr1, hr0]
    omega
  have hdist : sumTo (fun s => if 1 ≤ r s then 1 else 0) (T + 1) = T + 1 - n := by
    rw [htail_zero (fun s => if 1 ≤ r s then 1 else 0) (T - n) T (by omega) (fun s hs => by rw [hr2 s hs]; rfl)]
    rw [hsum_step (fun s => if 1 ≤ r s then 1 else 0) (T - n) 1 (fun s hs1 hs2 => by rw [hr1 s hs1 hs2]; rfl)]
    rw [hr0]; simp only [show 1 ≤ n by omega, ↓reduceIte]; omega
  have hcoll : sumTo (fun s => r s - 1) (T + 1) = n - 1 := by
    rw [htail_zero (fun s => r s - 1) (T - n) T (by omega) (fun s hs => by rw [hr2 s hs])]
    rw [hsum_step (fun s => r s - 1) (T - n) 0 (fun s hs1 hs2 => by rw [hr1 s hs1 hs2])]
    rw [hr0]; omega
  have hl2 : sumTo (fun s => r s * r s) (T + 1) = n * n + (T - n) := by
    rw [htail_zero (fun s => r s * r s) (T - n) T (by omega) (fun s hs => by rw [hr2 s hs])]
    rw [hsum_step (fun s => r s * r s) (T - n) 1 (fun s hs1 hs2 => by rw [hr1 s hs1 hs2])]
    rw [hr0, Nat.mul_one]
  refine ⟨hr_sum, hdist, hcoll, ?_⟩
  rw [hr_sum, hl2]
  -- Need 2 * T ≤ n * n + (T - n), i.e., T + n ≤ n * n, i.e., n(n+1)/2 + n ≤ n^2, which holds for n ≥ 3!
  have hT2 : 2 * T ≤ n * (n + 1) := Nat.mul_div_le (n * (n + 1)) 2
  have hnn : n * (n + 1) + 2 * n ≤ 2 * (n * n) := by
    have e1 : n * (n + 1) = n * n + n := by rw [Nat.mul_add, Nat.mul_one]
    have h3 : 3 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    omega
  omega

#print axioms indicator_to_kernel_exact
#print axioms allUpper_upperHalf_excess_le_slack
#print axioms all_upper_with_slack_and_shape
#print axioms outside_curved_shape_below_7_16
#print axioms universal_odd_cancel
#print axioms near_five_three_below_7_16
#print axioms inCurvedNon53Corner_rev
#print axioms above_7_16_forced_into_curved_non53_corner
#print axioms curved_anti_tiling_implies_below_7_16
#print axioms curved_anti_tiling_implies_below_7_16_general
#print axioms bounded_L2_energy_implies_below_7_16
#print axioms arith_slack_implies_below_7_16
#print axioms uncapped_L2_energy_insufficient

end E34CurvedReduction

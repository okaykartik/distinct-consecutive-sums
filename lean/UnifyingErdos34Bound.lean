import OEUpper
import Layouts
import MomentChirality
import FourierKantorovich
import FourierCertEngine
import FourierPhiEngine
import FourierEndToEnd
import AllUpperHeader
import AllUpperEndToEnd
import StableLeech
import TwoAxisAndAffineViews
import CompressedDriftAntiSidon
import OddFlatShapeReduction
import OddLiftAndModObstruction
import OddParityEnergyAndAltPairs
import CurvedShapeReduction

/-!
# Unifying Four-Way Conservation Law for Erdős #34, Unclipped Parametric Transfers,
# Continuous Quadratic Joint `#34 + ODD` Ceiling, Strict Alternating-Parity `BND-13` (`< 0.47285`),
# & Parabolic Tip-Wing Injection

Pure Init-only Core Lean 4 (`v4.37.0`) formalization directly on `E34OE.distinctSumCount`,
`E34TwoAxis.affineDistinctCount`, `E34CurvedReduction.arithSlack`, and `E34SL.dirichlet_kernel_leech_bound`
(ZERO Mathlib, ZERO `Real`, ZERO `AnalyticBridge`, ZERO `FloorBridge`, ZERO `sorry`,
ZERO `native_decide`, ZERO custom `axiom`).

## Main Theorems

1. **Section 1 — Multi-Region Exact Kernel Weight Certification (`allUpperLambda`):**
   - `allUpper_lowerFifth_cos_ge` & `allUpper_top45_cos_le`: exact cosine bounds on `[1, T/5]`
     (`Re((zh*zh)^s) ≥ 17/25`) and `[11T/20, T]` (`Re((zh*zh)^s) ≤ -11/20`).
   - `lowerFifth_bern_sound` & `top45_bern_sound`: kernel-verified degree-12 Bernstein certificates
     proving `Λ_C(s) ≥ 19/20` on `[1, T/5]` (lower-fifth holes!) and `1 - Λ_C(s) ≥ 499/500 = 0.998`
     on `[11T/20, T]` (top-45% & top-quarter `[3T/4, T]` excess collisions!).
   - `allUpper_holes_and_collisions_le_slack`:
     `(19/20) * (lowerFifthHoles n π + upperHalfExcessCollisions n π) ≤q arithSlack n π (allUpperLambda n π)`.
   - `allUpper_top45_excess_le_slack` & `allUpper_topQuarter_excess_le_slack`:
     `(499/500) * top45ExcessCollisions n π ≤q arithSlack n π (allUpperLambda n π)`.
   - `allUpper_three_band_le_slack`: simultaneous lower-fifth holes (`19/20`) + mid-upper `[T/2, 11T/20)`
     collisions (`19/20`) + top-45% `[11T/20, T]` collisions (`499/500`) inside `arithSlack`.

2. **Section 2 — Single Unifying 4-Way Master Conservation Bound & Unclipped Parametric Transfers:**
   - `mode1ShapeTax`: explicit nonnegative reversal-invariant quadratic mode-1 shape tax
     `(58923 / 200000) * dist(Gp_re(1), [0.1822 n, 0.257504 n])²`.
   - `unifying_master_bound_with_shape_tax` & `unifying_four_way_conservation_bound`:
     UNCONDITIONALLY for ALL `π ∈ S_n` (`n ≥ N_all`), retaining holes, collisions, AND shape tax:
       `S(π) + (19/20) * (lowerFifthHoles + upperHalfExcessCollisions) + mode1ShapeTax ≤ 0.43785 n² + C n`.
   - `unclipped_transfer_holes_and_upperHalf` & `unclipped_transfer_top45`:
     NO saturation at `0.43745`! ANY universal forced floor `Δ = Δ_num / Δ_den` transfers 1-to-1
     to `c ≤ 0.43785 - (19/20) Δ` (or `0.43785 - (499/500) Δ` on `[11T/20, T]`).
   - Explicit `Δ = 0.006` corollaries:
     - `unclipped_transfer_006_upperHalf`: `c ≤ 0.43215` (breaking `7/16`, `FiveThree = 0.43585`,
       and the 2-class parity relaxation ceiling `sup Φ_par ≈ 0.4322`!).
     - `unclipped_transfer_006_top45`: `c ≤ 0.431862`.

3. **Section 3 — Continuous Quadratic Joint `#34 + ODD ≤ 0.93677` (`14.7×` Below `15/16`) & All-Affine `$A_{\mathrm{eff}} \le 2$`:**
   - Continuous quadratic coupling of `mode1ShapeTax` with `K = 32` centered Fejér `oddPrefix` variance
     (`erdos34_plus_odd_joint_continuous_093677` and `all_affine_le2_joint_093677`).

4. **Section 4 — Unconditional Strict `O, E, O, E` `BND-13` Ceiling (`≤ 0.472846 n²`, ALL `2v + B` Odd `B`):**
   - `alt_parity_2vB_below_047285` & `alt_parity_odd_below_047285`: ZERO `n₀`, ALL `n : Nat`
     (even AND odd!), directly via `E34SL.bochner_diffMult_identity` + `E34SL.dirichlet_kernel_leech_bound`:
       `16000000 * affineDistinctCount 2 1 n π ≤ 7565533 * n² + 16000000 * n + 80008000000`
     (`7565533 / 16000000 = 0.4728458125 < 0.47285 < 1/2`), closing `BND-13` on all strictly
     parity-alternating permutations!

5. **Section 5 — Distinct-Step Wing Lower Bound & Top-Quarter Parabolic Wing Injection:**
   - `wing_prefix_sum_lower_bound`: for EVERY `IsPerm n π` and `a + b ≤ n`,
     `2 * (P(a) + (T - P(n - b))) ≥ (a + b) * (a + b + 1)`.
   - `wing_AB_collisions_le_topQuarterExcess` & `wing_AB_collisions_transfer_to_erdos34`:
     whenever `4 * (P(m) + (T - P(n - m))) ≤ T` (`2 * m ≤ n`), EVERY collision in the tip-wing sumset
     `A + B` injects into `topQuarterExcessCollisions` and transfers to Erdős #34 at `499/500` weight!
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 200000
set_option autoImplicit false

namespace E34Unifying

open E34OE E34MomentChirality E34FK E34FK.QC E34Cert E34Phi
open E34EndToEnd hiding SA SB SA_pos SB_pos Q.le_total
open E34CurvedReduction
open E34TwoAxis E34CompressedDrift E34OddFlat

local instance instDecidableQLe (a b : Q) : Decidable (a ≤q b) :=
  inferInstanceAs (Decidable (a.p * (b.q : Int) ≤ b.p * (a.q : Int)))

/-! ## Section 0: Small Rational & Complex Arithmetic Helpers -/

private theorem qc_re_le_of_normSq (a b : QC) (e : Q) (he : Q.zero ≤q e)
    (hns : normSq (a - b) ≤q e * e) : a.re ≤q b.re + e := by
  have habs := qc_abs_re_le (a - b) e he hns
  have h1 := Q.le_trans (Q.le_abs_self (a - b).re) habs
  have h2 : a.re - b.re ≤q e := h1
  have h3 := Q.add_le_add (Q.le_refl b.re) h2
  have hL : b.re + (a.re - b.re) ≈ a.re := by simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
  exact Q.le_of_eq_of_le hL.symm h3

private theorem qc_re_ge_of_normSq (a b : QC) (e : Q) (he : Q.zero ≤q e)
    (hns : normSq (a - b) ≤q e * e) : b.re - e ≤q a.re := by
  have habs := qc_abs_re_le (a - b) e he hns
  have h1 : -e ≤q a.re - b.re := (Q.abs_le_iff.mp habs).1
  have h2 := Q.add_le_add (Q.le_refl b.re) h1
  have hL : b.re + (-e) ≈ b.re - e := by simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.eq]
  have hR : b.re + (a.re - b.re) ≈ a.re := by simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
  exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq h2 hR)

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

private theorem checkChunkAllGo_mem (H : CertHeader) (nrows : List (List FlatRow)) :
    ∀ ch, checkChunkAllGo H nrows ch = true →
      ∀ item ∈ ch, checkLeafAll H nrows item.1 item.2.1 item.2.2 = true
  | [], _, _, hm => by simp at hm
  | it :: rest, h, x, hx => by
    simp only [checkChunkAllGo, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hr
    · exact h.1
    · exact checkChunkAllGo_mem H nrows rest h.2 x hr

private theorem bernPieces_nonneg_on_interval (p : List Int) (D : Nat) (hD : 0 < D)
    (lo hi : Int) (pcs : List (Int × Int × List Int))
    (hpcs : checkBernPieces (polySubstScale (D : Int) p) (p.length - 1) lo hi pcs = true)
    (hne : pcs ≠ []) (u : Q)
    (huLo : qOfScaled lo D hD ≤q u) (huHi : u ≤q qOfScaled hi D hD) :
    Q.zero ≤q polyEvalInt p u := by
  let d := p.length - 1
  let pScaled := polySubstScale (D : Int) p
  let x := Q.ofInt (D : Int) * u
  have hDnn : Q.zero ≤q Q.ofInt (D : Int) := by simp only [Q.zero, Q.ofInt, Q.le]; omega
  have hxLo : Q.ofInt lo ≤q x := by
    have h1 := Q.mul_le_mul_of_nonneg_left hDnn huLo
    have hL : Q.ofInt (D : Int) * qOfScaled lo D hD ≈ Q.ofInt lo := by
      simp only [qOfScaled, Q.mul_def, Q.ofInt, Q.mul, Q.eq]; push_cast; grind
    exact Q.le_of_eq_of_le hL.symm h1
  have hxHi : x ≤q Q.ofInt hi := by
    have h1 := Q.mul_le_mul_of_nonneg_left hDnn huHi
    have hR : Q.ofInt (D : Int) * qOfScaled hi D hD ≈ Q.ofInt hi := by
      simp only [qOfScaled, Q.mul_def, Q.ofInt, Q.mul, Q.eq]; push_cast; grind
    exact Q.le_of_le_of_eq h1 hR
  have hwalk : ∀ (cur : Int) (ps : List (Int × Int × List Int)),
      checkBernPieces pScaled d cur hi ps = true →
      (Q.ofInt cur ≤q x ∧ x ≤q Q.ofInt hi) →
      (ps = [] → False) →
      Q.zero ≤q polyEvalInt pScaled x := by
    intro cur ps
    induction ps generalizing cur with
    | nil => intro _ _ hc; exact absurd rfl hc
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
          rw [← hrest] at hhi
          have hnn_b := polyEvalInt_bernExpandAux_nonneg a b d x hlo hhi 0 cs (fun c hc => hcs_nn c hc)
          have heq_t : polyEvalInt (bernExpand a b d cs) x ≈ polyEvalInt (polyScale ((b - a) ^ d) pScaled) x :=
            Q.eq_trans (polyEvalInt_trim _ x).symm (htrim ▸ polyEvalInt_trim _ x)
          have hnn_s := Q.le_of_le_of_eq hnn_b (Q.eq_trans heq_t (polyEvalInt_scale ((b - a) ^ d) pScaled x))
          have hpos_ba : (0 : Int) < (b - a) ^ d := by
            clear hnn_b heq_t hnn_s htrim hcs_nn hlo hhi hbx hpcs
            induction d with | zero => simp | succ k ihk => rw [Int.pow_succ]; exact Int.mul_pos ihk (by omega)
          exact Q.le_of_mul_le_mul_left_pos (c := Q.ofInt ((b - a) ^ d)) (by simp only [Q.ofInt]; exact hpos_ba)
            (Q.le_of_eq_of_le (Q.mul_zero _) hnn_s)
        | cons pc2 rest2 =>
          exact ih b hrest ⟨hbx, hhi⟩ (by intro hc; cases hc)
  have hpS_nn : Q.zero ≤q polyEvalInt pScaled x := hwalk lo pcs hpcs ⟨hxLo, hxHi⟩ hne
  have hsub := polyEvalInt_substScaleAux (D : Int) u p d (by simp only [d]; omega)
  have hposD : (0 : Int) < (D : Int) ^ d := by
    clear hpS_nn hsub hwalk hpcs hxLo hxHi
    induction d with | zero => simp | succ k ihk => rw [Int.pow_succ]; exact Int.mul_pos ihk (by omega)
  exact Q.le_of_mul_le_mul_left_pos (c := Q.ofInt ((D : Int) ^ d)) (by simp only [Q.ofInt]; exact hposD)
    (Q.le_of_eq_of_le (Q.mul_zero _) (Q.le_of_le_of_eq hpS_nn hsub))

/-! ## Section 1: Multi-Region Kernel Weight Certification (`lowerFifthHoles`, `top45ExcessCollisions`, `topQuarterExcessCollisions`) -/

/-- Lower-fifth hole count: `#{s ∈ [1, T] : 5 * s ≤ T ∧ r_π(s) = 0}` (targets where `Λ_C(s) ≥ 19/20`). -/
def lowerFifthHoles (n : Nat) (π : Nat → Nat) : Nat :=
  let T := rangeSum π 0 n
  sumTo (fun s => if 5 * (s + 1) ≤ T ∧ runMult n π (s + 1) = 0 then 1 else 0) T

/-- Top-45% excess collision count: `∑_{s ∈ [11T/20, T]} (r_π(s) - 1)_+` (where `1 - Λ_C(s) ≥ 499/500 = 0.998`). -/
def top45ExcessCollisions (n : Nat) (π : Nat → Nat) : Nat :=
  let T := rangeSum π 0 n
  sumTo (fun s => if 11 * T ≤ 20 * (s + 1) then runMult n π (s + 1) - 1 else 0) T

/-- Mid-upper excess collision count: `∑_{s ∈ [T/2, 11T/20)} (r_π(s) - 1)_+` (where `1 - Λ_C(s) ≥ 19/20`). -/
def midUpperExcessCollisions (n : Nat) (π : Nat → Nat) : Nat :=
  let T := rangeSum π 0 n
  sumTo (fun s => if T ≤ 2 * (s + 1) ∧ 20 * (s + 1) < 11 * T then runMult n π (s + 1) - 1 else 0) T

/-- Top-quarter excess collision count: `∑_{s ∈ [3T/4, T]} (r_π(s) - 1)_+` (parabolic wing band!). -/
def topQuarterExcessCollisions (n : Nat) (π : Nat → Nat) : Nat :=
  let T := rangeSum π 0 n
  sumTo (fun s => if 3 * T ≤ 4 * (s + 1) then runMult n π (s + 1) - 1 else 0) T

theorem topQuarterExcess_le_top45Excess (n : Nat) (π : Nat → Nat) :
    topQuarterExcessCollisions n π ≤ top45ExcessCollisions n π := by
  have hmono : ∀ (f g : Nat → Nat) (k : Nat), (∀ s, s < k → f s ≤ g s) → sumTo f k ≤ sumTo g k := by
    intro f g k hle; induction k with
    | zero => exact Nat.le_refl 0
    | succ k ih => simp only [sumTo]; exact Nat.add_le_add (ih (fun s hs => hle s (by omega))) (hle k (by omega))
  unfold topQuarterExcessCollisions top45ExcessCollisions
  apply hmono; intro s _
  split
  · rename_i hq
    have h45 : 11 * rangeSum π 0 n ≤ 20 * (s + 1) := by omega
    simp only [h45, ↓reduceIte]; exact Nat.le_refl _
  · exact Nat.zero_le _

theorem upperHalfExcess_eq_mid_add_top45 (n : Nat) (π : Nat → Nat) :
    upperHalfExcessCollisions n π = midUpperExcessCollisions n π + top45ExcessCollisions n π := by
  have hadd : ∀ (f g : Nat → Nat) (k : Nat), sumTo (fun s => f s + g s) k = sumTo f k + sumTo g k := by
    intro f g k; induction k with
    | zero => rfl
    | succ k ih => simp only [sumTo, ih]; omega
  have hcongr : ∀ (f g : Nat → Nat) (k : Nat), (∀ s, s < k → f s = g s) → sumTo f k = sumTo g k := by
    intro f g k h; induction k with
    | zero => rfl
    | succ k ih => simp only [sumTo, ih (fun s hs => h s (by omega)), h k (by omega)]
  unfold upperHalfExcessCollisions midUpperExcessCollisions top45ExcessCollisions
  rw [← hadd]
  apply hcongr; intro s _
  by_cases h1 : rangeSum π 0 n ≤ 2 * (s + 1)
  · by_cases h2 : 11 * rangeSum π 0 n ≤ 20 * (s + 1)
    · have hn2 : ¬ (20 * (s + 1) < 11 * rangeSum π 0 n) := by omega
      simp only [h1, h2, hn2, and_false, ↓reduceIte, Nat.zero_add]
    · have hlt : 20 * (s + 1) < 11 * rangeSum π 0 n := by omega
      simp only [h1, h2, hlt, and_self, ↓reduceIte, Nat.add_zero]
  · have hn2 : ¬ (11 * rangeSum π 0 n ≤ 20 * (s + 1)) := by omega
    simp only [h1, hn2, false_and, ↓reduceIte, Nat.add_zero]

/-- Exact 1-piece degree-12 Bernstein certificate (`D = 25`) proving `trigToPoly(ap_C)(u) ≥ 95000`
    on `u ∈ [17/25, 1]`, i.e., `Λ_C(s) ≥ 19/20` on the lower fifth `[1, T/5]`. -/
def lowerFifthBernPieces : List (Int × Int × List Int) := [
  (17, 25, [27450110785371458358, 1359173215990461042200, 12002374545070299097500,
            51243625378268794375000, 132479610582563297656250, 228507981289070468750000,
            276336169687205078125000, 239885032520996093750000, 149813337364807128906250,
            65843004852294921875000, 19310329818725585937500, 3428325653076171875000,
            297904014587402343750])
]

theorem h_lowerFifth_bern :
    let pLo := polySub (trigToPoly E34AllUpper.certHeader.ap_nums) [95000]
    checkBernPieces (polySubstScale 25 pLo) (pLo.length - 1) 17 25 lowerFifthBernPieces = true := by
  decide +kernel

theorem lowerFifth_bern_sound :
    ∀ u : Q, qOfScaled 17 25 (by decide) ≤q u → u ≤q Q.one →
      Q.ofInt 95000 ≤q polyEvalInt (trigToPoly E34AllUpper.certHeader.ap_nums) u := by
  intro u huLo huHi
  let pLo := polySub (trigToPoly E34AllUpper.certHeader.ap_nums) [95000]
  have huHi' : u ≤q qOfScaled 25 25 (by decide) :=
    Q.le_of_le_of_eq huHi (by simp only [qOfScaled, Q.one, Q.ofInt, Q.eq]; decide)
  have hnn := bernPieces_nonneg_on_interval pLo 25 (by decide) 17 25 lowerFifthBernPieces
    h_lowerFifth_bern (by intro h; cases h) u huLo huHi'
  have hpsub := polyEvalInt_sub (trigToPoly E34AllUpper.certHeader.ap_nums) [95000] u
  have h95 : polyEvalInt [95000] u ≈ Q.ofInt 95000 := by
    simp only [polyEvalInt, Q.mul_def, Q.add_def, Q.zero, Q.ofInt, Q.mul, Q.add, Q.eq]; grind
  have hdiff : Q.zero ≤q polyEvalInt (trigToPoly E34AllUpper.certHeader.ap_nums) u - Q.ofInt 95000 :=
    Q.le_of_le_of_eq hnn (Q.eq_trans hpsub (Q.sub_eq_sub (Q.eq_refl _) h95))
  simp only [Q.sub_def, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg, Q.le] at hdiff ⊢; grind

/-- Exact 2-piece degree-12 Bernstein certificate (`D = 20`) proving `trigToPoly(ap_C)(u) ≤ 200`
    on `u ∈ [-1, -11/20]`, i.e., `1 - Λ_C(s) ≥ 499/500 = 0.998` on `[11T/20, T]`. -/
def top45BernPieces : List (Int × Int × List Int) := [
  (-20, -15, [811008000000000000, 10065920000000000000, 39374336000000000000,
              109773312000000000000, 286399744000000000000, 584513856000000000000,
              806544448000000000000, 728438160000000000000, 427570120000000000000,
              160047696000000000000, 36511702000000000000, 4633836000000000000,
              261304000000000000]),
  (-15, -11, [261304000000000000, 1937097600000000000, 5844774400000000000,
              13334210688000000000, 45191994457600000000, 147178961909760000000,
              311960790863872000000, 417076757371699200000, 356098187867361280000,
              191556958714552320000, 61124160119295180800, 9902163290015989760,
              504929757000794112])
]

theorem h_top45_bern :
    let pTop := polySub [200] (trigToPoly E34AllUpper.certHeader.ap_nums)
    checkBernPieces (polySubstScale 20 pTop) (pTop.length - 1) (-20) (-11) top45BernPieces = true := by
  decide +kernel

theorem top45_bern_sound :
    ∀ u : Q, -Q.one ≤q u → u ≤q qOfScaled (-11) 20 (by decide) →
      polyEvalInt (trigToPoly E34AllUpper.certHeader.ap_nums) u ≤q Q.ofInt 200 := by
  intro u huLo huHi
  let pTop := polySub [200] (trigToPoly E34AllUpper.certHeader.ap_nums)
  have huLo' : qOfScaled (-20) 20 (by decide) ≤q u :=
    Q.le_of_eq_of_le (by simp only [qOfScaled, Q.neg_def, Q.one, Q.ofInt, Q.neg, Q.eq]; decide) huLo
  have hnn := bernPieces_nonneg_on_interval pTop 20 (by decide) (-20) (-11) top45BernPieces
    h_top45_bern (by intro h; cases h) u huLo' huHi
  have hpsub := polyEvalInt_sub [200] (trigToPoly E34AllUpper.certHeader.ap_nums) u
  have h200 : polyEvalInt [200] u ≈ Q.ofInt 200 := by
    simp only [polyEvalInt, Q.mul_def, Q.add_def, Q.zero, Q.ofInt, Q.mul, Q.add, Q.eq]; grind
  have hdiff : Q.zero ≤q Q.ofInt 200 - polyEvalInt (trigToPoly E34AllUpper.certHeader.ap_nums) u :=
    Q.le_of_le_of_eq hnn (Q.eq_trans hpsub (Q.sub_eq_sub h200 (Q.eq_refl _)))
  simp only [Q.sub_def, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg, Q.le] at hdiff ⊢; grind

/-- Kernel-verifiable check on `E34AllUpper.certTab.rows`: for every `j ∈ [0, 820]`,
    `Re(rows[j][0]) ≥ 69/100 · SC`. -/
def checkLowerFifthRows (rows : List (List (Int × Int))) : Bool :=
  (rows.take 821).all fun r =>
    let pj := r.getD 0 (0, 0)
    decide (69 * (SC : Int) ≤ 100 * pj.1)

theorem h_lowerFifth_rows : checkLowerFifthRows E34AllUpper.certTab.rows = true := by
  decide +kernel

/-- Kernel-verifiable check on `E34AllUpper.certTab.rows`: for every `j ∈ [200, 2048]`,
    `Re(rows[2048][0] · rows[j][0]) ≤ -58/100 · SC²`. -/
def checkTop45Rows (rows : List (List (Int × Int))) : Bool :=
  let pH := (rows.getD 2048 []).getD 0 (0, 0)
  (rows.drop 200).all fun r =>
    let pj := r.getD 0 (0, 0)
    decide (100 * (pH.1 * pj.1 - pH.2 * pj.2) ≤ -58 * (SC : Int) * (SC : Int))

theorem h_top45_rows : checkTop45Rows E34AllUpper.certTab.rows = true := by
  decide +kernel

private theorem allUpper_rows_lowerFifth_re_ge (j : Nat) (hj : j ≤ 820) :
    let rj := qcOfInt ((E34AllUpper.certTab.rows.getD j []).getD 0 (0, 0))
    qOfScaled 69 100 (by decide) ≤q rj.re := by
  have htab := checkTrigTable_sound E34AllUpper.certTab (checkHeaderCore_tab false E34AllUpper.certHeader E34AllUpper.h_header)
  have hlen : E34AllUpper.certTab.rows.length = E34AllUpper.certTab.Nhalf + 1 := htab.2.2.2.2.1
  have hNh : E34AllUpper.certTab.Nhalf = 2048 := rfl
  have hlt : j < E34AllUpper.certTab.rows.length := by omega
  have hlt_take : j < (E34AllUpper.certTab.rows.take 821).length := by
    rw [List.length_take]; omega
  have hmem : E34AllUpper.certTab.rows.getD j [] ∈ E34AllUpper.certTab.rows.take 821 := by
    have hget : E34AllUpper.certTab.rows.getD j [] = (E34AllUpper.certTab.rows.take 821)[j]'hlt_take := by
      simp [List.getD, List.getElem?_eq_getElem hlt, List.getElem_take]
    rw [hget]; exact List.getElem_mem hlt_take
  have hall := h_lowerFifth_rows
  unfold checkLowerFifthRows at hall
  rw [List.all_eq_true] at hall
  have hj_ok := decide_eq_true_eq.mp (hall _ hmem)
  simp only [qcOfInt, qOfScaled, Q.le]
  generalize ((E34AllUpper.certTab.rows.getD j []).getD 0 (0, 0)).1 = cj at hj_ok ⊢
  omega

private theorem allUpper_rows_top45_prod_re_le (j : Nat) (hj_lo : 200 ≤ j) (hj_hi : j ≤ E34AllUpper.certTab.Nhalf) :
    let rH := qcOfInt ((E34AllUpper.certTab.rows.getD 2048 []).getD 0 (0, 0))
    let rj := qcOfInt ((E34AllUpper.certTab.rows.getD j []).getD 0 (0, 0))
    (rH * rj).re ≤q qOfScaled (-58) 100 (by decide) := by
  have htab := checkTrigTable_sound E34AllUpper.certTab (checkHeaderCore_tab false E34AllUpper.certHeader E34AllUpper.h_header)
  have hlen : E34AllUpper.certTab.rows.length = E34AllUpper.certTab.Nhalf + 1 := htab.2.2.2.2.1
  have hlt : j < E34AllUpper.certTab.rows.length := by omega
  have hlt_drop : j - 200 < (E34AllUpper.certTab.rows.drop 200).length := by
    rw [List.length_drop]; omega
  have hmem : E34AllUpper.certTab.rows.getD j [] ∈ E34AllUpper.certTab.rows.drop 200 := by
    have hget : E34AllUpper.certTab.rows.getD j [] = (E34AllUpper.certTab.rows.drop 200)[j - 200]'hlt_drop := by
      simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_drop]
      congr 1; omega
    rw [hget]; exact List.getElem_mem hlt_drop
  have hall := h_top45_rows
  unfold checkTop45Rows at hall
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
  have hR : -58 * ((SC : Int) * (SC : Int) * ((SC : Int) * (SC : Int))) =
      -58 * (SC : Int) * (SC : Int) * ((SC : Int) * (SC : Int)) := by ac_rfl
  grind

/-- Shared phase-grid approximation for any `s ≤ T` (`n ≥ N0_tab`):
    writing `s = q * (64 * B) + r`, we have `q ≤ 4096` and
    `|(zh * zh)^s - w^q| ≤ 4*S*tw_sub + 4*N*S*tw_sub^3` (componentwise `≤ 3/1000`). -/
private theorem allUpper_pow_re_near_w (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (hn : N0_tab E34AllUpper.certTab ≤ n) (s : Nat) (hs_hi : s ≤ rangeSum π 0 n) :
    let hq : 0 < E34AllUpper.certTab.tw_q := checkHeaderCore_twq false E34AllUpper.certHeader E34AllUpper.h_header
    let tw_sub : Q := ⟨(E34AllUpper.certTab.tw_p : Int), E34AllUpper.certTab.tw_q, hq⟩
    let T := rangeSum π 0 n
    let S := E34AllUpper.certTab.S
    let N := E34AllUpper.certTab.N
    let B := T / (S * N)
    have hB : 0 < B := (N0_tab_props E34AllUpper.certTab (checkHeaderCore_tab false E34AllUpper.certHeader E34AllUpper.h_header) n T hn (perm_total_eq n π hp)).1
    let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
    let w : QC := pow (psi tw_sub) (2 * S)
    let q := s / (S * B)
    N ≤ B ∧ q ≤ N ∧
    Q.abs ((pow (zh * zh) s).re - (pow w q).re) ≤q qOfScaled 3 1000 (by decide) := by
  intro hq tw_sub T S N B hB zh w q
  have htab_ok := checkHeaderCore_tab false E34AllUpper.certHeader E34AllUpper.h_header
  have hprops := N0_tab_props E34AllUpper.certTab htab_ok n T hn (perm_total_eq n π hp)
  obtain ⟨_, hB_lo, hB_hi, _, _, _⟩ := hprops
  have hS_val : S = 64 := rfl
  have hN_val : N = 4096 := rfl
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
  let r := s % (S * B)
  have hSB_pos : 0 < S * B := Nat.mul_pos (by rw [hS_val]; decide) hB
  have hsr : s = q * (S * B) + r := by
    have := Nat.div_add_mod s (S * B); rw [Nat.mul_comm] at this; exact this.symm
  have hr_lt : r < S * B := Nat.mod_lt s hSB_pos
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
  let t_half : Q := Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)
  have ht_nn : Q.zero ≤q t_half := by
    simp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]
    have htp : 0 ≤ (E34AllUpper.certTab.tw_p : Int) := by decide
    omega
  have hu_zh : normSq zh ≈ Q.one := normSq_psi _
  have hu_w : normSq w ≈ Q.one := normSq_pow (psi tw_sub) (normSq_psi tw_sub) (2 * S)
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
  have h4S : Q.zero ≤q Q.ofNat (4 * S) := by rw [hS_val]; simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; decide
  have h4NS : Q.zero ≤q Q.ofNat (4 * N * S) := by rw [hN_val, hS_val]; simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; decide
  have htw3 : Q.zero ≤q tw_sub * (tw_sub * tw_sub) :=
    Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right (Q.sq_nonneg tw_sub) htw_nn)
  have ha1 := qc_abs_re_le (pow (zh * zh) s - pow z2H q) (Q.ofNat (4 * S) * tw_sub)
    (Q.le_of_eq_of_le (Q.zero_mul _).symm (Q.mul_le_mul_of_nonneg_right htw_nn h4S)) hstep1
  have ha2 := qc_abs_re_le (pow z2H q - pow w q) (Q.ofNat (4 * N * S) * (tw_sub * (tw_sub * tw_sub)))
    (Q.le_of_eq_of_le (Q.mul_zero _).symm (Q.mul_le_mul_of_nonneg_left h4NS htw3)) hstep2
  have hsplit : (pow (zh * zh) s).re - (pow w q).re ≈
      ((pow (zh * zh) s).re - (pow z2H q).re) + ((pow z2H q).re - (pow w q).re) := by
    simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
  have htri := Q.le_trans (Q.le_of_eq_of_le (Q.abs_eq_of_eq hsplit) (Q.abs_add_le _ _)) (Q.add_le_add ha1 ha2)
  have he1 : Q.ofNat (4 * S) * tw_sub ≤q qOfScaled 2 1000 (by decide) := by
    rw [hS_val]; simp only [tw_sub, qOfScaled, Q.mul_def, Q.ofNat, Q.mul, Q.le]; decide
  have he2 : Q.ofNat (4 * N * S) * (tw_sub * (tw_sub * tw_sub)) ≤q qOfScaled 1 1000 (by decide) := by
    rw [hN_val, hS_val]; simp only [tw_sub, qOfScaled, Q.mul_def, Q.ofNat, Q.mul, Q.le]; decide
  have h3 : Q.ofNat (4 * S) * tw_sub + Q.ofNat (4 * N * S) * (tw_sub * (tw_sub * tw_sub)) ≤q
      qOfScaled 3 1000 (by decide) :=
    Q.le_trans (Q.add_le_add he1 he2) (by simp only [qOfScaled, Q.add_def, Q.add, Q.le]; decide)
  exact ⟨hB_ge, hq_hi, Q.le_trans htri h3⟩

/-- **Lower-Fifth Cosine Floor (`s ≤ T/5`):** `Re((zh * zh)^s) ≥ 17/25` for all `n ≥ N0_tab`. -/
theorem allUpper_lowerFifth_cos_ge (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (hn : N0_tab E34AllUpper.certTab ≤ n) (s : Nat) (hs_lo : 5 * s ≤ rangeSum π 0 n) :
    let hq : 0 < E34AllUpper.certTab.tw_q := checkHeaderCore_twq false E34AllUpper.certHeader E34AllUpper.h_header
    let tw_sub : Q := ⟨(E34AllUpper.certTab.tw_p : Int), E34AllUpper.certTab.tw_q, hq⟩
    let T := rangeSum π 0 n
    let B := T / (E34AllUpper.certTab.S * E34AllUpper.certTab.N)
    have hB : 0 < B := (N0_tab_props E34AllUpper.certTab (checkHeaderCore_tab false E34AllUpper.certHeader E34AllUpper.h_header) n T hn (perm_total_eq n π hp)).1
    let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
    qOfScaled 17 25 (by decide) ≤q (pow (zh * zh) s).re := by
  intro hq tw_sub T B hB zh
  have htab_ok := checkHeaderCore_tab false E34AllUpper.certHeader E34AllUpper.h_header
  have htab := checkTrigTable_sound E34AllUpper.certTab htab_ok
  have hprops := N0_tab_props E34AllUpper.certTab htab_ok n T hn (perm_total_eq n π hp)
  obtain ⟨_, _, hB_hi, _, _, _⟩ := hprops
  let S := E34AllUpper.certTab.S
  let N := E34AllUpper.certTab.N
  have hS_val : S = 64 := rfl
  have hN_val : N = 4096 := rfl
  have hs_hi : s ≤ T := by omega
  have ⟨hB_ge, _, hnear⟩ := allUpper_pow_re_near_w n π hp hn s hs_hi
  let q := s / (S * B)
  have hq_le820 : q ≤ 820 := by
    have hSB_pos : 0 < S * B := Nat.mul_pos (by rw [hS_val]; decide) hB
    have h1 : q * (S * B) ≤ s := by
      have := Nat.mul_div_le s (S * B); rw [Nat.mul_comm] at this; exact this
    have h2 : 5 * (q * (S * B)) < 4097 * (S * B) := by
      have hSN_le : S * N ≤ S * B := Nat.mul_le_mul_left S hB_ge
      have hB_hi' : T < S * N * (B + 1) := hB_hi
      have e1 : S * N * (B + 1) = 4096 * (S * B) + S * N := by rw [hN_val]; grind
      omega
    exact Classical.byContradiction fun hgt => by
      have hge : 821 ≤ q := by omega
      have := Nat.mul_le_mul_right (S * B) hge
      omega
  let w : QC := pow (psi tw_sub) (2 * S)
  let rq := qcOfInt ((E34AllUpper.certTab.rows.getD q []).getD 0 (0, 0))
  let eR : Q := qOfScaled 100000000 SC SC_pos
  have heR_nn : Q.zero ≤q eR := by simp only [eR, qOfScaled, Q.zero, Q.ofInt, Q.le]; decide
  have hrowq : normSq (rq - pow w q) ≤q eR * eR := by
    have hNh : E34AllUpper.certTab.Nhalf = 2048 := rfl
    have h := htab.2.2.2.2.2.2 1 (by decide) (by decide) q (by omega)
    simp only [Nat.one_mul, Nat.sub_self] at h
    have he1 : qOfScaled (E34AllUpper.certTab.errRow 1 q : Int) SC SC_pos ≤q eR := by
      have h1 := errRow_mono_allUpper q (by omega)
      have h2 := errRow_allUpper_2048_le
      simp only [eR, qOfScaled, Q.le]
      exact Int.mul_le_mul_of_nonneg_right (by omega) (by decide : (0 : Int) ≤ (SC : Int))
    have hnn0 : Q.zero ≤q qOfScaled (E34AllUpper.certTab.errRow 1 q : Int) SC SC_pos := by
      simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega
    exact Q.le_trans h (Q.le_trans (Q.mul_le_mul_of_nonneg_right hnn0 he1) (Q.mul_le_mul_of_nonneg_left heR_nn he1))
  have hw_ge : rq.re - eR ≤q (pow w q).re :=
    qc_re_ge_of_normSq (pow w q) rq eR heR_nn (Q.le_of_eq_of_le (normSq_sub_comm _ _) hrowq)
  have hz_ge : (pow w q).re - qOfScaled 3 1000 (by decide) ≤q (pow (zh * zh) s).re := by
    have h1 := (Q.abs_le_iff.mp hnear).1
    have h2 := Q.add_le_add (Q.le_refl (pow w q).re) h1
    have hL : (pow w q).re + -qOfScaled 3 1000 (by decide) ≈ (pow w q).re - qOfScaled 3 1000 (by decide) := by
      simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.eq]
    have hR : (pow w q).re + ((pow (zh * zh) s).re - (pow w q).re) ≈ (pow (zh * zh) s).re := q_add_sub_cancel_left _ _
    exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq h2 hR)
  have hrow_ge := allUpper_rows_lowerFifth_re_ge q hq_le820
  have heR_small : eR ≤q qOfScaled 1 1000 (by decide) := by
    simp only [eR, qOfScaled, Q.le]; decide
  have hcomb : qOfScaled 69 100 (by decide) - qOfScaled 1 1000 (by decide) - qOfScaled 3 1000 (by decide) ≤q
      (pow (zh * zh) s).re :=
    Q.le_trans (Q.sub_le_sub (Q.le_trans (Q.sub_le_sub hrow_ge heR_small) hw_ge) (Q.le_refl _)) hz_ge
  exact Q.le_trans (by simp only [qOfScaled, Q.sub_def, Q.sub, Q.add, Q.neg, Q.le]; decide) hcomb

/-- **Top-45% Cosine Ceiling (`11 * T ≤ 20 * s`, `s ≤ T`):** `Re((zh * zh)^s) ≤ -11/20`. -/
theorem allUpper_top45_cos_le (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (hn : N0_tab E34AllUpper.certTab ≤ n) (s : Nat)
    (hs_lo : 11 * rangeSum π 0 n ≤ 20 * s) (hs_hi : s ≤ rangeSum π 0 n) :
    let hq : 0 < E34AllUpper.certTab.tw_q := checkHeaderCore_twq false E34AllUpper.certHeader E34AllUpper.h_header
    let tw_sub : Q := ⟨(E34AllUpper.certTab.tw_p : Int), E34AllUpper.certTab.tw_q, hq⟩
    let T := rangeSum π 0 n
    let B := T / (E34AllUpper.certTab.S * E34AllUpper.certTab.N)
    have hB : 0 < B := (N0_tab_props E34AllUpper.certTab (checkHeaderCore_tab false E34AllUpper.certHeader E34AllUpper.h_header) n T hn (perm_total_eq n π hp)).1
    let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
    (pow (zh * zh) s).re ≤q qOfScaled (-11) 20 (by decide) := by
  intro hq tw_sub T B hB zh
  have htab_ok := checkHeaderCore_tab false E34AllUpper.certHeader E34AllUpper.h_header
  have htab := checkTrigTable_sound E34AllUpper.certTab htab_ok
  have hprops := N0_tab_props E34AllUpper.certTab htab_ok n T hn (perm_total_eq n π hp)
  obtain ⟨_, hB_lo, _, _, _, _⟩ := hprops
  let S := E34AllUpper.certTab.S
  let N := E34AllUpper.certTab.N
  let Nhalf := E34AllUpper.certTab.Nhalf
  have hS_val : S = 64 := rfl
  have hN_val : N = 4096 := rfl
  have hNh_val : Nhalf = 2048 := rfl
  have ⟨_, hq_hi, hnear⟩ := allUpper_pow_re_near_w n π hp hn s hs_hi
  let q := s / (S * B)
  have hSB_pos : 0 < S * B := Nat.mul_pos (by rw [hS_val]; decide) hB
  have hq_lo : 2252 ≤ q := by
    have hs_lt : s < (q + 1) * (S * B) := by
      have hdm := Nat.div_add_mod s (S * B)
      have hml := Nat.mod_lt s hSB_pos
      have e : (q + 1) * (S * B) = S * B * (s / (S * B)) + S * B := by dsimp [q]; grind
      omega
    have h1 : 11 * (4096 * (S * B)) < 20 * ((q + 1) * (S * B)) := by
      have hB_lo' : S * N * B ≤ T := hB_lo
      have e : 4096 * (S * B) = S * N * B := by rw [hN_val]; grind
      rw [e]; omega
    exact Classical.byContradiction fun hlt => by
      have hle : q + 1 ≤ 2252 := by omega
      have := Nat.mul_le_mul_right (S * B) hle
      omega
  let j := q - Nhalf
  have hj_lo : 200 ≤ j := by dsimp [j]; rw [hNh_val]; omega
  have hj_hi : j ≤ Nhalf := by
    have hq_hi' : q ≤ N := hq_hi
    dsimp [j]; rw [hN_val] at hq_hi'; rw [hNh_val]; omega
  have hq_eq : q = Nhalf + j := by dsimp [j]; rw [hNh_val]; omega
  let w : QC := pow (psi tw_sub) (2 * S)
  have hu_w : normSq w ≈ Q.one := normSq_pow (psi tw_sub) (normSq_psi tw_sub) (2 * S)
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
    have h := htab.2.2.2.2.2.2 1 (by decide) (by decide) j hj_hi
    simp only [Nat.one_mul, Nat.sub_self] at h
    have he1 : qOfScaled (E34AllUpper.certTab.errRow 1 j : Int) SC SC_pos ≤q eR := by
      have h1 := errRow_mono_allUpper j (by rw [hNh_val] at hj_hi; exact hj_hi)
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
    have hr_le : Q.abs rH.re ≤q qOfScaled 11 10 (by decide) :=
      Q.le_trans (Q.le_trans (Q.le_of_eq_of_le (Q.abs_eq_of_eq (qc_re_eq_sub_add rH (pow w Nhalf))) (Q.abs_add_le _ _))
        (Q.le_of_le_of_eq (Q.add_le_add hre hwr) (Q.add_comm _ _)))
        (by simp only [eR, qOfScaled, Q.add_def, Q.one, Q.ofInt, Q.add, Q.le]; decide)
    have hi_le : Q.abs rH.im ≤q qOfScaled 11 10 (by decide) :=
      Q.le_trans (Q.le_trans (Q.le_of_eq_of_le (Q.abs_eq_of_eq (qc_im_eq_sub_add rH (pow w Nhalf))) (Q.abs_add_le _ _))
        (Q.le_of_le_of_eq (Q.add_le_add him hwi) (Q.add_comm _ _)))
        (by simp only [eR, qOfScaled, Q.add_def, Q.one, Q.ofInt, Q.add, Q.le]; decide)
    have hre2 : rH.re * rH.re ≤q Q.ofInt 2 :=
      Q.le_of_eq_of_le (q_sq_eq_abs_sq rH.re)
        (Q.le_trans (Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.abs_nonneg rH.re) hr_le)
          (Q.mul_le_mul_of_nonneg_left (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; decide) hr_le))
          (by simp only [qOfScaled, Q.mul_def, Q.ofInt, Q.mul, Q.le]; decide))
    have him2 : rH.im * rH.im ≤q Q.ofInt 2 :=
      Q.le_of_eq_of_le (q_sq_eq_abs_sq rH.im)
        (Q.le_trans (Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.abs_nonneg rH.im) hi_le)
          (Q.mul_le_mul_of_nonneg_left (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; decide) hi_le))
          (by simp only [qOfScaled, Q.mul_def, Q.ofInt, Q.mul, Q.le]; decide))
    unfold normSq
    exact Q.le_of_le_of_eq (Q.add_le_add hre2 him2) (by simp only [Q.add_def, Q.ofInt, Q.add, Q.eq]; decide)
  have hstep3 : (pow w q).re ≤q (rH * rj).re + Q.ofInt 3 * eR := by
    have hsplit : pow w q - rH * rj ≈c (pow w Nhalf - rH) * pow w j + rH * (pow w j - rj) := by
      have hpw : pow w q ≈c pow w Nhalf * pow w j := by rw [hq_eq]; exact pow_add w Nhalf j
      have h1 : pow w q - rH * rj ≈c pow w Nhalf * pow w j - rH * rj :=
        ⟨Q.sub_eq_sub hpw.1 (Q.eq_refl _), Q.sub_eq_sub hpw.2 (Q.eq_refl _)⟩
      exact QC.eq_trans h1 (qc_mul_sub_split (pow w Nhalf) (pow w j) rH rj)
    have hns1 : normSq ((pow w Nhalf - rH) * pow w j) ≤q eR * eR :=
      Q.le_of_eq_of_le (Q.eq_trans (normSq_mul _ _) (Q.eq_trans (Q.mul_eq_mul (normSq_sub_comm (pow w Nhalf) rH) (normSq_pow w hu_w j)) (Q.mul_one _))) hrowH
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
    have hR : eR + Q.ofInt 2 * eR ≈ Q.ofInt 3 * eR := by simp only [Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.eq]; grind
    have hd : (pow w q).re - (rH * rj).re ≤q Q.ofInt 3 * eR :=
      Q.le_of_eq_of_le hsplit.1 (Q.le_of_le_of_eq (Q.add_le_add hr1 hr2) hR)
    exact Q.le_of_eq_of_le (q_add_sub_cancel_left (pow w q).re (rH * rj).re).symm (Q.add_le_add (Q.le_refl _) hd)
  have hz_le : (pow (zh * zh) s).re ≤q (pow w q).re + qOfScaled 3 1000 (by decide) := by
    have h1 := (Q.abs_le_iff.mp hnear).2
    have h2 := Q.add_le_add (Q.le_refl (pow w q).re) h1
    exact Q.le_of_eq_of_le (q_add_sub_cancel_left _ _).symm h2
  have hrow_re := allUpper_rows_top45_prod_re_le j hj_lo hj_hi
  have he1 : Q.ofInt 3 * eR ≤q qOfScaled 1 1000 (by decide) := by
    simp only [eR, qOfScaled, Q.mul_def, Q.ofInt, Q.mul, Q.le]; decide
  have hcomb : (pow (zh * zh) s).re ≤q
      qOfScaled (-58) 100 (by decide) + qOfScaled 1 1000 (by decide) + qOfScaled 3 1000 (by decide) :=
    Q.le_trans hz_le (Q.add_le_add (Q.le_trans hstep3 (Q.add_le_add hrow_re he1)) (Q.le_refl _))
  exact Q.le_trans hcomb (by simp only [qOfScaled, Q.add_def, Q.add, Q.le]; decide)

/-- Helper: evaluate `allUpperLambda n π s` via `trigToPoly E34AllUpper.certHeader.ap_nums`. -/
private theorem allUpperLambda_eq_poly (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (hn : N0_tab E34AllUpper.certTab ≤ n) (s : Nat) :
    let hq : 0 < E34AllUpper.certTab.tw_q := checkHeaderCore_twq false E34AllUpper.certHeader E34AllUpper.h_header
    let tw_sub : Q := ⟨(E34AllUpper.certTab.tw_p : Int), E34AllUpper.certTab.tw_q, hq⟩
    let T := rangeSum π 0 n
    let B := T / (E34AllUpper.certTab.S * E34AllUpper.certTab.N)
    have hB : 0 < B := (N0_tab_props E34AllUpper.certTab (checkHeaderCore_tab false E34AllUpper.certHeader E34AllUpper.h_header) n T hn (perm_total_eq n π hp)).1
    let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
    allUpperLambda n π s ≈
      Q.divPos (polyEvalInt (trigToPoly E34AllUpper.certHeader.ap_nums) (pow (zh * zh) s).re)
        (Q.ofNat 100000) (by decide) ∧
    Q.zero ≤q allUpperLambda n π s ∧ allUpperLambda n π s ≤q Q.one := by
  intro hq tw_sub T B hB zh
  have hH := E34AllUpper.h_header
  have hf := checkHeaderCore_facts false E34AllUpper.certHeader hH
  have hden : 0 < E34AllUpper.certHeader.a_den := checkHeaderCore_den false E34AllUpper.certHeader hH
  have hker := checkKernelCerts_sound E34AllUpper.certHeader.a_den hden E34AllUpper.certHeader.ap_nums
    E34AllUpper.certHeader.am_nums E34AllUpper.certHeader.bcE0 E34AllUpper.certHeader.bcE1
    E34AllUpper.certHeader.bcO0 E34AllUpper.certHeader.bcO1 hf.hker
  have hu_zh : normSq zh ≈ Q.one := normSq_psi _
  have hu_zn : normSq (zh * zh) ≈ Q.one :=
    Q.eq_trans (normSq_mul zh zh) (Q.eq_trans (Q.mul_eq_mul hu_zh hu_zh) (Q.one_mul _))
  have hph : certPhase E34AllUpper.certHeader hH n π = zh := by
    have hB' : 0 < rangeSum π 0 n / (E34AllUpper.certHeader.tab.S * E34AllUpper.certHeader.tab.N) := hB
    unfold certPhase; simp only [hB', ↓reduceDIte]; rfl
  have hlam : allUpperLambda n π s =
      parityKernel E34AllUpper.certHeader.a_den hden E34AllUpper.certHeader.ap_nums
        E34AllUpper.certHeader.am_nums (zh * zh) s := by
    unfold allUpperLambda certLambda; rw [hph]
  rw [hlam]
  have hbd := hker.2 (zh * zh) hu_zn s
  refine ⟨?_, hbd.1, hbd.2⟩
  unfold parityKernel
  have ham0 : ∀ m, E34AllUpper.certHeader.am_nums.getD m 0 = 0 := by
    intro m
    have ham_eq : E34AllUpper.certHeader.am_nums = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl
    rw [ham_eq]
    match m with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
    | _ + 13 => rfl
  have hsum_eq : Q.sumRange (fun m => Q.ofInt (if s % 2 = 0 then
        E34AllUpper.certHeader.ap_nums.getD m 0 + E34AllUpper.certHeader.am_nums.getD m 0
      else E34AllUpper.certHeader.ap_nums.getD m 0 - E34AllUpper.certHeader.am_nums.getD m 0) *
      (pow (zh * zh) (m * s)).re) E34AllUpper.certHeader.ap_nums.length ≈
      polyEvalInt (trigToPoly E34AllUpper.certHeader.ap_nums) (pow (zh * zh) s).re := by
    have h1 : Q.sumRange (fun m => Q.ofInt (if s % 2 = 0 then
          E34AllUpper.certHeader.ap_nums.getD m 0 + E34AllUpper.certHeader.am_nums.getD m 0
        else E34AllUpper.certHeader.ap_nums.getD m 0 - E34AllUpper.certHeader.am_nums.getD m 0) *
        (pow (zh * zh) (m * s)).re) E34AllUpper.certHeader.ap_nums.length ≈
        Q.sumRange (fun m => Q.ofInt (E34AllUpper.certHeader.ap_nums.getD m 0) * (pow (zh * zh) (m * s)).re)
          E34AllUpper.certHeader.ap_nums.length := by
      apply Q.sumRange_eq; intro m _
      rw [ham0 m]; split <;> (simp only [Int.add_zero, Int.sub_zero]; exact Q.eq_refl _)
    exact Q.eq_trans h1 (polyEvalInt_trigToPoly E34AllUpper.certHeader.ap_nums (zh * zh) hu_zn s).symm
  have had : E34AllUpper.certHeader.a_den = 100000 := rfl
  simp only [Q.divPos, Q.invPos, had]
  exact Q.mul_eq_mul hsum_eq (Q.eq_refl _)

/-- **Lower-Fifth Kernel Weight Floor:** `Λ_C(s) ≥ 19/20` for every `s ≤ T/5` (`n ≥ N0_tab`). -/
theorem allUpperLambda_lowerFifth_ge (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (hn : N0_tab E34AllUpper.certTab ≤ n) (s : Nat) (hs : 5 * s ≤ rangeSum π 0 n) :
    qOfScaled 19 20 (by decide) ≤q allUpperLambda n π s := by
  have ⟨heq, _, _⟩ := allUpperLambda_eq_poly n π hp hn s
  have hcos_ge := allUpper_lowerFifth_cos_ge n π hp hn s hs
  have hq : 0 < E34AllUpper.certTab.tw_q := checkHeaderCore_twq false E34AllUpper.certHeader E34AllUpper.h_header
  let tw_sub : Q := ⟨(E34AllUpper.certTab.tw_p : Int), E34AllUpper.certTab.tw_q, hq⟩
  let T := rangeSum π 0 n
  let B := T / (E34AllUpper.certTab.S * E34AllUpper.certTab.N)
  have hB : 0 < B := (N0_tab_props E34AllUpper.certTab (checkHeaderCore_tab false E34AllUpper.certHeader E34AllUpper.h_header) n T hn (perm_total_eq n π hp)).1
  let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
  have hu_zn : normSq (zh * zh) ≈ Q.one :=
    Q.eq_trans (normSq_mul zh zh) (Q.eq_trans (Q.mul_eq_mul (normSq_psi _) (normSq_psi _)) (Q.one_mul _))
  have hcos_le1 : (pow (zh * zh) s).re ≤q Q.one :=
    (Q.abs_le_iff.mp (unit_abs_re_le_one _ (normSq_pow (zh * zh) hu_zn s))).2
  have hpoly := lowerFifth_bern_sound (pow (zh * zh) s).re hcos_ge hcos_le1
  have hdiv : qOfScaled 19 20 (by decide) ≤q
      Q.divPos (polyEvalInt (trigToPoly E34AllUpper.certHeader.ap_nums) (pow (zh * zh) s).re)
        (Q.ofNat 100000) (by decide) := by
    have hinv_nn : Q.zero ≤q Q.invPos (Q.ofNat 100000) (by decide) := by
      simp only [Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.le]; decide
    have h1 := Q.mul_le_mul_of_nonneg_right hinv_nn hpoly
    have hL : Q.ofInt 95000 * Q.invPos (Q.ofNat 100000) (by decide) ≈ qOfScaled 19 20 (by decide) := by
      simp only [qOfScaled, Q.invPos, Q.mul_def, Q.ofNat, Q.ofInt, Q.mul, Q.eq]; decide
    exact Q.le_of_eq_of_le hL.symm h1
  exact Q.le_of_le_of_eq hdiv heq.symm

/-- **Top-45% Kernel Weight Ceiling:** `Λ_C(s) ≤ 1/500` (so `1 - Λ_C(s) ≥ 499/500 = 0.998`)
    for every `s ∈ [11T/20, T]` (`n ≥ N0_tab`). -/
theorem allUpperLambda_top45_le (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (hn : N0_tab E34AllUpper.certTab ≤ n) (s : Nat)
    (hs_lo : 11 * rangeSum π 0 n ≤ 20 * s) (hs_hi : s ≤ rangeSum π 0 n) :
    allUpperLambda n π s ≤q qOfScaled 1 500 (by decide) := by
  have ⟨heq, _, _⟩ := allUpperLambda_eq_poly n π hp hn s
  have hcos_le := allUpper_top45_cos_le n π hp hn s hs_lo hs_hi
  have hq : 0 < E34AllUpper.certTab.tw_q := checkHeaderCore_twq false E34AllUpper.certHeader E34AllUpper.h_header
  let tw_sub : Q := ⟨(E34AllUpper.certTab.tw_p : Int), E34AllUpper.certTab.tw_q, hq⟩
  let T := rangeSum π 0 n
  let B := T / (E34AllUpper.certTab.S * E34AllUpper.certTab.N)
  have hB : 0 < B := (N0_tab_props E34AllUpper.certTab (checkHeaderCore_tab false E34AllUpper.certHeader E34AllUpper.h_header) n T hn (perm_total_eq n π hp)).1
  let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
  have hu_zn : normSq (zh * zh) ≈ Q.one :=
    Q.eq_trans (normSq_mul zh zh) (Q.eq_trans (Q.mul_eq_mul (normSq_psi _) (normSq_psi _)) (Q.one_mul _))
  have hcos_ge : -Q.one ≤q (pow (zh * zh) s).re :=
    (Q.abs_le_iff.mp (unit_abs_re_le_one _ (normSq_pow (zh * zh) hu_zn s))).1
  have hpoly := top45_bern_sound (pow (zh * zh) s).re hcos_ge hcos_le
  have hdiv : Q.divPos (polyEvalInt (trigToPoly E34AllUpper.certHeader.ap_nums) (pow (zh * zh) s).re)
        (Q.ofNat 100000) (by decide) ≤q qOfScaled 1 500 (by decide) := by
    have hinv_nn : Q.zero ≤q Q.invPos (Q.ofNat 100000) (by decide) := by
      simp only [Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.le]; decide
    have h1 := Q.mul_le_mul_of_nonneg_right hinv_nn hpoly
    have hR : Q.ofInt 200 * Q.invPos (Q.ofNat 100000) (by decide) ≈ qOfScaled 1 500 (by decide) := by
      simp only [qOfScaled, Q.invPos, Q.mul_def, Q.ofNat, Q.ofInt, Q.mul, Q.eq]; decide
    exact Q.le_of_le_of_eq h1 hR
  exact Q.le_of_eq_of_le heq hdiv

/-- **Upper-Half Kernel Weight Ceiling:** `Λ_C(s) ≤ 1/20` for every `s ∈ [T/2, T]` (`n ≥ N0_tab`). -/
theorem allUpperLambda_upperHalf_le (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (hn : N0_tab E34AllUpper.certTab ≤ n) (s : Nat)
    (hs_lo : rangeSum π 0 n ≤ 2 * s) (hs_hi : s ≤ rangeSum π 0 n) :
    allUpperLambda n π s ≤q qOfScaled 1 20 (by decide) := by
  have ⟨heq, _, _⟩ := allUpperLambda_eq_poly n π hp hn s
  have hcos_le := allUpper_upperHalf_cos_le n π hp hn s hs_lo hs_hi
  have hq : 0 < E34AllUpper.certTab.tw_q := checkHeaderCore_twq false E34AllUpper.certHeader E34AllUpper.h_header
  let tw_sub : Q := ⟨(E34AllUpper.certTab.tw_p : Int), E34AllUpper.certTab.tw_q, hq⟩
  let T := rangeSum π 0 n
  let B := T / (E34AllUpper.certTab.S * E34AllUpper.certTab.N)
  have hB : 0 < B := (N0_tab_props E34AllUpper.certTab (checkHeaderCore_tab false E34AllUpper.certHeader E34AllUpper.h_header) n T hn (perm_total_eq n π hp)).1
  let zh : QC := psi (Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega))
  have hu_zn : normSq (zh * zh) ≈ Q.one :=
    Q.eq_trans (normSq_mul zh zh) (Q.eq_trans (Q.mul_eq_mul (normSq_psi _) (normSq_psi _)) (Q.one_mul _))
  have hcos_ge : -Q.one ≤q (pow (zh * zh) s).re :=
    (Q.abs_le_iff.mp (unit_abs_re_le_one _ (normSq_pow (zh * zh) hu_zn s))).1
  have hpoly := tail_bern_sound (pow (zh * zh) s).re hcos_ge hcos_le
  have hdiv : Q.divPos (polyEvalInt (trigToPoly E34AllUpper.certHeader.ap_nums) (pow (zh * zh) s).re)
        (Q.ofNat 100000) (by decide) ≤q qOfScaled 1 20 (by decide) := by
    have hinv_nn : Q.zero ≤q Q.invPos (Q.ofNat 100000) (by decide) := by
      simp only [Q.invPos, Q.ofNat, Q.zero, Q.ofInt, Q.le]; decide
    have h1 := Q.mul_le_mul_of_nonneg_right hinv_nn hpoly
    have hR : Q.ofInt 5000 * Q.invPos (Q.ofNat 100000) (by decide) ≈ qOfScaled 1 20 (by decide) := by
      simp only [qOfScaled, Q.invPos, Q.mul_def, Q.ofNat, Q.ofInt, Q.mul, Q.eq]; decide
    exact Q.le_of_le_of_eq h1 hR
  exact Q.le_of_eq_of_le heq hdiv

/-- **Three-Band Simultaneous Arithmetic Slack Lower Bound (`allUpper_three_band_le_slack`):**
    Simultaneously extracts lower-fifth holes (`19/20`), mid-upper collisions `[T/2, 11T/20)` (`19/20`),
    and top-45% collisions `[11T/20, T]` (`499/500 = 0.998`) from `arithSlack n π (allUpperLambda n π)`. -/
theorem allUpper_three_band_le_slack (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (hn : N0_tab E34AllUpper.certTab ≤ n) :
    qOfScaled 19 20 (by decide) * Q.ofNat (lowerFifthHoles n π) +
    qOfScaled 19 20 (by decide) * Q.ofNat (midUpperExcessCollisions n π) +
    qOfScaled 499 500 (by decide) * Q.ofNat (top45ExcessCollisions n π) ≤q
      arithSlack n π (allUpperLambda n π) := by
  let T := rangeSum π 0 n
  let Λ := allUpperLambda n π
  let f1 : Nat → Nat := fun s => if 5 * (s + 1) ≤ T ∧ runMult n π (s + 1) = 0 then 1 else 0
  let f2 : Nat → Nat := fun s => if T ≤ 2 * (s + 1) ∧ 20 * (s + 1) < 11 * T then runMult n π (s + 1) - 1 else 0
  let f3 : Nat → Nat := fun s => if 11 * T ≤ 20 * (s + 1) then runMult n π (s + 1) - 1 else 0
  let c19 : Q := qOfScaled 19 20 (by decide)
  let c499 : Q := qOfScaled 499 500 (by decide)
  have hsum_eq :
      c19 * Q.ofNat (lowerFifthHoles n π) +
      c19 * Q.ofNat (midUpperExcessCollisions n π) +
      c499 * Q.ofNat (top45ExcessCollisions n π) ≈
      Q.sumRange (fun s => c19 * Q.ofNat (f1 s) + c19 * Q.ofNat (f2 s) + c499 * Q.ofNat (f3 s)) T := by
    have h1 : c19 * Q.ofNat (sumTo f1 T) ≈ Q.sumRange (fun s => c19 * Q.ofNat (f1 s)) T :=
      Q.eq_trans (Q.mul_eq_mul (Q.eq_refl c19) (Q.sumRange_ofNat f1 T).symm)
        (Q.sumRange_mul_left c19 (fun s => Q.ofNat (f1 s)) T).symm
    have h2 : c19 * Q.ofNat (sumTo f2 T) ≈ Q.sumRange (fun s => c19 * Q.ofNat (f2 s)) T :=
      Q.eq_trans (Q.mul_eq_mul (Q.eq_refl c19) (Q.sumRange_ofNat f2 T).symm)
        (Q.sumRange_mul_left c19 (fun s => Q.ofNat (f2 s)) T).symm
    have h3 : c499 * Q.ofNat (sumTo f3 T) ≈ Q.sumRange (fun s => c499 * Q.ofNat (f3 s)) T :=
      Q.eq_trans (Q.mul_eq_mul (Q.eq_refl c499) (Q.sumRange_ofNat f3 T).symm)
        (Q.sumRange_mul_left c499 (fun s => Q.ofNat (f3 s)) T).symm
    have h12 := Q.eq_trans (Q.add_eq_add h1 h2) (Q.sumRange_add _ _ T).symm
    exact Q.eq_trans (Q.add_eq_add h12 h3) (Q.sumRange_add _ _ T).symm
  refine Q.le_of_eq_of_le hsum_eq ?_
  unfold arithSlack
  apply Q.sumRange_add_le; intro s hs
  have ⟨_, hΛ0, hΛ1⟩ := allUpperLambda_eq_poly n π hp hn (s + 1)
  have h1m_nn : Q.zero ≤q Q.one - Λ (s + 1) :=
    Q.le_of_eq_of_le (Q.sub_self (Λ (s + 1))).symm (Q.sub_le_sub hΛ1 (Q.le_refl _))
  have hite0 : ∀ (p : Prop) [Decidable p], (if p then 0 else 0) = 0 := fun _ _ => by split <;> rfl
  have hz3 : ∀ a : Q, Q.zero ≤q a → c19 * Q.ofNat 0 + c19 * Q.ofNat 0 + c499 * Q.ofNat 0 ≤q a := fun a ha => by
    have h0 : c19 * Q.ofNat 0 + c19 * Q.ofNat 0 + c499 * Q.ofNat 0 ≈ Q.zero := by
      simp only [c19, c499, qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.zero, Q.ofInt, Q.add, Q.mul, Q.eq]; decide
    exact Q.le_of_eq_of_le h0 ha
  have hgen00r : ∀ (a b c : Q) (r : Nat), a * Q.ofNat 0 + b * Q.ofNat 0 + c * Q.ofNat r ≈ Q.ofNat r * c := fun a b c r => by
    simp only [Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.eq]; grind
  have hgen0r0 : ∀ (a b c : Q) (r : Nat), a * Q.ofNat 0 + b * Q.ofNat r + c * Q.ofNat 0 ≈ Q.ofNat r * b := fun a b c r => by
    simp only [Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.eq]; grind
  dsimp only [f1, f2, f3]
  cases hr : runMult n π (s + 1) with
  | zero =>
    simp only [Nat.zero_sub, ↓reduceIte, hite0]
    by_cases h5 : 5 * (s + 1) ≤ T
    · simp only [h5, and_self, ↓reduceIte]
      have hL : c19 * Q.ofNat 1 + c19 * Q.ofNat 0 + c499 * Q.ofNat 0 ≈ c19 := by
        simp only [c19, c499, qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.eq]; decide
      exact Q.le_of_eq_of_le hL (allUpperLambda_lowerFifth_ge n π hp hn (s + 1) h5)
    · simp only [h5, false_and, ↓reduceIte]
      exact hz3 _ hΛ0
  | succ r =>
    have hne : ¬ (r + 1 = 0) := by omega
    simp only [hne, and_false, ↓reduceIte, Nat.add_sub_cancel]
    by_cases h45 : 11 * T ≤ 20 * (s + 1)
    · have hnmid : ¬ (T ≤ 2 * (s + 1) ∧ 20 * (s + 1) < 11 * T) := by omega
      simp only [h45, hnmid, ↓reduceIte]
      have h1m : c499 ≤q Q.one - Λ (s + 1) := by
        have ht := allUpperLambda_top45_le n π hp hn (s + 1) h45 (by omega)
        have hsub := Q.sub_le_sub (Q.le_refl Q.one) ht
        have heq : Q.one - qOfScaled 1 500 (by decide) ≈ c499 := by
          simp only [c499, qOfScaled, Q.sub_def, Q.one, Q.ofInt, Q.sub, Q.add, Q.neg, Q.eq]; decide
        exact Q.le_of_eq_of_le heq.symm hsub
      exact Q.le_of_eq_of_le (hgen00r c19 c19 c499 r)
        (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) h1m)
    · by_cases hup : T ≤ 2 * (s + 1)
      · have hmid : T ≤ 2 * (s + 1) ∧ 20 * (s + 1) < 11 * T := ⟨hup, by omega⟩
        simp only [h45, hmid, ↓reduceIte]
        have h1m : c19 ≤q Q.one - Λ (s + 1) := by
          have ht := allUpperLambda_upperHalf_le n π hp hn (s + 1) hup (by omega)
          have hsub := Q.sub_le_sub (Q.le_refl Q.one) ht
          have heq : Q.one - qOfScaled 1 20 (by decide) ≈ c19 := by
            simp only [c19, qOfScaled, Q.sub_def, Q.one, Q.ofInt, Q.sub, Q.add, Q.neg, Q.eq]; decide
          exact Q.le_of_eq_of_le heq.symm hsub
        exact Q.le_of_eq_of_le (hgen0r0 c19 c19 c499 r)
          (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) h1m)
      · have hnmid : ¬ (T ≤ 2 * (s + 1) ∧ 20 * (s + 1) < 11 * T) := by omega
        simp only [h45, hnmid, ↓reduceIte]
        exact hz3 _ (Q.le_of_eq_of_le (Q.zero_mul _).symm
          (Q.mul_le_mul_of_nonneg_right h1m_nn (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega)))

/-- **Clean Simultaneous Holes + Upper-Half Collisions Bound:**
    `(19/20) * (lowerFifthHoles n π + upperHalfExcessCollisions n π) ≤ arithSlack n π (allUpperLambda n π)`. -/
theorem allUpper_holes_and_collisions_le_slack (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (hn : N0_tab E34AllUpper.certTab ≤ n) :
    qOfScaled 19 20 (by decide) * Q.ofNat (lowerFifthHoles n π + upperHalfExcessCollisions n π) ≤q
      arithSlack n π (allUpperLambda n π) := by
  have h3 := allUpper_three_band_le_slack n π hp hn
  rw [upperHalfExcess_eq_mid_add_top45]
  have h19_le_499 : qOfScaled 19 20 (by decide) * Q.ofNat (top45ExcessCollisions n π) ≤q
      qOfScaled 499 500 (by decide) * Q.ofNat (top45ExcessCollisions n π) :=
    Q.mul_le_mul_of_nonneg_right (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega)
      (by simp only [qOfScaled, Q.le]; decide)
  have hL : qOfScaled 19 20 (by decide) * Q.ofNat (lowerFifthHoles n π + (midUpperExcessCollisions n π + top45ExcessCollisions n π)) ≈
      qOfScaled 19 20 (by decide) * Q.ofNat (lowerFifthHoles n π) +
      qOfScaled 19 20 (by decide) * Q.ofNat (midUpperExcessCollisions n π) +
      qOfScaled 19 20 (by decide) * Q.ofNat (top45ExcessCollisions n π) := by
    simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.eq]; push_cast; grind
  exact Q.le_trans (Q.le_of_eq_of_le hL (Q.add_le_add (Q.le_refl _) h19_le_499)) h3

/-- **Top-45% Exact `499/500 = 0.998` Weight Bound:**
    `(499/500) * top45ExcessCollisions n π ≤ arithSlack n π (allUpperLambda n π)`. -/
theorem allUpper_top45_excess_le_slack (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (hn : N0_tab E34AllUpper.certTab ≤ n) :
    qOfScaled 499 500 (by decide) * Q.ofNat (top45ExcessCollisions n π) ≤q
      arithSlack n π (allUpperLambda n π) := by
  have h3 := allUpper_three_band_le_slack n π hp hn
  have hnn1 : Q.zero ≤q qOfScaled 19 20 (by decide) * Q.ofNat (lowerFifthHoles n π) := by
    simp only [qOfScaled, Q.zero, Q.ofInt, Q.ofNat, Q.mul_def, Q.mul, Q.le]; omega
  have hnn2 : Q.zero ≤q qOfScaled 19 20 (by decide) * Q.ofNat (midUpperExcessCollisions n π) := by
    simp only [qOfScaled, Q.zero, Q.ofInt, Q.ofNat, Q.mul_def, Q.mul, Q.le]; omega
  have hnn12 : Q.zero ≤q qOfScaled 19 20 (by decide) * Q.ofNat (lowerFifthHoles n π) +
      qOfScaled 19 20 (by decide) * Q.ofNat (midUpperExcessCollisions n π) :=
    Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add hnn1 hnn2)
  have hdrop := Q.le_of_eq_of_le (Q.zero_add _).symm (Q.add_le_add hnn12 (Q.le_refl (qOfScaled 499 500 (by decide) * Q.ofNat (top45ExcessCollisions n π))))
  exact Q.le_trans hdrop h3

/-- **Top-Quarter Parabolic-Wing `499/500 = 0.998` Weight Bound:**
    `(499/500) * topQuarterExcessCollisions n π ≤ arithSlack n π (allUpperLambda n π)`. -/
theorem allUpper_topQuarter_excess_le_slack (n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (hn : N0_tab E34AllUpper.certTab ≤ n) :
    qOfScaled 499 500 (by decide) * Q.ofNat (topQuarterExcessCollisions n π) ≤q
      arithSlack n π (allUpperLambda n π) := by
  have hle : Q.ofNat (topQuarterExcessCollisions n π) ≤q Q.ofNat (top45ExcessCollisions n π) := by
    have := topQuarterExcess_le_top45Excess n π; simp only [Q.ofNat, Q.le]; omega
  exact Q.le_trans
    (Q.mul_le_mul_of_nonneg_left (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; decide) hle)
    (allUpper_top45_excess_le_slack n π hp hn)

/-! ## Section 2: Single Unifying 4-Way Master Conservation Bound & Unclipped Parametric Transfers -/

/-- Distance of `allUpperGpRe n π 1` outside the global leaf mode-1 box `[0.182200 n, 0.257504 n]`. -/
noncomputable def mode1BoxDist (n : Nat) (π : Nat → Nat) : Q :=
  let x := allUpperGpRe n π 1
  let hi := Q.ofNat n * qOfScaled 257504 1000000 (by decide)
  let lo := Q.ofNat n * qOfScaled 182200 1000000 (by decide)
  if hi ≤q x then x - hi
  else if x ≤q lo then lo - x
  else Q.zero

/-- Explicit nonnegative quadratic mode-1 curvature tax:
    `mode1ShapeTax n π := (58923 / 200000) * (mode1BoxDist n π)²`. -/
noncomputable def mode1ShapeTax (n : Nat) (π : Nat → Nat) : Q :=
  qOfScaled 58923 200000 (by decide) * (mode1BoxDist n π * mode1BoxDist n π)

theorem mode1ShapeTax_nonneg (n : Nat) (π : Nat → Nat) : Q.zero ≤q mode1ShapeTax n π := by
  unfold mode1ShapeTax
  exact Q.le_of_eq_of_le (Q.mul_zero _).symm
    (Q.mul_le_mul_of_nonneg_left (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; decide) (Q.sq_nonneg _))

theorem mode1BoxDist_nonneg (n : Nat) (π : Nat → Nat) : Q.zero ≤q mode1BoxDist n π := by
  dsimp only [mode1BoxDist]
  split
  · rename_i h
    exact Q.le_of_eq_of_le (Q.sub_self _).symm (Q.sub_le_sub h (Q.le_refl _))
  · split
    · rename_i h
      exact Q.le_of_eq_of_le (Q.sub_self _).symm (Q.sub_le_sub h (Q.le_refl _))
    · exact Q.le_refl Q.zero

theorem mode1ShapeTax_rev (n : Nat) (π : Nat → Nat) :
    mode1ShapeTax n (revPerm n π) ≈ mode1ShapeTax n π := by
  have hr : allUpperGpRe n (revPerm n π) 1 ≈ allUpperGpRe n π 1 := allUpperGpRe_rev n π 1
  have hd : mode1BoxDist n (revPerm n π) ≈ mode1BoxDist n π := by
    dsimp only [mode1BoxDist]
    let hi := Q.ofNat n * qOfScaled 257504 1000000 (by decide)
    let lo := Q.ofNat n * qOfScaled 182200 1000000 (by decide)
    by_cases h1 : hi ≤q allUpperGpRe n π 1
    · have h1' : hi ≤q allUpperGpRe n (revPerm n π) 1 := Q.le_of_le_of_eq h1 hr.symm
      change (if hi ≤q allUpperGpRe n (revPerm n π) 1 then allUpperGpRe n (revPerm n π) 1 - hi
        else if allUpperGpRe n (revPerm n π) 1 ≤q lo then lo - allUpperGpRe n (revPerm n π) 1 else Q.zero) ≈
        (if hi ≤q allUpperGpRe n π 1 then allUpperGpRe n π 1 - hi
        else if allUpperGpRe n π 1 ≤q lo then lo - allUpperGpRe n π 1 else Q.zero)
      simp only [h1, h1', ↓reduceIte]
      exact Q.sub_eq_sub hr (Q.eq_refl _)
    · have h1' : ¬ (hi ≤q allUpperGpRe n (revPerm n π) 1) := fun h => h1 (Q.le_of_le_of_eq h hr)
      by_cases h2 : allUpperGpRe n π 1 ≤q lo
      · have h2' : allUpperGpRe n (revPerm n π) 1 ≤q lo := Q.le_of_eq_of_le hr h2
        change (if hi ≤q allUpperGpRe n (revPerm n π) 1 then allUpperGpRe n (revPerm n π) 1 - hi
          else if allUpperGpRe n (revPerm n π) 1 ≤q lo then lo - allUpperGpRe n (revPerm n π) 1 else Q.zero) ≈
          (if hi ≤q allUpperGpRe n π 1 then allUpperGpRe n π 1 - hi
          else if allUpperGpRe n π 1 ≤q lo then lo - allUpperGpRe n π 1 else Q.zero)
        simp only [h1, h1', h2, h2', ↓reduceIte]
        exact Q.sub_eq_sub (Q.eq_refl _) hr
      · have h2' : ¬ (allUpperGpRe n (revPerm n π) 1 ≤q lo) := fun h => h2 (Q.le_of_eq_of_le hr.symm h)
        change (if hi ≤q allUpperGpRe n (revPerm n π) 1 then allUpperGpRe n (revPerm n π) 1 - hi
          else if allUpperGpRe n (revPerm n π) 1 ≤q lo then lo - allUpperGpRe n (revPerm n π) 1 else Q.zero) ≈
          (if hi ≤q allUpperGpRe n π 1 then allUpperGpRe n π 1 - hi
          else if allUpperGpRe n π 1 ≤q lo then lo - allUpperGpRe n π 1 else Q.zero)
        simp only [h1, h1', h2, h2', ↓reduceIte]
        exact Q.eq_refl Q.zero
  unfold mode1ShapeTax
  exact Q.mul_eq_mul (Q.eq_refl _) (Q.mul_eq_mul hd hd)

private theorem mode1ShapeTax_le_leafPsdSlack (n : Nat) (π : Nat → Nat) (lf : LeafAll)
    (hal_lo : 182200 ≤ lf.al.getD 0 0) (hal_hi : lf.al.getD 0 0 ≤ 257504) :
    let H := E34AllUpper.certHeader
    let hH := E34AllUpper.h_header
    let hden : 0 < H.a_den := checkHeaderCore_den false H hH
    mode1ShapeTax n π ≤q leafPsdSlack H hden lf n (allUpperGpRe n π) (allUpperGpIm n π) := by
  intro H hH hden
  have hm0 := modePsdSlack_le_leafPsdSlack H hH lf n 0 (by decide) (allUpperGpRe n π) (allUpperGpIm n π)
  refine Q.le_trans ?_ hm0
  unfold modePsdSlack
  have hfn : findNegIdx H.neg_ms 1 0 = none := by decide
  have hap1 : H.ap_nums.getD 1 0 = 58923 := rfl
  have had : H.a_den = 100000 := rfl
  have hcoeff : Q.divPos (qOfScaled (H.ap_nums.getD 1 0) H.a_den hden) (Q.ofInt 2) (by decide) ≈
      qOfScaled 58923 200000 (by decide) := by
    rw [hap1]; simp only [qOfScaled, had, Q.divPos, Q.invPos, Q.ofInt, Q.mul, Q.eq]; decide
  simp only [Nat.zero_add, hfn]
  have hnonneg_c : Q.zero ≤q qOfScaled 58923 200000 (by decide) := by
    simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; decide
  have hdrop_im : (allUpperGpRe n π 1 - Q.ofNat n * qOfScaled (lf.al.getD 0 0) SA SA_pos) *
      (allUpperGpRe n π 1 - Q.ofNat n * qOfScaled (lf.al.getD 0 0) SA SA_pos) ≤q
      (allUpperGpRe n π 1 - Q.ofNat n * qOfScaled (lf.al.getD 0 0) SA SA_pos) *
      (allUpperGpRe n π 1 - Q.ofNat n * qOfScaled (lf.al.getD 0 0) SA SA_pos) +
      (allUpperGpIm n π 1 - Q.ofNat n * qOfScaled (lf.be.getD 0 0) SA SA_pos) *
      (allUpperGpIm n π 1 - Q.ofNat n * qOfScaled (lf.be.getD 0 0) SA SA_pos) :=
    Q.le_of_eq_of_le (Q.add_zero _).symm (Q.add_le_add (Q.le_refl _) (Q.sq_nonneg _))
  have hdist_le : mode1BoxDist n π ≤q Q.abs (allUpperGpRe n π 1 - Q.ofNat n * qOfScaled (lf.al.getD 0 0) SA SA_pos) := by
    dsimp only [mode1BoxDist]
    have hSA : SA = 1000000 := rfl
    have hnn_n : Q.zero ≤q Q.ofNat n := by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega
    split
    · rename_i hhi
      have hal : qOfScaled (lf.al.getD 0 0) SA SA_pos ≤q qOfScaled 257504 1000000 (by decide) := by
        simp only [qOfScaled, Q.le, hSA]; omega
      have hsub := Q.sub_le_sub (Q.le_refl (allUpperGpRe n π 1)) (Q.mul_le_mul_of_nonneg_left hnn_n hal)
      exact Q.le_trans hsub (Q.le_abs_self _)
    · split
      · rename_i hlo
        have hal : qOfScaled 182200 1000000 (by decide) ≤q qOfScaled (lf.al.getD 0 0) SA SA_pos := by
          simp only [qOfScaled, Q.le, hSA]; omega
        have hsub := Q.sub_le_sub (Q.mul_le_mul_of_nonneg_left hnn_n hal) (Q.le_refl (allUpperGpRe n π 1))
        have hneg : Q.ofNat n * qOfScaled (lf.al.getD 0 0) SA SA_pos - allUpperGpRe n π 1 ≈
            -(allUpperGpRe n π 1 - Q.ofNat n * qOfScaled (lf.al.getD 0 0) SA SA_pos) := by
          simp only [Q.sub_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
        exact Q.le_trans hsub (Q.le_of_eq_of_le hneg (Q.le_of_le_of_eq (Q.le_abs_self _) (Q.abs_neg _)))
      · exact Q.abs_nonneg _
  have hsq_le : mode1BoxDist n π * mode1BoxDist n π ≤q
      (allUpperGpRe n π 1 - Q.ofNat n * qOfScaled (lf.al.getD 0 0) SA SA_pos) *
      (allUpperGpRe n π 1 - Q.ofNat n * qOfScaled (lf.al.getD 0 0) SA SA_pos) := by
    have hd_nn := mode1BoxDist_nonneg n π
    have h1 := Q.le_trans (Q.mul_le_mul_of_nonneg_right hd_nn hdist_le)
      (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg _) hdist_le)
    exact Q.le_of_le_of_eq h1 (q_sq_eq_abs_sq _).symm
  unfold mode1ShapeTax
  have hmul := Q.mul_le_mul_of_nonneg_left hnonneg_c (Q.le_trans hsq_le hdrop_im)
  exact Q.le_of_le_of_eq hmul (Q.mul_eq_mul hcoeff.symm (Q.eq_refl _))

/-- **Single Unifying Master Inequality with Exact Arithmetic Slack & Quadratic Mode-1 Shape Tax:**
    Unconditionally for EVERY `π ∈ S_n` (`n ≥ N_all`), ZERO corner hypothesis, ZERO saturation:
      `distinctSumCount n π + arithSlack n π Λ_C + mode1ShapeTax n π ≤ 0.4378500 n² + C_all n`. -/
theorem unifying_master_bound_with_shape_tax :
    ∃ N_all C_all : Nat, N0_tab E34AllUpper.certTab ≤ N_all ∧
      ∀ (n : Nat) (π : Nat → Nat), IsPerm n π → N_all ≤ n →
        Q.ofNat (distinctSumCount n π) + arithSlack n π (allUpperLambda n π) + mode1ShapeTax n π ≤q
          Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (C_all * n) := by
  let H := E34AllUpper.certHeader
  let hH := E34AllUpper.h_header
  let hden : 0 < H.a_den := checkHeaderCore_den false H hH
  have hall_items : ∀ item ∈ E34AllUpper.allChunks.flatten, checkLeafAll H H.natRows item.1 item.2.1 item.2.2 = true := by
    intro item hmem
    obtain ⟨ch, hch_mem, hitem_ch⟩ := List.mem_flatten.mp hmem
    exact checkChunkAllGo_mem H H.natRows ch (E34AllUpper.h_all_chunks ch hch_mem) item hitem_ch
  have hall_boxes : ∀ item ∈ E34AllUpper.allChunks.flatten,
      182200 ≤ item.2.2.al.getD 0 0 ∧ item.2.2.al.getD 0 0 ≤ 257504 := by
    intro item hmem
    obtain ⟨ch, hch_mem, hitem_ch⟩ := List.mem_flatten.mp hmem
    have hb := h_all_mode_boxes
    unfold checkAllLeafModeBoxes at hb
    rw [List.all_eq_true] at hb
    have hch_ok := hb ch hch_mem
    rw [List.all_eq_true] at hch_ok
    have hok := decide_eq_true_eq.mp (hch_ok item hitem_ch)
    exact ⟨hok.1, hok.2.1⟩
  have hunif : ∀ (items : List (List Int × List Int × LeafAll)),
      (∀ item ∈ items, checkLeafAll H H.natRows item.1 item.2.1 item.2.2 = true) →
      ∃ C_u : Nat, ∀ item ∈ items, ∀ (n : Nat) (π : Nat → Nat), IsPerm n π → N0_tab H.tab ≤ n →
        inBoxScaled n item.1 item.2.1 (fun d => if d % 2 = 0 then allUpperGpRe n π (H.neg_ms.getD (d / 2) 0) else allUpperGpIm n π (H.neg_ms.getD (d / 2) 0)) →
        Q.ofNat (distinctSumCount n π) + arithSlack n π (allUpperLambda n π) +
          leafPsdSlack H hden item.2.2 n (allUpperGpRe n π) (allUpperGpIm n π) ≤q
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
        have hU : H.U_num = 4378500 := rfl
        rw [hU] at hb
        have hb' : Q.ofNat (distinctSumCount n π) + arithSlack n π (allUpperLambda n π) +
            leafPsdSlack H hden x.2.2 n (allUpperGpRe n π) (allUpperGpIm n π) ≤q
            Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (C1 * n) := by
          unfold allUpperLambda allUpperGpRe allUpperGpIm at hin ⊢
          unfold certLambda
          unfold certGpRe certGpIm at hin ⊢
          change _ at hin ⊢
          rw [hph] at hin ⊢
          exact hb hin
        have hmax : Q.ofNat (C1 * n) ≤q Q.ofNat (max C1 C2 * n) := by
          have := Nat.mul_le_mul_right n (Nat.le_max_left C1 C2); simp only [Q.ofNat, Q.le]; omega
        exact Q.le_trans hb' (Q.add_le_add (Q.le_refl _) hmax)
      · have hb := hC2 x hr n π hp hn hin
        have hmax : Q.ofNat (C2 * n) ≤q Q.ofNat (max C1 C2 * n) := by
          have := Nat.mul_le_mul_right n (Nat.le_max_right C1 C2); simp only [Q.ofNat, Q.le]; omega
        exact Q.le_trans hb (Q.add_le_add (Q.le_refl _) hmax)
  obtain ⟨N_root, hNr, hroots⟩ := roots_enclose_all H E34AllUpper.certRoots hH E34AllUpper.h_roots
  obtain ⟨C_all, hC_all⟩ := hunif E34AllUpper.allChunks.flatten hall_items
  refine ⟨N_root, C_all, hNr, fun n π hp hn => ?_⟩
  have hn0 : N0_tab H.tab ≤ n := Nat.le_trans hNr hn
  have hsolve : ∀ (π' : Nat → Nat), IsPerm n π' →
      distinctSumCount n π' = distinctSumCount n π →
      arithSlack n π' (allUpperLambda n π') ≈ arithSlack n π (allUpperLambda n π) →
      mode1ShapeTax n π' ≈ mode1ShapeTax n π →
      (0 < H.neg_ms.length → Q.zero ≤q allUpperGpIm n π' (H.neg_ms.getD 0 0)) →
      Q.ofNat (distinctSumCount n π) + arithSlack n π (allUpperLambda n π) + mode1ShapeTax n π ≤q
        Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (C_all * n) := by
    intro π' hp' hcnt hsl htax hpos0
    have hB' : 0 < rangeSum π' 0 n / (H.tab.S * H.tab.N) :=
      (N0_tab_props H.tab (checkHeaderCore_tab false H hH) n (rangeSum π' 0 n) hn0 (perm_total_eq n π' hp')).1
    have hph' : certPhase H hH n π' = psi (Q.divPos ⟨(H.tab.tw_p : Int), H.tab.tw_q, checkHeaderCore_twq false H hH⟩
        (Q.ofNat (rangeSum π' 0 n / (H.tab.S * H.tab.N))) (by simp only [Q.ofNat]; omega)) := by
      unfold certPhase; simp only [hB', ↓reduceDIte]
    have hinRoot : inBoxScaled n H.root_lo H.root_hi
        (fun d => if d % 2 = 0 then allUpperGpRe n π' (H.neg_ms.getD (d / 2) 0) else allUpperGpIm n π' (H.neg_ms.getD (d / 2) 0)) := by
      unfold allUpperGpRe allUpperGpIm at hpos0 ⊢
      unfold certGpIm at hpos0 ⊢
      unfold certGpRe
      rw [hph'] at hpos0 ⊢
      exact hroots n π' hp' hn hpos0
    obtain ⟨b, hb_mem, hbin⟩ := treeMatchesBoxes_sound E34AllUpper.certTree H.root_lo H.root_hi
      (E34AllUpper.allChunks.flatten.map fun x => (x.1, x.2.1)) [] E34AllUpper.h_cover n _ hinRoot
    obtain ⟨item, hitem_mem, hitem_eq⟩ := List.mem_map.mp hb_mem
    rw [← hitem_eq] at hbin
    have hleaf := hC_all item hitem_mem n π' hp' hn0 hbin
    have ⟨hlo, hhi⟩ := hall_boxes item hitem_mem
    have htax_le := mode1ShapeTax_le_leafPsdSlack n π' item.2.2 hlo hhi
    have hLHS_eq : Q.ofNat (distinctSumCount n π) + arithSlack n π (allUpperLambda n π) + mode1ShapeTax n π ≈
        Q.ofNat (distinctSumCount n π') + arithSlack n π' (allUpperLambda n π') + mode1ShapeTax n π' := by
      rw [hcnt]; exact Q.add_eq_add (Q.add_eq_add (Q.eq_refl _) hsl.symm) htax.symm
    exact Q.le_of_eq_of_le hLHS_eq (Q.le_trans (Q.add_le_add (Q.le_refl _) htax_le) hleaf)
  rcases Q.le_total Q.zero (allUpperGpIm n π (H.neg_ms.getD 0 0)) with hge | hle
  · exact hsolve π hp rfl (Q.eq_refl _) (Q.eq_refl _) (fun _ => hge)
  · refine hsolve (revPerm n π) (E34FK.isPerm_rev n π hp) (distinctSumCount_rev n π) ?_ (mode1ShapeTax_rev n π) (fun _ => ?_)
    · have hL_rev : allUpperLambda n (revPerm n π) = allUpperLambda n π := by
        have hph_rev : certPhase E34AllUpper.certHeader E34AllUpper.h_header n (revPerm n π) =
            certPhase E34AllUpper.certHeader E34AllUpper.h_header n π := allUpperPhase_rev n π
        unfold allUpperLambda certLambda
        rw [hph_rev]
      rw [hL_rev]; exact arithSlack_rev n π (allUpperLambda n π)
    · have h1 := Q.neg_le_neg hle
      have h2 := Q.le_of_eq_of_le (by simp only [Q.neg_def, Q.zero, Q.ofInt, Q.neg, Q.eq]; decide : Q.zero ≈ -Q.zero) h1
      exact Q.le_of_le_of_eq h2 (allUpperGpIm_rev n π (H.neg_ms.getD 0 0)).symm

/-- **Unifying Four-Way Conservation Inequality (`unifying_four_way_conservation_bound`):**
    For EVERY `π ∈ S_n` (`n ≥ N_all`), simultaneously:
      `S(π) + (19/20) * (lowerFifthHoles + upperHalfExcessCollisions) + mode1ShapeTax ≤ 0.43785 n² + C n`. -/
theorem unifying_four_way_conservation_bound :
    ∃ N_all C_all : Nat, N0_tab E34AllUpper.certTab ≤ N_all ∧
      ∀ (n : Nat) (π : Nat → Nat), IsPerm n π → N_all ≤ n →
        Q.ofNat (distinctSumCount n π) +
        qOfScaled 19 20 (by decide) * Q.ofNat (lowerFifthHoles n π + upperHalfExcessCollisions n π) +
        mode1ShapeTax n π ≤q
          Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (C_all * n) := by
  obtain ⟨N_all, C_all, hN0, hM⟩ := unifying_master_bound_with_shape_tax
  refine ⟨N_all, C_all, hN0, fun n π hp hn => ?_⟩
  have h1 := hM n π hp hn
  have h2 := allUpper_holes_and_collisions_le_slack n π hp (Nat.le_trans hN0 hn)
  exact Q.le_trans (Q.add_le_add (Q.add_le_add (Q.le_refl _) h2) (Q.le_refl _)) h1

/-- **Unclipped Parametric Transfer Theorem (Lower-Fifth Holes + Upper-Half Collisions):**
    ZERO saturation at `0.43745`! For ANY rational `Δ = Δ_num / Δ_den`, if EVERY `π ∈ S_n` (`n ≥ N_b`)
    satisfies `Δ_num * n² ≤ Δ_den * (lowerFifthHoles n π + upperHalfExcessCollisions n π) + C_b * n`,
    then EVERY `π ∈ S_n` satisfies `c ≤ 0.43785 - (19/20) * (Δ_num / Δ_den)` (exact integer form). -/
theorem unclipped_transfer_holes_and_upperHalf
    (Δ_num Δ_den : Nat) (_hden : 0 < Δ_den)
    (hFloor : ∃ N_b C_b : Nat, ∀ (n : Nat) (π : Nat → Nat), IsPerm n π → N_b ≤ n →
      Δ_num * (n * n) ≤ Δ_den * (lowerFifthHoles n π + upperHalfExcessCollisions n π) + C_b * n) :
    ∃ C : Nat, ∀ (n : Nat) (π : Nat → Nat), IsPerm n π →
      (20 * 10000000 * Δ_den) * distinctSumCount n π ≤
        (20 * 4378500 * Δ_den - min (19 * 10000000 * Δ_num) (20 * 4378500 * Δ_den)) * (n * n) + C * n := by
  obtain ⟨N_all, C_all, _, hM⟩ := unifying_four_way_conservation_bound
  obtain ⟨N_b, C_b, hF⟩ := hFloor
  let N_th := max N_all N_b
  let D : Nat := 20 * 10000000 * Δ_den
  let sav : Nat := min (19 * 10000000 * Δ_num) (20 * 4378500 * Δ_den)
  let U : Nat := 20 * 4378500 * Δ_den - sav
  let C_cor : Nat := 20 * 10000000 * Δ_den * C_all + 19 * 10000000 * C_b
  let C_big : Nat := max C_cor (D * (N_th + 1))
  refine ⟨C_big, fun n π hp => ?_⟩
  by_cases hn : N_th ≤ n
  · have h1 := hM n π hp (Nat.le_trans (Nat.le_max_left _ _) hn)
    have htax := mode1ShapeTax_nonneg n π
    have hdrop := Q.le_trans (Q.le_of_eq_of_le (Q.add_zero _).symm (Q.add_le_add (Q.le_refl _) htax)) h1
    simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le] at hdrop
    have hSU : SU = 10000000 := rfl; rw [hSU] at hdrop
    have hca : (200000000 * C_all) * n = 200000000 * (C_all * n) := by grind
    have hcomb_nat : 200000000 * distinctSumCount n π +
        190000000 * (lowerFifthHoles n π + upperHalfExcessCollisions n π) ≤
        (20 * 4378500) * (n * n) + (200000000 * C_all) * n := by omega
    have hfn := hF n π hp (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hm1 := Nat.mul_le_mul_left Δ_den hcomb_nat
    have hm2 := Nat.mul_le_mul_left (19 * 10000000) hfn
    have hsav1 : sav * (n * n) ≤ (19 * 10000000 * Δ_num) * (n * n) :=
      Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
    have hC1 : C_cor * n ≤ C_big * n := Nat.mul_le_mul_right n (Nat.le_max_left _ _)
    have e1 : Δ_den * (200000000 * distinctSumCount n π + 190000000 * (lowerFifthHoles n π + upperHalfExcessCollisions n π)) =
        D * distinctSumCount n π + 19 * 10000000 * (Δ_den * (lowerFifthHoles n π + upperHalfExcessCollisions n π)) := by
      dsimp [D]; grind
    have e2 : Δ_den * ((20 * 4378500) * (n * n) + (200000000 * C_all) * n) =
        (20 * 4378500 * Δ_den) * (n * n) + (20 * 10000000 * Δ_den * C_all) * n := by grind
    have e3 : 19 * 10000000 * (Δ_num * (n * n)) = (19 * 10000000 * Δ_num) * (n * n) := by grind
    have e4 : 19 * 10000000 * (Δ_den * (lowerFifthHoles n π + upperHalfExcessCollisions n π) + C_b * n) =
        19 * 10000000 * (Δ_den * (lowerFifthHoles n π + upperHalfExcessCollisions n π)) + (19 * 10000000 * C_b) * n := by grind
    have e5 : (20 * 4378500 * Δ_den) * (n * n) = U * (n * n) + sav * (n * n) := by
      have hsum : 20 * 4378500 * Δ_den = U + sav := by dsimp [U, sav]; omega
      rw [hsum, Nat.add_mul]
    have e6 : (20 * 10000000 * Δ_den * C_all) * n + (19 * 10000000 * C_b) * n = C_cor * n := by
      dsimp [C_cor]; rw [← Nat.add_mul]
    change D * distinctSumCount n π ≤ U * (n * n) + C_big * n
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
    change D * distinctSumCount n π ≤ U * (n * n) + C_big * n
    omega

/-- **Explicit `Δ = 0.006` Unclipped Corollary (`c ≤ 0.43215`):**
    A forced floor of `0.006 n²` in `lowerFifthHoles + upperHalfExcessCollisions` immediately yields
    `100000 * distinctSumCount n π ≤ 43215 * n² + C * n` (`0.43215 < sup Φ_par ≈ 0.4322 < 0.43585 < 7/16`). -/
theorem unclipped_transfer_006_upperHalf
    (hFloor : ∃ N_b C_b : Nat, ∀ (n : Nat) (π : Nat → Nat), IsPerm n π → N_b ≤ n →
      6 * (n * n) ≤ 1000 * (lowerFifthHoles n π + upperHalfExcessCollisions n π) + C_b * n) :
    ∃ C : Nat, ∀ (n : Nat) (π : Nat → Nat), IsPerm n π →
      100000 * distinctSumCount n π ≤ 43215 * (n * n) + C * n := by
  obtain ⟨C0, hC0⟩ := unclipped_transfer_holes_and_upperHalf 6 1000 (by decide) hFloor
  refine ⟨C0 / 2000000 + 1, fun n π hp => ?_⟩
  have h := hC0 n π hp
  have hm : 20 * 4378500 * 1000 - min (19 * 10000000 * 6) (20 * 4378500 * 1000) = 86430000000 := by decide
  rw [hm] at h
  have hc : C0 * n ≤ 2000000 * ((C0 / 2000000 + 1) * n) := by
    have h1 : C0 ≤ 2000000 * (C0 / 2000000 + 1) := by omega
    have h2 := Nat.mul_le_mul_right n h1
    grind
  omega

/-- **Unclipped Parametric Transfer Theorem (Top-45% `[11T/20, T]` Collisions at `499/500 = 0.998` Weight):** -/
theorem unclipped_transfer_top45
    (Δ_num Δ_den : Nat) (_hden : 0 < Δ_den)
    (hFloor : ∃ N_b C_b : Nat, ∀ (n : Nat) (π : Nat → Nat), IsPerm n π → N_b ≤ n →
      Δ_num * (n * n) ≤ Δ_den * top45ExcessCollisions n π + C_b * n) :
    ∃ C : Nat, ∀ (n : Nat) (π : Nat → Nat), IsPerm n π →
      (500 * 10000000 * Δ_den) * distinctSumCount n π ≤
        (500 * 4378500 * Δ_den - min (499 * 10000000 * Δ_num) (500 * 4378500 * Δ_den)) * (n * n) + C * n := by
  obtain ⟨N_all, C_all, hN0, hM⟩ := unifying_master_bound_with_shape_tax
  obtain ⟨N_b, C_b, hF⟩ := hFloor
  let N_th := max N_all N_b
  let D : Nat := 500 * 10000000 * Δ_den
  let sav : Nat := min (499 * 10000000 * Δ_num) (500 * 4378500 * Δ_den)
  let U : Nat := 500 * 4378500 * Δ_den - sav
  let C_cor : Nat := 500 * 10000000 * Δ_den * C_all + 499 * 10000000 * C_b
  let C_big : Nat := max C_cor (D * (N_th + 1))
  refine ⟨C_big, fun n π hp => ?_⟩
  by_cases hn : N_th ≤ n
  · have hn_all := Nat.le_trans (Nat.le_max_left _ _) hn
    have h1 := hM n π hp hn_all
    have htax := mode1ShapeTax_nonneg n π
    have htop := allUpper_top45_excess_le_slack n π hp (Nat.le_trans hN0 hn_all)
    have hdrop := Q.le_trans
      (Q.add_le_add (Q.le_refl _) htop)
      (Q.le_trans (Q.le_of_eq_of_le (Q.add_zero _).symm (Q.add_le_add (Q.le_refl _) htax)) h1)
    simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le] at hdrop
    have hSU : SU = 10000000 := rfl; rw [hSU] at hdrop
    have hca : (5000000000 * C_all) * n = 5000000000 * (C_all * n) := by grind
    have hcomb_nat : 5000000000 * distinctSumCount n π + 4990000000 * top45ExcessCollisions n π ≤
        (500 * 4378500) * (n * n) + (5000000000 * C_all) * n := by omega
    have hfn := hF n π hp (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hm1 := Nat.mul_le_mul_left Δ_den hcomb_nat
    have hm2 := Nat.mul_le_mul_left (499 * 10000000) hfn
    have hsav1 : sav * (n * n) ≤ (499 * 10000000 * Δ_num) * (n * n) :=
      Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
    have hC1 : C_cor * n ≤ C_big * n := Nat.mul_le_mul_right n (Nat.le_max_left _ _)
    have e1 : Δ_den * (5000000000 * distinctSumCount n π + 4990000000 * top45ExcessCollisions n π) =
        D * distinctSumCount n π + 499 * 10000000 * (Δ_den * top45ExcessCollisions n π) := by
      dsimp [D]; grind
    have e2 : Δ_den * ((500 * 4378500) * (n * n) + (5000000000 * C_all) * n) =
        (500 * 4378500 * Δ_den) * (n * n) + (500 * 10000000 * Δ_den * C_all) * n := by grind
    have e3 : 499 * 10000000 * (Δ_num * (n * n)) = (499 * 10000000 * Δ_num) * (n * n) := by grind
    have e4 : 499 * 10000000 * (Δ_den * top45ExcessCollisions n π + C_b * n) =
        499 * 10000000 * (Δ_den * top45ExcessCollisions n π) + (499 * 10000000 * C_b) * n := by grind
    have e5 : (500 * 4378500 * Δ_den) * (n * n) = U * (n * n) + sav * (n * n) := by
      have hsum : 500 * 4378500 * Δ_den = U + sav := by dsimp [U, sav]; omega
      rw [hsum, Nat.add_mul]
    have e6 : (500 * 10000000 * Δ_den * C_all) * n + (499 * 10000000 * C_b) * n = C_cor * n := by
      dsimp [C_cor]; rw [← Nat.add_mul]
    change D * distinctSumCount n π ≤ U * (n * n) + C_big * n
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
    change D * distinctSumCount n π ≤ U * (n * n) + C_big * n
    omega

/-- **Explicit `Δ = 0.006` Top-45% Unclipped Corollary (`c ≤ 0.431862`):** -/
theorem unclipped_transfer_006_top45
    (hFloor : ∃ N_b C_b : Nat, ∀ (n : Nat) (π : Nat → Nat), IsPerm n π → N_b ≤ n →
      6 * (n * n) ≤ 1000 * top45ExcessCollisions n π + C_b * n) :
    ∃ C : Nat, ∀ (n : Nat) (π : Nat → Nat), IsPerm n π →
      1000000 * distinctSumCount n π ≤ 431862 * (n * n) + C * n := by
  obtain ⟨C0, hC0⟩ := unclipped_transfer_top45 6 1000 (by decide) hFloor
  refine ⟨C0 / 5000000 + 1, fun n π hp => ?_⟩
  have h := hC0 n π hp
  have hm : 500 * 4378500 * 1000 - min (499 * 10000000 * 6) (500 * 4378500 * 1000) = 2159310000000 := by decide
  rw [hm] at h
  have hc : C0 * n ≤ 5000000 * ((C0 / 5000000 + 1) * n) := by
    have h1 : C0 ≤ 5000000 * (C0 / 5000000 + 1) := by omega
    have h2 := Nat.mul_le_mul_right n h1
    grind
  omega

/-! ## Section 3: Continuous Quadratic Joint `#34 + ODD ≤ 0.93677` (`14.6×` Below `15/16`) & All-Affine `$A_{\mathrm{eff}} \le 2$` -/

/-! ### Section 3A: Centered Rational Cauchy–Schwarz & Uniform Cosine Moments for General Shift `B2` -/

private def sec3_w64_int : Int × Int := (998045530183220, 62490956817016)
private def sec3_w2048_int : Int × Int := (-417069039829495, 908874807714893)

private def sec3_checkTab (t : TrigTable) : Bool :=
  decide ((t.rows.getD 64 []).getD 0 (0, 0) = sec3_w64_int) &&
  decide ((t.rows.getD 2048 []).getD 0 (0, 0) = sec3_w2048_int) &&
  decide (t.errRow 1 64 ≤ 10000000) &&
  decide (t.errRow 1 2048 ≤ 100000000) &&
  decide (t.tw_p = 3816632135) &&
  decide (t.tw_q = 1000000000000000) &&
  decide (t.K = 12) &&
  decide (t.S = 64) &&
  decide (t.Nhalf = 2048) &&
  decide (t.S * t.N = 262144)

private theorem sec3_checkTab_ok : sec3_checkTab E34AllUpper.certTab = true := by decide +kernel

private theorem sec3_certTab_facts :
    (E34AllUpper.certTab.rows.getD 64 []).getD 0 (0, 0) = sec3_w64_int ∧
    (E34AllUpper.certTab.rows.getD 2048 []).getD 0 (0, 0) = sec3_w2048_int ∧
    E34AllUpper.certTab.errRow 1 64 ≤ 10000000 ∧
    E34AllUpper.certTab.errRow 1 2048 ≤ 100000000 ∧
    E34AllUpper.certTab.tw_p = 3816632135 ∧
    E34AllUpper.certTab.tw_q = 1000000000000000 ∧
    E34AllUpper.certTab.K = 12 ∧
    E34AllUpper.certTab.S = 64 ∧
    E34AllUpper.certTab.Nhalf = 2048 ∧
    E34AllUpper.certTab.S * E34AllUpper.certTab.N = 262144 := by
  have h := sec3_checkTab_ok
  unfold sec3_checkTab at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

private theorem sec3_twq_pos : 0 < E34AllUpper.certTab.tw_q :=
  checkHeaderCore_twq false E34AllUpper.certHeader E34AllUpper.h_header

private theorem sec3_q_le_of_sub_nonneg {a b : Q} (h : Q.zero ≤q b - a) : a ≤q b := by
  simp only [Q.zero, Q.sub_def, Q.sub, Q.add, Q.neg, Q.ofInt, Q.le] at h ⊢
  have hneg : (-a.p) * (b.q : Int) = -(a.p * (b.q : Int)) := Int.neg_mul a.p (b.q : Int)
  omega

private theorem sec3_q_le_of_two_mul_sub_nonneg {a b : Q} (h : Q.zero ≤q Q.ofInt 2 * (b - a)) : a ≤q b := by
  simp only [Q.zero, Q.mul_def, Q.sub_def, Q.mul, Q.sub, Q.add, Q.neg, Q.ofInt, Q.le] at h ⊢
  have hneg : (-a.p) * (b.q : Int) = -(a.p * (b.q : Int)) := Int.neg_mul a.p (b.q : Int)
  omega

private theorem sec3_q_sub_zero (a : Q) : a - Q.zero ≈ a := by
  simp only [Q.sub_def, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg, Q.eq]; grind

private theorem sec3_q_mul_cancel_left {c a b : Q} (hc : 0 < c.p) (h : c * a ≤q c * b) : a ≤q b := by
  simp only [Q.mul_def, Q.mul, Q.le] at h ⊢
  have hq : (0 : Int) < (c.q : Int) := Q.q_pos_int c
  have hcp : (0 : Int) < c.p * (c.q : Int) := Int.mul_pos hc hq
  have e1 : c.p * a.p * ((c.q * b.q : Nat) : Int) = (c.p * (c.q : Int)) * (a.p * (b.q : Int)) := by push_cast; grind
  have e2 : c.p * b.p * ((c.q * a.q : Nat) : Int) = (c.p * (c.q : Int)) * (b.p * (a.q : Int)) := by push_cast; grind
  rw [e1, e2] at h
  exact Int.le_of_mul_le_mul_left h hcp

private theorem sec3_q_mul_le_of_nonpos_right {a b c : Q} (hab : a ≤q b) (hc : c ≤q Q.zero) :
    b * c ≤q a * c := by
  simp only [Q.mul_def, Q.zero, Q.ofInt, Q.mul, Q.le] at hab hc ⊢
  have hcp : c.p ≤ 0 := by omega
  have hqc : (0 : Int) < (c.q : Int) := Q.q_pos_int c
  have hm := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonpos_right hab hcp) (Int.le_of_lt hqc)
  have e1 : b.p * c.p * ((a.q * c.q : Nat) : Int) = (b.p * (a.q : Int)) * c.p * (c.q : Int) := by push_cast; grind
  have e2 : a.p * c.p * ((b.q * c.q : Nat) : Int) = (a.p * (b.q : Int)) * c.p * (c.q : Int) := by push_cast; grind
  rw [e1, e2]; exact hm

private theorem sec3_q_abs_sub_le (x y : Q) : Q.abs (x - y) ≤q Q.abs x + Q.abs y := by
  have h1 : x - y ≈ x + (-y) := by simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.eq]
  have h2 : Q.abs (-y) ≈ Q.abs y := by simp only [Q.abs, Q.neg_def, Q.neg, Q.eq, Int.natAbs_neg]
  exact Q.le_of_eq_of_le (Q.abs_eq_of_eq h1) (Q.le_of_le_of_eq (Q.abs_add_le x (-y)) (Q.add_eq_add (Q.eq_refl _) h2))

private theorem sec3_q_mul_le_of_abs_le {x y a b : Q} (hx : Q.abs x ≤q a) (hy : Q.abs y ≤q b) :
    x * y ≤q a * b := by
  have hx' := Q.abs_le_iff.mp hx
  have hy' := Q.abs_le_iff.mp hy
  have ha : Q.zero ≤q a := Q.le_trans (Q.abs_nonneg x) hx
  have hb : Q.zero ≤q b := Q.le_trans (Q.abs_nonneg y) hy
  by_cases hxp : 0 ≤ x.p
  · have hxnn : Q.zero ≤q x := (Q.nonneg_iff x).mpr hxp
    exact Q.le_trans (Q.mul_le_mul_of_nonneg_left hxnn hy'.2) (Q.mul_le_mul_of_nonneg_right hb hx'.2)
  · have hxle : x ≤q Q.zero := by simp only [Q.zero, Q.ofInt, Q.le]; omega
    have h1 : x * y ≤q x * (-b) :=
      sec3_q_mul_le_of_nonpos_right hy'.1 hxle |> fun h =>
        Q.le_of_eq_of_le (Q.mul_comm _ _) (Q.le_of_le_of_eq h (Q.mul_comm _ _))
    have h2 : x * (-b) ≈ (-x) * b := by simp only [Q.mul_def, Q.neg_def, Q.mul, Q.neg, Q.eq]; grind
    have hnx : -x ≤q a := by
      have h := hx'.1
      simp only [Q.neg_def, Q.neg, Q.le] at h ⊢
      have e1 : (-a.p) * (x.q : Int) = -(a.p * (x.q : Int)) := Int.neg_mul a.p (x.q : Int)
      have e2 : (-x.p) * (a.q : Int) = -(x.p * (a.q : Int)) := Int.neg_mul x.p (a.q : Int)
      omega
    exact Q.le_trans h1 (Q.le_of_eq_of_le h2 (Q.mul_le_mul_of_nonneg_right hb hnx))

private theorem sec3_q_sq_le_sq_of_nonneg {a b : Q} (ha : Q.zero ≤q a) (hab : a ≤q b) :
    a * a ≤q b * b :=
  Q.le_trans (Q.mul_le_mul_of_nonneg_left ha hab) (Q.mul_le_mul_of_nonneg_right (Q.le_trans ha hab) hab)

private theorem sec3_qc_conj_eq {x y : QC} (h : x ≈c y) : conj x ≈c conj y :=
  ⟨h.1, Q.neg_eq_neg h.2⟩

private theorem sec3_qc_sub_eq {x1 x2 y1 y2 : QC} (hx : x1 ≈c x2) (hy : y1 ≈c y2) :
    x1 - y1 ≈c x2 - y2 :=
  ⟨Q.sub_eq_sub hx.1 hy.1, Q.sub_eq_sub hx.2 hy.2⟩

private theorem sec3_q_sumRange_nonneg (f : Nat → Q) (n : Nat) (h : ∀ i, i < n → Q.zero ≤q f i) :
    Q.zero ≤q Q.sumRange f n := by
  induction n with
  | zero => exact Q.le_refl _
  | succ k ih =>
    simp only [Q.sumRange]
    exact Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add (ih (fun i hi => h i (by omega))) (h k (by omega)))

private theorem sec3_q_sumRange_ofInt (f : Nat → Int) (n : Nat) :
    Q.sumRange (fun i => Q.ofInt (f i)) n ≈ Q.ofInt (sumI n f) := by
  induction n with
  | zero => exact Q.eq_refl _
  | succ k ih =>
    simp only [Q.sumRange, sumI]
    have hadd : Q.ofInt (sumI k f) + Q.ofInt (f k) ≈ Q.ofInt (sumI k f + f k) := by
      simp only [Q.add_def, Q.ofInt, Q.add, Q.eq]; omega
    exact Q.eq_trans (Q.add_eq_add ih (Q.eq_refl _)) hadd

private theorem sec3_q_sumRange_swap (m n : Nat) (f : Nat → Nat → Q) :
    Q.sumRange (fun i => Q.sumRange (fun j => f i j) n) m ≈
    Q.sumRange (fun j => Q.sumRange (fun i => f i j) m) n := by
  induction m with
  | zero =>
    simp only [Q.sumRange]
    exact (Q.eq_trans (Q.sumRange_const Q.zero n) (Q.mul_zero _)).symm
  | succ k ih =>
    simp only [Q.sumRange]
    exact Q.eq_trans (Q.add_eq_add ih (Q.eq_refl _))
      (Q.sumRange_add (fun j => Q.sumRange (fun i => f i j) k) (fun j => f k j) n).symm

private theorem sec3_cauchy_schwarz_Q (n : Nat) (a b : Nat → Q) :
    Q.sumRange (fun i => a i * b i) n * Q.sumRange (fun i => a i * b i) n ≤q
      Q.sumRange (fun i => a i * a i) n * Q.sumRange (fun i => b i * b i) n := by
  have hnn : Q.zero ≤q Q.sumRange (fun i => Q.sumRange (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i)) n) n :=
    sec3_q_sumRange_nonneg _ n (fun i _ => sec3_q_sumRange_nonneg _ n (fun j _ => Q.sq_nonneg _))
  have hid : Q.sumRange (fun i => Q.sumRange (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i)) n) n ≈
      Q.ofInt 2 * (Q.sumRange (fun i => a i * a i) n * Q.sumRange (fun i => b i * b i) n -
                   Q.sumRange (fun i => a i * b i) n * Q.sumRange (fun i => a i * b i) n) := by
    have hpt : ∀ i j, (a i * b j - a j * b i) * (a i * b j - a j * b i) ≈
        (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i) -
        Q.ofInt 2 * ((a i * b i) * (a j * b j)) := fun i j => by
      simp only [Q.sub_def, Q.add_def, Q.mul_def, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; push_cast; grind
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
      simp only [Q.sub_def, Q.add_def, Q.mul_def, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; push_cast; grind
    exact Q.eq_trans houter (Q.eq_trans hS (Q.eq_trans (Q.sub_eq_sub (Q.eq_trans hS1 (Q.add_eq_add hSA hSB)) hSAB) hfin))
  exact sec3_q_le_of_two_mul_sub_nonneg (Q.le_of_le_of_eq hnn hid)

private theorem sec3_centered_cs_Q (B : Nat) (hB : 0 < B) (c : Nat → Int) (φ : Nat → Q) :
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
  have hcs := sec3_cauchy_schwarz_Q B a b
  have hM : Q.sumRange (fun w => Q.ofInt (c w)) B ≈ Q.ofInt M := sec3_q_sumRange_ofInt c B
  have hL : Q.sumRange (fun w => a w * b w) B ≈ Q.ofNat B * (Q.ofNat B * IP - Q.ofInt M * S1) := by
    have hpt : ∀ w, a w * b w ≈
        (Q.ofNat B * Q.ofNat B) * (Q.ofInt (c w) * φ w) -
        (Q.ofNat B * S1) * Q.ofInt (c w) -
        (Q.ofNat B * Q.ofInt M) * φ w +
        Q.ofInt M * S1 := fun w => by
      dsimp [a, b]; simp only [Q.ofNat, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; push_cast; grind
    have h1 := Q.sumRange_eq _ _ B (fun w _ => hpt w)
    have h2 := Q.sumRange_add (fun w => (Q.ofNat B * Q.ofNat B) * (Q.ofInt (c w) * φ w) -
        (Q.ofNat B * S1) * Q.ofInt (c w) - (Q.ofNat B * Q.ofInt M) * φ w) (fun _ => Q.ofInt M * S1) B
    have h3 := Q.sumRange_sub (fun w => (Q.ofNat B * Q.ofNat B) * (Q.ofInt (c w) * φ w) -
        (Q.ofNat B * S1) * Q.ofInt (c w)) (fun w => (Q.ofNat B * Q.ofInt M) * φ w) B
    have h4 := Q.sumRange_sub (fun w => (Q.ofNat B * Q.ofNat B) * (Q.ofInt (c w) * φ w))
      (fun w => (Q.ofNat B * S1) * Q.ofInt (c w)) B
    have hA1 := Q.sumRange_mul_left (Q.ofNat B * Q.ofNat B) (fun w => Q.ofInt (c w) * φ w) B
    have hA2 := Q.eq_trans (Q.sumRange_mul_left (Q.ofNat B * S1) (fun w => Q.ofInt (c w)) B) (Q.mul_eq_mul (Q.eq_refl _) hM)
    have hA3 := Q.sumRange_mul_left (Q.ofNat B * Q.ofInt M) φ B
    have hA4 := Q.sumRange_const (Q.ofInt M * S1) B
    have hcomb := Q.eq_trans h1 (Q.eq_trans h2 (Q.add_eq_add
      (Q.eq_trans h3 (Q.sub_eq_sub (Q.eq_trans h4 (Q.sub_eq_sub hA1 hA2)) hA3)) hA4))
    have hfin : (Q.ofNat B * Q.ofNat B) * IP - (Q.ofNat B * S1) * Q.ofInt M -
        (Q.ofNat B * Q.ofInt M) * S1 + Q.ofNat B * (Q.ofInt M * S1) ≈
        Q.ofNat B * (Q.ofNat B * IP - Q.ofInt M * S1) := by
      simp only [Q.sub_def, Q.add_def, Q.mul_def, Q.ofNat, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; push_cast; grind
    exact Q.eq_trans hcomb hfin
  have hR1 : Q.sumRange (fun w => a w * a w) B ≈ Q.ofInt Vc := by
    have hpt : ∀ w, a w * a w ≈ Q.ofInt (((B : Int) * c w - M) ^ 2) := fun w => by
      dsimp [a]; simp only [Q.ofNat, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; push_cast; grind
    exact Q.eq_trans (Q.sumRange_eq _ _ B (fun w _ => hpt w)) (sec3_q_sumRange_ofInt _ B)
  have hR2 : Q.sumRange (fun w => b w * b w) B ≈ Q.ofNat B * (Q.ofNat B * S2 - S1 * S1) := by
    have hpt : ∀ w, b w * b w ≈
        (Q.ofNat B * Q.ofNat B) * (φ w * φ w) - (Q.ofInt 2 * (Q.ofNat B * S1)) * φ w + S1 * S1 := fun w => by
      dsimp [b]; simp only [Q.ofNat, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; push_cast; grind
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
      simp only [Q.sub_def, Q.add_def, Q.mul_def, Q.ofNat, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; push_cast; grind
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
  exact sec3_q_mul_cancel_left (by simp only [Q.ofNat]; omega : 0 < (Q.ofNat B).p)
    (Q.le_of_eq_of_le hL_fac (Q.le_of_le_of_eq hle hR_fac))

private theorem sec3_sumRange_binCount_phi (n N W : Nat) (S : Nat → Int)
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
      refine Q.eq_trans (sec3_q_sumRange_ofInt _ (n + 1)).symm (Q.sumRange_eq _ _ (n + 1) fun j _ => ?_)
      split <;> exact Q.eq_refl _
    have hmul := Q.mul_eq_mul hsm (Q.eq_refl (φ w))
    have hdist : Q.sumRange (fun j => if S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int) then Q.one else Q.zero) (n + 1) * φ w ≈
        Q.sumRange (fun j => (if S j ≤ (w : Int) ∧ (w : Int) < S j + (W : Int) then Q.one else Q.zero) * φ w) (n + 1) :=
      Q.eq_trans (Q.mul_comm _ _)
        (Q.eq_trans (Q.sumRange_mul_left (φ w) _ (n + 1)).symm
          (Q.sumRange_eq _ _ (n + 1) (fun j _ => Q.mul_comm _ _)))
    exact Q.eq_trans hmul hdist
  refine Q.eq_trans h1 (Q.eq_trans (sec3_q_sumRange_swap (N + W) (n + 1) _) (Q.sumRange_eq _ _ (n + 1) fun j hj => ?_))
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
  exact Q.eq_trans hsp2 (Q.eq_trans (Q.add_eq_add (Q.add_eq_add hz1 hmid) hz3) (Q.eq_trans (Q.add_zero _) (Q.zero_add _)))

private theorem sec3_symm_zpow_sum_real (zh : QC) (hu : normSq zh ≈ Q.one) (H : Nat) :
    Q.sumRange (fun u => (zpow zh ((u : Int) - (H : Int))).im) (2 * H + 1) ≈ Q.zero ∧
    Q.abs (Q.sumRange (fun u => (zpow zh ((u : Int) - (H : Int))).re) (2 * H + 1)) ≤q Q.ofNat (2 * H + 1) ∧
    Q.sumRange (fun u => (zpow zh ((u : Int) - (H : Int))).re) (2 * H + 1) ≈
      Q.one + Q.ofInt 2 * (sumPow zh H).re := by
  have hsp : 2 * H + 1 = H + (1 + H) := by omega
  have hre_spl : Q.sumRange (fun u => (zpow zh ((u : Int) - (H : Int))).re) (2 * H + 1) ≈
      Q.sumRange (fun u => (zpow zh ((u : Int) - (H : Int))).re) H + (zpow zh 0).re +
      Q.sumRange (fun r => (zpow zh ((r + 1 : Nat) : Int)).re) H := by
    rw [hsp]
    have h1 := Q.sumRange_split (fun u => (zpow zh ((u : Int) - (H : Int))).re) H (1 + H)
    have h2 := Q.sumRange_split (fun k => (zpow zh (((H + k : Nat) : Int) - (H : Int))).re) 1 H
    have h0 : Q.sumRange (fun k => (zpow zh (((H + k : Nat) : Int) - (H : Int))).re) 1 ≈ (zpow zh 0).re := by
      simp only [Q.sumRange]; have : ((H + 0 : Nat) : Int) - (H : Int) = 0 := by omega
      rw [this]; exact Q.zero_add _
    have h3 : Q.sumRange (fun r => (zpow zh (((H + (1 + r) : Nat) : Int) - (H : Int))).re) H ≈
        Q.sumRange (fun r => (zpow zh ((r + 1 : Nat) : Int)).re) H :=
      Q.sumRange_eq _ _ H (fun r _ => by
        have : ((H + (1 + r) : Nat) : Int) - (H : Int) = ((r + 1 : Nat) : Int) := by omega
        rw [this]; exact Q.eq_refl _)
    exact Q.eq_trans (Q.eq_trans h1 (Q.add_eq_add (Q.eq_refl _) (Q.eq_trans h2 (Q.add_eq_add h0 h3)))) (Q.add_assoc _ _ _).symm
  have him_spl : Q.sumRange (fun u => (zpow zh ((u : Int) - (H : Int))).im) (2 * H + 1) ≈
      Q.sumRange (fun u => (zpow zh ((u : Int) - (H : Int))).im) H + (zpow zh 0).im +
      Q.sumRange (fun r => (zpow zh ((r + 1 : Nat) : Int)).im) H := by
    rw [hsp]
    have h1 := Q.sumRange_split (fun u => (zpow zh ((u : Int) - (H : Int))).im) H (1 + H)
    have h2 := Q.sumRange_split (fun k => (zpow zh (((H + k : Nat) : Int) - (H : Int))).im) 1 H
    have h0 : Q.sumRange (fun k => (zpow zh (((H + k : Nat) : Int) - (H : Int))).im) 1 ≈ (zpow zh 0).im := by
      simp only [Q.sumRange]; have : ((H + 0 : Nat) : Int) - (H : Int) = 0 := by omega
      rw [this]; exact Q.zero_add _
    have h3 : Q.sumRange (fun r => (zpow zh (((H + (1 + r) : Nat) : Int) - (H : Int))).im) H ≈
        Q.sumRange (fun r => (zpow zh ((r + 1 : Nat) : Int)).im) H :=
      Q.sumRange_eq _ _ H (fun r _ => by
        have : ((H + (1 + r) : Nat) : Int) - (H : Int) = ((r + 1 : Nat) : Int) := by omega
        rw [this]; exact Q.eq_refl _)
    exact Q.eq_trans (Q.eq_trans h1 (Q.add_eq_add (Q.eq_refl _) (Q.eq_trans h2 (Q.add_eq_add h0 h3)))) (Q.add_assoc _ _ _).symm
  have hrev_re : Q.sumRange (fun u => (zpow zh ((u : Int) - (H : Int))).re) H ≈
      Q.sumRange (fun r => (zpow zh ((r + 1 : Nat) : Int)).re) H := by
    refine Q.eq_trans (Q.eq_symm (Q.sumRange_rev _ H)) (Q.sumRange_eq _ _ H fun r hr => ?_)
    have e : (((H - 1 - r : Nat) : Int) - (H : Int)) = -(((r + 1 : Nat) : Int)) := by omega
    rw [e]; exact (zpow_neg zh ((r + 1 : Nat) : Int)).1
  have hrev_im : Q.sumRange (fun u => (zpow zh ((u : Int) - (H : Int))).im) H ≈
      -Q.sumRange (fun r => (zpow zh ((r + 1 : Nat) : Int)).im) H := by
    refine Q.eq_trans (Q.eq_symm (Q.sumRange_rev _ H))
      (Q.eq_trans (Q.sumRange_eq _ _ H fun r hr => ?_) (Q.sumRange_neg _ H))
    have e : (((H - 1 - r : Nat) : Int) - (H : Int)) = -(((r + 1 : Nat) : Int)) := by omega
    rw [e]; exact (zpow_neg zh ((r + 1 : Nat) : Int)).2
  have hsp_re : Q.sumRange (fun r => (zpow zh ((r + 1 : Nat) : Int)).re) H ≈ (sumPow zh H).re := by
    have hgen : ∀ k, Q.sumRange (fun r => (zpow zh ((r + 1 : Nat) : Int)).re) k ≈ (sumPow zh k).re := fun k => by
      induction k with
      | zero => exact Q.eq_refl _
      | succ r ihr => simp only [Q.sumRange, sumPow]; exact Q.add_eq_add ihr (Q.eq_refl _)
    exact hgen H
  refine ⟨?_, ?_, ?_⟩
  · have hz0 : (zpow zh 0).im = Q.zero := rfl
    refine Q.eq_trans him_spl ?_; rw [hz0]
    refine Q.eq_trans (Q.add_eq_add (Q.add_eq_add hrev_im (Q.eq_refl Q.zero)) (Q.eq_refl _)) ?_
    have hgen : ∀ X : Q, (-X + Q.zero) + X ≈ Q.zero := fun X => by
      simp only [Q.add_def, Q.neg_def, Q.zero, Q.ofInt, Q.add, Q.neg, Q.eq]; grind
    exact hgen _
  · have htri := Q.sumRange_abs_le (fun u => (zpow zh ((u : Int) - (H : Int))).re) (2 * H + 1)
    have hbd : Q.sumRange (fun u => Q.abs (zpow zh ((u : Int) - (H : Int))).re) (2 * H + 1) ≤q
        Q.sumRange (fun _ => Q.one) (2 * H + 1) :=
      Q.sumRange_add_le _ _ _ (fun u _ => unit_abs_re_le_one _ (normSq_zpow zh hu _))
    exact Q.le_trans htri (Q.le_of_le_of_eq hbd (Q.eq_trans (Q.sumRange_const Q.one _) (Q.mul_one _)))
  · have hz0 : (zpow zh 0).re = Q.one := rfl
    refine Q.eq_trans hre_spl ?_; rw [hz0]
    refine Q.eq_trans (Q.add_eq_add (Q.add_eq_add (Q.eq_trans hrev_re hsp_re) (Q.eq_refl Q.one)) hsp_re) ?_
    have hgen : ∀ X : Q, (X + Q.one) + X ≈ Q.one + Q.ofInt 2 * X := fun X => by
      simp only [Q.add_def, Q.mul_def, Q.one, Q.ofInt, Q.add, Q.mul, Q.eq]; grind
    exact hgen _

private theorem sec3_window_factor_zpow_re (zh : QC) (hu : normSq zh ≈ Q.one) (H : Nat) (a : Int) :
    Q.sumRange (fun u => (zpow zh (a + ((u : Int) - (H : Int)))).re) (2 * H + 1) ≈
    (Q.one + Q.ofInt 2 * (sumPow zh H).re) * (zpow zh a).re := by
  have hsym := sec3_symm_zpow_sum_real zh hu H
  have h1 := Q.sumRange_eq _ _ (2 * H + 1) (fun u _ => (zpow_add zh hu a ((u : Int) - (H : Int))).1)
  have h2 := Q.sumRange_sub (fun u => (zpow zh a).re * (zpow zh ((u : Int) - (H : Int))).re)
    (fun u => (zpow zh a).im * (zpow zh ((u : Int) - (H : Int))).im) (2 * H + 1)
  have h3 := Q.sumRange_mul_left (zpow zh a).re (fun u => (zpow zh ((u : Int) - (H : Int))).re) (2 * H + 1)
  have h4 := Q.sumRange_mul_left (zpow zh a).im (fun u => (zpow zh ((u : Int) - (H : Int))).im) (2 * H + 1)
  have hcomb := Q.eq_trans h1 (Q.eq_trans h2 (Q.sub_eq_sub
    (Q.eq_trans h3 (Q.mul_eq_mul (Q.eq_refl _) hsym.2.2))
    (Q.eq_trans h4 (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) hsym.1) (Q.mul_zero _)))))
  exact Q.eq_trans hcomb (Q.eq_trans (sec3_q_sub_zero _) (Q.mul_comm _ _))

private theorem sec3_unit_two_re_sq (z : QC) (hu : normSq z ≈ Q.one) :
    Q.ofInt 2 * (z.re * z.re) ≈ Q.one + (z * z).re := by
  simp only [normSq, QC.mul_def, QC.mul, Q.add_def, Q.sub_def, Q.mul_def, Q.one, Q.ofInt,
    Q.add, Q.sub, Q.mul, Q.neg, Q.eq] at hu ⊢
  grind

private theorem sec3_symm_zpow_sq_sum (zh : QC) (hu : normSq zh ≈ Q.one) (K : Nat) :
    Q.ofInt 2 * Q.sumRange (fun u => (zpow zh ((u : Int) - (K : Int))).re * (zpow zh ((u : Int) - (K : Int))).re) (2 * K + 1) ≈
    Q.ofNat (2 * K + 2) + Q.ofInt 2 * (sumPow (zh * zh) K).re := by
  have hu2 : normSq (zh * zh) ≈ Q.one :=
    Q.eq_trans (normSq_mul zh zh) (Q.eq_trans (Q.mul_eq_mul hu hu) (Q.mul_one Q.one))
  have hsym2 := (sec3_symm_zpow_sum_real (zh * zh) hu2 K).2.2
  have hzp2 : ∀ r : Int, zpow zh r * zpow zh r ≈c zpow (zh * zh) r := by
    intro r
    have h1 := zpow_add zh hu r r
    have h3 : zpow (zh * zh) r ≈c zpow (pow zh 2) r := by
      have hsq : zh * zh ≈c pow zh 2 := mul_eq_mul (QC.eq_symm (one_mul _)) (eq_refl _)
      have hpow_eq : ∀ k : Nat, pow (zh * zh) k ≈c pow (pow zh 2) k := fun k => by
        induction k with | zero => exact eq_refl QC.one | succ k ih => simp only [pow]; exact mul_eq_mul ih hsq
      cases r with | ofNat k => exact hpow_eq k | negSucc k => exact sec3_qc_conj_eq (hpow_eq (k + 1))
    have h4 : ∀ (k : Int), zpow (pow zh 2) k ≈c zpow zh (2 * k) := fun k => by
      cases k with
      | ofNat m =>
        have e : (2 : Int) * Int.ofNat m = Int.ofNat (2 * m) := by change (2 : Int) * (m : Int) = ((2 * m : Nat) : Int); push_cast; rfl
        rw [e]; exact QC.eq_symm (pow_mul zh 2 m)
      | negSucc m =>
        have e1 : (2 : Int) * Int.negSucc m = -(((2 * (m + 1) : Nat) : Int)) := by push_cast; omega
        rw [e1]; exact eq_trans (sec3_qc_conj_eq (QC.eq_symm (pow_mul zh 2 (m + 1)))) (QC.eq_symm (zpow_neg zh _))
    have h5 : (2 : Int) * r = r + r := by omega
    have h4' : zpow (pow zh 2) r ≈c zpow zh (r + r) := by rw [← h5]; exact h4 r
    exact eq_trans (QC.eq_symm h1) (eq_trans (QC.eq_symm h4') (QC.eq_symm h3))
  have hpt : ∀ u, Q.ofInt 2 * ((zpow zh ((u : Int) - (K : Int))).re * (zpow zh ((u : Int) - (K : Int))).re) ≈
      Q.one + (zpow (zh * zh) ((u : Int) - (K : Int))).re := fun u =>
    Q.eq_trans (sec3_unit_two_re_sq _ (normSq_zpow zh hu _)) (Q.add_eq_add (Q.eq_refl Q.one) (hzp2 _).1)
  have h1 := Q.eq_trans (Q.sumRange_mul_left (Q.ofInt 2) _ (2 * K + 1)).symm (Q.sumRange_eq _ _ (2 * K + 1) (fun u _ => hpt u))
  have h2 := Q.sumRange_add (fun _ => Q.one) (fun u => (zpow (zh * zh) ((u : Int) - (K : Int))).re) (2 * K + 1)
  have hc := Q.eq_trans (Q.sumRange_const Q.one (2 * K + 1)) (Q.mul_one _)
  have hcomb := Q.eq_trans h1 (Q.eq_trans h2 (Q.add_eq_add hc hsym2))
  refine Q.eq_trans hcomb ?_
  have hgen : ∀ X : Q, Q.ofNat (2 * K + 1) + (Q.one + Q.ofInt 2 * X) ≈ Q.ofNat (2 * K + 2) + Q.ofInt 2 * X := fun X => by
    simp only [Q.add_def, Q.mul_def, Q.one, Q.ofNat, Q.ofInt, Q.add, Q.mul, Q.eq]; push_cast; grind
  exact hgen _

private theorem sec3_qc_normSq_add_le (X Y : QC) :
    normSq (X + Y) ≤q Q.ofInt 2 * (normSq X + normSq Y) := by
  have hsc : ∀ a b : Q, (a + b) * (a + b) ≤q Q.ofInt 2 * (a * a + b * b) := fun a b => by
    have h0 : Q.zero ≤q (a - b) * (a - b) := Q.sq_nonneg _
    have hid : (a - b) * (a - b) ≈ Q.ofInt 2 * (a * a + b * b) - (a + b) * (a + b) := by
      simp only [Q.sub_def, Q.add_def, Q.mul_def, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; push_cast; grind
    exact sec3_q_le_of_sub_nonneg (Q.le_of_le_of_eq h0 hid)
  have hsum := Q.add_le_add (hsc X.re Y.re) (hsc X.im Y.im)
  have hR : Q.ofInt 2 * (X.re * X.re + Y.re * Y.re) + Q.ofInt 2 * (X.im * X.im + Y.im * Y.im) ≈
      Q.ofInt 2 * (normSq X + normSq Y) := by
    simp only [normSq, Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.eq]; push_cast; grind
  exact Q.le_of_le_of_eq hsum hR

private theorem sec3_pow_zh_TH1_approx (T B : Nat) (hB : 5000 ≤ B)
    (hB_lo : 262144 * B ≤ T) (hB_hi : T < 262144 * (B + 1)) :
    let tw_sub : Q := ⟨(E34AllUpper.certTab.tw_p : Int), E34AllUpper.certTab.tw_q, sec3_twq_pos⟩
    let t_half : Q := Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)
    let zh : QC := psi t_half
    let H : Nat := 8192 * B
    let w2112 : QC := qcOfInt sec3_w2048_int * qcOfInt sec3_w64_int
    normSq (pow zh (T + H + 1) - w2112) ≤q qOfScaled 1 1000 (by decide) * qOfScaled 1 1000 (by decide) := by
  intro tw_sub t_half zh H w2112
  have htab := checkTrigTable_sound E34AllUpper.certTab (checkHeaderCore_tab false E34AllUpper.certHeader E34AllUpper.h_header)
  let w : QC := pow (psi tw_sub) (2 * E34AllUpper.certTab.S)
  have hu_zh : normSq zh ≈ Q.one := normSq_psi t_half
  have hu_w : normSq w ≈ Q.one := normSq_pow (psi tw_sub) (normSq_psi tw_sub) _
  have htwp := sec3_certTab_facts.2.2.2.2.1
  have htwq := sec3_certTab_facts.2.2.2.2.2.1
  have hK := sec3_certTab_facts.2.2.2.2.2.2.1
  have hS := sec3_certTab_facts.2.2.2.2.2.2.2.1
  have hNh := sec3_certTab_facts.2.2.2.2.2.2.2.2.1
  let r := T - 262144 * B
  have hr_lt : r < 262144 := by dsimp [r]; omega
  have hTH1 : T + H + 1 = 2112 * (2 * E34AllUpper.certTab.S * B) + (r + 1) := by rw [hS]; dsimp [H, r]; omega
  have htw_nn0 : Q.zero ≤q tw_sub := by dsimp only [tw_sub, Q.zero, Q.ofInt, Q.le]; rw [htwp]; omega
  have htw_le10 : tw_sub ≤q ⟨1, 10, by omega⟩ := by dsimp only [tw_sub, Q.le]; rw [htwp, htwq]; omega
  have h2H := pow_zhalf_2H_approx tw_sub htw_nn0 htw_le10 E34AllUpper.certTab.S B (by omega)
  have hpow_step : normSq (pow zh (2112 * (2 * E34AllUpper.certTab.S * B)) - pow w 2112) ≤q
      qOfScaled 1 10000 (by decide) * qOfScaled 1 10000 (by decide) := by
    have heq : pow zh (2112 * (2 * E34AllUpper.certTab.S * B)) ≈c pow (pow zh (2 * (E34AllUpper.certTab.S * B))) 2112 := by
      have e : 2112 * (2 * E34AllUpper.certTab.S * B) = 2 * (E34AllUpper.certTab.S * B) * 2112 := by grind
      rw [e]; exact pow_mul zh _ 2112
    have hdiff := pow_diff_normSq (pow zh (2 * (E34AllUpper.certTab.S * B))) w (normSq_pow zh hu_zh _) hu_w 2112
    have h1 := Q.le_trans (Q.le_of_eq_of_le (normSq_sub_eq_left _ heq) hdiff) (Q.mul_le_mul_of_nonneg_left (by decide) h2H)
    have hnum : Q.ofNat (2112 * 2112) * ((Q.ofNat (4 * E34AllUpper.certTab.S) * (tw_sub * (tw_sub * tw_sub))) *
        (Q.ofNat (4 * E34AllUpper.certTab.S) * (tw_sub * (tw_sub * tw_sub)))) ≤q
        qOfScaled 1 10000 (by decide) * qOfScaled 1 10000 (by decide) := by
      rw [hS]
      have htw : tw_sub ≤q qOfScaled 4 1000000 (by decide) := by dsimp only [tw_sub, qOfScaled, Q.le]; rw [htwp, htwq]; omega
      have htw2 : tw_sub * tw_sub ≤q qOfScaled 4 1000000 (by decide) * qOfScaled 4 1000000 (by decide) :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_left htw_nn0 htw) (Q.mul_le_mul_of_nonneg_right (by decide) htw)
      have htw3 : tw_sub * (tw_sub * tw_sub) ≤q qOfScaled 64 1000000000000000000 (by decide) :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_left htw_nn0 htw2)
          (Q.le_trans (Q.mul_le_mul_of_nonneg_right (by decide) htw) (by simp only [qOfScaled, Q.mul_def, Q.mul, Q.le]; omega))
      have hlin : Q.ofNat (4 * 64) * (tw_sub * (tw_sub * tw_sub)) ≤q qOfScaled 1 100000000 (by decide) :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_left (by decide) htw3) (by simp only [qOfScaled, Q.ofNat, Q.mul_def, Q.mul, Q.le]; omega)
      have hlin_nn : Q.zero ≤q Q.ofNat (4 * 64) * (tw_sub * (tw_sub * tw_sub)) := by
        dsimp only [tw_sub, Q.zero, Q.ofInt, Q.ofNat, Q.mul_def, Q.mul, Q.le]; rw [htwp]; omega
      have hsq : (Q.ofNat (4 * 64) * (tw_sub * (tw_sub * tw_sub))) * (Q.ofNat (4 * 64) * (tw_sub * (tw_sub * tw_sub))) ≤q
          qOfScaled 1 100000000 (by decide) * qOfScaled 1 100000000 (by decide) :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_left hlin_nn hlin) (Q.mul_le_mul_of_nonneg_right (by decide) hlin)
      exact Q.le_trans (Q.mul_le_mul_of_nonneg_left (by decide) hsq) (by simp only [qOfScaled, Q.ofNat, Q.mul_def, Q.mul, Q.le]; omega)
    exact Q.le_trans h1 hnum
  have hr64 := htab.2.2.2.2.2.2 1 (by omega) (by rw [hK]; omega) 64 (by rw [hNh]; omega)
  have hr2048 := htab.2.2.2.2.2.2 1 (by omega) (by rw [hK]; omega) 2048 (by rw [hNh]; omega)
  rw [sec3_certTab_facts.1, Nat.one_mul] at hr64
  rw [sec3_certTab_facts.2.1, Nat.one_mul] at hr2048
  have h104 : qOfScaled (E34AllUpper.certTab.errRow 1 64 : Int) SC SC_pos ≤q qOfScaled 1 100000 (by decide) := by
    have := sec3_certTab_facts.2.2.1
    simp only [qOfScaled, Q.le]; have hSC : SC = 1000000000000000 := rfl; rw [hSC]; omega
  have h204 : qOfScaled (E34AllUpper.certTab.errRow 1 2048 : Int) SC SC_pos ≤q qOfScaled 1 100000 (by decide) := by
    have := sec3_certTab_facts.2.2.2.1
    simp only [qOfScaled, Q.le]; have hSC : SC = 1000000000000000 := rfl; rw [hSC]; omega
  have hr64' : normSq (pow w 64 - qcOfInt sec3_w64_int) ≤q qOfScaled 1 100000 (by decide) * qOfScaled 1 100000 (by decide) :=
    Q.le_of_eq_of_le (normSq_sub_comm _ _) (normSq_le_mono (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega) h104 hr64)
  have hr2048' : normSq (pow w 2048 - qcOfInt sec3_w2048_int) ≤q qOfScaled 1 100000 (by decide) * qOfScaled 1 100000 (by decide) :=
    Q.le_of_eq_of_le (normSq_sub_comm _ _) (normSq_le_mono (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; omega) h204 hr2048)
  have hw2112_diff : normSq (pow w 2112 - w2112) ≤q qOfScaled 1 10000 (by decide) * qOfScaled 1 10000 (by decide) := by
    have hspw : pow w 2112 ≈c pow w 2048 * pow w 64 := pow_add w 2048 64
    have hid := qc_mul_sub_split (pow w 2048) (pow w 64) (qcOfInt sec3_w2048_int) (qcOfInt sec3_w64_int)
    have hX : normSq ((pow w 2048 - qcOfInt sec3_w2048_int) * pow w 64) ≤q
        qOfScaled 1 100000 (by decide) * qOfScaled 1 100000 (by decide) :=
      Q.le_of_eq_of_le (Q.eq_trans (normSq_mul _ _) (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (normSq_pow w hu_w 64)) (Q.mul_one _))) hr2048'
    have hw2048_bd : normSq (qcOfInt sec3_w2048_int) ≤q Q.ofInt 4 := by
      simp only [normSq, qcOfInt, sec3_w2048_int, SC, Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.le]; omega
    have hY : normSq (qcOfInt sec3_w2048_int * (pow w 64 - qcOfInt sec3_w64_int)) ≤q
        qOfScaled 2 100000 (by decide) * qOfScaled 2 100000 (by decide) := by
      have h1 := Q.le_trans (Q.le_of_eq_of_le (normSq_mul _ _) (Q.mul_le_mul_of_nonneg_right (normSq_nonneg _) hw2048_bd))
        (Q.mul_le_mul_of_nonneg_left (by decide) hr64')
      exact Q.le_of_le_of_eq h1 (by simp only [qOfScaled, Q.mul_def, Q.ofInt, Q.mul, Q.eq]; omega)
    have hsum := Q.le_trans (Q.le_of_eq_of_le (normSq_eq (eq_trans (sec3_qc_sub_eq hspw (eq_refl w2112)) hid))
      (sec3_qc_normSq_add_le _ _)) (Q.mul_le_mul_of_nonneg_left (by decide) (Q.add_le_add hX hY))
    exact Q.le_trans hsum (by simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.le]; omega)
  have hR_diff : normSq (pow zh (r + 1) - QC.one) ≤q qOfScaled 5 10000 (by decide) * qOfScaled 5 10000 (by decide) := by
    have h1 := pow_psi_sub_one_normSq t_half (r + 1)
    have hle : Q.ofNat (2 * (r + 1)) * t_half ≤q qOfScaled 5 10000 (by decide) := by
      dsimp only [t_half, tw_sub, qOfScaled, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.mul, Q.le]
      have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
      rw [htwp, htwq]
      have hcast1 : ((1 * (1000000000000000 * (B : Int).toNat) : Nat) : Int) = 1000000000000000 * (B : Int) := by
        rw [Nat.one_mul, Int.natCast_mul, hBn]; rfl
      rw [hcast1]; have : 2 * (r + 1) ≤ 524288 := by omega
      omega
    have hnn : Q.zero ≤q Q.ofNat (2 * (r + 1)) * t_half := by
      dsimp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]; rw [htwp]; omega
    exact normSq_le_mono hnn hle h1
  have h3xyz : ∀ (X Y Z : QC), normSq (X + Y + Z) ≤q Q.ofInt 3 * (normSq X + normSq Y + normSq Z) := by
    intro X Y Z
    have hsc : ∀ (a b c : Q), (a + b + c) * (a + b + c) ≤q Q.ofInt 3 * (a * a + b * b + c * c) := fun a b c => by
      have h0 : Q.zero ≤q (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) :=
        Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add
          (Q.le_of_eq_of_le (Q.add_zero Q.zero).symm (Q.add_le_add (Q.sq_nonneg _) (Q.sq_nonneg _))) (Q.sq_nonneg _))
      have hid : (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) ≈
          Q.ofInt 3 * (a * a + b * b + c * c) - (a + b + c) * (a + b + c) := by
        simp only [Q.sub_def, Q.add_def, Q.mul_def, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; push_cast; grind
      exact sec3_q_le_of_sub_nonneg (Q.le_of_le_of_eq h0 hid)
    have hcomb := Q.add_le_add (hsc X.re Y.re Z.re) (hsc X.im Y.im Z.im)
    have hR : Q.ofInt 3 * (X.re * X.re + Y.re * Y.re + Z.re * Z.re) +
        Q.ofInt 3 * (X.im * X.im + Y.im * Y.im + Z.im * Z.im) ≈
        Q.ofInt 3 * (normSq X + normSq Y + normSq Z) := by
      simp only [normSq, Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.eq]; push_cast; grind
    exact Q.le_of_le_of_eq hcomb hR
  let A := pow zh (2112 * (2 * E34AllUpper.certTab.S * B))
  let R := pow zh (r + 1)
  have hdec : pow zh (T + H + 1) - w2112 ≈c A * (R - QC.one) + (A - pow w 2112) + (pow w 2112 - w2112) := by
    have hp : pow zh (T + H + 1) ≈c A * R := by rw [hTH1]; exact pow_add zh _ _
    have h3 : A * R - w2112 ≈c A * (R - QC.one) + (A - pow w 2112) + (pow w 2112 - w2112) := by
      have hgen : ∀ X Y Z W : QC, X * Y - W ≈c X * (Y - QC.one) + (X - Z) + (Z - W) := fun X Y Z W => by
        constructor <;> (simp only [QC.sub_def, QC.add_def, QC.mul_def, QC.one, QC.sub, QC.add, QC.mul,
          Q.sub_def, Q.add_def, Q.mul_def, Q.one, Q.zero, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; grind)
      exact hgen A R (pow w 2112) w2112
    exact eq_trans (sec3_qc_sub_eq hp (eq_refl w2112)) h3
  have hAR : normSq (A * (R - QC.one)) ≤q qOfScaled 5 10000 (by decide) * qOfScaled 5 10000 (by decide) :=
    Q.le_of_eq_of_le (Q.eq_trans (normSq_mul A _) (Q.eq_trans (Q.mul_eq_mul (normSq_pow zh hu_zh _) (Q.eq_refl _)) (Q.one_mul _))) hR_diff
  have htot := Q.le_trans (Q.le_of_eq_of_le (normSq_eq hdec) (h3xyz _ _ _))
    (Q.mul_le_mul_of_nonneg_left (by decide) (Q.add_le_add (Q.add_le_add hAR hpow_step) hw2112_diff))
  exact Q.le_trans htot (by simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.le]; omega)

/-- Uniform moments `S1 ≥ 0.425 * B_len` and `S2 ≤ 0.401 * B_len` for ANY shift `B2 : Nat`
    (`N = n² + (B2 + 2) * n`, `B_len = N + W`, `n ≥ max 100000 (100000 * (B2 + 2))`). -/
private theorem sec3_uniform_phi_moments_B2 (B2 n : Nat) (hn : max 100000 (100000 * (B2 + 2)) ≤ n) :
    let T : Nat := n * (n + 1) / 2
    let B : Nat := T / 262144
    have hB : 5000 ≤ B := by
      dsimp [B, T]
      have hn1 : 100000 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
      have : 100000 * 100001 ≤ n * (n + 1) := Nat.mul_le_mul hn1 (by omega)
      omega
    let tw_sub : Q := ⟨(E34AllUpper.certTab.tw_p : Int), E34AllUpper.certTab.tw_q, sec3_twq_pos⟩
    let t_half : Q := Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)
    let zh : QC := psi t_half
    let H : Nat := 8192 * B
    let W : Nat := 2 * H + 1
    let B_len : Nat := n * n + (B2 + 2) * n + W
    let φ : Nat → Q := fun w => (zpow zh ((w : Int) - (H : Int) - (T : Int))).re
    let S1 : Q := Q.sumRange φ B_len
    let S2 : Q := Q.sumRange (fun w => φ w * φ w) B_len
    Q.ofNat B_len * qOfScaled 425 1000 (by decide) ≤q S1 ∧
    S2 ≤q Q.ofNat B_len * qOfScaled 401 1000 (by decide) := by
  intro T B hB tw_sub t_half zh H W B_len φ S1 S2
  have hn100k : 100000 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hnB2 : 100000 * (B2 + 2) ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have htwp := sec3_certTab_facts.2.2.2.2.1
  have htwq := sec3_certTab_facts.2.2.2.2.2.1
  have h2T : 2 * T = n * (n + 1) := by
    dsimp [T]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have hne : n = 2 * (n / 2) := by omega
      have : n * (n + 1) = 2 * ((n / 2) * (n + 1)) := by grind
      omega
    · have hne : n + 1 = 2 * ((n + 1) / 2) := by omega
      have : n * (n + 1) = 2 * (n * ((n + 1) / 2)) := by grind
      omega
  have hB_lo : 262144 * B ≤ T := Nat.mul_div_le T 262144
  have hB_hi : T < 262144 * (B + 1) := by
    dsimp [B]; have := Nat.div_add_mod T 262144; have := Nat.mod_lt T (by decide : 0 < 262144); omega
  have hu_zh : normSq zh ≈ Q.one := normSq_psi t_half
  let tail : Nat := (B2 + 1) * n
  have hBlen_eq : B_len = (2 * (T + H) + 1) + tail := by
    dsimp [B_len, W, tail]
    have e1 : n * (n + 1) = n * n + n := Nat.mul_succ n n
    have e2 : (B2 + 2) * n = (B2 + 1) * n + n := Nat.succ_mul (B2 + 1) n
    omega
  have htail_le_2T : 100000 * tail ≤ 2 * T := by
    dsimp [tail]
    have h1 : 100000 * (B2 + 1) ≤ n := by omega
    have h2 : (100000 * (B2 + 1)) * n ≤ n * n := Nat.mul_le_mul_right n h1
    have e1 : 100000 * ((B2 + 1) * n) = (100000 * (B2 + 1)) * n := (Nat.mul_assoc 100000 (B2 + 1) n).symm
    have e2 : n * (n + 1) = n * n + n := Nat.mul_succ n n
    omega
  have hS1_tail : Q.abs (S1 - (Q.one + Q.ofInt 2 * (sumPow zh (T + H)).re)) ≤q Q.ofNat tail := by
    have hsp := Q.sumRange_split φ (2 * (T + H) + 1) tail
    rw [← hBlen_eq] at hsp
    have hmain : Q.sumRange φ (2 * (T + H) + 1) ≈ Q.one + Q.ofInt 2 * (sumPow zh (T + H)).re :=
      Q.eq_trans (Q.sumRange_eq _ _ _ (fun u _ => by
        dsimp [φ]; have : (u : Int) - (H : Int) - (T : Int) = (u : Int) - ((T + H : Nat) : Int) := by push_cast; omega
        rw [this]; exact Q.eq_refl _)) (sec3_symm_zpow_sum_real zh hu_zh (T + H)).2.2
    have hdiff : S1 - (Q.one + Q.ofInt 2 * (sumPow zh (T + H)).re) ≈ Q.sumRange (fun k => φ (2 * (T + H) + 1 + k)) tail := by
      let c0 := Q.one + Q.ofInt 2 * (sumPow zh (T + H)).re
      have h1 := Q.sub_eq_sub hsp (Q.eq_refl c0)
      have h2 := Q.sub_eq_sub (Q.add_eq_add hmain (Q.eq_refl (Q.sumRange (fun k => φ (2 * (T + H) + 1 + k)) tail))) (Q.eq_refl c0)
      have h3 : ∀ x y : Q, (x + y) - x ≈ y := fun x y => by simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
      exact Q.eq_trans h1 (Q.eq_trans h2 (h3 _ _))
    have htri := Q.sumRange_abs_le (fun k => φ (2 * (T + H) + 1 + k)) tail
    have hbd : Q.sumRange (fun k => Q.abs (φ (2 * (T + H) + 1 + k))) tail ≤q Q.sumRange (fun _ => Q.one) tail :=
      Q.sumRange_add_le _ _ tail (fun k _ => unit_abs_re_le_one _ (normSq_zpow zh hu_zh _))
    exact Q.le_of_eq_of_le (Q.abs_eq_of_eq hdiff) (Q.le_trans htri (Q.le_of_le_of_eq hbd (Q.eq_trans (Q.sumRange_const Q.one tail) (Q.mul_one _))))
  have hS2_tail : Q.ofInt 2 * S2 ≤q Q.ofNat (2 * (T + H) + 2 + 2 * tail) + Q.ofInt 2 * (sumPow (zh * zh) (T + H)).re := by
    have hsp := Q.sumRange_split (fun w => φ w * φ w) (2 * (T + H) + 1) tail
    rw [← hBlen_eq] at hsp
    have hmain : Q.ofInt 2 * Q.sumRange (fun w => φ w * φ w) (2 * (T + H) + 1) ≈
        Q.ofNat (2 * (T + H) + 2) + Q.ofInt 2 * (sumPow (zh * zh) (T + H)).re :=
      Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (Q.sumRange_eq _ _ _ (fun u _ => by
        dsimp [φ]; have : (u : Int) - (H : Int) - (T : Int) = (u : Int) - ((T + H : Nat) : Int) := by push_cast; omega
        rw [this]; exact Q.eq_refl _))) (sec3_symm_zpow_sq_sum zh hu_zh (T + H))
    have htail : Q.sumRange (fun k => φ (2 * (T + H) + 1 + k) * φ (2 * (T + H) + 1 + k)) tail ≤q Q.ofNat tail :=
      Q.le_of_le_of_eq (Q.sumRange_add_le _ _ tail (fun k _ => Q.le_of_le_of_eq (re_sq_le_normSq _) (normSq_zpow zh hu_zh _)))
        (Q.eq_trans (Q.sumRange_const Q.one tail) (Q.mul_one _))
    have hdist : Q.ofInt 2 * S2 ≈ Q.ofInt 2 * Q.sumRange (fun w => φ w * φ w) (2 * (T + H) + 1) +
        Q.ofInt 2 * Q.sumRange (fun k => φ (2 * (T + H) + 1 + k) * φ (2 * (T + H) + 1 + k)) tail := by
      have hd : ∀ a b : Q, Q.ofInt 2 * (a + b) ≈ Q.ofInt 2 * a + Q.ofInt 2 * b := fun a b => by
        simp only [Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.eq]; grind
      exact Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) hsp) (hd _ _)
    have hsum := Q.add_le_add (Q.le_of_eq hmain) (Q.mul_le_mul_of_nonneg_left (by decide : Q.zero ≤q Q.ofInt 2) htail)
    have hrhs : (Q.ofNat (2 * (T + H) + 2) + Q.ofInt 2 * (sumPow (zh * zh) (T + H)).re) + Q.ofInt 2 * Q.ofNat tail ≈
        Q.ofNat (2 * (T + H) + 2 + 2 * tail) + Q.ofInt 2 * (sumPow (zh * zh) (T + H)).re := by
      simp only [Q.add_def, Q.mul_def, Q.ofNat, Q.ofInt, Q.add, Q.mul, Q.eq]; push_cast; grind
    exact Q.le_of_eq_of_le hdist (Q.le_of_le_of_eq hsum hrhs)
  have happrox := sec3_pow_zh_TH1_approx T B hB hB_lo hB_hi
  let w2112 : QC := qcOfInt sec3_w2048_int * qcOfInt sec3_w64_int
  have ht_pos : 0 < t_half.p := by dsimp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.ofNat, Q.mul]; rw [htwp]; omega
  have ht_nn : Q.zero ≤q t_half := by rw [Q.nonneg_iff]; omega
  have ht_small : t_half ≤q qOfScaled 1 1000000 (by decide) := by
    dsimp only [t_half, tw_sub, qOfScaled, Q.divPos, Q.invPos, Q.ofNat, Q.mul, Q.le]
    have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
    rw [htwp, htwq]
    have hcast1 : ((1000000000000000 * (B : Int).toNat : Nat) : Int) = 1000000000000000 * (B : Int) := by
      rw [Int.natCast_mul, hBn]; rfl
    rw [hcast1]; omega
  have hBlen_int : (B_len : Int) = 2 * (T : Int) + (tail : Int) + 16384 * (B : Int) + 1 := by
    have hnat : B_len = 2 * T + tail + 16384 * B + 1 := by dsimp [B_len, W, H]; omega
    have h := congrArg (fun k : Nat => (k : Int)) hnat
    simp only [Int.natCast_add, Int.natCast_mul] at h; omega
  have hsum1_lb : Q.ofNat B_len * qOfScaled 425 1000 (by decide) ≤q S1 := by
    have hgeom := geom_sum_psi_re t_half ht_pos (T + H)
    have him_err : Q.abs ((pow zh (T + H + 1)).im - w2112.im) ≤q qOfScaled 1 1000 (by decide) :=
      qc_abs_im_le _ _ (by decide) happrox
    have hw2112_im_lb : qOfScaled 881 1000 (by decide) ≤q w2112.im := by
      simp only [w2112, qcOfInt, sec3_w2048_int, sec3_w64_int, qOfScaled, SC, QC.mul_def, QC.mul,
        Q.add_def, Q.mul_def, Q.add, Q.mul, Q.le]; omega
    have hzh_im : Q.abs zh.im ≤q qOfScaled 1 100000 (by decide) := by
      have h1 : normSq (zh - QC.one) ≤q (Q.ofNat 2 * t_half) * (Q.ofNat 2 * t_half) :=
        Q.le_of_eq_of_le (normSq_sub_eq_left _ (QC.eq_symm (QC.one_mul _))) (pow_psi_sub_one_normSq t_half 1)
      have him := qc_abs_im_le _ (Q.ofNat 2 * t_half) (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.mul_def, Q.mul, Q.le]; omega) h1
      have hzh0 : (zh - QC.one).im ≈ zh.im := by
        simp only [QC.sub_def, QC.one, QC.sub, Q.sub_def, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg, Q.eq]; grind
      exact Q.le_trans (Q.le_of_eq_of_le (Q.abs_eq_of_eq hzh0).symm him)
        (Q.le_trans (Q.mul_le_mul_of_nonneg_left (by decide) ht_small) (by decide))
    have hDre_bd : Q.abs ((pow zh (T + H + 1) - zh).re) ≤q Q.ofInt 2 :=
      Q.le_trans (sec3_q_abs_sub_le _ _) (Q.le_of_le_of_eq (Q.add_le_add (unit_abs_re_le_one _ (normSq_pow zh hu_zh _)) (unit_abs_re_le_one _ hu_zh))
        (by simp only [Q.add_def, Q.one, Q.ofInt, Q.add, Q.eq]; decide))
    have hD_lb : qOfScaled 879 1000 (by decide) ≤q (pow zh (T + H + 1) - zh).im - t_half * (pow zh (T + H + 1) - zh).re := by
      have h1 : w2112.im - qOfScaled 1 1000 (by decide) ≤q (pow zh (T + H + 1)).im := by
        have h := (Q.abs_le_iff.mp him_err).1
        have hadd := Q.add_le_add h (Q.le_refl w2112.im)
        have hL : -qOfScaled 1 1000 (by decide) + w2112.im ≈ w2112.im - qOfScaled 1 1000 (by decide) := by
          simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
        have hR : ((pow zh (T + H + 1)).im - w2112.im) + w2112.im ≈ (pow zh (T + H + 1)).im := by
          simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
        exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq hadd hR)
      have h2 : zh.im ≤q qOfScaled 1 100000 (by decide) := (Q.abs_le_iff.mp hzh_im).2
      have h3 : t_half * (pow zh (T + H + 1) - zh).re ≤q qOfScaled 2 1000000 (by decide) :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_left ht_nn (Q.abs_le_iff.mp hDre_bd).2)
          (Q.le_trans (Q.mul_le_mul_of_nonneg_right (by decide) ht_small) (by decide))
      have hsub1 : qOfScaled 880 1000 (by decide) ≤q (pow zh (T + H + 1)).im :=
        Q.le_trans (by decide) (Q.le_trans (Q.sub_le_sub hw2112_im_lb (Q.le_refl _)) h1)
      have hsub2 : qOfScaled 87999 100000 (by decide) ≤q (pow zh (T + H + 1) - zh).im :=
        Q.le_trans (by decide) (Q.sub_le_sub hsub1 h2)
      exact Q.le_trans (by decide) (Q.sub_le_sub hsub2 h3)
    have hprod_lb : qOfScaled 879 1000 (by decide) ≤q (Q.ofInt 2 * t_half) * (sumPow zh (T + H)).re :=
      Q.le_of_le_of_eq hD_lb hgeom.symm
    have hmul_B : Q.ofNat B * qOfScaled 879 1000 (by decide) ≤q tw_sub * (Q.ofInt 2 * (sumPow zh (T + H)).re) := by
      have h1 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat B) hprod_lb
      have hR : Q.ofNat B * ((Q.ofInt 2 * t_half) * (sumPow zh (T + H)).re) ≈ tw_sub * (Q.ofInt 2 * (sumPow zh (T + H)).re) := by
        dsimp only [t_half, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.ofInt, Q.mul, Q.eq]
        have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
        have hcast : ∀ (q1 q2 : Nat), ((1 * (1 * (q1 * (B : Int).toNat) * q2) : Nat) : Int) = (q1 : Int) * (B : Int) * (q2 : Int) :=
          fun q1 q2 => by rw [Nat.one_mul, Nat.one_mul, Int.natCast_mul, Int.natCast_mul, hBn]
        have hcast2 : ∀ (q1 q2 : Nat), ((q1 * (1 * q2) : Nat) : Int) = (q1 : Int) * (q2 : Int) :=
          fun q1 q2 => by rw [Nat.one_mul, Int.natCast_mul]
        rw [hcast, hcast2]; grind
      exact Q.le_of_le_of_eq h1 hR
    have htw_nn : Q.zero ≤q tw_sub := by dsimp only [tw_sub, Q.zero, Q.ofInt, Q.le]; rw [htwp]; omega
    have hS1_ge : Q.one + Q.ofInt 2 * (sumPow zh (T + H)).re - Q.ofNat tail ≤q S1 := by
      have h := (Q.abs_le_iff.mp hS1_tail).1
      let X := Q.one + Q.ofInt 2 * (sumPow zh (T + H)).re
      have hL : -Q.ofNat tail + X ≈ X - Q.ofNat tail := by simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
      have hR : (S1 - X) + X ≈ S1 := by simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
      exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq (Q.add_le_add h (Q.le_refl X)) hR)
    have hgoal_tw : tw_sub * (Q.ofNat B_len * qOfScaled 425 1000 (by decide) + Q.ofNat tail) ≤q
        Q.ofNat B * qOfScaled 879 1000 (by decide) := by
      simp only [tw_sub, qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le]
      rw [htwp, htwq]; simp only [Int.natCast_mul]
      have h1 : (B_len : Int) * 425 + (tail : Int) * 1000 ≤ 230300000 * (B : Int) := by omega
      omega
    have htw_S1 : tw_sub * (Q.ofNat B_len * qOfScaled 425 1000 (by decide)) ≤q tw_sub * S1 := by
      have h1 : tw_sub * (Q.ofNat B_len * qOfScaled 425 1000 (by decide)) ≤q
          tw_sub * (Q.ofInt 2 * (sumPow zh (T + H)).re - Q.ofNat tail) := by
        have hsub := Q.sub_le_sub (Q.le_trans hgoal_tw hmul_B) (Q.le_refl (tw_sub * Q.ofNat tail))
        have hL : tw_sub * (Q.ofNat B_len * qOfScaled 425 1000 (by decide) + Q.ofNat tail) - tw_sub * Q.ofNat tail ≈
            tw_sub * (Q.ofNat B_len * qOfScaled 425 1000 (by decide)) := by
          have hgen : ∀ a b c : Q, a * (b + c) - a * c ≈ a * b := fun a b c => by
            simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.add, Q.sub, Q.mul, Q.neg, Q.eq, Int.natCast_mul]; grind
          exact hgen _ _ _
        have hR : tw_sub * (Q.ofInt 2 * (sumPow zh (T + H)).re) - tw_sub * Q.ofNat tail ≈
            tw_sub * (Q.ofInt 2 * (sumPow zh (T + H)).re - Q.ofNat tail) := by
          have hgen : ∀ a b c : Q, a * b - a * c ≈ a * (b - c) := fun a b c => by
            simp only [Q.sub_def, Q.mul_def, Q.add, Q.sub, Q.mul, Q.neg, Q.eq, Int.natCast_mul]; grind
          exact hgen _ _ _
        exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq hsub hR)
      have h2 : Q.ofInt 2 * (sumPow zh (T + H)).re - Q.ofNat tail ≤q S1 :=
        Q.le_trans (Q.sub_le_sub (Q.le_of_eq_of_le (Q.zero_add _).symm (Q.add_le_add (by decide) (Q.le_refl _))) (Q.le_refl _)) hS1_ge
      exact Q.le_trans h1 (Q.mul_le_mul_of_nonneg_left htw_nn h2)
    exact sec3_q_mul_cancel_left (by dsimp only [tw_sub]; rw [htwp]; omega : 0 < tw_sub.p) htw_S1
  have hsum2_ub : S2 ≤q Q.ofNat B_len * qOfScaled 401 1000 (by decide) := by
    have h2t : Q.ofNat 2 * t_half ≤q ⟨1, 10, by decide⟩ :=
      Q.le_trans (Q.mul_le_mul_of_nonneg_left (by decide) ht_small) (by decide)
    obtain ⟨u, hu_lo, hu_hi, hpow_u⟩ := psi_pow_root_exists t_half ht_nn 2 h2t
    have hzh2_eq : zh * zh ≈c psi u := eq_trans (mul_eq_mul (QC.eq_symm (one_mul _)) (eq_refl _)) hpow_u
    have hsp2_eq : ∀ k, sumPow (zh * zh) k ≈c sumPow (psi u) k := fun k => by
      induction k with
      | zero => exact eq_refl QC.zero
      | succ k ih =>
        simp only [sumPow]
        have hp : ∀ r, pow (zh * zh) r ≈c pow (psi u) r := fun r => by
          induction r with | zero => exact eq_refl QC.one | succ r ihr => simp only [pow]; exact mul_eq_mul ihr hzh2_eq
        exact ⟨Q.add_eq_add ih.1 (hp (k + 1)).1, Q.add_eq_add ih.2 (hp (k + 1)).2⟩
    have hu_pos : 0 < u.p := by
      simp only [Q.mul_def, Q.ofNat, Q.mul, Q.le] at hu_lo
      have h1 : (0 : Int) < ((2 : Nat) : Int) * t_half.p * (u.q : Int) := Int.mul_pos (Int.mul_pos (by decide) ht_pos) (Q.q_pos_int u)
      have hq : (0 : Int) < ((1 * t_half.q : Nat) : Int) := by rw [Nat.one_mul]; exact Q.q_pos_int t_half
      apply Classical.byContradiction; intro hle
      have hnp : u.p * ((1 * t_half.q : Nat) : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hq)
      omega
    have hu_nn : Q.zero ≤q u := by rw [Q.nonneg_iff]; omega
    have hu_ub : u ≤q qOfScaled 3 1000000 (by decide) := by
      have h1 : Q.ofNat 2 * t_half ≤q qOfScaled 2 1000000 (by decide) :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_left (by decide) ht_small) (by decide)
      have h2 : Q.ofNat 8 * (t_half * (t_half * t_half)) ≤q qOfScaled 1 1000000 (by decide) := by
        have ht2 := Q.le_trans (Q.mul_le_mul_of_nonneg_left ht_nn ht_small) (Q.mul_le_mul_of_nonneg_right (by decide) ht_small)
        have ht3 := Q.le_trans (Q.mul_le_mul_of_nonneg_left ht_nn ht2) (Q.mul_le_mul_of_nonneg_right (by decide) ht_small)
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
            constructor <;> (simp only [QC.mul_def, QC.mul, Q.add_def, Q.sub_def, Q.mul_def, Q.add, Q.sub, Q.mul, Q.neg, Q.eq]; grind)
          exact eq_trans h1 h2
      exact hp1 (T + H + 1)
    let w4224 : QC := w2112 * w2112
    have h4224_diff : normSq (pow (psi u) (T + H + 1) - w4224) ≤q qOfScaled 4 1000 (by decide) * qOfScaled 4 1000 (by decide) := by
      let X := pow zh (T + H + 1)
      have hid : X * X - w2112 * w2112 ≈c (X - w2112) * X + w2112 * (X - w2112) := qc_mul_sub_split X X w2112 w2112
      have hX1 : normSq ((X - w2112) * X) ≤q qOfScaled 1 1000 (by decide) * qOfScaled 1 1000 (by decide) :=
        Q.le_of_eq_of_le (Q.eq_trans (normSq_mul _ _) (Q.eq_trans (Q.mul_eq_mul (Q.eq_refl _) (normSq_pow zh hu_zh _)) (Q.mul_one _))) happrox
      have hw2112_bd : normSq w2112 ≤q Q.ofInt 4 := by
        have h1 : normSq (qcOfInt sec3_w2048_int) ≤q Q.ofInt 2 := by
          simp only [normSq, qcOfInt, sec3_w2048_int, SC, Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.le]; omega
        have h2 : normSq (qcOfInt sec3_w64_int) ≤q Q.ofInt 2 := by
          simp only [normSq, qcOfInt, sec3_w64_int, SC, Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.le]; omega
        exact Q.le_of_eq_of_le (normSq_mul _ _) (Q.le_trans (Q.mul_le_mul_of_nonneg_left (normSq_nonneg _) h2) (Q.le_trans (Q.mul_le_mul_of_nonneg_right (by decide) h1) (by decide)))
      have hX2 : normSq (w2112 * (X - w2112)) ≤q Q.ofInt 4 * (qOfScaled 1 1000 (by decide) * qOfScaled 1 1000 (by decide)) :=
        Q.le_trans (Q.le_of_eq_of_le (normSq_mul _ _) (Q.mul_le_mul_of_nonneg_right (normSq_nonneg _) hw2112_bd))
          (Q.mul_le_mul_of_nonneg_left (by decide) happrox)
      have hsum := Q.le_trans (Q.le_of_eq_of_le (normSq_eq (eq_trans (sec3_qc_sub_eq hpow2_eq (eq_refl w4224)) hid))
        (sec3_qc_normSq_add_le _ _)) (Q.mul_le_mul_of_nonneg_left (by decide) (Q.add_le_add hX1 hX2))
      exact Q.le_trans hsum (by decide)
    have him2_err : Q.abs ((pow (psi u) (T + H + 1)).im - w4224.im) ≤q qOfScaled 4 1000 (by decide) :=
      qc_abs_im_le _ _ (by decide) h4224_diff
    have hw4224_im_ub : w4224.im ≤q qOfScaled (-833) 1000 (by decide) := by
      have hre_ub : w2112.re ≤q qOfScaled (-473) 1000 (by decide) := by
        simp only [w2112, qcOfInt, sec3_w2048_int, sec3_w64_int, qOfScaled, SC, QC.mul_def, QC.mul, Q.sub_def, Q.mul_def, Q.sub, Q.add, Q.mul, Q.neg, Q.le]; omega
      have him_lb : qOfScaled 881 1000 (by decide) ≤q w2112.im := by
        simp only [w2112, qcOfInt, sec3_w2048_int, sec3_w64_int, qOfScaled, SC, QC.mul_def, QC.mul, Q.add_def, Q.mul_def, Q.add, Q.mul, Q.le]; omega
      have him_nn : Q.zero ≤q w2112.im := Q.le_trans (by decide) him_lb
      have hprod : w2112.re * w2112.im ≤q qOfScaled (-473) 1000 (by decide) * qOfScaled 881 1000 (by decide) :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_right him_nn hre_ub)
          (sec3_q_mul_le_of_nonpos_right him_lb (by decide : qOfScaled (-473) 1000 (by decide) ≤q Q.zero) |> fun h =>
            Q.le_of_eq_of_le (Q.mul_comm _ _) (Q.le_of_le_of_eq h (Q.mul_comm _ _)))
      have h2prod : w4224.im ≈ Q.ofInt 2 * (w2112.re * w2112.im) := by
        dsimp only [w4224]; simp only [QC.mul_def, QC.mul, Q.add_def, Q.mul_def, Q.ofInt, Q.add, Q.mul, Q.eq]; grind
      exact Q.le_of_eq_of_le h2prod (Q.le_trans (Q.mul_le_mul_of_nonneg_left (by decide) hprod) (by decide))
    have hpsiu_im : Q.abs (psi u).im ≤q qOfScaled 1 100000 (by decide) := by
      have him := qc_abs_im_le _ (Q.ofNat 2 * u) (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.mul_def, Q.mul, Q.le]; omega)
        (Q.le_of_eq_of_le (normSq_sub_eq_left _ (QC.eq_symm (QC.one_mul _))) (pow_psi_sub_one_normSq u 1))
      have hz0 : (psi u - QC.one).im ≈ (psi u).im := by
        simp only [QC.sub_def, QC.one, QC.sub, Q.sub_def, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg, Q.eq]; grind
      exact Q.le_trans (Q.le_of_eq_of_le (Q.abs_eq_of_eq hz0).symm him)
        (Q.le_trans (Q.mul_le_mul_of_nonneg_left (by decide) hu_ub) (by decide))
    have hD2re_bd : Q.abs ((pow (psi u) (T + H + 1) - psi u).re) ≤q Q.ofInt 2 :=
      Q.le_trans (sec3_q_abs_sub_le _ _) (Q.le_of_le_of_eq (Q.add_le_add (unit_abs_re_le_one _ (normSq_pow (psi u) (normSq_psi u) _)) (unit_abs_re_le_one _ (normSq_psi u)))
        (by simp only [Q.add_def, Q.one, Q.ofInt, Q.add, Q.eq]; decide))
    have hD2_ub : (pow (psi u) (T + H + 1) - psi u).im - u * (pow (psi u) (T + H + 1) - psi u).re ≤q qOfScaled (-828) 1000 (by decide) := by
      have h1 : (pow (psi u) (T + H + 1)).im ≤q w4224.im + qOfScaled 4 1000 (by decide) := by
        have hadd := Q.add_le_add (Q.abs_le_iff.mp him2_err).2 (Q.le_refl w4224.im)
        have hL : ((pow (psi u) (T + H + 1)).im - w4224.im) + w4224.im ≈ (pow (psi u) (T + H + 1)).im := by
          simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
        exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq hadd (Q.add_comm _ _))
      have h2 : -qOfScaled 1 100000 (by decide) ≤q (psi u).im := (Q.abs_le_iff.mp hpsiu_im).1
      have h3 : -qOfScaled 6 1000000 (by decide) ≤q u * (pow (psi u) (T + H + 1) - psi u).re := by
        have h1' := Q.mul_le_mul_of_nonneg_left hu_nn (Q.abs_le_iff.mp hD2re_bd).1
        have h2' : -qOfScaled 6 1000000 (by decide) ≤q u * (-Q.ofInt 2) := by
          simp only [qOfScaled, Q.mul_def, Q.neg_def, Q.ofInt, Q.mul, Q.neg, Q.le] at hu_ub ⊢; omega
        exact Q.le_trans h2' h1'
      have hsub1 : (pow (psi u) (T + H + 1)).im ≤q qOfScaled (-829) 1000 (by decide) :=
        Q.le_trans h1 (Q.le_trans (Q.add_le_add hw4224_im_ub (Q.le_refl _)) (by decide))
      have hsub2 : (pow (psi u) (T + H + 1) - psi u).im ≤q qOfScaled (-82899) 100000 (by decide) :=
        Q.le_trans (Q.sub_le_sub hsub1 h2) (by decide)
      exact Q.le_trans (Q.sub_le_sub hsub2 h3) (by decide)
    have hprod2_ub : (Q.ofInt 2 * u) * (sumPow (zh * zh) (T + H)).re ≤q qOfScaled (-828) 1000 (by decide) :=
      Q.le_of_eq_of_le (Q.mul_eq_mul (Q.eq_refl _) (hsp2_eq (T + H)).1) (Q.le_of_eq_of_le hgeom2 hD2_ub)
    have hsum2_neg : (sumPow (zh * zh) (T + H)).re ≤q Q.zero := by
      simp only [Q.mul_def, Q.ofInt, Q.zero, qOfScaled, Q.mul, Q.le] at hprod2_ub ⊢
      apply Classical.byContradiction; intro hpos
      have hp3 : 0 < ((2 * u.p) * (sumPow (zh * zh) (T + H)).re.p) * 1000 := Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by decide)
      have hq3 : (0 : Int) < ((1 * u.q * (sumPow (zh * zh) (T + H)).re.q : Nat) : Int) := by
        push_cast; exact Int.mul_pos (by have := Q.q_pos_int u; omega) (Q.q_pos_int _)
      omega
    have hu_le_2001 : u ≤q qOfScaled 2001 1000 (by decide) * t_half := by
      have h8t2 : Q.ofNat 8 * (t_half * t_half) ≤q qOfScaled 1 1000 (by decide) := by
        have ht2 := Q.le_trans (Q.mul_le_mul_of_nonneg_left ht_nn ht_small) (Q.mul_le_mul_of_nonneg_right (by decide) ht_small)
        exact Q.le_trans (Q.mul_le_mul_of_nonneg_left (by decide) ht2) (by decide)
      have hterm : Q.ofNat 8 * (t_half * (t_half * t_half)) ≤q qOfScaled 1 1000 (by decide) * t_half := by
        have h1 : Q.ofNat 8 * (t_half * (t_half * t_half)) ≈ (Q.ofNat 8 * (t_half * t_half)) * t_half := by
          simp only [Q.mul_def, Q.ofNat, Q.mul, Q.eq, Int.natCast_mul]; grind
        exact Q.le_of_eq_of_le h1 (Q.mul_le_mul_of_nonneg_right ht_nn h8t2)
      have hrhs : Q.ofNat 2 * t_half + qOfScaled 1 1000 (by decide) * t_half ≈ qOfScaled 2001 1000 (by decide) * t_half := by
        simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.eq, Int.natCast_mul]; grind
      exact Q.le_of_le_of_eq (Q.le_trans hu_hi (Q.add_le_add (Q.le_refl _) hterm)) hrhs
    have hprod2_t : (qOfScaled 2001 1000 (by decide) * t_half) * (Q.ofInt 2 * (sumPow (zh * zh) (T + H)).re) ≤q qOfScaled (-828) 1000 (by decide) := by
      have hneg : Q.ofInt 2 * (sumPow (zh * zh) (T + H)).re ≤q Q.zero := by simp only [Q.mul_def, Q.ofInt, Q.zero, Q.mul, Q.le] at hsum2_neg ⊢; omega
      have h2 : u * (Q.ofInt 2 * (sumPow (zh * zh) (T + H)).re) ≈ (Q.ofInt 2 * u) * (sumPow (zh * zh) (T + H)).re := by
        simp only [Q.mul_def, Q.ofInt, Q.mul, Q.eq]; grind
      exact Q.le_trans (sec3_q_mul_le_of_nonpos_right hu_le_2001 hneg) (Q.le_of_eq_of_le h2 hprod2_ub)
    have htw2 : (qOfScaled 2001 1000 (by decide) * tw_sub) * (Q.ofInt 2 * (sumPow (zh * zh) (T + H)).re) ≤q Q.ofNat B * qOfScaled (-828) 1000 (by decide) := by
      have h1 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat B) hprod2_t
      have hL : Q.ofNat B * ((qOfScaled 2001 1000 (by decide) * t_half) * (Q.ofInt 2 * (sumPow (zh * zh) (T + H)).re)) ≈
          (qOfScaled 2001 1000 (by decide) * tw_sub) * (Q.ofInt 2 * (sumPow (zh * zh) (T + H)).re) := by
        dsimp only [t_half, qOfScaled, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.ofInt, Q.mul, Q.eq]
        have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
        have hcast : ∀ (q1 q2 : Nat), ((1 * (1000 * (q1 * (B : Int).toNat) * (1 * q2)) : Nat) : Int) = 1000 * (q1 : Int) * (B : Int) * (q2 : Int) :=
          fun q1 q2 => by rw [Nat.one_mul, Nat.one_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, hBn]; grind
        have hcast2 : ∀ (q1 q2 : Nat), ((1000 * q1 * (1 * q2) : Nat) : Int) = 1000 * (q1 : Int) * (q2 : Int) :=
          fun q1 q2 => by rw [Nat.one_mul, Int.natCast_mul, Int.natCast_mul]; grind
        rw [hcast, hcast2]; grind
      exact Q.le_of_eq_of_le hL.symm h1
    let c := qOfScaled 2001 1000 (by decide) * tw_sub
    have hc_pos : 0 < c.p := by dsimp only [c, tw_sub, qOfScaled, Q.mul_def, Q.mul]; rw [htwp]; decide
    have hc_nn : Q.zero ≤q c := by rw [Q.nonneg_iff]; omega
    have hstep1 : c * (Q.ofInt 2 * S2) ≤q c * Q.ofNat (2 * (T + H) + 2 + 2 * tail) + Q.ofNat B * qOfScaled (-828) 1000 (by decide) := by
      have hdist : c * (Q.ofNat (2 * (T + H) + 2 + 2 * tail) + Q.ofInt 2 * (sumPow (zh * zh) (T + H)).re) ≈
          c * Q.ofNat (2 * (T + H) + 2 + 2 * tail) + c * (Q.ofInt 2 * (sumPow (zh * zh) (T + H)).re) := by
        have hgen : ∀ a b d : Q, a * (b + d) ≈ a * b + a * d := fun a b d => by
          simp only [Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq, Int.natCast_mul]; grind
        exact hgen _ _ _
      exact Q.le_trans (Q.le_of_le_of_eq (Q.mul_le_mul_of_nonneg_left hc_nn hS2_tail) hdist) (Q.add_le_add (Q.le_refl _) htw2)
    have hstep2 : c * Q.ofNat (2 * (T + H) + 2 + 2 * tail) + Q.ofNat B * qOfScaled (-828) 1000 (by decide) ≤q
        c * (Q.ofInt 2 * (Q.ofNat B_len * qOfScaled 401 1000 (by decide))) := by
      simp only [c, tw_sub, qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.ofInt, Q.add, Q.mul, Q.le]
      rw [htwp, htwq]; simp only [Int.natCast_mul, Int.natCast_add]
      have hB_eq : (2 * (T + H) + 2 + 2 * tail : Int) = (B_len : Int) + (tail : Int) + 1 := by omega
      have h1 : (B_len : Int) * 198 + ((tail : Int) + 1) * 1000 ≤ 108000000 * (B : Int) := by omega
      omega
    exact sec3_q_mul_cancel_left (by decide : 0 < (Q.ofInt 2).p) (sec3_q_mul_cancel_left hc_pos (Q.le_trans hstep1 hstep2))
  exact ⟨hsum1_lb, hsum2_ub⟩

/-! ### Section 3B: Continuous Quadratic Fejér Ceiling for ANY `2v + B2` (`B2 : Nat`) -/

/-- Prefix sums of `affineSeq 2 B2 π` as integers. -/
def affine2BPrefix (B2 : Nat) (π : Nat → Nat) (k : Nat) : Int :=
  (rangeSum (affineSeq 2 B2 π) 0 k : Int)

private theorem affine2BPrefix_eq (B2 : Nat) (π : Nat → Nat) (k : Nat) :
    affine2BPrefix B2 π k = 2 * (rangeSum π 0 k : Int) + (B2 : Int) * (k : Int) := by
  unfold affine2BPrefix; rw [affine_rangeSum]; push_cast; omega

private theorem affine2BPrefix_strict_mono (B2 n : Nat) (π : Nat → Nat) (hp : ∀ k, k < n → 1 ≤ π k) :
    ∀ i j, i < j → j ≤ n → affine2BPrefix B2 π i < affine2BPrefix B2 π j := by
  intro i j hij hjn
  induction j with
  | zero => omega
  | succ r ihr =>
    have hstep : affine2BPrefix B2 π (r + 1) = affine2BPrefix B2 π r + (2 * (π r : Int) + (B2 : Int)) := by
      unfold affine2BPrefix; simp only [rangeSum, affineSeq, Nat.zero_add]; push_cast; omega
    have hpos := hp r (by omega)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | rfl
    · have := ihr hlt (by omega); omega
    · omega

private theorem affine2BPrefix_bounds (B2 n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    ∀ k, k ≤ n → 0 ≤ affine2BPrefix B2 π k ∧ affine2BPrefix B2 π k ≤ ((n * n + (B2 + 2) * n : Nat) : Int) := by
  intro k hk
  refine ⟨by unfold affine2BPrefix; omega, ?_⟩
  have hmono : rangeSum π 0 k ≤ rangeSum π 0 n := by
    have hsp := E34OE.rangeSum_add π 0 k (n - k)
    have he : k + (n - k) = n := by omega
    rw [he] at hsp; omega
  have h2T := perm_total_eq n π hp
  rw [affine2BPrefix_eq]
  have e1 : n * (n + 1) = n * n + n := Nat.mul_succ n n
  have e2 : (B2 + 2) * n = B2 * n + 2 * n := by rw [Nat.add_mul]
  have hbn : B2 * k ≤ B2 * n := Nat.mul_le_mul_left B2 hk
  rw [e2]; push_cast; omega

private theorem distinctDiffCount_affine2BPrefix_eq (B2 n : Nat) (π : Nat → Nat) :
    distinctDiffCount n (affine2BPrefix B2 π) = affineDistinctCount 2 B2 n π := by
  unfold distinctDiffCount affineDistinctCount distinctSumCount
  have hmap : allDiffs n (affine2BPrefix B2 π) = (allConsecSums n (affineSeq 2 B2 π)).map Int.ofNat := by
    unfold allDiffs allConsecSums
    rw [List.map_flatMap]
    congr 1; funext i
    rw [List.map_map]
    congr 1; funext d
    unfold affine2BPrefix
    have hseg := E34OE.seg_eq (affineSeq 2 B2 π) i d
    have he : i + (d + 1) = i + d + 1 := by omega
    rw [he] at hseg
    have hle : rangeSum (affineSeq 2 B2 π) 0 i ≤ rangeSum (affineSeq 2 B2 π) 0 (i + d + 1) := by omega
    change ((rangeSum (affineSeq 2 B2 π) 0 (i + d + 1) : Nat) : Int) - ((rangeSum (affineSeq 2 B2 π) 0 i : Nat) : Int) =
      ((segSum (affineSeq 2 B2 π) i (i + d) : Nat) : Int)
    omega
  rw [hmap]
  exact E34TwoAxis.eraseDups_map_eq_of_inj Int.ofNat _ (fun _ _ _ _ hxy => Int.ofNat.inj hxy)

private theorem fejer_L2_variance_general_N (n N W : Nat) (hW : 1 ≤ W) (_hN : (n + 1) * (n + 1) ≤ N + 1)
    (S : Nat → Int) (hS : ∀ k, k ≤ n → 0 ≤ S k ∧ S k ≤ (N : Int))
    (hmono : ∀ i j, i < j → j ≤ n → S i < S j) :
    let B : Int := ((N + W : Nat) : Int)
    let M : Int := ((n + 1 : Nat) : Int) * (W : Int)
    sumI (N + W) (fun w => (B * binCount n S W w - M) ^ 2) ≤
      B * ((W : Int) ^ 2 * ((W : Int) + (N : Int) - ((n + 1) * (n + 1) : Nat) + 1) +
        B * (W : Int) * (((n + 1 : Nat) : Int) + 2 * (totalColl n S : Int))) := by
  intro B M
  have hS1 : sumI (N + W) (binCount n S W) = M := by
    have h := sumI_binCount_weight n N W S hS (fun _ => (1 : Int))
    have hL : sumI (N + W) (fun w => binCount n S W w * 1) = sumI (N + W) (binCount n S W) :=
      sumI_congr (N + W) _ _ (fun w _ => Int.mul_one _)
    rw [hL] at h; rw [h]
    rw [sumI_congr (n + 1) _ (fun _ => (W : Int)) (fun k _ => by rw [sumI_const]; omega), sumI_const]
  have hNorm : sumI (N + W) (fun w => (B * binCount n S W w - M) ^ 2) =
      B * (B * binSqSum n N W S - M ^ 2) := by
    have he : sumI (N + W) (fun w => (B * binCount n S W w - M) ^ 2) =
        sumI (N + W) (fun w => B ^ 2 * (binCount n S W w) ^ 2 - (2 * B * M) * binCount n S W w + M ^ 2) :=
      sumI_congr (N + W) _ _ (fun w _ => by grind)
    rw [he, sumI_add, sumI_sub, sumI_mul_left, sumI_mul_left, sumI_const, hS1]
    unfold binSqSum; dsimp [B]; grind
  rw [hNorm]
  have hup := fejer_binSqSum_upper_mod n N W 1 hW (by decide) S hS hmono
  rw [collMod_one_eq_totalColl] at hup
  have hBnn : (0 : Int) ≤ B := by dsimp [B]; omega
  apply Int.mul_le_mul_of_nonneg_left _ hBnn
  have hbm := Int.mul_le_mul_of_nonneg_left hup hBnn
  have hM2 : M ^ 2 = (((n + 1) * (n + 1) : Nat) : Int) * (W : Int) ^ 2 := by dsimp [M]; push_cast; grind
  have hW2nn : (0 : Int) ≤ (W : Int) ^ 2 := E34CompressedDrift.sq_nonneg (W : Int)
  have hBdef : B = (N : Int) + (W : Int) := Int.natCast_add N W
  have hgap : (B * (W : Int) ^ 2 - M ^ 2) ≤ (W : Int) ^ 2 * ((W : Int) + (N : Int) - ((n + 1) * (n + 1) : Nat) + 1) := by
    rw [hM2, hBdef]; grind
  grind

/-- **Continuous Quadratic Fejér Ceiling for EVERY `2v + B2` View (`B2 : Nat`):**
    Whenever `n ≥ max (N0_tab) (100000 * (B2 + 2))`, `0 ≤ allUpperGpRe n π 1`, and
    `allUpperGpRe n π 1 + 5 * (B2 + 1) ≤ (425/1000) * n`:
      `affineDistinctCount 2 B2 n π + (137/2000) * v² ≤ (1057/2112) * n² + (B2 + 5) * n`
    where `v = (425/1000) * n - allUpperGpRe n π 1 - 5 * (B2 + 1)` (`1057/2112 = 1/2 + 1/2112`). -/
theorem affine2B_fejer_quadratic_ceiling (B2 n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (hn : max (N0_tab E34AllUpper.certTab) (100000 * (B2 + 2)) ≤ n)
    (hG_nn : Q.zero ≤q allUpperGpRe n π 1)
    (hG_hi : allUpperGpRe n π 1 + Q.ofNat (5 * (B2 + 1)) ≤q Q.ofNat n * qOfScaled 425 1000 (by decide)) :
    let v : Q := Q.ofNat n * qOfScaled 425 1000 (by decide) - allUpperGpRe n π 1 - Q.ofNat (5 * (B2 + 1))
    Q.ofNat (affineDistinctCount 2 B2 n π) + qOfScaled 137 2000 (by decide) * (v * v) ≤q
      Q.ofNat (n * n) * qOfScaled 1057 2112 (by decide) + Q.ofNat ((B2 + 5) * n) := by
  intro v
  have hn100k : 100000 ≤ n := by have := Nat.le_trans (Nat.le_max_right _ _) hn; omega
  have hnB2 : max 100000 (100000 * (B2 + 2)) ≤ n := by
    have := Nat.le_trans (Nat.le_max_right _ _) hn; omega
  have htwp := sec3_certTab_facts.2.2.2.2.1
  have htwq := sec3_certTab_facts.2.2.2.2.2.1
  have hSN := sec3_certTab_facts.2.2.2.2.2.2.2.2.2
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
  have hT_eq : rangeSum π 0 n = T := by have := perm_total_eq n π hp; omega
  let B : Nat := T / 262144
  have hB : 5000 ≤ B := by
    dsimp [B, T]; have : 100000 * 100001 ≤ n * (n + 1) := Nat.mul_le_mul hn100k (by omega); omega
  have hB_lo : 262144 * B ≤ T := Nat.mul_div_le T 262144
  have hB_hi : T < 262144 * (B + 1) := by
    dsimp [B]; have := Nat.div_add_mod T 262144; have := Nat.mod_lt T (by decide : 0 < 262144); omega
  let tw_sub : Q := ⟨(E34AllUpper.certTab.tw_p : Int), E34AllUpper.certTab.tw_q, sec3_twq_pos⟩
  let t_half : Q := Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)
  let zh : QC := psi t_half
  have hu_zh : normSq zh ≈ Q.one := normSq_psi t_half
  let H : Nat := 8192 * B
  let W : Nat := 2 * H + 1
  let N : Nat := n * n + (B2 + 2) * n
  let B_len : Nat := N + W
  let S : Nat → Int := affine2BPrefix B2 π
  let c : Nat → Int := binCount n S W
  let φ : Nat → Q := fun w => (zpow zh ((w : Int) - (H : Int) - (T : Int))).re
  have ⟨hS1_lb, hS2_ub⟩ := sec3_uniform_phi_moments_B2 B2 n hnB2
  let S1 : Q := Q.sumRange φ B_len
  let S2 : Q := Q.sumRange (fun w => φ w * φ w) B_len
  let IP : Q := Q.sumRange (fun w => Q.ofInt (c w) * φ w) B_len
  have hS_bds := affine2BPrefix_bounds B2 n π hp
  have hM_eq : sumI B_len c = ((n + 1 : Nat) : Int) * (W : Int) := by
    have h := sumI_binCount_weight n N W S hS_bds (fun _ => (1 : Int))
    have hL : sumI (N + W) (fun w => binCount n S W w * 1) = sumI (N + W) (binCount n S W) :=
      sumI_congr (N + W) _ _ (fun w _ => Int.mul_one _)
    rw [hL] at h; dsimp [B_len, c]; rw [h]
    rw [sumI_congr (n + 1) _ (fun _ => (W : Int)) (fun k _ => by rw [sumI_const]; omega), sumI_const]; push_cast; rfl
  let D_H : Q := Q.one + Q.ofInt 2 * (sumPow zh H).re
  let G_aff : Q := Q.sumRange (fun j => (zpow zh (S j - (T : Int))).re) (n + 1)
  have hIP_eq : IP ≈ D_H * G_aff := by
    have h1 := sec3_sumRange_binCount_phi n N W S hS_bds φ
    have h2 : Q.sumRange (fun j => Q.sumRange (fun u => φ ((S j).toNat + u)) W) (n + 1) ≈
        Q.sumRange (fun j => D_H * (zpow zh (S j - (T : Int))).re) (n + 1) := by
      apply Q.sumRange_eq; intro j hj
      have hSj_nn : 0 ≤ S j := (hS_bds j (by omega)).1
      have hSj_nat : ((S j).toNat : Int) = S j := Int.toNat_of_nonneg hSj_nn
      have hcongr : Q.sumRange (fun u => φ ((S j).toNat + u)) W ≈
          Q.sumRange (fun u => (zpow zh ((S j - (T : Int)) + ((u : Int) - (H : Int)))).re) (2 * H + 1) :=
        Q.sumRange_eq _ _ (2 * H + 1) (fun u _ => by
          dsimp [φ]
          have e : ((S j).toNat : Int) + (u : Int) - (H : Int) - (T : Int) = (S j - (T : Int)) + ((u : Int) - (H : Int)) := by rw [hSj_nat]; omega
          push_cast; rw [e]; exact Q.eq_refl _)
      exact Q.eq_trans hcongr (sec3_window_factor_zpow_re zh hu_zh H (S j - (T : Int)))
    exact Q.eq_trans h1 (Q.eq_trans h2 (Q.sumRange_mul_left D_H _ (n + 1)))
  -- Compare G_aff with allUpperGpRe n π 1 (error ≤ 5 * (B2 + 1))!
  have hcert_ph : certPhase E34AllUpper.certHeader E34AllUpper.h_header n π = zh := by
    unfold certPhase
    have hBpos : 0 < rangeSum π 0 n / (E34AllUpper.certHeader.tab.S * E34AllUpper.certHeader.tab.N) := by
      change 0 < rangeSum π 0 n / (E34AllUpper.certTab.S * E34AllUpper.certTab.N); rw [hT_eq, hSN]; omega
    simp only [hBpos, ↓reduceDIte]
    change psi (Q.divPos ⟨(E34AllUpper.certTab.tw_p : Int), E34AllUpper.certTab.tw_q, _⟩
      (Q.ofNat (rangeSum π 0 n / (E34AllUpper.certTab.S * E34AllUpper.certTab.N))) _) = zh
    have hBeq : rangeSum π 0 n / (E34AllUpper.certTab.S * E34AllUpper.certTab.N) = B := by rw [hT_eq, hSN]
    congr 1; simp only [Q.divPos, Q.invPos, hBeq]; rfl
  have hG_diff : Q.abs (G_aff - allUpperGpRe n π 1) ≤q Q.ofNat (5 * (B2 + 1)) := by
    have hgp : allUpperGpRe n π 1 = Q.sumRange (fun j => (zetaPhase zh T 1 (rangeSum π 0 j)).re) (n + 1) := by
      unfold allUpperGpRe certGpRe; rw [hcert_ph, hT_eq]
    rw [hgp]
    have hsub := Q.sumRange_sub (fun j => (zpow zh (S j - (T : Int))).re)
      (fun j => (zetaPhase zh T 1 (rangeSum π 0 j)).re) (n + 1)
    have htri := Q.sumRange_abs_le (fun j => (zpow zh (S j - (T : Int))).re -
      (zetaPhase zh T 1 (rangeSum π 0 j)).re) (n + 1)
    have hpt : ∀ j, j < n + 1 →
        Q.abs ((zpow zh (S j - (T : Int))).re - (zetaPhase zh T 1 (rangeSum π 0 j)).re) ≤q
        Q.ofNat (2 * B2 * n) * t_half := by
      intro j hj
      have hSj_eq : S j - (T : Int) = (1 : Int) * (2 * ((rangeSum π 0 j : Nat) : Int) - (T : Int)) + ((B2 * j : Nat) : Int) := by
        dsimp [S]; rw [affine2BPrefix_eq]; push_cast; omega
      have hzp : zpow zh (S j - (T : Int)) ≈c zetaPhase zh T 1 (rangeSum π 0 j) * pow zh (B2 * j) := by
        unfold zetaPhase; rw [hSj_eq]; exact zpow_add zh hu_zh _ ((B2 * j : Nat) : Int)
      have hdiff_c : zpow zh (S j - (T : Int)) - zetaPhase zh T 1 (rangeSum π 0 j) ≈c
          zetaPhase zh T 1 (rangeSum π 0 j) * (pow zh (B2 * j) - QC.one) := by
        have h1 := sec3_qc_sub_eq hzp (eq_refl (zetaPhase zh T 1 (rangeSum π 0 j)))
        have h2 : ∀ A B : QC, A * B - A ≈c A * (B - QC.one) := fun A B => by
          constructor <;> (simp only [QC.sub_def, QC.mul_def, QC.one, QC.sub, QC.mul,
            Q.sub_def, Q.add_def, Q.mul_def, Q.one, Q.zero, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; grind)
        exact eq_trans h1 (h2 _ _)
      have hnsq : normSq (zpow zh (S j - (T : Int)) - zetaPhase zh T 1 (rangeSum π 0 j)) ≤q
          (Q.ofNat (2 * (B2 * j)) * t_half) * (Q.ofNat (2 * (B2 * j)) * t_half) :=
        Q.le_of_eq_of_le (Q.eq_trans (normSq_eq hdiff_c)
          (Q.eq_trans (normSq_mul _ _) (Q.eq_trans (Q.mul_eq_mul (normSq_zetaPhase zh hu_zh T 1 _) (Q.eq_refl _)) (Q.one_mul _))))
          (pow_psi_sub_one_normSq t_half (B2 * j))
      have hre := qc_abs_re_le _ (Q.ofNat (2 * (B2 * j)) * t_half) (by
        dsimp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.zero, Q.ofInt, Q.mul, Q.le]; rw [htwp]; omega) hnsq
      have hbj : 2 * (B2 * j) ≤ 2 * B2 * n := by
        have h1 : B2 * j ≤ B2 * n := Nat.mul_le_mul_left B2 (by omega)
        have e : 2 * B2 * n = 2 * (B2 * n) := Nat.mul_assoc 2 B2 n
        omega
      exact Q.le_trans hre (Q.mul_le_mul_of_nonneg_right
        (by dsimp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.zero, Q.ofInt, Q.mul, Q.le]; rw [htwp]; omega)
        (by simp only [Q.ofNat, Q.le]; omega))
    have hsum_bd : Q.sumRange (fun j => Q.abs ((zpow zh (S j - (T : Int))).re -
        (zetaPhase zh T 1 (rangeSum π 0 j)).re)) (n + 1) ≤q Q.ofNat (n + 1) * (Q.ofNat (2 * B2 * n) * t_half) :=
      Q.le_of_le_of_eq (Q.sumRange_add_le _ _ (n + 1) hpt) (Q.sumRange_const _ (n + 1))
    have h5B : Q.ofNat (n + 1) * (Q.ofNat (2 * B2 * n) * t_half) ≤q Q.ofNat (5 * (B2 + 1)) := by
      dsimp only [t_half, tw_sub, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.mul, Q.le]
      have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
      rw [htwp, htwq]
      have hcast : ((1 * (1 * (1000000000000000 * (B : Int).toNat)) : Nat) : Int) = 1000000000000000 * (B : Int) := by
        rw [Nat.one_mul, Nat.one_mul, Int.natCast_mul, hBn]; rfl
      rw [hcast]
      have hprod : ((n + 1 : Nat) : Int) * ((2 * B2 * n : Nat) : Int) = (B2 : Int) * (4 * (T : Int)) := by
        have hnat : (n + 1) * (2 * B2 * n) = B2 * (4 * T) := by
          have e1 : (n + 1) * (2 * B2 * n) = B2 * (2 * (n * (n + 1))) := by grind
          have e2 : 2 * (n * (n + 1)) = 4 * T := by omega
          rw [e1, e2]
        have h := congrArg (fun k : Nat => (k : Int)) hnat
        simp only [Int.natCast_mul] at h
        exact h
      have h1 : (((n + 1 : Nat) : Int) * (((2 * B2 * n : Nat) : Int) * ((3816632135 : Nat) : Int))) =
          (B2 : Int) * ((4 * (T : Int)) * 3816632135) := by rw [← Int.mul_assoc, hprod, Int.mul_assoc]; rfl
      simp only [show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one]
      rw [h1]
      have hT_ub : (4 * (T : Int)) * 3816632135 ≤ 5 * (1000000000000000 * (B : Int)) := by omega
      have hB2_nn : (0 : Int) ≤ (B2 : Int) := by omega
      have hm := Int.mul_le_mul_of_nonneg_left hT_ub hB2_nn
      have hB_pos : (0 : Int) ≤ 1000000000000000 * (B : Int) := by omega
      have e1 : (B2 : Int) * (5 * (1000000000000000 * (B : Int))) = ((5 * B2 : Nat) : Int) * (1000000000000000 * (B : Int)) := by
        push_cast; grind
      have e2 : ((5 * (B2 + 1) : Nat) : Int) * (1000000000000000 * (B : Int)) =
          ((5 * B2 : Nat) : Int) * (1000000000000000 * (B : Int)) + 5 * (1000000000000000 * (B : Int)) := by
        push_cast; grind
      omega
    exact Q.le_trans (Q.le_of_eq_of_le (Q.abs_eq_of_eq hsub.symm) htri) (Q.le_trans hsum_bd h5B)
  -- Since G ≥ 0, |G_aff| ≤ G + 5 * (B2 + 1), and |D_H| ≤ W → IP ≤ W * (G + 5 * (B2 + 1))!
  have hG_abs : Q.abs G_aff ≤q allUpperGpRe n π 1 + Q.ofNat (5 * (B2 + 1)) := by
    have hgp_abs : Q.abs (allUpperGpRe n π 1) ≈ allUpperGpRe n π 1 := by
      simp only [Q.abs, Q.zero, Q.ofInt, Q.le, Q.eq] at hG_nn ⊢
      have hnonneg : 0 ≤ (allUpperGpRe n π 1).p := by omega
      have hnat : ((allUpperGpRe n π 1).p.natAbs : Int) = (allUpperGpRe n π 1).p := Int.natAbs_of_nonneg hnonneg
      change ((allUpperGpRe n π 1).p.natAbs : Int) * ((allUpperGpRe n π 1).q : Int) =
        (allUpperGpRe n π 1).p * ((allUpperGpRe n π 1).q : Int)
      rw [hnat]
    have hid : G_aff ≈ (G_aff - allUpperGpRe n π 1) + allUpperGpRe n π 1 := by
      have hgen : ∀ x y : Q, x ≈ (x - y) + y := fun x y => by simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
      exact hgen _ _
    exact Q.le_trans (Q.le_of_eq_of_le (Q.abs_eq_of_eq hid) (Q.abs_add_le _ _))
      (Q.le_of_le_of_eq (Q.add_le_add hG_diff (Q.le_of_eq hgp_abs)) (Q.add_comm _ _))
  have hDH_abs : Q.abs D_H ≤q Q.ofNat W :=
    Q.le_of_eq_of_le (Q.abs_eq_of_eq (sec3_symm_zpow_sum_real zh hu_zh H).2.2.symm) (sec3_symm_zpow_sum_real zh hu_zh H).2.1
  have hIP_ub : IP ≤q Q.ofNat W * (allUpperGpRe n π 1 + Q.ofNat (5 * (B2 + 1))) :=
    Q.le_of_eq_of_le hIP_eq (sec3_q_mul_le_of_abs_le hDH_abs hG_abs)
  -- Centered discrepancy: Δ = B_len * W * v ≤ M * S1 - B_len * IP (with v ≥ 0)!
  let M : Int := sumI B_len c
  let Vc : Int := sumI B_len (fun w => ((B_len : Int) * c w - M) ^ 2)
  have hv_nn : Q.zero ≤q v := by
    have hsub := Q.sub_le_sub hG_hi (Q.le_refl (allUpperGpRe n π 1 + Q.ofNat (5 * (B2 + 1))))
    have hL : (allUpperGpRe n π 1 + Q.ofNat (5 * (B2 + 1))) - (allUpperGpRe n π 1 + Q.ofNat (5 * (B2 + 1))) ≈ Q.zero := Q.sub_self _
    have hR : Q.ofNat n * qOfScaled 425 1000 (by decide) - (allUpperGpRe n π 1 + Q.ofNat (5 * (B2 + 1))) ≈ v := by
      dsimp only [v]; simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
    exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq hsub hR)
  let Δ : Q := Q.ofNat B_len * Q.ofNat W * v
  have hBW_nn : Q.zero ≤q Q.ofNat B_len * Q.ofNat W := by
    simp only [Q.zero, Q.ofInt, Q.ofNat, Q.mul_def, Q.mul, Q.le]
    have : (0 : Int) ≤ (B_len : Int) * (W : Int) := Int.mul_nonneg (by omega) (by omega)
    omega
  have hΔ_nn : Q.zero ≤q Δ := Q.le_of_eq_of_le (Q.mul_zero _).symm (Q.mul_le_mul_of_nonneg_left hBW_nn hv_nn)
  have hBlen_nn : Q.zero ≤q Q.ofNat B_len := by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega
  have hΔ_le : Δ ≤q Q.ofInt M * S1 - Q.ofNat B_len * IP := by
    have hM_nn : Q.zero ≤q Q.ofInt M := by
      dsimp [M]; rw [hM_eq]; simp only [Q.zero, Q.ofInt, Q.le]
      have : (0 : Int) ≤ ((n + 1 : Nat) : Int) * (W : Int) := Int.mul_nonneg (by omega) (by omega)
      omega
    have hMS1 := Q.mul_le_mul_of_nonneg_left hM_nn hS1_lb
    have hBIP := Q.mul_le_mul_of_nonneg_left hBlen_nn hIP_ub
    have hsub := Q.sub_le_sub hMS1 hBIP
    have hM_ge : Q.ofNat n * Q.ofNat W ≤q Q.ofInt M := by
      dsimp [M]; rw [hM_eq]; simp only [Q.ofNat, Q.ofInt, Q.mul, Q.le]
      have h1 : (n : Int) * (W : Int) ≤ ((n + 1 : Nat) : Int) * (W : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    have hM_step : Q.ofNat n * Q.ofNat W * (Q.ofNat B_len * qOfScaled 425 1000 (by decide)) ≤q
        Q.ofInt M * (Q.ofNat B_len * qOfScaled 425 1000 (by decide)) :=
      Q.mul_le_mul_of_nonneg_right (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.ofNat, Q.mul_def, Q.mul, Q.le]; omega) hM_ge
    have hident : Δ ≈ Q.ofNat n * Q.ofNat W * (Q.ofNat B_len * qOfScaled 425 1000 (by decide)) -
        Q.ofNat B_len * (Q.ofNat W * (allUpperGpRe n π 1 + Q.ofNat (5 * (B2 + 1)))) := by
      dsimp only [Δ, v]
      have hgen : ∀ (b w a g k : Q), b * w * (a - g - k) ≈ a * w * b - b * (w * (g + k)) := fun b w a g k => by
        simp only [Q.sub_def, Q.add_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]; grind
      have h1 := hgen (Q.ofNat B_len) (Q.ofNat W) (Q.ofNat n * qOfScaled 425 1000 (by decide)) (allUpperGpRe n π 1) (Q.ofNat (5 * (B2 + 1)))
      have h2 : (Q.ofNat n * qOfScaled 425 1000 (by decide)) * Q.ofNat W * Q.ofNat B_len ≈
          Q.ofNat n * Q.ofNat W * (Q.ofNat B_len * qOfScaled 425 1000 (by decide)) := by
        have hg : ∀ p q r s : Q, (p * q) * r * s ≈ p * r * (s * q) := fun p q r s => by
          simp only [Q.mul_def, Q.mul, Q.eq]; grind
        exact hg _ _ _ _
      exact Q.eq_trans h1 (Q.sub_eq_sub h2 (Q.eq_refl _))
    exact Q.le_of_eq_of_le hident (Q.le_trans (Q.sub_le_sub hM_step (Q.le_refl _)) hsub)
  -- Variance factor: B_len * S2 - S1^2 ≤ (221/1000) * B_len^2
  have hvar_ub : Q.ofNat B_len * S2 - S1 * S1 ≤q Q.ofNat B_len * Q.ofNat B_len * qOfScaled 221 1000 (by decide) := by
    have h1 := Q.mul_le_mul_of_nonneg_left hBlen_nn hS2_ub
    have h2 := sec3_q_sq_le_sq_of_nonneg (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.ofNat, Q.mul_def, Q.mul, Q.le]; omega) hS1_lb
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
    exact Q.le_trans (Q.sub_le_sub h1 h2) hnum
  -- Apply sec3_centered_cs_Q + fejer_L2_variance_general_N!
  have hcs := sec3_centered_cs_Q B_len (by dsimp [B_len, W]; omega) c φ
  have hsq_lb : Δ * Δ ≤q (Q.ofNat B_len * IP - Q.ofInt M * S1) * (Q.ofNat B_len * IP - Q.ofInt M * S1) := by
    have h1 := sec3_q_sq_le_sq_of_nonneg hΔ_nn hΔ_le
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
        | succ k ih => simp only [sumI]; have := E34CompressedDrift.sq_nonneg ((B_len : Int) * c k - M); omega
      exact hgen B_len
    simp only [Q.zero, Q.ofInt, Q.le]; omega
  have hN_ge : (n + 1) * (n + 1) ≤ N + 1 := by
    dsimp [N]
    have e1 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    have e2 : (B2 + 2) * n = B2 * n + 2 * n := Nat.add_mul B2 2 n
    omega
  have hfejer := fejer_L2_variance_general_N n N W (by dsimp [W]; omega) hN_ge S hS_bds
    (affine2BPrefix_strict_mono B2 n π (fun k hk => (hp.1 k hk).1))
  let W_eff : Nat := W + (B2 + 1) * n
  have hVc_ub : Q.ofInt Vc ≤q Q.ofNat B_len * Q.ofNat W *
      (Q.ofNat (W * W_eff) + Q.ofNat B_len * Q.ofNat (n + 1 + 2 * totalColl n S)) := by
    have hVc_le : Vc ≤ (B_len : Int) * (W : Int) * (((W * W_eff : Nat) : Int) + (B_len : Int) * ((n + 1 + 2 * totalColl n S : Nat) : Int)) := by
      dsimp [Vc, M]; rw [hM_eq]
      have hgap : (W : Int) + (N : Int) - ((n + 1) * (n + 1) : Nat) + 1 ≤ (W_eff : Int) := by
        dsimp [N, W_eff]; push_cast; grind
      have hW2nn : (0 : Int) ≤ (W : Int) ^ 2 := E34CompressedDrift.sq_nonneg (W : Int)
      have hBnn : (0 : Int) ≤ (B_len : Int) := by omega
      have h1 : (W : Int) ^ 2 * ((W : Int) + (N : Int) - ((n + 1) * (n + 1) : Nat) + 1) ≤ (W : Int) * ((W * W_eff : Nat) : Int) := by
        have hm := Int.mul_le_mul_of_nonneg_left hgap hW2nn
        have he : (W : Int) ^ 2 * (W_eff : Int) = (W : Int) * ((W * W_eff : Nat) : Int) := by push_cast; grind
        omega
      have h2 := Int.mul_le_mul_of_nonneg_left (show (W : Int) ^ 2 * ((W : Int) + (N : Int) - ((n + 1) * (n + 1) : Nat) + 1) +
          (B_len : Int) * (W : Int) * (((n + 1 : Nat) : Int) + 2 * (totalColl n S : Int)) ≤
          (W : Int) * (((W * W_eff : Nat) : Int) + (B_len : Int) * ((n + 1 + 2 * totalColl n S : Nat) : Int)) by
        push_cast; grind) hBnn
      exact Int.le_trans hfejer (by grind)
    simp only [Q.add_def, Q.mul_def, Q.ofNat, Q.ofInt, Q.add, Q.mul, Q.le, Int.natCast_mul, Int.natCast_add,
      show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one]
    simp only [Int.natCast_add, Int.natCast_mul] at hVc_le
    exact hVc_le
  have hmain_Q : Q.ofNat B_len * (Δ * Δ) ≤q
      (Q.ofNat B_len * Q.ofNat W * (Q.ofNat (W * W_eff) + Q.ofNat B_len * Q.ofNat (n + 1 + 2 * totalColl n S))) *
      (Q.ofNat B_len * Q.ofNat B_len * qOfScaled 221 1000 (by decide)) :=
    Q.le_trans (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) hsq_lb)
      (Q.le_trans hcs (Q.le_trans (Q.mul_le_mul_of_nonneg_left hVc_nn hvar_ub)
        (Q.mul_le_mul_of_nonneg_right (by
          simp only [qOfScaled, Q.zero, Q.ofInt, Q.ofNat, Q.mul_def, Q.mul, Q.le]
          have : (0 : Int) ≤ (B_len : Int) * (B_len : Int) * 221 := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by decide)
          omega) hVc_ub)))
  -- Cancel B_len^3 * W > 0 → W * v² ≤ (221/1000) * (W * W_eff + B_len * (n + 1 + 2 * totalColl))!
  let K_fac : Q := Q.ofNat B_len * Q.ofNat B_len * Q.ofNat B_len * Q.ofNat W
  have hK_pos : 0 < K_fac.p := by
    dsimp only [K_fac, Q.mul_def, Q.ofNat, Q.mul]
    exact Int.mul_pos (Int.mul_pos (Int.mul_pos (by dsimp [B_len, W]; omega) (by dsimp [B_len, W]; omega)) (by dsimp [B_len, W]; omega)) (by dsimp [W]; omega)
  have hL_fac : K_fac * (Q.ofNat W * (v * v)) ≈ Q.ofNat B_len * (Δ * Δ) := by
    dsimp only [K_fac, Δ]
    have hgen : ∀ (b w u : Q), (b * b * b * w) * (w * (u * u)) ≈ b * ((b * w * u) * (b * w * u)) := fun b w u => by
      simp only [Q.mul_def, Q.mul, Q.eq]; grind
    exact hgen _ _ _
  have hR_fac : (Q.ofNat B_len * Q.ofNat W * (Q.ofNat (W * W_eff) + Q.ofNat B_len * Q.ofNat (n + 1 + 2 * totalColl n S))) *
      (Q.ofNat B_len * Q.ofNat B_len * qOfScaled 221 1000 (by decide)) ≈
      K_fac * (qOfScaled 221 1000 (by decide) * (Q.ofNat (W * W_eff) + Q.ofNat B_len * Q.ofNat (n + 1 + 2 * totalColl n S))) := by
    dsimp only [K_fac]
    have hgen : ∀ (b w x c : Q), (b * w * x) * (b * b * c) ≈ (b * b * b * w) * (c * x) := fun b w x c => by
      simp only [Q.mul_def, Q.mul, Q.eq]; grind
    exact hgen _ _ _ _
  have hred : Q.ofNat W * (v * v) ≤q
      qOfScaled 221 1000 (by decide) * (Q.ofNat (W * W_eff) + Q.ofNat B_len * Q.ofNat (n + 1 + 2 * totalColl n S)) :=
    sec3_q_mul_cancel_left hK_pos (Q.le_of_eq_of_le hL_fac (Q.le_of_le_of_eq hmain_Q hR_fac))
  -- Exact ratio bounds: 1000 * B_len ≤ 33020 * W (so (137/2000) * 2 * (221/1000) * B_len ≤ W)
  -- AND 33 * W ≤ B_len, 32 * W ≤ n² + n + 32 → W * W_eff ≤ (1/1056) * B_len * n² + 2 * B_len * (B2 + 2) * n!
  have hBlen_ub_W : 1000 * B_len ≤ 33020 * W := by
    have h1 : 100000 * ((B2 + 1) * n) ≤ 2 * T := by
      have ha : 100000 * (B2 + 1) ≤ n := by omega
      have hb := Nat.mul_le_mul_right n ha
      have e1 : 100000 * ((B2 + 1) * n) = (100000 * (B2 + 1)) * n := (Nat.mul_assoc 100000 (B2 + 1) n).symm
      have e2 : n * (n + 1) = n * n + n := Nat.mul_succ n n
      omega
    have eB : B_len = 2 * T + (B2 + 1) * n + W := by
      dsimp [B_len, N]
      have e1 : n * (n + 1) = n * n + n := Nat.mul_succ n n
      have e2 : (B2 + 2) * n = (B2 + 1) * n + n := Nat.succ_mul (B2 + 1) n
      omega
    dsimp [W, H] at eB ⊢
    omega
  have hcoeff_le_W : qOfScaled 221 1000 (by decide) * (Q.ofNat (2 * B_len) * qOfScaled 137 2000 (by decide)) ≤q Q.ofNat W := by
    simp only [qOfScaled, Q.mul_def, Q.ofNat, Q.mul, Q.le]
    have e1 : ((2 * B_len : Nat) : Int) = 2 * (B_len : Int) := by push_cast; rfl
    rw [e1]; omega
  have hstep_v : qOfScaled 221 1000 (by decide) * (Q.ofNat (2 * B_len) * (qOfScaled 137 2000 (by decide) * (v * v))) ≤q
      qOfScaled 221 1000 (by decide) * (Q.ofNat (W * W_eff) + Q.ofNat B_len * Q.ofNat (n + 1 + 2 * totalColl n S)) := by
    have hassoc : qOfScaled 221 1000 (by decide) * (Q.ofNat (2 * B_len) * (qOfScaled 137 2000 (by decide) * (v * v))) ≈
        (qOfScaled 221 1000 (by decide) * (Q.ofNat (2 * B_len) * qOfScaled 137 2000 (by decide))) * (v * v) := by
      have hgen : ∀ a b c d : Q, a * (b * (c * d)) ≈ (a * (b * c)) * d := fun a b c d => by
        simp only [Q.mul_def, Q.mul, Q.eq]; grind
      exact hgen _ _ _ _
    exact Q.le_trans (Q.le_of_eq_of_le hassoc (Q.mul_le_mul_of_nonneg_right (Q.sq_nonneg v) hcoeff_le_W)) hred
  have hcancel221 : Q.ofNat (2 * B_len) * (qOfScaled 137 2000 (by decide) * (v * v)) ≤q
      Q.ofNat (W * W_eff) + Q.ofNat B_len * Q.ofNat (n + 1 + 2 * totalColl n S) :=
    sec3_q_mul_cancel_left (by simp only [qOfScaled]; decide) hstep_v
  -- Bound W * W_eff ≤ (2 * B_len) * ((1/2112) * n² + (B2 + 2) * n)
  have hWW_ub : 2112 * (W * W_eff) ≤ 2 * B_len * (n * n) + 2112 * (2 * B_len * ((B2 + 2) * n)) := by
    have h33W : 33 * W ≤ B_len := by
      have eB : B_len = 2 * T + (B2 + 1) * n + W := by
        dsimp [B_len, N]
        have e1 : n * (n + 1) = n * n + n := Nat.mul_succ n n
        have e2 : (B2 + 2) * n = (B2 + 1) * n + n := Nat.succ_mul (B2 + 1) n
        omega
      have h1 : n ≤ (B2 + 1) * n := Nat.le_mul_of_pos_left n (by omega)
      dsimp [W, H] at eB ⊢; omega
    have h32W : 32 * W ≤ n * n + n + 32 := by
      have e1 : n * (n + 1) = n * n + n := Nat.mul_succ n n
      dsimp [W, H]; omega
    have hW_le_B : W ≤ B_len := by omega
    have hterm1 : 2112 * (W * W) ≤ 2 * B_len * (n * n + n + 32) := by
      have hm := Nat.mul_le_mul h33W h32W
      have eL : 2112 * (W * W) = 2 * ((33 * W) * (32 * W)) := by grind
      have eR : 2 * (B_len * (n * n + n + 32)) = 2 * B_len * (n * n + n + 32) := (Nat.mul_assoc 2 B_len _).symm
      omega
    have hterm2 : W * ((B2 + 1) * n) ≤ B_len * ((B2 + 1) * n) := Nat.mul_le_mul_right _ hW_le_B
    have hsp : W * W_eff = W * W + W * ((B2 + 1) * n) := Nat.mul_add W W ((B2 + 1) * n)
    have hlin : 2 * B_len * (n + 32) + 2112 * (B_len * ((B2 + 1) * n)) ≤ 2112 * (2 * B_len * ((B2 + 2) * n)) := by
      have h1 : n + 32 ≤ 2112 * n := by omega
      have h2 := Nat.mul_le_mul_left (2 * B_len) h1
      have e1 : 2 * B_len * (2112 * n) = 2112 * (2 * B_len * n) := by grind
      have e2 : (B2 + 2) * n = (B2 + 1) * n + n := Nat.succ_mul (B2 + 1) n
      have e3 : 2112 * (2 * B_len * ((B2 + 1) * n + n)) = 2112 * (2 * B_len * ((B2 + 1) * n)) + 2112 * (2 * B_len * n) := by
        rw [Nat.mul_add, Nat.mul_add]
      have e4 : 2112 * (B_len * ((B2 + 1) * n)) ≤ 2112 * (2 * B_len * ((B2 + 1) * n)) := by
        have : B_len ≤ 2 * B_len := by omega
        exact Nat.mul_le_mul_left 2112 (Nat.mul_le_mul_right _ this)
      rw [e2, e3]; omega
    have e_exp : 2 * B_len * (n * n + n + 32) = 2 * B_len * (n * n) + 2 * B_len * (n + 32) := by
      have : n * n + n + 32 = n * n + (n + 32) := by omega
      rw [this, Nat.mul_add]
    rw [hsp, Nat.mul_add]
    have hm2 := Nat.mul_le_mul_left 2112 hterm2
    omega
  have hRHS_ub : Q.ofNat (W * W_eff) + Q.ofNat B_len * Q.ofNat (n + 1 + 2 * totalColl n S) ≤q
      Q.ofNat (2 * B_len) * (Q.ofNat (n * n) * qOfScaled 1 2112 (by decide) + Q.ofNat ((B2 + 3) * n) + Q.ofNat (totalColl n S)) := by
    have h1 : Q.ofNat (W * W_eff) ≤q Q.ofNat (2 * B_len) * (Q.ofNat (n * n) * qOfScaled 1 2112 (by decide) + Q.ofNat ((B2 + 2) * n)) := by
      simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le]
      have hcast := Int.ofNat_le.mpr hWW_ub
      simp only [Int.natCast_add, Int.natCast_mul] at hcast
      grind
    have h2 : Q.ofNat B_len * Q.ofNat (n + 1 + 2 * totalColl n S) ≤q Q.ofNat (2 * B_len) * (Q.ofNat n + Q.ofNat (totalColl n S)) := by
      simp only [Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le]
      have hnat : B_len * (n + 1 + 2 * totalColl n S) ≤ 2 * B_len * (n + totalColl n S) := by
        have h1' : n + 1 + 2 * totalColl n S ≤ 2 * (n + totalColl n S) := by omega
        have h2' := Nat.mul_le_mul_left B_len h1'
        have e : B_len * (2 * (n + totalColl n S)) = 2 * B_len * (n + totalColl n S) := by grind
        omega
      have hc := Int.ofNat_le.mpr hnat
      simp only [Int.natCast_add, Int.natCast_mul] at hc
      grind
    have hsum := Q.add_le_add h1 h2
    have hmerge : Q.ofNat (2 * B_len) * (Q.ofNat (n * n) * qOfScaled 1 2112 (by decide) + Q.ofNat ((B2 + 2) * n)) +
        Q.ofNat (2 * B_len) * (Q.ofNat n + Q.ofNat (totalColl n S)) ≈
        Q.ofNat (2 * B_len) * (Q.ofNat (n * n) * qOfScaled 1 2112 (by decide) + Q.ofNat ((B2 + 3) * n) + Q.ofNat (totalColl n S)) := by
      have e3 : (B2 + 3) * n = (B2 + 2) * n + n := Nat.succ_mul (B2 + 2) n
      rw [e3]
      have hgen : ∀ (a b c d e : Q), a * (b + c) + a * (d + e) ≈ a * (b + (c + d) + e) := fun a b c d e => by
        simp only [Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; grind
      have hcd : Q.ofNat ((B2 + 2) * n) + Q.ofNat n ≈ Q.ofNat ((B2 + 2) * n + n) := by
        simp only [Q.add_def, Q.ofNat, Q.add, Q.eq]; push_cast; omega
      exact Q.eq_trans (hgen _ _ _ _ _) (Q.mul_eq_mul (Q.eq_refl _) (Q.add_eq_add (Q.add_eq_add (Q.eq_refl _) hcd) (Q.eq_refl _)))
    exact Q.le_of_le_of_eq hsum hmerge
  have hv_le_coll : qOfScaled 137 2000 (by decide) * (v * v) ≤q
      Q.ofNat (n * n) * qOfScaled 1 2112 (by decide) + Q.ofNat ((B2 + 3) * n) + Q.ofNat (totalColl n S) :=
    sec3_q_mul_cancel_left (by simp only [Q.ofNat]; dsimp [B_len, W]; omega) (Q.le_trans hcancel221 hRHS_ub)
  -- Finally add affineDistinctCount 2 B2 n π + totalColl n S = T ≤ n²/2 + n!
  have hsum_ST : affineDistinctCount 2 B2 n π + totalColl n S = T := by
    dsimp only [S]
    rw [← distinctDiffCount_affine2BPrefix_eq B2 n π]
    unfold distinctDiffCount totalColl
    have hlen := allDiffs_length n (affine2BPrefix B2 π)
    have hed_le : (allDiffs n (affine2BPrefix B2 π)).eraseDups.length ≤ (allDiffs n (affine2BPrefix B2 π)).length :=
      E34TwoAxis.nodup_length_le_of_subset _ _ (E34TwoAxis.eraseDups_nodup _)
        (fun x hx => (E34TwoAxis.mem_eraseDups_iff _ x).mp hx)
    omega
  have hadd := Q.add_le_add (Q.le_refl (Q.ofNat (affineDistinctCount 2 B2 n π))) hv_le_coll
  have hR_fin : Q.ofNat (affineDistinctCount 2 B2 n π) +
      (Q.ofNat (n * n) * qOfScaled 1 2112 (by decide) + Q.ofNat ((B2 + 3) * n) + Q.ofNat (totalColl n S)) ≤q
      Q.ofNat (n * n) * qOfScaled 1057 2112 (by decide) + Q.ofNat ((B2 + 5) * n) := by
    have hST_Q : Q.ofNat (affineDistinctCount 2 B2 n π) + Q.ofNat (totalColl n S) ≤q
        Q.ofNat (n * n) * qOfScaled 1 2 (by decide) + Q.ofNat n := by
      have h1 : Q.ofNat (affineDistinctCount 2 B2 n π) + Q.ofNat (totalColl n S) ≈ Q.ofNat T := by
        rw [← hsum_ST]; simp only [Q.add_def, Q.ofNat, Q.add, Q.eq]; push_cast; omega
      refine Q.le_of_eq_of_le h1 ?_
      simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le]
      have e : n * (n + 1) = n * n + n := Nat.mul_succ n n
      have : 2 * T ≤ n * n + 2 * n := by omega
      have hc := Int.ofNat_le.mpr this
      simp only [Int.natCast_add, Int.natCast_mul] at hc
      omega
    have hre : Q.ofNat (affineDistinctCount 2 B2 n π) +
        (Q.ofNat (n * n) * qOfScaled 1 2112 (by decide) + Q.ofNat ((B2 + 3) * n) + Q.ofNat (totalColl n S)) ≈
        (Q.ofNat (affineDistinctCount 2 B2 n π) + Q.ofNat (totalColl n S)) +
        Q.ofNat (n * n) * qOfScaled 1 2112 (by decide) + Q.ofNat ((B2 + 3) * n) := by
      have hgen : ∀ a b c d : Q, a + (b + c + d) ≈ (a + d) + b + c := fun a b c d => by
        simp only [Q.add_def, Q.add, Q.eq]; grind
      exact hgen _ _ _ _
    have hcomb := Q.le_of_eq_of_le hre (Q.add_le_add (Q.add_le_add hST_Q (Q.le_refl _)) (Q.le_refl _))
    have hmerge : (Q.ofNat (n * n) * qOfScaled 1 2 (by decide) + Q.ofNat n) +
        Q.ofNat (n * n) * qOfScaled 1 2112 (by decide) + Q.ofNat ((B2 + 3) * n) ≤q
        Q.ofNat (n * n) * qOfScaled 1057 2112 (by decide) + Q.ofNat ((B2 + 5) * n) := by
      have h12 : Q.ofNat (n * n) * qOfScaled 1 2 (by decide) + Q.ofNat (n * n) * qOfScaled 1 2112 (by decide) ≈
          Q.ofNat (n * n) * qOfScaled 1057 2112 (by decide) := by
        have hgen : ∀ x : Q, x * qOfScaled 1 2 (by decide) + x * qOfScaled 1 2112 (by decide) ≈
            x * qOfScaled 1057 2112 (by decide) := fun x => by
          simp only [qOfScaled, Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; grind
        exact hgen _
      have hlin : Q.ofNat n + Q.ofNat ((B2 + 3) * n) ≤q Q.ofNat ((B2 + 5) * n) := by
        have e : (B2 + 5) * n = (B2 + 3) * n + 2 * n := by
          have : B2 + 5 = (B2 + 3) + 2 := by omega
          rw [this, Nat.add_mul]
        simp only [Q.add_def, Q.ofNat, Q.add, Q.le]; rw [e]; push_cast; omega
      have hre2 : (Q.ofNat (n * n) * qOfScaled 1 2 (by decide) + Q.ofNat n) +
          Q.ofNat (n * n) * qOfScaled 1 2112 (by decide) + Q.ofNat ((B2 + 3) * n) ≈
          (Q.ofNat (n * n) * qOfScaled 1 2 (by decide) + Q.ofNat (n * n) * qOfScaled 1 2112 (by decide)) +
          (Q.ofNat n + Q.ofNat ((B2 + 3) * n)) := by
        have hgen : ∀ a b c d : Q, (a + b) + c + d ≈ (a + c) + (b + d) := fun a b c d => by
          simp only [Q.add_def, Q.add, Q.eq]; grind
        exact hgen _ _ _ _
      exact Q.le_of_eq_of_le hre2 (Q.add_le_add (Q.le_of_eq h12) hlin)
    exact Q.le_trans hcomb hmerge
  exact Q.le_trans hadd hR_fin

/-! ### Section 3C: Shift-Padding Reduction for `v + B1` & Mode-1 Phase Stability -/

/-- Shift-padded permutation on `{1, …, n + B1}` embedding `v + B1` (`affineSeq 1 B1 π`)
    at positions `B1, …, B1 + n - 1` after the prefix `1, …, B1`. -/
def padShiftPerm (B1 : Nat) (π : Nat → Nat) (i : Nat) : Nat :=
  if i < B1 then i + 1 else π (i - B1) + B1

theorem isPerm_padShiftPerm (B1 n : Nat) (π : Nat → Nat) (hp : IsPerm n π) :
    IsPerm (n + B1) (padShiftPerm B1 π) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    unfold padShiftPerm
    by_cases hlt : i < B1
    · simp only [hlt, ↓reduceIte]; omega
    · simp only [hlt, ↓reduceIte]
      have h1 := hp.1 (i - B1) (by omega)
      omega
  · intro i j hi hj heq
    unfold padShiftPerm at heq
    by_cases hi1 : i < B1 <;> by_cases hj1 : j < B1
    · simp only [hi1, hj1, ↓reduceIte] at heq; omega
    · simp only [hi1, hj1, ↓reduceIte] at heq
      have := (hp.1 (j - B1) (by omega)).1; omega
    · simp only [hi1, hj1, ↓reduceIte] at heq
      have := (hp.1 (i - B1) (by omega)).1; omega
    · simp only [hi1, hj1, ↓reduceIte] at heq
      have hpeq : π (i - B1) = π (j - B1) := by omega
      have hsub := hp.2.1 (i - B1) (j - B1) (by omega) (by omega) hpeq
      omega
  · intro y hy1 hy2
    by_cases hlt : y ≤ B1
    · refine ⟨y - 1, by omega, ?_⟩
      unfold padShiftPerm
      have h1 : y - 1 < B1 := by omega
      simp only [h1, ↓reduceIte]; omega
    · obtain ⟨j, hj, hjy⟩ := hp.2.2 (y - B1) (by omega) (by omega)
      refine ⟨B1 + j, by omega, ?_⟩
      unfold padShiftPerm
      have h1 : ¬ (B1 + j < B1) := by omega
      simp only [h1, ↓reduceIte]
      have e : B1 + j - B1 = j := by omega
      rw [e, hjy]; omega

private theorem rangeSum_padShiftPerm_prefix (B1 : Nat) (π : Nat → Nat) :
    ∀ k, k ≤ B1 → 2 * rangeSum (padShiftPerm B1 π) 0 k = k * (k + 1) := by
  intro k hk
  induction k with
  | zero => rfl
  | succ r ihr =>
    simp only [rangeSum, Nat.zero_add]
    have hlt : r < B1 := by omega
    have hval : padShiftPerm B1 π r = r + 1 := by unfold padShiftPerm; simp only [hlt, ↓reduceIte]
    rw [hval]
    have hprev := ihr (by omega)
    have e1 : (r + 1) * (r + 1 + 1) = r * (r + 1) + 2 * (r + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add]; omega
    omega

private theorem rangeSum_padShiftPerm_shift (B1 : Nat) (π : Nat → Nat) (i : Nat) :
    ∀ len, rangeSum (padShiftPerm B1 π) (B1 + i) len = rangeSum (affineSeq 1 B1 π) i len := by
  intro len
  induction len with
  | zero => rfl
  | succ r ihr =>
    simp only [rangeSum]
    rw [ihr]
    have hge : ¬ (B1 + i + r < B1) := by omega
    have hval : padShiftPerm B1 π (B1 + i + r) = affineSeq 1 B1 π (i + r) := by
      unfold padShiftPerm affineSeq
      simp only [hge, ↓reduceIte]
      have e : B1 + i + r - B1 = i + r := by omega
      rw [e, Nat.one_mul]
    rw [hval]

private theorem rangeSum_padShiftPerm_from0 (B1 : Nat) (π : Nat → Nat) (j : Nat) :
    rangeSum (padShiftPerm B1 π) 0 (B1 + j) = rangeSum (padShiftPerm B1 π) 0 B1 + rangeSum π 0 j + B1 * j := by
  have h1 := E34OE.rangeSum_add (padShiftPerm B1 π) 0 B1 j
  rw [Nat.zero_add] at h1
  rw [h1]
  have h2 := rangeSum_padShiftPerm_shift B1 π 0 j
  rw [Nat.add_zero] at h2
  rw [h2, affine_rangeSum, Nat.one_mul]; omega

/-- Every consecutive run sum of `v + B1` appears as a consecutive run sum of `padShiftPerm B1 π`. -/
theorem affineDistinctCount_1_le_padShift (B1 n : Nat) (π : Nat → Nat) :
    affineDistinctCount 1 B1 n π ≤ distinctSumCount (n + B1) (padShiftPerm B1 π) := by
  unfold affineDistinctCount distinctSumCount
  apply E34OE.length_le_of_nodup_subset (E34TwoAxis.eraseDups_nodup _)
  intro x hx
  rw [E34TwoAxis.mem_eraseDups_iff] at hx ⊢
  unfold allConsecSums at hx ⊢
  rw [List.mem_flatMap] at hx ⊢
  obtain ⟨i, hi, hxi⟩ := hx
  rw [List.mem_range] at hi
  rw [List.mem_map] at hxi
  obtain ⟨d, hd, rfl⟩ := hxi
  rw [List.mem_range] at hd
  refine ⟨B1 + i, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), ?_⟩⟩
  unfold segSum
  have he1 : B1 + i + d + 1 - (B1 + i) = d + 1 := by omega
  have he2 : i + d + 1 - i = d + 1 := by omega
  rw [he1, he2]
  exact rangeSum_padShiftPerm_shift B1 π i (d + 1)

private theorem sec3_zpow_diff_normSq (z1 z2 : QC) (h1 : normSq z1 ≈ Q.one) (h2 : normSq z2 ≈ Q.one) (m : Int) :
    normSq (zpow z1 m - zpow z2 m) ≤q Q.ofNat (m.natAbs * m.natAbs) * normSq (z1 - z2) := by
  cases m with
  | ofNat k => exact pow_diff_normSq z1 z2 h1 h2 k
  | negSucc k =>
    have hconj : zpow z1 (Int.negSucc k) - zpow z2 (Int.negSucc k) ≈c conj (pow z1 (k + 1) - pow z2 (k + 1)) := by
      constructor
      · simp only [zpow, conj, QC.sub_def, QC.sub, Q.sub_def, Q.sub, Q.add, Q.neg, Q.eq]
      · simp only [zpow, conj, QC.sub_def, QC.sub, Q.sub_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
    have hns : normSq (zpow z1 (Int.negSucc k) - zpow z2 (Int.negSucc k)) ≈ normSq (pow z1 (k + 1) - pow z2 (k + 1)) :=
      Q.eq_trans (normSq_eq hconj) (normSq_conj _)
    exact Q.le_of_eq_of_le hns (pow_diff_normSq z1 z2 h1 h2 (k + 1))

private theorem sec3_zpow_shift_normSq (t : Q) (m1 m2 : Int) :
    normSq (zpow (psi t) m1 - zpow (psi t) m2) ≤q
      (Q.ofNat (2 * (m1 - m2).natAbs) * t) * (Q.ofNat (2 * (m1 - m2).natAbs) * t) := by
  have hu : normSq (psi t) ≈ Q.one := normSq_psi t
  have hfac : zpow (psi t) m1 - zpow (psi t) m2 ≈c zpow (psi t) m2 * (zpow (psi t) (m1 - m2) - QC.one) := by
    have hadd : zpow (psi t) m1 ≈c zpow (psi t) m2 * zpow (psi t) (m1 - m2) := by
      have hm : m1 = m2 + (m1 - m2) := by omega
      conv => lhs; rw [hm]
      exact zpow_add (psi t) hu m2 (m1 - m2)
    have hgen : ∀ A B : QC, A * B - A ≈c A * (B - QC.one) := fun A B => by
      constructor <;> (simp only [QC.sub_def, QC.mul_def, QC.one, QC.sub, QC.mul,
        Q.sub_def, Q.add_def, Q.mul_def, Q.one, Q.zero, Q.ofInt, Q.sub, Q.add, Q.mul, Q.neg, Q.eq]; grind)
    exact eq_trans (sec3_qc_sub_eq hadd (eq_refl _)) (hgen _ _)
  have hns1 : normSq (zpow (psi t) m1 - zpow (psi t) m2) ≈ normSq (zpow (psi t) (m1 - m2) - QC.one) :=
    Q.eq_trans (normSq_eq hfac)
      (Q.eq_trans (normSq_mul _ _) (Q.eq_trans (Q.mul_eq_mul (normSq_zpow (psi t) hu m2) (Q.eq_refl _)) (Q.one_mul _)))
  have hns2 : normSq (zpow (psi t) (m1 - m2) - QC.one) ≈ normSq (pow (psi t) (m1 - m2).natAbs - QC.one) := by
    cases h : (m1 - m2) with
    | ofNat k => exact Q.eq_refl _
    | negSucc k =>
      have hc : zpow (psi t) (Int.negSucc k) - QC.one ≈c conj (pow (psi t) (k + 1) - QC.one) := by
        constructor
        · simp only [zpow, conj, QC.sub_def, QC.one, QC.sub, Q.sub_def, Q.one, Q.ofInt, Q.sub, Q.add, Q.neg, Q.eq]
        · simp only [zpow, conj, QC.sub_def, QC.one, QC.sub, Q.sub_def, Q.neg_def, Q.zero, Q.ofInt, Q.sub, Q.add, Q.neg, Q.eq]; grind
      exact Q.eq_trans (normSq_eq hc) (normSq_conj _)
  exact Q.le_of_eq_of_le (Q.eq_trans hns1 hns2) (pow_psi_sub_one_normSq t (m1 - m2).natAbs)

/-- **Mode-1 Phase Stability under `padShiftPerm` (`O(B1)` Constant Error):**
    For EVERY `B1 : Nat`, `n ≥ max (N0_tab) (100000 * (B1 + 2) * (B1 + 2))`, and `IsPerm n π`:
      `|allUpperGpRe (n + B1) (padShiftPerm B1 π) 1 - allUpperGpRe n π 1| ≤ 100 * (B1 + 1)`. -/
theorem padShiftPerm_gpRe_close (B1 n : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (hn : max (N0_tab E34AllUpper.certTab) (100000 * (B1 + 2) * (B1 + 2)) ≤ n) :
    Q.abs (allUpperGpRe (n + B1) (padShiftPerm B1 π) 1 - allUpperGpRe n π 1) ≤q Q.ofNat (100 * (B1 + 1)) := by
  have hnB : 100000 * (B1 + 2) * (B1 + 2) ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  clear hn
  have hn100k : 100000 ≤ n := by
    have h1 : 100000 * 1 ≤ 100000 * ((B1 + 2) * (B1 + 2)) := Nat.mul_le_mul_left 100000 (by
      have h2 : 1 ≤ B1 + 2 := Nat.succ_le_succ (Nat.zero_le _)
      exact Nat.mul_le_mul h2 h2)
    have e : 100000 * (B1 + 2) * (B1 + 2) = 100000 * ((B1 + 2) * (B1 + 2)) := Nat.mul_assoc 100000 (B1 + 2) (B1 + 2)
    exact Nat.le_trans (Nat.le_trans (by decide : 100000 ≤ 100000 * 1) h1) (e ▸ hnB)
  have hB1sq_le_n : B1 * (B1 + 1) ≤ n := by
    have h1 : B1 * (B1 + 1) ≤ (B1 + 2) * (B1 + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (B1 + 2) * (B1 + 2) ≤ 100000 * ((B1 + 2) * (B1 + 2)) := Nat.le_mul_of_pos_left _ (by decide)
    have e : 100000 * (B1 + 2) * (B1 + 2) = 100000 * ((B1 + 2) * (B1 + 2)) := Nat.mul_assoc 100000 (B1 + 2) (B1 + 2)
    exact Nat.le_trans (Nat.le_trans h1 h2) (e ▸ hnB)
  have htwp := sec3_certTab_facts.2.2.2.2.1
  have htwq := sec3_certTab_facts.2.2.2.2.2.1
  have hSN := sec3_certTab_facts.2.2.2.2.2.2.2.2.2
  let n' := n + B1
  let π' := padShiftPerm B1 π
  have hp' : IsPerm n' π' := isPerm_padShiftPerm B1 n π hp
  let T := rangeSum π 0 n
  let T' := rangeSum π' 0 n'
  let S0 := rangeSum π' 0 B1
  have h2T : 2 * T = n * (n + 1) := perm_total_eq n π hp
  have h2T' : 2 * T' = n' * (n' + 1) := perm_total_eq n' π' hp'
  have h2S0 : 2 * S0 = B1 * (B1 + 1) := rangeSum_padShiftPerm_prefix B1 π B1 (Nat.le_refl B1)
  have hT'_eq : T' = T + B1 * n + S0 := by
    have e1 : n' * (n' + 1) = n * (n + 1) + 2 * (B1 * n) + B1 * (B1 + 1) := by
      dsimp [n']; rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; grind
    omega
  let B := T / 262144
  let B' := T' / 262144
  have hB_ge : 5000 ≤ B := by
    have h1 : 100000 * 100001 ≤ n * (n + 1) := Nat.mul_le_mul hn100k (Nat.succ_le_succ hn100k)
    dsimp [B]; omega
  have hB_le_B' : B ≤ B' := Nat.div_le_div_right (by omega)
  have hB_lo : 262144 * B ≤ T := Nat.mul_div_le T 262144
  have hB_hi : T < 262144 * (B + 1) := by
    dsimp [B]; have := Nat.div_add_mod T 262144; have := Nat.mod_lt T (by decide : 0 < 262144); omega
  have hB'_lo : 262144 * B' ≤ T' := Nat.mul_div_le T' 262144
  have hB'_hi : T' < 262144 * (B' + 1) := by
    dsimp [B']; have := Nat.div_add_mod T' 262144; have := Nat.mod_lt T' (by decide : 0 < 262144); omega
  let tw_sub : Q := ⟨(E34AllUpper.certTab.tw_p : Int), E34AllUpper.certTab.tw_q, sec3_twq_pos⟩
  let t := Q.divPos tw_sub (Q.ofNat B) (by simp only [Q.ofNat]; omega)
  let t' := Q.divPos tw_sub (Q.ofNat B') (by simp only [Q.ofNat]; omega)
  let zh := psi t
  let zh' := psi t'
  have hu_zh : normSq zh ≈ Q.one := normSq_psi t
  have hu_zh' : normSq zh' ≈ Q.one := normSq_psi t'
  have hph : certPhase E34AllUpper.certHeader E34AllUpper.h_header n π = zh := by
    unfold certPhase
    have hpos : 0 < rangeSum π 0 n / (E34AllUpper.certHeader.tab.S * E34AllUpper.certHeader.tab.N) := by
      change 0 < T / (E34AllUpper.certTab.S * E34AllUpper.certTab.N); rw [hSN]; omega
    simp only [hpos, ↓reduceDIte]
    change psi (Q.divPos ⟨(E34AllUpper.certTab.tw_p : Int), E34AllUpper.certTab.tw_q, _⟩
      (Q.ofNat (T / (E34AllUpper.certTab.S * E34AllUpper.certTab.N))) _) = zh
    congr 1
  have hph' : certPhase E34AllUpper.certHeader E34AllUpper.h_header n' π' = zh' := by
    unfold certPhase
    have hpos : 0 < rangeSum π' 0 n' / (E34AllUpper.certHeader.tab.S * E34AllUpper.certHeader.tab.N) := by
      change 0 < T' / (E34AllUpper.certTab.S * E34AllUpper.certTab.N); rw [hSN]; omega
    simp only [hpos, ↓reduceDIte]
    change psi (Q.divPos ⟨(E34AllUpper.certTab.tw_p : Int), E34AllUpper.certTab.tw_q, _⟩
      (Q.ofNat (T' / (E34AllUpper.certTab.S * E34AllUpper.certTab.N))) _) = zh'
    congr 1
  -- Split allUpperGpRe n' π' 1 = prefix(B1) + shifted(n + 1)
  have hgp : allUpperGpRe n π 1 = Q.sumRange (fun j => (zetaPhase zh T 1 (rangeSum π 0 j)).re) (n + 1) := by
    unfold allUpperGpRe certGpRe; rw [hph]
  have hgp' : allUpperGpRe n' π' 1 = Q.sumRange (fun k => (zetaPhase zh' T' 1 (rangeSum π' 0 k)).re) (B1 + (n + 1)) := by
    unfold allUpperGpRe certGpRe
    have he : n' + 1 = B1 + (n + 1) := by dsimp [n']; omega
    rw [hph', he]
  change Q.abs (allUpperGpRe n' π' 1 - allUpperGpRe n π 1) ≤q Q.ofNat (100 * (B1 + 1))
  rw [hgp', hgp]
  have hsp := Q.sumRange_split (fun k => (zetaPhase zh' T' 1 (rangeSum π' 0 k)).re) B1 (n + 1)
  let Pre := Q.sumRange (fun k => (zetaPhase zh' T' 1 (rangeSum π' 0 k)).re) B1
  let Shift := Q.sumRange (fun j => (zetaPhase zh' T' 1 (rangeSum π' 0 (B1 + j))).re) (n + 1)
  let Orig := Q.sumRange (fun j => (zetaPhase zh T 1 (rangeSum π 0 j)).re) (n + 1)
  have hsplit_sub : Q.sumRange (fun k => (zetaPhase zh' T' 1 (rangeSum π' 0 k)).re) (B1 + (n + 1)) - Orig ≈
      Pre + (Shift - Orig) := by
    have h1 := Q.sub_eq_sub hsp (Q.eq_refl Orig)
    have hgen : ∀ a b c : Q, (a + b) - c ≈ a + (b - c) := fun a b c => by
      simp only [Q.add_def, Q.sub_def, Q.add, Q.sub, Q.neg, Q.eq]; grind
    exact Q.eq_trans h1 (hgen _ _ _)
  -- Bound |Pre| ≤ B1
  have hPre_bd : Q.abs Pre ≤q Q.ofNat B1 := by
    have htri := Q.sumRange_abs_le (fun k => (zetaPhase zh' T' 1 (rangeSum π' 0 k)).re) B1
    have hbd : Q.sumRange (fun k => Q.abs (zetaPhase zh' T' 1 (rangeSum π' 0 k)).re) B1 ≤q Q.sumRange (fun _ => Q.one) B1 :=
      Q.sumRange_add_le _ _ B1 (fun k _ => unit_abs_re_le_one _ (normSq_zetaPhase zh' hu_zh' T' 1 _))
    exact Q.le_trans htri (Q.le_of_le_of_eq hbd (Q.eq_trans (Q.sumRange_const Q.one B1) (Q.mul_one _)))
  -- Bound |Shift - Orig| by pointwise split into phase-change (zh' → zh) + exponent-shift (m' → m)
  have ht_ge_t' : Q.zero ≤q t - t' := by
    dsimp only [t, t', tw_sub, Q.divPos, Q.invPos, Q.sub_def, Q.zero, Q.ofInt, Q.ofNat, Q.sub, Q.add, Q.neg, Q.mul, Q.le]
    have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
    have hB'n : ((B' : Int).toNat : Int) = (B' : Int) := Int.toNat_of_nonneg (by omega)
    rw [htwp, htwq]
    have hc1 : ((1000000000000000 * (B : Int).toNat : Nat) : Int) = 1000000000000000 * (B : Int) := by
      rw [Int.natCast_mul, hBn]; rfl
    have hc2 : ((1000000000000000 * (B' : Int).toNat : Nat) : Int) = 1000000000000000 * (B' : Int) := by
      rw [Int.natCast_mul, hB'n]; rfl
    rw [hc1, hc2]
    have hm : 3816632135 * (1000000000000000 * (B : Int)) ≤ 3816632135 * (1000000000000000 * (B' : Int)) :=
      Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left (by omega) (by decide)) (by decide)
    omega
  have ht'_nn : Q.zero ≤q t' := by
    dsimp only [t', tw_sub, Q.divPos, Q.invPos, Q.zero, Q.ofInt, Q.ofNat, Q.mul, Q.le]; rw [htwp]; omega
  -- Key integer inequalities: n^2 ≤ 4 * 262144 * B', (B' - B) * n ≤ 16 * (B1 + 1) * B', T ≤ 262200 * B
  have hn2_le_B' : n * n ≤ 4 * (262144 * B') := by
    have e : n * (n + 1) = n * n + n := Nat.mul_succ n n
    have h1 : 100000 * 100000 ≤ n * n := Nat.mul_le_mul hn100k hn100k
    omega
  have hBdiff_n : (B' - B) * n ≤ 16 * (B1 + 1) * B' := by
    have hTdiff : T' - T ≤ (B1 + 1) * n := by
      have : S0 ≤ n := by omega
      have : B1 * n + S0 ≤ B1 * n + n := by omega
      have e : (B1 + 1) * n = B1 * n + n := Nat.succ_mul B1 n
      omega
    have h1 : 262144 * (B' - B) ≤ 4 * (B1 + 1) * n := by
      have e1 : 262144 * (B' - B) = 262144 * B' - 262144 * B := Nat.mul_sub_left_distrib 262144 B' B
      have h262 : 262144 ≤ 3 * n := Nat.le_trans (by decide : 262144 ≤ 3 * 100000) (Nat.mul_le_mul_left 3 hn100k)
      have h3 : 4 * (B1 + 1) * n = (B1 + 1) * n + 3 * (B1 + 1) * n := by
        have : 4 * (B1 + 1) = (B1 + 1) + 3 * (B1 + 1) := by omega
        rw [this, Nat.add_mul]
      have h4 : 3 * n ≤ 3 * (B1 + 1) * n := by
        have : 3 ≤ 3 * (B1 + 1) := by omega
        exact Nat.mul_le_mul_right n this
      omega
    have hm1 := Nat.mul_le_mul_right n h1
    have hm2 := Nat.mul_le_mul_left (4 * (B1 + 1)) hn2_le_B'
    have eL : 262144 * (B' - B) * n = 262144 * ((B' - B) * n) := Nat.mul_assoc 262144 (B' - B) n
    have eM : 4 * (B1 + 1) * n * n = 4 * (B1 + 1) * (n * n) := Nat.mul_assoc (4 * (B1 + 1)) n n
    have eR : 4 * (B1 + 1) * (4 * (262144 * B')) = 262144 * (16 * (B1 + 1) * B') := by grind
    omega
  -- Pointwise bound on each j ≤ n
  have hpt : ∀ j, j < n + 1 →
      Q.abs ((zetaPhase zh' T' 1 (rangeSum π' 0 (B1 + j))).re - (zetaPhase zh T 1 (rangeSum π 0 j)).re) ≤q
        Q.ofNat (2 * T) * (t - t') + Q.ofNat (2 * ((B1 + 1) * n)) * t' := by
    intro j hj
    let m : Int := 2 * (rangeSum π 0 j : Int) - (T : Int)
    let m' : Int := 2 * (rangeSum π' 0 (B1 + j) : Int) - (T' : Int)
    have hm_eq : zetaPhase zh T 1 (rangeSum π 0 j) = zpow zh m := by
      unfold zetaPhase; dsimp [m]; rw [Int.one_mul]
    have hm'_eq : zetaPhase zh' T' 1 (rangeSum π' 0 (B1 + j)) = zpow zh' m' := by
      unfold zetaPhase; dsimp [m']; rw [Int.one_mul]
    rw [hm'_eq, hm_eq]
    have hsplit_re : (zpow zh' m').re - (zpow zh m).re ≈
        ((zpow zh' m' - zpow zh' m).re) + ((zpow zh' m - zpow zh m).re) := by
      simp only [QC.sub_def, QC.sub, Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
    have htri := Q.le_of_eq_of_le (Q.abs_eq_of_eq hsplit_re) (Q.abs_add_le _ _)
    -- Part A: |zpow zh' m' - zpow zh' m| ≤ 2 * (B1 + 1) * n * t'
    have hmdiff_le : (m' - m).natAbs ≤ (B1 + 1) * n := by
      have hr := rangeSum_padShiftPerm_from0 B1 π j
      have hd : m' - m = (S0 : Int) + 2 * ((B1 * j : Nat) : Int) - ((B1 * n : Nat) : Int) := by
        dsimp [m', m, S0, π']; rw [hr, hT'_eq]; dsimp [S0, π']; push_cast; omega
      have hbj_le : B1 * j ≤ B1 * n := Nat.mul_le_mul_left B1 (by omega)
      have hS0_le : S0 ≤ n := by omega
      have e : (B1 + 1) * n = B1 * n + n := Nat.succ_mul B1 n
      rw [hd]
      have hhi : (S0 : Int) + 2 * ((B1 * j : Nat) : Int) - ((B1 * n : Nat) : Int) ≤ (((B1 + 1) * n : Nat) : Int) := by
        rw [e]; push_cast; omega
      have hlo : -(((B1 + 1) * n : Nat) : Int) ≤ (S0 : Int) + 2 * ((B1 * j : Nat) : Int) - ((B1 * n : Nat) : Int) := by
        rw [e]; push_cast; omega
      omega
    have hA_re : Q.abs (zpow zh' m' - zpow zh' m).re ≤q Q.ofNat (2 * ((B1 + 1) * n)) * t' := by
      have hns := sec3_zpow_shift_normSq t' m' m
      have hnn : Q.zero ≤q Q.ofNat (2 * (m' - m).natAbs) * t' :=
        Q.le_of_eq_of_le (Q.mul_zero _).symm (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) ht'_nn)
      have h1 := qc_abs_re_le _ _ hnn hns
      exact Q.le_trans h1 (Q.mul_le_mul_of_nonneg_right ht'_nn (by simp only [Q.ofNat, Q.le]; omega))
    -- Part B: |zpow zh' m - zpow zh m| ≤ 2 * T * (t - t')
    have hm_abs : m.natAbs ≤ T := by
      have hmono : rangeSum π 0 j ≤ T := by
        dsimp [T]; have hsp := E34OE.rangeSum_add π 0 j (n - j); have he : j + (n - j) = n := by omega
        rw [he] at hsp; omega
      dsimp [m]; omega
    have hB_re : Q.abs (zpow zh' m - zpow zh m).re ≤q Q.ofNat (2 * T) * (t - t') := by
      have hns1 := sec3_zpow_diff_normSq zh' zh hu_zh' hu_zh m
      have hns2 : normSq (zh' - zh) ≤q Q.ofInt 4 * ((t - t') * (t - t')) := by
        have h1 := psi_diff_normSq t t'
        have hsq : (t' - t) * (t' - t) ≈ (t - t') * (t - t') := by
          simp only [Q.sub_def, Q.mul_def, Q.sub, Q.add, Q.neg, Q.mul, Q.eq]; grind
        exact Q.le_of_le_of_eq h1 (Q.mul_eq_mul (Q.eq_refl _) hsq)
      have hns3 : normSq (zpow zh' m - zpow zh m) ≤q (Q.ofNat (2 * T) * (t - t')) * (Q.ofNat (2 * T) * (t - t')) := by
        have hm2 : m.natAbs * m.natAbs ≤ T * T := Nat.mul_le_mul hm_abs hm_abs
        have h1 := Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega : Q.zero ≤q Q.ofNat (m.natAbs * m.natAbs)) hns2
        have h4nn : Q.zero ≤q Q.ofInt 4 * ((t - t') * (t - t')) :=
          Q.le_of_eq_of_le (Q.mul_zero _).symm (Q.mul_le_mul_of_nonneg_left (by decide : Q.zero ≤q Q.ofInt 4) (Q.sq_nonneg _))
        have h2 := Q.mul_le_mul_of_nonneg_right h4nn
          (by simp only [Q.ofNat, Q.le]; omega : Q.ofNat (m.natAbs * m.natAbs) ≤q Q.ofNat (T * T))
        have hmul := Q.le_trans hns1 (Q.le_trans h1 h2)
        have heq : Q.ofNat (T * T) * (Q.ofInt 4 * ((t - t') * (t - t'))) ≈
            (Q.ofNat (2 * T) * (t - t')) * (Q.ofNat (2 * T) * (t - t')) := by
          have hgen : ∀ (k : Nat) (x : Q), Q.ofNat (k * k) * (Q.ofInt 4 * (x * x)) ≈
              (Q.ofNat (2 * k) * x) * (Q.ofNat (2 * k) * x) := fun k x => by
            simp only [Q.mul_def, Q.ofNat, Q.ofInt, Q.mul, Q.eq, Int.natCast_mul]; grind
          exact hgen T (t - t')
        exact Q.le_of_le_of_eq hmul heq
      have hnn : Q.zero ≤q Q.ofNat (2 * T) * (t - t') :=
        Q.le_of_eq_of_le (Q.mul_zero _).symm (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega) ht_ge_t')
      exact qc_abs_re_le _ _ hnn hns3
    exact Q.le_trans htri (Q.le_of_le_of_eq (Q.add_le_add hA_re hB_re) (Q.add_comm _ _))
  -- Sum pointwise bound over n + 1 terms!
  have hSO_bd : Q.abs (Shift - Orig) ≤q Q.ofNat (n + 1) * (Q.ofNat (2 * T) * (t - t')) +
      Q.ofNat (n + 1) * (Q.ofNat (2 * ((B1 + 1) * n)) * t') := by
    have hsub := Q.sumRange_sub (fun j => (zetaPhase zh' T' 1 (rangeSum π' 0 (B1 + j))).re)
      (fun j => (zetaPhase zh T 1 (rangeSum π 0 j)).re) (n + 1)
    have htri := Q.sumRange_abs_le (fun j => (zetaPhase zh' T' 1 (rangeSum π' 0 (B1 + j))).re -
      (zetaPhase zh T 1 (rangeSum π 0 j)).re) (n + 1)
    have hsum := Q.le_of_le_of_eq (Q.sumRange_add_le _ _ (n + 1) hpt) (Q.sumRange_const _ (n + 1))
    have hdist : Q.ofNat (n + 1) * (Q.ofNat (2 * T) * (t - t') + Q.ofNat (2 * ((B1 + 1) * n)) * t') ≈
        Q.ofNat (n + 1) * (Q.ofNat (2 * T) * (t - t')) + Q.ofNat (n + 1) * (Q.ofNat (2 * ((B1 + 1) * n)) * t') := by
      have hgen : ∀ a b c : Q, a * (b + c) ≈ a * b + a * c := fun a b c => by
        simp only [Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; grind
      exact hgen _ _ _
    exact Q.le_trans (Q.le_of_eq_of_le (Q.abs_eq_of_eq hsub.symm) htri) (Q.le_of_le_of_eq hsum hdist)
  -- Numerical bound 1: (n + 1) * 2 * T * (t - t') ≤ 65 * (B1 + 1)
  have hNum1 : Q.ofNat (n + 1) * (Q.ofNat (2 * T) * (t - t')) ≤q Q.ofNat (65 * (B1 + 1)) := by
    dsimp only [t, t', tw_sub, Q.divPos, Q.invPos, Q.sub_def, Q.mul_def, Q.ofNat, Q.sub, Q.add, Q.neg, Q.mul, Q.le]
    have hBn : ((B : Int).toNat : Int) = (B : Int) := Int.toNat_of_nonneg (by omega)
    have hB'n : ((B' : Int).toNat : Int) = (B' : Int) := Int.toNat_of_nonneg (by omega)
    rw [htwp, htwq]
    have hc1 : ((1000000000000000 * (B : Int).toNat : Nat) : Int) = 1000000000000000 * (B : Int) := by
      rw [Int.natCast_mul, hBn]; rfl
    have hc2 : ((1000000000000000 * (B' : Int).toNat : Nat) : Int) = 1000000000000000 * (B' : Int) := by
      rw [Int.natCast_mul, hB'n]; rfl
    simp only [Int.natCast_mul, hc1, hc2, show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one, Int.one_mul]
    -- Numerator factor: (n + 1) * (2 * T) * (3816632135 * 10^15 * (B' - B))
    -- Denominator factor: 65 * (B1 + 1) * (10^15 * B) * (10^15 * B')
    have hT_ub : T ≤ 262200 * B := by omega
    have hBdiff_n1 : (B' - B) * (n + 1) ≤ 32 * (B1 + 1) * B' := by
      have h1 : n + 1 ≤ 2 * n := by omega
      have h2 := Nat.mul_le_mul_left (B' - B) h1
      have e1 : (B' - B) * (2 * n) = 2 * ((B' - B) * n) := by grind
      have e2 : 2 * (16 * (B1 + 1) * B') = 32 * (B1 + 1) * B' := by grind
      omega
    have hprod_nat : (n + 1) * (2 * T) * (B' - B) ≤ 2 * 262200 * 32 * (B1 + 1) * (B * B') := by
      have hm := Nat.mul_le_mul hT_ub hBdiff_n1
      have eL : (n + 1) * (2 * T) * (B' - B) = 2 * (T * ((B' - B) * (n + 1))) := by grind
      have eR : 2 * (262200 * B * (32 * (B1 + 1) * B')) = 2 * 262200 * 32 * (B1 + 1) * (B * B') := by grind
      omega
    have hprod_int := Int.ofNat_le.mpr hprod_nat
    simp only [Int.natCast_mul] at hprod_int
    have hBsub : ((B' - B : Nat) : Int) = (B' : Int) - (B : Int) := by omega
    rw [hBsub] at hprod_int
    have hcoeff : ((2 * 262200 * 32 : Nat) : Int) * 3816632135 ≤ 65 * 1000000000000000 := by decide
    have hBB'_nn : (0 : Int) ≤ (((B1 + 1 : Nat) : Int) * ((B : Int) * (B' : Int))) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
    have hstep1 := Int.mul_le_mul_of_nonneg_right hprod_int (by decide : (0 : Int) ≤ 3816632135 * 1000000000000000)
    have hstep2 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hcoeff hBB'_nn) (by decide : (0 : Int) ≤ 1000000000000000)
    grind
  -- Numerical bound 2: (n + 1) * 2 * ((B1 + 1) * n) * t' ≤ 34 * (B1 + 1)
  have hNum2 : Q.ofNat (n + 1) * (Q.ofNat (2 * ((B1 + 1) * n)) * t') ≤q Q.ofNat (34 * (B1 + 1)) := by
    dsimp only [t', tw_sub, Q.divPos, Q.invPos, Q.mul_def, Q.ofNat, Q.mul, Q.le]
    have hB'n : ((B' : Int).toNat : Int) = (B' : Int) := Int.toNat_of_nonneg (by omega)
    rw [htwp, htwq]
    have hc2 : ((1 * (1 * (1000000000000000 * (B' : Int).toNat)) : Nat) : Int) = 1000000000000000 * (B' : Int) := by
      rw [Nat.one_mul, Nat.one_mul, Int.natCast_mul, hB'n]; rfl
    rw [hc2]
    simp only [show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one]
    have hnn1 : (n + 1) * n ≤ 8 * 262144 * B' := by
      have h1 : n + 1 ≤ 2 * n := by omega
      have h2 := Nat.mul_le_mul_right n h1
      have e1 : 2 * n * n = 2 * (n * n) := Nat.mul_assoc 2 n n
      have e2 : 2 * (4 * (262144 * B')) = 8 * 262144 * B' := by grind
      omega
    have hprod_nat : (n + 1) * (2 * ((B1 + 1) * n)) ≤ 2 * (8 * 262144) * ((B1 + 1) * B') := by
      have hm := Nat.mul_le_mul_left (2 * (B1 + 1)) hnn1
      have eL : (n + 1) * (2 * ((B1 + 1) * n)) = 2 * (B1 + 1) * ((n + 1) * n) := by grind
      have eR : 2 * (B1 + 1) * (8 * 262144 * B') = 2 * (8 * 262144) * ((B1 + 1) * B') := by grind
      omega
    have hprod_int := Int.ofNat_le.mpr hprod_nat
    simp only [Int.natCast_mul] at hprod_int
    have hcoeff : ((2 * (8 * 262144) : Nat) : Int) * 3816632135 ≤ 34 * 1000000000000000 := by decide
    have hnn_b : (0 : Int) ≤ ((B1 + 1 : Nat) : Int) * (B' : Int) := Int.mul_nonneg (by omega) (by omega)
    have hstep1 := Int.mul_le_mul_of_nonneg_right hprod_int (by decide : (0 : Int) ≤ 3816632135)
    have hstep2 := Int.mul_le_mul_of_nonneg_left hcoeff hnn_b
    grind
  -- Combine Pre + (Shift - Orig): B1 + 65*(B1 + 1) + 34*(B1 + 1) ≤ 100*(B1 + 1)
  have htot := Q.le_trans (Q.le_of_eq_of_le (Q.abs_eq_of_eq hsplit_sub) (Q.abs_add_le Pre (Shift - Orig)))
    (Q.add_le_add hPre_bd (Q.le_trans hSO_bd (Q.add_le_add hNum1 hNum2)))
  have h100 : Q.ofNat B1 + (Q.ofNat (65 * (B1 + 1)) + Q.ofNat (34 * (B1 + 1))) ≤q Q.ofNat (100 * (B1 + 1)) := by
    simp only [Q.add_def, Q.ofNat, Q.add, Q.le]; push_cast; omega
  exact Q.le_trans htot h100

/-! ### Section 3D: Continuous Quadratic Joint `#34 + ODD ≤ 0.93677` & All-Affine `$A_{\mathrm{eff}} \le 2$` -/

private theorem affineDistinctCount_le_tri (A B n : Nat) (π : Nat → Nat) :
    2 * affineDistinctCount A B n π ≤ n * (n + 1) := by
  unfold affineDistinctCount distinctSumCount
  have hed : (allConsecSums n (affineSeq A B π)).eraseDups.length ≤ (allConsecSums n (affineSeq A B π)).length :=
    E34TwoAxis.nodup_length_le_of_subset _ _ (E34TwoAxis.eraseDups_nodup _)
      (fun x hx => (E34TwoAxis.mem_eraseDups_iff _ x).mp hx)
  have hlen : 2 * (allConsecSums n (affineSeq A B π)).length = n * (n + 1) := by
    unfold allConsecSums
    have hgen : ∀ (m : Nat) (f : Nat → Nat),
        2 * ((List.range m).flatMap (fun i => (List.range (m - i)).map (fun d => segSum f i (i + d)))).length = m * (m + 1) := by
      intro m f
      rw [List.length_flatMap]
      have hm : ((List.range m).map (fun i => ((List.range (m - i)).map (fun d => segSum f i (i + d))).length)) =
          (List.range m).map (fun i => m - i) := by
        congr 1; funext i; rw [List.length_map, List.length_range]
      rw [hm]
      have hsum : ∀ k, 2 * ((List.range k).map (fun i => k - i)).sum = k * (k + 1) := fun k => by
        induction k with
        | zero => rfl
        | succ r ihr =>
          have hshift : (List.range (r + 1)).map (fun i => r + 1 - i) =
              (r + 1) :: (List.range r).map (fun i => r - i) := by
            rw [List.range_succ_eq_map, List.map_cons, List.map_map]
            congr 1
            congr 1; funext x; dsimp; omega
          rw [hshift, List.sum_cons, Nat.mul_add]
          have e : (r + 1) * (r + 1 + 1) = r * (r + 1) + 2 * (r + 1) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add]; omega
          omega
      exact hsum m
    exact hgen n (affineSeq A B π)
  omega

private theorem sec3_complete_square_Q (P Q_c u v : Q) :
    P * Q_c * ((u + v) * (u + v)) ≤q (P + Q_c) * (P * (u * u) + Q_c * (v * v)) := by
  have hsq : Q.zero ≤q (P * u - Q_c * v) * (P * u - Q_c * v) := Q.sq_nonneg _
  have hid : (P * u - Q_c * v) * (P * u - Q_c * v) ≈
      (P + Q_c) * (P * (u * u) + Q_c * (v * v)) - P * Q_c * ((u + v) * (u + v)) := by
    simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.add, Q.sub, Q.neg, Q.mul, Q.eq]; grind
  exact sec3_q_le_of_sub_nonneg (Q.le_of_le_of_eq hsq hid)

/-- **All-Affine `$A_{\mathrm{eff}} \le 2$` Continuous Quadratic Joint Ceiling (`≤ 0.93677`):**
    For EVERY pair of shifts `B1, B2 : Nat`, there exists `C : Nat` such that for ALL `n : Nat`
    and ALL `π ∈ S_n`:
      `100000 * (S_{1, B1}(n, π) + S_{2, B2}(n, π)) ≤ 93677 * n² + C * n`.
    In particular `lim sup (S_{v + B1} + S_{2v + B2}) / n² ≤ 0.93677 < 15/16 = 0.9375`
    (**`14.6×` sharper** below `15/16` than `CNT-55 ✓`'s `0.93745`!). -/
theorem all_affine_le2_joint_093677 (B1 B2 : Nat) :
    ∃ C : Nat, ∀ (n : Nat) (π : Nat → Nat), IsPerm n π →
      100000 * (affineDistinctCount 1 B1 n π + affineDistinctCount 2 B2 n π) ≤
        93677 * (n * n) + C * n := by
  obtain ⟨N_all, C_all, hN_all_ge, hMaster⟩ := unifying_master_bound_with_shape_tax
  let K0 : Nat := 101 * (B1 + 1) + 5 * (B2 + 1) + 1
  let N_join : Nat := max N_all (max (100000 * (B1 + 2) * (B1 + 2))
    (max (100000 * (B2 + 2)) (50000 * K0)))
  let C_1 : Nat := C_all + C_all * B1 + 2 * B1 + B1 * B1 + 1
  let C_big : Nat := max (C_1 + B2 + 6) (N_join + 2)
  refine ⟨100000 * C_big, fun n π hp => ?_⟩
  by_cases hlt : n < N_join
  · have h1 := affineDistinctCount_le_tri 1 B1 n π
    have h2 := affineDistinctCount_le_tri 2 B2 n π
    have hsum : affineDistinctCount 1 B1 n π + affineDistinctCount 2 B2 n π ≤ C_big * n := by
      have hle1 : n + 1 ≤ C_big := by dsimp [C_big]; omega
      have hle2 : n * (n + 1) ≤ n * C_big := Nat.mul_le_mul_left n hle1
      have e : n * C_big = C_big * n := Nat.mul_comm n C_big
      omega
    have hm := Nat.mul_le_mul_left 100000 hsum
    have e : 100000 * (C_big * n) = 100000 * C_big * n := (Nat.mul_assoc 100000 C_big n).symm
    omega
  -- Large-n regime: n ≥ N_join
  have hn_join : N_join ≤ n := by omega
  have hn_all : N_all ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn_join
  have hn_B1 : max (N0_tab E34AllUpper.certTab) (100000 * (B1 + 2) * (B1 + 2)) ≤ n := by
    have h1 : N0_tab E34AllUpper.certTab ≤ n := Nat.le_trans hN_all_ge hn_all
    have h2 : 100000 * (B1 + 2) * (B1 + 2) ≤ n :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hn_join)
    exact Nat.max_le.mpr ⟨h1, h2⟩
  have hn_B2 : max (N0_tab E34AllUpper.certTab) (100000 * (B2 + 2)) ≤ n := by
    have h1 : N0_tab E34AllUpper.certTab ≤ n := Nat.le_trans hN_all_ge hn_all
    have h2 : 100000 * (B2 + 2) ≤ n :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hn_join))
    exact Nat.max_le.mpr ⟨h1, h2⟩
  have hn_K0 : 50000 * K0 ≤ n :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hn_join))
  have hn_pos : 1 ≤ n := by dsimp [K0] at hn_K0; omega
  -- Apply unifying_master_bound_with_shape_tax to (n + B1, padShiftPerm B1 π)
  let n' := n + B1
  let π' := padShiftPerm B1 π
  have hM' := hMaster n' π' (isPerm_padShiftPerm B1 n π hp) (by dsimp [n']; omega)
  have hsl_nn : Q.zero ≤q arithSlack n' π' (allUpperLambda n' π') :=
    Q.le_trans (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.ofNat, Q.mul_def, Q.mul, Q.le]; omega)
      (allUpper_holes_and_collisions_le_slack n' π' (isPerm_padShiftPerm B1 n π hp) (Nat.le_trans hN_all_ge (by dsimp [n']; omega)))
  have hS1_tax : Q.ofNat (affineDistinctCount 1 B1 n π) + mode1ShapeTax n' π' ≤q
      Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (C_1 * n) := by
    have hle1 : Q.ofNat (affineDistinctCount 1 B1 n π) ≤q Q.ofNat (distinctSumCount n' π') := by
      dsimp only [n', π']; have := affineDistinctCount_1_le_padShift B1 n π; simp only [Q.ofNat, Q.le]; omega
    have hdrop : Q.ofNat (affineDistinctCount 1 B1 n π) + mode1ShapeTax n' π' ≤q
        Q.ofNat (distinctSumCount n' π') + arithSlack n' π' (allUpperLambda n' π') + mode1ShapeTax n' π' := by
      have h1 : Q.ofNat (affineDistinctCount 1 B1 n π) ≤q
          Q.ofNat (distinctSumCount n' π') + arithSlack n' π' (allUpperLambda n' π') :=
        Q.le_trans hle1 (Q.le_of_eq_of_le (Q.add_zero _).symm (Q.add_le_add (Q.le_refl _) hsl_nn))
      exact Q.add_le_add h1 (Q.le_refl _)
    have hrhs : Q.ofNat (n' * n') * qOfScaled 4378500 SU SU_pos + Q.ofNat (C_all * n') ≤q
        Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (C_1 * n) := by
      have h1 : n' * n' ≤ n * n + (2 * B1 + B1 * B1) * n := by
        have e1 : n' * n' = n * n + 2 * B1 * n + B1 * B1 := by
          dsimp [n']; rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; grind
        have hsq : B1 * B1 ≤ (B1 * B1) * n := Nat.le_mul_of_pos_right _ hn_pos
        have e2 : (2 * B1 + B1 * B1) * n = 2 * B1 * n + B1 * B1 * n := Nat.add_mul (2 * B1) (B1 * B1) n
        omega
      have h2 : C_all * n' ≤ (C_all + C_all * B1) * n := by
        have e1 : C_all * n' = C_all * n + C_all * B1 := by dsimp [n']; rw [Nat.mul_add]
        have hcb : C_all * B1 ≤ (C_all * B1) * n := Nat.le_mul_of_pos_right _ hn_pos
        have e2 : (C_all + C_all * B1) * n = C_all * n + (C_all * B1) * n := Nat.add_mul C_all (C_all * B1) n
        omega
      simp only [qOfScaled, SU, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le]
      have h1i := Int.ofNat_le.mpr h1
      have h2i := Int.ofNat_le.mpr h2
      have hC1 : (C_all + C_all * B1) * n + (2 * B1 + B1 * B1) * n ≤ C_1 * n := by
        have e : (C_all + C_all * B1) * n + (2 * B1 + B1 * B1) * n = (C_all + C_all * B1 + (2 * B1 + B1 * B1)) * n :=
          (Nat.add_mul _ _ n).symm
        have hle : C_all + C_all * B1 + (2 * B1 + B1 * B1) ≤ C_1 := by dsimp [C_1]; omega
        rw [e]; exact Nat.mul_le_mul_right n hle
      have hC1i := Int.ofNat_le.mpr hC1
      simp only [Int.natCast_add, Int.natCast_mul] at h1i h2i hC1i
      omega
    exact Q.le_trans (Q.le_trans hdrop hM') hrhs
  -- Trivial 1/2 bound on S_{2,B2}
  have hS2_triv : Q.ofNat (affineDistinctCount 2 B2 n π) ≤q Q.ofNat (n * n) * qOfScaled 1 2 (by decide) + Q.ofNat n := by
    have ht := affineDistinctCount_le_tri 2 B2 n π
    have e : n * (n + 1) = n * n + n := Nat.mul_succ n n
    simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le]
    have hle : 2 * affineDistinctCount 2 B2 n π ≤ n * n + 2 * n := by omega
    have hi := Int.ofNat_le.mpr hle
    simp only [Int.natCast_add, Int.natCast_mul] at hi
    omega
  -- Mode-1 closeness between π' and π
  have hclose := padShiftPerm_gpRe_close B1 n π hp hn_B1
  have ⟨hclose_lo, hclose_hi⟩ := Q.abs_le_iff.mp hclose
  let G := allUpperGpRe n π 1
  let G' := allUpperGpRe n' π' 1
  let a_c := qOfScaled 257504 1000000 (by decide)
  let lo_c := qOfScaled 182200 1000000 (by decide)
  let m1_c := qOfScaled 425 1000 (by decide)
  let P_c := qOfScaled 58923 200000 (by decide)
  let Q_c := qOfScaled 137 2000 (by decide)
  -- Helper: G' - a_c * n' ≥ G - a_c * n - K0
  have hG'_ge_sub : G - Q.ofNat n * a_c - Q.ofNat K0 ≤q G' - Q.ofNat n' * a_c := by
    have h1 : G - Q.ofNat (100 * (B1 + 1)) ≤q G' := by
      have h := Q.add_le_add hclose_lo (Q.le_refl G)
      have hL : -Q.ofNat (100 * (B1 + 1)) + G ≈ G - Q.ofNat (100 * (B1 + 1)) := by
        simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
      have hR : (G' - G) + G ≈ G' := by simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
      exact Q.le_of_eq_of_le hL.symm (Q.le_of_le_of_eq h hR)
    have h2 : Q.ofNat n' * a_c ≤q Q.ofNat n * a_c + Q.ofNat (B1 + 1) := by
      dsimp only [n', a_c, qOfScaled]; simp only [Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le, Int.natCast_add]; omega
    have h3 := Q.sub_le_sub h1 h2
    have h4 : G - Q.ofNat n * a_c - Q.ofNat K0 ≤q (G - Q.ofNat (100 * (B1 + 1))) - (Q.ofNat n * a_c + Q.ofNat (B1 + 1)) := by
      have hK : Q.ofNat (100 * (B1 + 1)) + Q.ofNat (B1 + 1) ≤q Q.ofNat K0 := by
        dsimp only [K0]; simp only [Q.add_def, Q.ofNat, Q.add, Q.le, Int.natCast_add, Int.natCast_mul]; omega
      have hre : (G - Q.ofNat (100 * (B1 + 1))) - (Q.ofNat n * a_c + Q.ofNat (B1 + 1)) ≈
          (G - Q.ofNat n * a_c) - (Q.ofNat (100 * (B1 + 1)) + Q.ofNat (B1 + 1)) := by
        have hgen : ∀ x y z w : Q, (x - y) - (z + w) ≈ (x - z) - (y + w) := fun x y z w => by
          simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
        exact hgen _ _ _ _
      exact Q.le_of_le_of_eq (Q.sub_le_sub (Q.le_refl _) hK) hre.symm
    exact Q.le_trans h4 h3
  -- Helper: if 0 ≤ w ≤ G' - a_c * n', then P_c * w^2 ≤ mode1ShapeTax n' π'
  have htax_hi_lb : ∀ w : Q, Q.zero ≤q w → w ≤q G' - Q.ofNat n' * a_c →
      P_c * (w * w) ≤q mode1ShapeTax n' π' := by
    intro w hw hwg
    have hge_hi : Q.ofNat n' * a_c ≤q G' := sec3_q_le_of_sub_nonneg (Q.le_trans hw hwg)
    have hdist_eq : mode1BoxDist n' π' = G' - Q.ofNat n' * a_c := by
      dsimp only [mode1BoxDist]
      change (if Q.ofNat n' * a_c ≤q G' then G' - Q.ofNat n' * a_c else _) = G' - Q.ofNat n' * a_c
      simp only [hge_hi, ↓reduceIte]
    unfold mode1ShapeTax; rw [hdist_eq]
    exact Q.mul_le_mul_of_nonneg_left (by simp only [P_c, qOfScaled, Q.zero, Q.ofInt, Q.le]; decide)
      (sec3_q_sq_le_sq_of_nonneg hw hwg)
  -- Helper: finish from Q-bound Q.ofNat (S1 + S2) ≤ n^2 * (93677/100000) + C_big * n
  have hfinish : Q.ofNat (affineDistinctCount 1 B1 n π) + Q.ofNat (affineDistinctCount 2 B2 n π) ≤q
      Q.ofNat (n * n) * qOfScaled 93677 100000 (by decide) + Q.ofNat (C_big * n) →
      100000 * (affineDistinctCount 1 B1 n π + affineDistinctCount 2 B2 n π) ≤ 93677 * (n * n) + 100000 * C_big * n := by
    intro hq
    simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le] at hq
    have hnat : ((100000 * (affineDistinctCount 1 B1 n π + affineDistinctCount 2 B2 n π) : Nat) : Int) ≤
        ((93677 * (n * n) + 100000 * C_big * n : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul] at hq ⊢
      rw [Int.mul_assoc ((100000 : Nat) : Int)]
      omega
    exact Int.ofNat_le.mp hnat
  apply hfinish
  have hC_lin : Q.ofNat (C_1 * n) + Q.ofNat ((B2 + 5) * n) ≤q Q.ofNat (C_big * n) := by
    have hle : C_1 + (B2 + 5) ≤ C_big := by dsimp [C_big]; omega
    have hm := Nat.mul_le_mul_right n hle
    have e : (C_1 + (B2 + 5)) * n = C_1 * n + (B2 + 5) * n := Nat.add_mul C_1 (B2 + 5) n
    have hmi := Int.ofNat_le.mpr (e ▸ hm)
    simp only [Int.natCast_add] at hmi
    simp only [Q.add_def, Q.ofNat, Q.add, Q.le]; omega
  have hC_lin1 : Q.ofNat (C_1 * n) + Q.ofNat n ≤q Q.ofNat (C_big * n) := by
    have hle : C_1 + 1 ≤ C_big := by dsimp [C_big]; omega
    have hm := Nat.mul_le_mul_right n hle
    have e : (C_1 + 1) * n = C_1 * n + n := Nat.succ_mul C_1 n
    have hmi := Int.ofNat_le.mpr (e ▸ hm)
    simp only [Int.natCast_add] at hmi
    simp only [Q.add_def, Q.ofNat, Q.add, Q.le]; omega
  -- Case split on G!
  rcases Q.le_total G Q.zero with hG_le0 | hG_ge0
  · -- Case 1: G ≤ 0 → mode1ShapeTax ≥ P_c * (0.182 n)^2, S2 ≤ 0.5 n^2 + n
    have hG'_ub : G' ≤q Q.ofNat K0 := by
      have h1 := Q.add_le_add hclose_hi hG_le0
      have hL : (G' - G) + G ≈ G' := by simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
      have hR : Q.ofNat (100 * (B1 + 1)) + Q.zero ≤q Q.ofNat K0 := by
        dsimp only [K0]; simp only [Q.add_def, Q.ofNat, Q.zero, Q.ofInt, Q.add, Q.le, Int.natCast_add, Int.natCast_mul]; omega
      exact Q.le_trans (Q.le_of_eq_of_le hL.symm h1) hR
    have hlo_ge : Q.ofNat n * qOfScaled 182 1000 (by decide) ≤q Q.ofNat n' * lo_c - G' := by
      have h1 : Q.ofNat n * lo_c ≤q Q.ofNat n' * lo_c := by
        dsimp only [n', lo_c, qOfScaled]; simp only [Q.mul_def, Q.ofNat, Q.mul, Q.le, Int.natCast_add]; omega
      have h2 := Q.sub_le_sub h1 hG'_ub
      have h3 : Q.ofNat n * qOfScaled 182 1000 (by decide) ≤q Q.ofNat n * lo_c - Q.ofNat K0 := by
        dsimp only [lo_c, qOfScaled]; simp only [Q.sub_def, Q.mul_def, Q.ofNat, Q.sub, Q.add, Q.neg, Q.mul, Q.le]; omega
      exact Q.le_trans h3 h2
    have hdist_ge : Q.ofNat n * qOfScaled 182 1000 (by decide) ≤q mode1BoxDist n' π' := by
      have hle_lo : G' ≤q Q.ofNat n' * lo_c :=
        sec3_q_le_of_sub_nonneg (Q.le_trans (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.ofNat, Q.mul_def, Q.mul, Q.le]; omega) hlo_ge)
      have hnot_hi : ¬ (Q.ofNat n' * a_c ≤q G') := by
        intro hhi
        have hlt : Q.ofNat n' * lo_c <q Q.ofNat n' * a_c := by
          dsimp only [lo_c, a_c, qOfScaled]; simp only [Q.mul_def, Q.ofNat, Q.mul, Q.lt]; omega
        have := Q.le_trans hhi hle_lo
        simp only [Q.le, Q.lt] at hlt this; omega
      have hdeq : mode1BoxDist n' π' = Q.ofNat n' * lo_c - G' := by
        dsimp only [mode1BoxDist]
        change (if Q.ofNat n' * a_c ≤q G' then G' - Q.ofNat n' * a_c
          else if G' ≤q Q.ofNat n' * lo_c then Q.ofNat n' * lo_c - G' else Q.zero) = Q.ofNat n' * lo_c - G'
        simp only [hnot_hi, hle_lo, ↓reduceIte]
      rw [hdeq]; exact hlo_ge
    have htax : P_c * ((Q.ofNat n * qOfScaled 182 1000 (by decide)) * (Q.ofNat n * qOfScaled 182 1000 (by decide))) ≤q mode1ShapeTax n' π' := by
      unfold mode1ShapeTax
      exact Q.mul_le_mul_of_nonneg_left (by simp only [P_c, qOfScaled, Q.zero, Q.ofInt, Q.le]; decide)
        (sec3_q_sq_le_sq_of_nonneg (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.ofNat, Q.mul_def, Q.mul, Q.le]; omega) hdist_ge)
    have hS1_only : Q.ofNat (affineDistinctCount 1 B1 n π) +
        P_c * ((Q.ofNat n * qOfScaled 182 1000 (by decide)) * (Q.ofNat n * qOfScaled 182 1000 (by decide))) ≤q
        Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (C_1 * n) :=
      Q.le_trans (Q.add_le_add (Q.le_refl _) htax) hS1_tax
    have hadd := Q.add_le_add hS1_only hS2_triv
    have hnum : ∀ (s1 s2 : Q),
        (s1 + P_c * ((Q.ofNat n * qOfScaled 182 1000 (by decide)) * (Q.ofNat n * qOfScaled 182 1000 (by decide)))) + s2 ≤q
        (Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (C_1 * n)) + (Q.ofNat (n * n) * qOfScaled 1 2 (by decide) + Q.ofNat n) →
        s1 + s2 ≤q Q.ofNat (n * n) * qOfScaled 93677 100000 (by decide) + Q.ofNat (C_big * n) := by
      intro s1 s2 h
      have hcoef : Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (n * n) * qOfScaled 1 2 (by decide) -
          P_c * ((Q.ofNat n * qOfScaled 182 1000 (by decide)) * (Q.ofNat n * qOfScaled 182 1000 (by decide))) ≤q
          Q.ofNat (n * n) * qOfScaled 93677 100000 (by decide) := by
        have hn2_nn : (0 : Int) ≤ (n : Int) * (n : Int) := Int.mul_nonneg (by omega) (by omega)
        dsimp only [P_c, qOfScaled, SU]
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.ofNat, Q.add, Q.sub, Q.neg, Q.mul, Q.le, Int.natCast_mul]
        have hm := Int.mul_le_mul_of_nonneg_left (by decide : (4378500 : Int) * 2 * 200000 * 1000000 + 1 * 10000000 * 200000 * 1000000 - 58923 * 182 * 182 * 2 * 10000000 ≤ 93677 * 200 * 200000 * 1000000) hn2_nn
        grind
      have hsub := Q.sub_le_sub h (Q.le_refl (P_c * ((Q.ofNat n * qOfScaled 182 1000 (by decide)) * (Q.ofNat n * qOfScaled 182 1000 (by decide)))))
      have hL : ∀ a b c : Q, (a + b) + c - b ≈ a + c := fun a b c => by
        simp only [Q.add_def, Q.sub_def, Q.add, Q.sub, Q.neg, Q.eq]; grind
      have hR : ∀ a b c d e : Q, (a + b) + (c + d) - e ≈ (a + c - e) + (b + d) := fun a b c d e => by
        simp only [Q.add_def, Q.sub_def, Q.add, Q.sub, Q.neg, Q.eq]; grind
      exact Q.le_trans (Q.le_of_eq_of_le (hL _ _ _).symm (Q.le_of_le_of_eq hsub (hR _ _ _ _ _))) (Q.add_le_add hcoef hC_lin1)
    exact hnum _ _ hadd
  -- Now 0 ≤ G! Split on G + 5*(B2 + 1) ≤ m1_c * n
  rcases Q.le_total (G + Q.ofNat (5 * (B2 + 1))) (Q.ofNat n * m1_c) with hG_lo_m1 | hG_hi_m1
  · -- Subcase A: 0 ≤ G and G + 5*(B2 + 1) ≤ m1_c * n → affine2B_fejer_quadratic_ceiling applies!
    have hS2_q := affine2B_fejer_quadratic_ceiling B2 n π hp hn_B2 hG_ge0 hG_lo_m1
    let v := Q.ofNat n * m1_c - G - Q.ofNat (5 * (B2 + 1))
    -- Split on G ≤ a_c * n + K0 vs a_c * n + K0 ≤ G
    rcases Q.le_total G (Q.ofNat n * a_c + Q.ofNat K0) with hG_flat | hG_curv
    · -- Case 2: 0 ≤ G ≤ a_c * n + K0 → v ≥ (16745/100000) * n
      have hv_lb : Q.ofNat n * qOfScaled 16745 100000 (by decide) ≤q v := by
        have h1 : Q.ofNat n * m1_c - (Q.ofNat n * a_c + Q.ofNat K0) - Q.ofNat (5 * (B2 + 1)) ≤q v :=
          Q.sub_le_sub (Q.sub_le_sub (Q.le_refl _) hG_flat) (Q.le_refl _)
        have h2 : Q.ofNat n * qOfScaled 16745 100000 (by decide) ≤q
            Q.ofNat n * m1_c - (Q.ofNat n * a_c + Q.ofNat K0) - Q.ofNat (5 * (B2 + 1)) := by
          have h5 : 5 * (B2 + 1) ≤ K0 := by dsimp [K0]; omega
          dsimp only [m1_c, a_c, qOfScaled]
          simp only [Q.sub_def, Q.add_def, Q.mul_def, Q.ofNat, Q.sub, Q.add, Q.neg, Q.mul, Q.le]; omega
        exact Q.le_trans h2 h1
      have hS1_only : Q.ofNat (affineDistinctCount 1 B1 n π) ≤q Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (C_1 * n) :=
        Q.le_trans (Q.le_of_eq_of_le (Q.add_zero _).symm (Q.add_le_add (Q.le_refl _) (mode1ShapeTax_nonneg n' π'))) hS1_tax
      have hv2_lb : Q_c * ((Q.ofNat n * qOfScaled 16745 100000 (by decide)) * (Q.ofNat n * qOfScaled 16745 100000 (by decide))) ≤q Q_c * (v * v) :=
        Q.mul_le_mul_of_nonneg_left (by simp only [Q_c, qOfScaled, Q.zero, Q.ofInt, Q.le]; decide)
          (sec3_q_sq_le_sq_of_nonneg (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.ofNat, Q.mul_def, Q.mul, Q.le]; omega) hv_lb)
      have hS2_v : Q.ofNat (affineDistinctCount 2 B2 n π) +
          Q_c * ((Q.ofNat n * qOfScaled 16745 100000 (by decide)) * (Q.ofNat n * qOfScaled 16745 100000 (by decide))) ≤q
          Q.ofNat (n * n) * qOfScaled 1057 2112 (by decide) + Q.ofNat ((B2 + 5) * n) :=
        Q.le_trans (Q.add_le_add (Q.le_refl _) hv2_lb) hS2_q
      have hadd := Q.add_le_add hS1_only hS2_v
      have hcoef : Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (n * n) * qOfScaled 1057 2112 (by decide) -
          Q_c * ((Q.ofNat n * qOfScaled 16745 100000 (by decide)) * (Q.ofNat n * qOfScaled 16745 100000 (by decide))) ≤q
          Q.ofNat (n * n) * qOfScaled 93677 100000 (by decide) := by
        have hn2_nn : (0 : Int) ≤ (n : Int) * (n : Int) := Int.mul_nonneg (by omega) (by omega)
        dsimp only [Q_c, qOfScaled, SU]
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.ofNat, Q.add, Q.sub, Q.neg, Q.mul, Q.le, Int.natCast_mul]
        have hm := Int.mul_le_mul_of_nonneg_left (by decide :
          (4378500 : Int) * 2112 * 2000 * 10000000000 + 1057 * 10000000 * 2000 * 10000000000 -
          137 * 16745 * 16745 * 10000000 * 2112 ≤ 93677 * 100 * 2112 * 2000 * 10000000000) hn2_nn
        grind
      have hsub := Q.sub_le_sub hadd (Q.le_refl (Q_c * ((Q.ofNat n * qOfScaled 16745 100000 (by decide)) * (Q.ofNat n * qOfScaled 16745 100000 (by decide)))))
      have hL : ∀ a b c : Q, a + (b + c) - c ≈ a + b := fun a b c => by
        simp only [Q.add_def, Q.sub_def, Q.add, Q.sub, Q.neg, Q.eq]; grind
      have hR : ∀ a b c d e : Q, (a + b) + (c + d) - e ≈ (a + c - e) + (b + d) := fun a b c d e => by
        simp only [Q.add_def, Q.sub_def, Q.add, Q.sub, Q.neg, Q.eq]; grind
      exact Q.le_trans (Q.le_of_eq_of_le (hL _ _ _).symm (Q.le_of_le_of_eq hsub (hR _ _ _ _ _))) (Q.add_le_add hcoef hC_lin)
    · -- Case 3: a_c * n + K0 ≤ G and G + 5*(B2 + 1) ≤ m1_c * n → COMPLETE THE SQUARE!
      let u := G - Q.ofNat n * a_c - Q.ofNat K0
      have hu_nn : Q.zero ≤q u := by
        have h1 : Q.zero ≤q G - (Q.ofNat n * a_c + Q.ofNat K0) :=
          Q.le_of_eq_of_le (Q.sub_self _).symm (Q.sub_le_sub hG_curv (Q.le_refl _))
        have h2 : G - (Q.ofNat n * a_c + Q.ofNat K0) ≈ u := by
          dsimp only [u]; simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
        exact Q.le_of_le_of_eq h1 h2
      have htax_u : P_c * (u * u) ≤q mode1ShapeTax n' π' := htax_hi_lb u hu_nn hG'_ge_sub
      have hS1_u : Q.ofNat (affineDistinctCount 1 B1 n π) + P_c * (u * u) ≤q
          Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (C_1 * n) :=
        Q.le_trans (Q.add_le_add (Q.le_refl _) htax_u) hS1_tax
      have huv_lb : Q.ofNat n * qOfScaled 16745 100000 (by decide) ≤q u + v := by
        have hid : u + v ≈ Q.ofNat n * m1_c - Q.ofNat n * a_c - Q.ofNat K0 - Q.ofNat (5 * (B2 + 1)) := by
          dsimp only [u, v]; simp only [Q.sub_def, Q.add_def, Q.sub, Q.add, Q.neg, Q.eq]; grind
        have hnum : Q.ofNat n * qOfScaled 16745 100000 (by decide) ≤q
            Q.ofNat n * m1_c - Q.ofNat n * a_c - Q.ofNat K0 - Q.ofNat (5 * (B2 + 1)) := by
          have h5 : 5 * (B2 + 1) ≤ K0 := by dsimp [K0]; omega
          dsimp only [m1_c, a_c, qOfScaled]
          simp only [Q.sub_def, Q.mul_def, Q.ofNat, Q.sub, Q.add, Q.neg, Q.mul, Q.le]; omega
        exact Q.le_of_le_of_eq hnum hid.symm
      have hcs_sq := sec3_complete_square_Q P_c Q_c u v
      have huv2_lb : P_c * Q_c * ((Q.ofNat n * qOfScaled 16745 100000 (by decide)) * (Q.ofNat n * qOfScaled 16745 100000 (by decide))) ≤q
          (P_c + Q_c) * (P_c * (u * u) + Q_c * (v * v)) :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_left (by simp only [P_c, Q_c, qOfScaled, Q.zero, Q.ofInt, Q.mul_def, Q.mul, Q.le]; decide)
          (sec3_q_sq_le_sq_of_nonneg (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.ofNat, Q.mul_def, Q.mul, Q.le]; omega) huv_lb)) hcs_sq
      have hPQ_pos : 0 < (P_c + Q_c).p := by simp only [P_c, Q_c, qOfScaled, Q.add_def, Q.add]; decide
      have hPQ_nn : Q.zero ≤q P_c + Q_c := by rw [Q.nonneg_iff]; omega
      have hadd := Q.add_le_add hS1_u hS2_q
      have hadd_re : (Q.ofNat (affineDistinctCount 1 B1 n π) + Q.ofNat (affineDistinctCount 2 B2 n π)) +
          (P_c * (u * u) + Q_c * (v * v)) ≤q
          (Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (n * n) * qOfScaled 1057 2112 (by decide)) +
          Q.ofNat (C_big * n) := by
        have hL : ∀ a b c d : Q, (a + b) + (c + d) ≈ (a + c) + (b + d) := fun a b c d => by
          simp only [Q.add_def, Q.add, Q.eq]; grind
        exact Q.le_trans (Q.le_of_eq_of_le (hL _ _ _ _).symm (Q.le_of_le_of_eq hadd (hL _ _ _ _)))
          (Q.add_le_add (Q.le_refl _) hC_lin)
      have hmul := Q.mul_le_mul_of_nonneg_left hPQ_nn hadd_re
      have hdist : ∀ k a b : Q, k * (a + b) ≈ k * a + k * b := fun k a b => by
        simp only [Q.add_def, Q.mul_def, Q.add, Q.mul, Q.eq]; grind
      have hmul2 : (P_c + Q_c) * (Q.ofNat (affineDistinctCount 1 B1 n π) + Q.ofNat (affineDistinctCount 2 B2 n π)) +
          P_c * Q_c * ((Q.ofNat n * qOfScaled 16745 100000 (by decide)) * (Q.ofNat n * qOfScaled 16745 100000 (by decide))) ≤q
          (P_c + Q_c) * (Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (n * n) * qOfScaled 1057 2112 (by decide)) +
          (P_c + Q_c) * Q.ofNat (C_big * n) :=
        Q.le_trans (Q.add_le_add (Q.le_refl _) huv2_lb)
          (Q.le_of_eq_of_le (hdist _ _ _).symm (Q.le_of_le_of_eq hmul (hdist _ _ _)))
      have hcoef : (P_c + Q_c) * (Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (n * n) * qOfScaled 1057 2112 (by decide)) -
          P_c * Q_c * ((Q.ofNat n * qOfScaled 16745 100000 (by decide)) * (Q.ofNat n * qOfScaled 16745 100000 (by decide))) ≤q
          (P_c + Q_c) * (Q.ofNat (n * n) * qOfScaled 93677 100000 (by decide)) := by
        have hn2_nn : (0 : Int) ≤ (n : Int) * (n : Int) := Int.mul_nonneg (by omega) (by omega)
        have hPQ_eq : P_c + Q_c ≈ qOfScaled 72623 200000 (by decide) := by
          simp only [P_c, Q_c, qOfScaled, Q.add_def, Q.add, Q.eq]; decide
        have hPQ_mul : P_c * Q_c ≈ qOfScaled 8072451 400000000 (by decide) := by
          simp only [P_c, Q_c, qOfScaled, Q.mul_def, Q.mul, Q.eq]; decide
        have hL_eq : (P_c + Q_c) * (Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (n * n) * qOfScaled 1057 2112 (by decide)) -
            P_c * Q_c * ((Q.ofNat n * qOfScaled 16745 100000 (by decide)) * (Q.ofNat n * qOfScaled 16745 100000 (by decide))) ≈
            qOfScaled 72623 200000 (by decide) * (Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (n * n) * qOfScaled 1057 2112 (by decide)) -
            qOfScaled 8072451 400000000 (by decide) * ((Q.ofNat n * qOfScaled 16745 100000 (by decide)) * (Q.ofNat n * qOfScaled 16745 100000 (by decide))) :=
          Q.sub_eq_sub (Q.mul_eq_mul hPQ_eq (Q.eq_refl _)) (Q.mul_eq_mul hPQ_mul (Q.eq_refl _))
        have hR_eq : qOfScaled 72623 200000 (by decide) * (Q.ofNat (n * n) * qOfScaled 93677 100000 (by decide)) ≈
            (P_c + Q_c) * (Q.ofNat (n * n) * qOfScaled 93677 100000 (by decide)) :=
          Q.mul_eq_mul hPQ_eq.symm (Q.eq_refl _)
        refine Q.le_of_eq_of_le hL_eq (Q.le_of_le_of_eq ?_ hR_eq)
        dsimp only [qOfScaled, SU]
        simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.ofNat, Q.add, Q.sub, Q.neg, Q.mul, Q.le, Int.natCast_mul]
        have hm := Int.mul_le_mul_of_nonneg_left (by decide :
          (72623 : Int) * (4378500 * 2112 + 1057 * 10000000) * 2000 * 10000000000 -
          8072451 * 16745 * 16745 * 10000000 * 2112 ≤
          72623 * 93677 * 100 * 2112 * 2000 * 10000000000) hn2_nn
        grind
      have hsub := Q.sub_le_sub hmul2 (Q.le_refl (P_c * Q_c * ((Q.ofNat n * qOfScaled 16745 100000 (by decide)) * (Q.ofNat n * qOfScaled 16745 100000 (by decide)))))
      have hL : ∀ a b : Q, (a + b) - b ≈ a := fun a b => by simp only [Q.add_def, Q.sub_def, Q.add, Q.sub, Q.neg, Q.eq]; grind
      have hR : ∀ a b c : Q, (a + b) - c ≈ (a - c) + b := fun a b c => by simp only [Q.add_def, Q.sub_def, Q.add, Q.sub, Q.neg, Q.eq]; grind
      have hfin := Q.le_trans (Q.le_of_eq_of_le (hL _ _).symm (Q.le_of_le_of_eq hsub (hR _ _ _)))
        (Q.le_of_le_of_eq (Q.add_le_add hcoef (Q.le_refl _)) (hdist _ _ _).symm)
      exact sec3_q_mul_cancel_left hPQ_pos hfin
  · -- Case 4: m1_c * n ≤ G + 5*(B2 + 1) → mode1ShapeTax ≥ P_c * (0.16745 n)^2, S2 ≤ 0.5 n^2 + n
    have hw_le : Q.ofNat n * qOfScaled 16745 100000 (by decide) ≤q G' - Q.ofNat n' * a_c := by
      have hG_lb : Q.ofNat n * m1_c - Q.ofNat (5 * (B2 + 1)) ≤q G := by
        have h := Q.sub_le_sub hG_hi_m1 (Q.le_refl (Q.ofNat (5 * (B2 + 1))))
        have hR : G + Q.ofNat (5 * (B2 + 1)) - Q.ofNat (5 * (B2 + 1)) ≈ G := by
          simp only [Q.add_def, Q.sub_def, Q.add, Q.sub, Q.neg, Q.eq]; grind
        exact Q.le_of_le_of_eq h hR
      have h1 : Q.ofNat n * m1_c - Q.ofNat (5 * (B2 + 1)) - Q.ofNat n * a_c - Q.ofNat K0 ≤q G' - Q.ofNat n' * a_c :=
        Q.le_trans (Q.sub_le_sub (Q.sub_le_sub hG_lb (Q.le_refl _)) (Q.le_refl _)) hG'_ge_sub
      have h2 : Q.ofNat n * qOfScaled 16745 100000 (by decide) ≤q
          Q.ofNat n * m1_c - Q.ofNat (5 * (B2 + 1)) - Q.ofNat n * a_c - Q.ofNat K0 := by
        have h5 : 5 * (B2 + 1) ≤ K0 := by dsimp [K0]; omega
        dsimp only [m1_c, a_c, qOfScaled]
        simp only [Q.sub_def, Q.mul_def, Q.ofNat, Q.sub, Q.add, Q.neg, Q.mul, Q.le]; omega
      exact Q.le_trans h2 h1
    have htax := htax_hi_lb (Q.ofNat n * qOfScaled 16745 100000 (by decide))
      (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.ofNat, Q.mul_def, Q.mul, Q.le]; omega) hw_le
    have hS1_only : Q.ofNat (affineDistinctCount 1 B1 n π) +
        P_c * ((Q.ofNat n * qOfScaled 16745 100000 (by decide)) * (Q.ofNat n * qOfScaled 16745 100000 (by decide))) ≤q
        Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (C_1 * n) :=
      Q.le_trans (Q.add_le_add (Q.le_refl _) htax) hS1_tax
    have hadd := Q.add_le_add hS1_only hS2_triv
    have hcoef : Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (n * n) * qOfScaled 1 2 (by decide) -
        P_c * ((Q.ofNat n * qOfScaled 16745 100000 (by decide)) * (Q.ofNat n * qOfScaled 16745 100000 (by decide))) ≤q
        Q.ofNat (n * n) * qOfScaled 93677 100000 (by decide) := by
      have hn2_nn : (0 : Int) ≤ (n : Int) * (n : Int) := Int.mul_nonneg (by omega) (by omega)
      dsimp only [P_c, qOfScaled, SU]
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.ofNat, Q.add, Q.sub, Q.neg, Q.mul, Q.le, Int.natCast_mul]
      have hm := Int.mul_le_mul_of_nonneg_left (by decide :
        (4378500 : Int) * 2 * 200000 * 10000000000 + 1 * 10000000 * 200000 * 10000000000 -
        58923 * 16745 * 16745 * 2 * 10000000 ≤ 93677 * 200 * 200000 * 10000000000) hn2_nn
      grind
    have hsub := Q.sub_le_sub hadd (Q.le_refl (P_c * ((Q.ofNat n * qOfScaled 16745 100000 (by decide)) * (Q.ofNat n * qOfScaled 16745 100000 (by decide)))))
    have hL : ∀ a b c : Q, (a + b) + c - b ≈ a + c := fun a b c => by
      simp only [Q.add_def, Q.sub_def, Q.add, Q.sub, Q.neg, Q.eq]; grind
    have hR : ∀ a b c d e : Q, (a + b) + (c + d) - e ≈ (a + c - e) + (b + d) := fun a b c d e => by
      simp only [Q.add_def, Q.sub_def, Q.add, Q.sub, Q.neg, Q.eq]; grind
    exact Q.le_trans (Q.le_of_eq_of_le (hL _ _ _).symm (Q.le_of_le_of_eq hsub (hR _ _ _ _ _))) (Q.add_le_add hcoef hC_lin1)

/-- **Continuous Quadratic Joint `#34 + ODD` Ceiling (`≤ 0.93677`, `14.6×` Below `15/16`):**
    Immediate `B1 = 0, B2 = 1` specialization of `all_affine_le2_joint_093677`! -/
theorem erdos34_plus_odd_joint_continuous_093677 :
    ∃ C : Nat, ∀ (n : Nat) (π : Nat → Nat), IsPerm n π →
      100000 * (distinctSumCount n π + affineDistinctCount 2 1 n π) ≤
        93677 * (n * n) + C * n := by
  obtain ⟨C, hC⟩ := all_affine_le2_joint_093677 0 1
  refine ⟨C, fun n π hp => ?_⟩
  have h1 : affineDistinctCount 1 0 n π = distinctSumCount n π := by
    unfold affineDistinctCount
    have hseq : affineSeq 1 0 π = π := by funext i; unfold affineSeq; omega
    rw [hseq]
  rw [← h1]
  exact hC n π hp

/-! ## Section 4: Unconditional Strict `O, E, O, E` `BND-13` Ceiling (`≤ 0.472846 n²`, ALL `2v + B` Odd `B`) -/

/-- Count of positive integers `d ∈ [1, N]` realized as a positive difference in `A` OR in `B`. -/
def unionPosDiffCount (A B : List Nat) (N : Nat) : Nat :=
  ((List.range N).filter (fun i => 0 < E34SL.diffMult A (i + 1) + E34SL.diffMult B (i + 1))).length

private theorem pointwise_union_leech (r : Nat) (c : Q) (hc : Q.abs c ≤q Q.one) :
    Q.ofNat (if 0 < r then 4 else 0) ≤q
      Q.ofInt 2 + Q.ofInt 2 * c + Q.ofInt 2 * Q.ofNat r - Q.ofInt 2 * (Q.ofNat r * c) := by
  have ⟨hlo, hhi⟩ := Q.abs_le_iff.mp hc
  cases r with
  | zero =>
    simp only [Nat.lt_irrefl, ↓reduceIte]
    have hR : Q.ofInt 2 + Q.ofInt 2 * c + Q.ofInt 2 * Q.ofNat 0 - Q.ofInt 2 * (Q.ofNat 0 * c) ≈
        Q.ofInt 2 * (Q.one + c) := by
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.one, Q.ofNat, Q.ofInt, Q.add, Q.sub, Q.neg, Q.mul, Q.eq]; grind
    have h1 : Q.zero ≤q Q.one + c := by
      have := Q.add_le_add (Q.le_refl Q.one) hlo
      have hL : Q.one + (-Q.one) ≈ Q.zero := by
        simp only [Q.add_def, Q.neg_def, Q.one, Q.zero, Q.ofInt, Q.add, Q.neg, Q.eq]; decide
      exact Q.le_of_eq_of_le hL.symm this
    have h2 : Q.zero ≤q Q.ofInt 2 * (Q.one + c) :=
      Q.le_of_eq_of_le (Q.mul_zero _).symm (Q.mul_le_mul_of_nonneg_left (by simp only [Q.zero, Q.ofInt, Q.le]; decide) h1)
    exact Q.le_of_le_of_eq h2 hR.symm
  | succ k =>
    have hpos : 0 < k + 1 := by omega
    simp only [hpos, ↓reduceIte]
    have h1mc : Q.zero ≤q Q.one - c :=
      Q.le_of_eq_of_le (Q.sub_self c).symm (Q.sub_le_sub hhi (Q.le_refl c))
    have hk : Q.zero ≤q Q.ofNat (2 * k) := by simp only [Q.zero, Q.ofInt, Q.ofNat, Q.le]; omega
    have hterm : Q.zero ≤q Q.ofNat (2 * k) * (Q.one - c) :=
      Q.le_of_eq_of_le (Q.mul_zero _).symm (Q.mul_le_mul_of_nonneg_left hk h1mc)
    have h4 : Q.ofNat 4 ≤q Q.ofNat 4 + Q.ofNat (2 * k) * (Q.one - c) :=
      Q.le_of_eq_of_le (Q.add_zero _).symm (Q.add_le_add (Q.le_refl _) hterm)
    have hR : Q.ofNat 4 + Q.ofNat (2 * k) * (Q.one - c) ≈
        Q.ofInt 2 + Q.ofInt 2 * c + Q.ofInt 2 * Q.ofNat (k + 1) - Q.ofInt 2 * (Q.ofNat (k + 1) * c) := by
      simp only [Q.add_def, Q.sub_def, Q.mul_def, Q.one, Q.ofNat, Q.ofInt, Q.add, Q.sub, Q.neg, Q.mul, Q.eq]
      push_cast; grind
    exact Q.le_of_le_of_eq h4 hR

/-- **Two-Set Stable Leech Union-Difference Ceiling:**
    For ANY two `Nodup` subsets `A, B ⊆ [0, N]`:
      `4000000 * unionPosDiffCount A B N ≤ 1565533 * N + 1000000 * (|A|² + |B|²) + 20000000000`. -/
theorem unionPosDiffCount_stable_leech (A B : List Nat) (N : Nat)
    (hndA : A.Nodup) (hbA : ∀ a ∈ A, a ≤ N)
    (hndB : B.Nodup) (hbB : ∀ b ∈ B, b ≤ N) :
    4000000 * unionPosDiffCount A B N ≤
      1565533 * N + 1000000 * (A.length * A.length + B.length * B.length) + 20000000000 := by
  obtain ⟨z, hu, hdir⟩ := E34SL.dirichlet_kernel_leech_bound N
  have hbochA := E34SL.bochner_diffMult_identity A N hndA hbA z hu
  have hbochB := E34SL.bochner_diffMult_identity B N hndB hbB z hu
  have hsumA := E34SL.sum_diffMult_eq A N hndA hbA
  have hsumB := E34SL.sum_diffMult_eq B N hndB hbB
  -- Sum pointwise_union_leech over i ∈ [0, N)
  let M : Nat → Nat := fun i => E34SL.diffMult A (i + 1) + E34SL.diffMult B (i + 1)
  have hpw : ∀ i, i < N →
      Q.ofNat (if 0 < M i then 4 else 0) ≤q
        Q.ofInt 2 + Q.ofInt 2 * (QC.pow z (i + 1)).re +
        Q.ofInt 2 * Q.ofNat (M i) - Q.ofInt 2 * (Q.ofNat (M i) * (QC.pow z (i + 1)).re) := fun i _ =>
    pointwise_union_leech (M i) (QC.pow z (i + 1)).re
      (QC.unit_abs_re_le_one _ (QC.normSq_pow z hu (i + 1)))
  have hsum_le := Q.sumRange_add_le _ _ N hpw
  -- LHS sum = 4 * unionPosDiffCount A B N
  have hLHS : Q.ofNat (4 * unionPosDiffCount A B N) ≈
      Q.sumRange (fun i => Q.ofNat (if 0 < M i then 4 else 0)) N := by
    have hnat : 4 * unionPosDiffCount A B N =
        ((List.range N).map (fun i => if 0 < M i then 4 else 0)).sum := by
      unfold unionPosDiffCount
      have hgen : ∀ (k : Nat) (p : Nat → Bool),
          4 * ((List.range k).filter p).length = ((List.range k).map (fun i => if p i then 4 else 0)).sum := by
        intro k p; induction k with
        | zero => rfl
        | succ k ih =>
          rw [List.range_succ, List.filter_append, List.length_append, List.map_append, List.sum_append]
          simp only [List.filter_cons, List.filter_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          cases p k <;> simp <;> omega
      have h := hgen N (fun i => decide (0 < M i))
      simpa only [decide_eq_true_eq] using h
    rw [hnat]
    exact (E34SL.sumRange_ofNat_eq (fun i => if 0 < M i then 4 else 0) N).symm
  -- Split RHS sum into 4 pieces
  have hS_const : Q.sumRange (fun _ => Q.ofInt 2) N ≈ Q.ofNat (2 * N) := by
    refine Q.eq_trans (Q.sumRange_const (Q.ofInt 2) N) ?_
    simp only [Q.mul_def, Q.ofNat, Q.ofInt, Q.mul, Q.eq]; grind
  have hS_dir : Q.sumRange (fun i => Q.ofInt 2 * (QC.pow z (i + 1)).re) N ≈ Q.ofInt 2 * (QC.sumPow z N).re :=
    Q.eq_trans (Q.sumRange_mul_left (Q.ofInt 2) _ N) (Q.mul_eq_mul (Q.eq_refl _) (E34SL.sumPow_re_eq_sumRange z N).symm)
  have hS_M : Q.sumRange (fun i => Q.ofInt 2 * Q.ofNat (M i)) N ≈
      Q.ofNat (2 * ((List.range N).map (fun i => E34SL.diffMult A (i + 1))).sum +
               2 * ((List.range N).map (fun i => E34SL.diffMult B (i + 1))).sum) := by
    have hnat : ((List.range N).map (fun i => 2 * M i)).sum =
        2 * ((List.range N).map (fun i => E34SL.diffMult A (i + 1))).sum +
        2 * ((List.range N).map (fun i => E34SL.diffMult B (i + 1))).sum := by
      have hgen : ∀ (k : Nat) (f g : Nat → Nat),
          ((List.range k).map (fun i => 2 * (f i + g i))).sum =
          2 * ((List.range k).map f).sum + 2 * ((List.range k).map g).sum := by
        intro k f g; induction k with
        | zero => rfl
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.map_append, List.map_append,
              List.sum_append, List.sum_append, List.sum_append, ih]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
      exact hgen N (fun i => E34SL.diffMult A (i + 1)) (fun i => E34SL.diffMult B (i + 1))
    have hpt : Q.sumRange (fun i => Q.ofInt 2 * Q.ofNat (M i)) N ≈
        Q.sumRange (fun i => Q.ofNat (2 * M i)) N :=
      Q.sumRange_eq _ _ N (fun i _ => by simp only [Q.mul_def, Q.ofInt, Q.ofNat, Q.mul, Q.eq]; push_cast; grind)
    exact Q.eq_trans hpt (Q.eq_trans (E34SL.sumRange_ofNat_eq (fun i => 2 * M i) N) (by rw [hnat]; exact Q.eq_refl _))
  have hS_boch : Q.sumRange (fun i => Q.ofInt 2 * (Q.ofNat (M i) * (QC.pow z (i + 1)).re)) N ≈
      Q.ofInt 2 * Q.sumRange (fun i => Q.ofNat (E34SL.diffMult A (i + 1)) * (QC.pow z (i + 1)).re) N +
      Q.ofInt 2 * Q.sumRange (fun i => Q.ofNat (E34SL.diffMult B (i + 1)) * (QC.pow z (i + 1)).re) N := by
    have h1 : Q.sumRange (fun i => Q.ofInt 2 * (Q.ofNat (M i) * (QC.pow z (i + 1)).re)) N ≈
        Q.sumRange (fun i => Q.ofInt 2 * (Q.ofNat (E34SL.diffMult A (i + 1)) * (QC.pow z (i + 1)).re) +
                             Q.ofInt 2 * (Q.ofNat (E34SL.diffMult B (i + 1)) * (QC.pow z (i + 1)).re)) N :=
      Q.sumRange_eq _ _ N (fun i _ => by
        dsimp [M]; simp only [Q.ofInt, Q.ofNat, Q.add, Q.mul, Q.eq]; push_cast; grind)
    exact Q.eq_trans h1 (Q.eq_trans (Q.sumRange_add _ _ N)
      (Q.add_eq_add (Q.sumRange_mul_left _ _ N) (Q.sumRange_mul_left _ _ N)))
  have hRHS_split :
      Q.sumRange (fun i => Q.ofInt 2 + Q.ofInt 2 * (QC.pow z (i + 1)).re +
        Q.ofInt 2 * Q.ofNat (M i) - Q.ofInt 2 * (Q.ofNat (M i) * (QC.pow z (i + 1)).re)) N ≈
      Q.ofNat (2 * N) + Q.ofInt 2 * (QC.sumPow z N).re +
      Q.ofNat (2 * ((List.range N).map (fun i => E34SL.diffMult A (i + 1))).sum +
               2 * ((List.range N).map (fun i => E34SL.diffMult B (i + 1))).sum) -
      (Q.ofInt 2 * Q.sumRange (fun i => Q.ofNat (E34SL.diffMult A (i + 1)) * (QC.pow z (i + 1)).re) N +
       Q.ofInt 2 * Q.sumRange (fun i => Q.ofNat (E34SL.diffMult B (i + 1)) * (QC.pow z (i + 1)).re) N) := by
    have h1 := Q.sumRange_sub (fun i => Q.ofInt 2 + Q.ofInt 2 * (QC.pow z (i + 1)).re + Q.ofInt 2 * Q.ofNat (M i))
      (fun i => Q.ofInt 2 * (Q.ofNat (M i) * (QC.pow z (i + 1)).re)) N
    have h2 := Q.sumRange_add (fun i => Q.ofInt 2 + Q.ofInt 2 * (QC.pow z (i + 1)).re)
      (fun i => Q.ofInt 2 * Q.ofNat (M i)) N
    have h3 := Q.sumRange_add (fun _ => Q.ofInt 2) (fun i => Q.ofInt 2 * (QC.pow z (i + 1)).re) N
    exact Q.eq_trans h1 (Q.sub_eq_sub (Q.eq_trans h2 (Q.add_eq_add (Q.eq_trans h3 (Q.add_eq_add hS_const hS_dir)) hS_M)) hS_boch)
  -- Negate Bochner sum: -(2*SA + 2*SB) ≤ |A| + |B|
  have hboch_neg : -(Q.ofInt 2 * Q.sumRange (fun i => Q.ofNat (E34SL.diffMult A (i + 1)) * (QC.pow z (i + 1)).re) N +
       Q.ofInt 2 * Q.sumRange (fun i => Q.ofNat (E34SL.diffMult B (i + 1)) * (QC.pow z (i + 1)).re) N) ≤q
      Q.ofNat (A.length + B.length) := by
    have hsum := Q.add_le_add hbochA hbochB
    have h0 : Q.zero + Q.zero ≈ Q.zero := Q.add_zero Q.zero
    have hge : Q.zero ≤q Q.ofNat (A.length + B.length) +
        (Q.ofInt 2 * Q.sumRange (fun i => Q.ofNat (E34SL.diffMult A (i + 1)) * (QC.pow z (i + 1)).re) N +
         Q.ofInt 2 * Q.sumRange (fun i => Q.ofNat (E34SL.diffMult B (i + 1)) * (QC.pow z (i + 1)).re) N) := by
      have hre : (Q.ofNat A.length + Q.ofInt 2 * Q.sumRange (fun i => Q.ofNat (E34SL.diffMult A (i + 1)) * (QC.pow z (i + 1)).re) N) +
          (Q.ofNat B.length + Q.ofInt 2 * Q.sumRange (fun i => Q.ofNat (E34SL.diffMult B (i + 1)) * (QC.pow z (i + 1)).re) N) ≈
          Q.ofNat (A.length + B.length) +
          (Q.ofInt 2 * Q.sumRange (fun i => Q.ofNat (E34SL.diffMult A (i + 1)) * (QC.pow z (i + 1)).re) N +
           Q.ofInt 2 * Q.sumRange (fun i => Q.ofNat (E34SL.diffMult B (i + 1)) * (QC.pow z (i + 1)).re) N) := by
        simp only [Q.add_def, Q.ofNat, Q.add, Q.eq]; push_cast; grind
      exact Q.le_of_eq_of_le h0.symm (Q.le_of_le_of_eq hsum hre)
    have hgen : ∀ x y : Q, Q.zero ≤q x + y → -y ≤q x := fun x y h => by
      simp only [Q.add_def, Q.neg_def, Q.zero, Q.ofInt, Q.add, Q.neg, Q.le] at h ⊢; grind
    exact hgen _ _ hge
  -- Combine all bounds!
  have h1 := Q.le_of_eq_of_le hLHS (Q.le_of_le_of_eq hsum_le hRHS_split)
  have hsub_add : ∀ x y : Q, x - y ≈ x + (-y) := fun x y => by
    simp only [Q.sub_def, Q.add_def, Q.neg_def, Q.sub, Q.add, Q.neg, Q.eq]
  have h2 := Q.le_trans (Q.le_of_le_of_eq h1 (hsub_add _ _))
    (Q.add_le_add (Q.add_le_add (Q.add_le_add (Q.le_refl _) hdir) (Q.le_refl _)) hboch_neg)
  -- Replace 2*sumA + 2*sumB + (|A| + |B|) = |A|^2 + |B|^2!
  have hsq_eq : 2 * ((List.range N).map (fun i => E34SL.diffMult A (i + 1))).sum +
      2 * ((List.range N).map (fun i => E34SL.diffMult B (i + 1))).sum + (A.length + B.length) =
      A.length * A.length + B.length * B.length := by omega
  have hsimp :
      Q.ofNat (2 * N) + (-(E34SL.leechAlpha * Q.ofNat N) + Q.ofNat 20000) +
      Q.ofNat (2 * ((List.range N).map (fun i => E34SL.diffMult A (i + 1))).sum +
               2 * ((List.range N).map (fun i => E34SL.diffMult B (i + 1))).sum) +
      Q.ofNat (A.length + B.length) ≈
      qOfScaled 1565533 1000000 (by decide) * Q.ofNat N +
      Q.ofNat (A.length * A.length + B.length * B.length) + Q.ofNat 20000 := by
    have hmerge :
        Q.ofNat (2 * ((List.range N).map (fun i => E34SL.diffMult A (i + 1))).sum +
                 2 * ((List.range N).map (fun i => E34SL.diffMult B (i + 1))).sum) +
        Q.ofNat (A.length + B.length) ≈ Q.ofNat (A.length * A.length + B.length * B.length) := by
      rw [← hsq_eq]; simp only [Q.add_def, Q.ofNat, Q.add, Q.eq]; push_cast; grind
    have h2m : Q.ofNat (2 * N) + -(E34SL.leechAlpha * Q.ofNat N) ≈
        qOfScaled 1565533 1000000 (by decide) * Q.ofNat N := by
      dsimp only [E34SL.leechAlpha, qOfScaled, Q.ofNat, Q.add_def, Q.mul_def, Q.neg_def, Q.add, Q.mul, Q.neg, Q.eq]
      rw [Int.natCast_mul]
      change (((2 : Int) * (N : Int)) * ((1000000 * 1 : Nat) : Int) + -(434467 * (N : Int)) * ((1 : Nat) : Int)) * ((1000000 * 1 : Nat) : Int) =
        (1565533 * (N : Int)) * ((1 * (1000000 * 1) : Nat) : Int)
      omega
    have hre : ∀ a b c d e : Q, a + (b + c) + d + e ≈ (a + b) + (d + e) + c := fun a b c d e => by
      simp only [Q.add_def, Q.add, Q.eq]; grind
    exact Q.eq_trans (hre _ _ _ _ _) (Q.add_eq_add (Q.add_eq_add h2m hmerge) (Q.eq_refl _))
  have hfin := Q.le_of_le_of_eq h2 hsimp
  simp only [qOfScaled, Q.add_def, Q.mul_def, Q.ofNat, Q.add, Q.mul, Q.le] at hfin
  omega

/-- **Unconditional Strict `O, E, O, E` Ceiling Across ALL `2v + B` Odd-`B` Views (`≤ 0.472846 n²`, ZERO `n₀`!):**
    For EVERY odd `B` (`B % 2 = 1`), EVERY `n : Nat` (even OR odd!), and EVERY strictly
    parity-alternating permutation `π ∈ S_n` (`∀ i, i + 1 < n → (π i + π (i + 1)) % 2 = 1`):
      `16000000 * affineDistinctCount 2 B n π ≤ 7565533 * n² + (7565533 * (B + 1) + 16000000) * n + 84000000000`
    (`7565533 / 16000000 = 0.4728458125 < 0.47285 < 1/2`), closing `BND-13` on the entire
    strictly parity-alternating class! -/
theorem alt_parity_2vB_below_047285 (B n : Nat) (hBodd : B % 2 = 1) (π : Nat → Nat)
    (hp : IsPerm n π) (halt : ∀ i, i + 1 < n → (π i + π (i + 1)) % 2 = 1) :
    16000000 * affineDistinctCount 2 B n π ≤
      7565533 * (n * n) + (1565533 * (B + 1) + 16000000) * n + 84000000000 := by
  let f : Nat → Nat := affineSeq 2 B π
  let P : Nat → Nat := fun k => rangeSum f 0 k
  have hP_step : ∀ k, P (k + 1) = P k + (2 * π k + B) := fun k => by
    simp only [P, f, rangeSum, affineSeq, Nat.zero_add]
  have hP_pos : ∀ k, k < n → 1 ≤ f k := fun k _ => by simp only [f, affineSeq]; omega
  have hP_mono : ∀ i j, i < j → j ≤ n → P i < P j := by
    intro i j hij hjn
    induction j with
    | zero => omega
    | succ r ihr =>
      have hs := hP_step r
      have hf : 1 ≤ 2 * π r + B := by omega
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | rfl
      · have := ihr hlt (by omega); omega
      · omega
  -- Mod-4 invariance of even-index and odd-index prefixes!
  have hPeven : ∀ j, 2 * j ≤ n → P (2 * j) % 4 = 0 := by
    intro j hj
    induction j with
    | zero => simp [P, rangeSum]
    | succ r ihr =>
      have hih := ihr (by omega)
      have h2 : P (2 * (r + 1)) = P (2 * r) + (2 * π (2 * r) + B) + (2 * π (2 * r + 1) + B) := by
        have e : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
        rw [e, hP_step, hP_step]
      have ha := halt (2 * r) (by omega)
      omega
  let c : Nat := P 1 % 4
  have hc_lt : c < 4 := Nat.mod_lt _ (by decide)
  have hPodd : ∀ j, 2 * j + 1 ≤ n → P (2 * j + 1) % 4 = c := by
    intro j hj
    induction j with
    | zero => rfl
    | succ r ihr =>
      have hih := ihr (by omega)
      have h2 : P (2 * (r + 1) + 1) = P (2 * r + 1) + 2 * (π (2 * r + 1) + π (2 * r + 2) + B) := by
        have e : 2 * (r + 1) + 1 = (2 * r + 2) + 1 := by omega
        rw [e, hP_step, hP_step]; omega
      have ha := halt (2 * r + 1) (by omega)
      have e2 : 2 * r + 1 + 1 = 2 * r + 2 := by omega
      rw [e2] at ha
      have hab : (π (2 * r + 1) + π (2 * r + 2) + B) % 2 = 0 := by omega
      have h4 : (2 * (π (2 * r + 1) + π (2 * r + 2) + B)) % 4 = 0 := by omega
      omega
  have hc_odd : c % 2 = 1 := by
    dsimp [c]; rw [hP_step 0]; simp only [P, rangeSum]; omega
  -- Total span N = P(n) / 4
  have hPn : P n = n * (n + 1) + B * n := by
    dsimp [P, f]; rw [affine_rangeSum]
    have h2T := perm_total_eq n π hp; omega
  let N : Nat := P n / 4
  have h4N : 4 * N ≤ n * n + (B + 1) * n := by
    have h1 : 4 * N ≤ P n := Nat.mul_div_le (P n) 4
    have h2 : n * (n + 1) = n * n + n := Nat.mul_succ n n
    have h3 : (B + 1) * n = B * n + n := Nat.succ_mul B n
    omega
  -- Construct A = even-index prefixes / 4 and Bset = (odd-index prefixes - c) / 4
  let aLen : Nat := n / 2 + 1
  let bLen : Nat := (n + 1) / 2
  let A : List Nat := (List.range aLen).map (fun j => P (2 * j) / 4)
  let Bset : List Nat := (List.range bLen).map (fun j => (P (2 * j + 1) - c) / 4)
  have hA_len : A.length = aLen := by simp [A]
  have hB_len : Bset.length = bLen := by simp [Bset]
  have hA_nd : A.Nodup := by
    apply E34OE.nodup_map_on _ _ List.nodup_range
    intro i hi j hj heq
    rw [List.mem_range] at hi hj
    have hmi := hPeven i (by omega)
    have hmj := hPeven j (by omega)
    have hp_eq : P (2 * i) = P (2 * j) := by omega
    rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
    · have := hP_mono (2 * i) (2 * j) (by omega) (by omega); omega
    · rfl
    · have := hP_mono (2 * j) (2 * i) (by omega) (by omega); omega
  have hB_nd : Bset.Nodup := by
    apply E34OE.nodup_map_on _ _ List.nodup_range
    intro i hi j hj heq
    rw [List.mem_range] at hi hj
    have hmi := hPodd i (by omega)
    have hmj := hPodd j (by omega)
    have hgei : c ≤ P (2 * i + 1) := by
      have : P 1 ≤ P (2 * i + 1) := by
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (hP_mono 1 (2 * i + 1) (by omega) (by omega))
      have : c ≤ P 1 := Nat.mod_le (P 1) 4
      omega
    have hgej : c ≤ P (2 * j + 1) := by
      have : P 1 ≤ P (2 * j + 1) := by
        rcases Nat.eq_zero_or_pos j with rfl | hpos
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (hP_mono 1 (2 * j + 1) (by omega) (by omega))
      have : c ≤ P 1 := Nat.mod_le (P 1) 4
      omega
    have hp_eq : P (2 * i + 1) = P (2 * j + 1) := by omega
    rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
    · have := hP_mono (2 * i + 1) (2 * j + 1) (by omega) (by omega); omega
    · rfl
    · have := hP_mono (2 * j + 1) (2 * i + 1) (by omega) (by omega); omega
  have hA_bd : ∀ x ∈ A, x ≤ N := by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨j, hj, rfl⟩ := hx; rw [List.mem_range] at hj
    have hle : P (2 * j) ≤ P n := by
      rcases Nat.eq_or_lt_of_le (show 2 * j ≤ n by omega) with he | hlt
      · rw [he]; exact Nat.le_refl _
      · exact Nat.le_of_lt (hP_mono (2 * j) n hlt (Nat.le_refl n))
    exact Nat.div_le_div_right hle
  have hB_bd : ∀ x ∈ Bset, x ≤ N := by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨j, hj, rfl⟩ := hx; rw [List.mem_range] at hj
    have hle : P (2 * j + 1) ≤ P n := by
      rcases Nat.eq_or_lt_of_le (show 2 * j + 1 ≤ n by omega) with he | hlt
      · rw [he]; exact Nat.le_refl _
      · exact Nat.le_of_lt (hP_mono (2 * j + 1) n hlt (Nat.le_refl n))
    exact Nat.div_le_div_right (by omega)
  -- Split distinct sums of f = affineSeq 2 B π into odd sums (≤ aLen * bLen) and even sums (≤ unionPosDiffCount A Bset N)
  let allD : List Nat := (allConsecSums n f).eraseDups
  have hallD_nd : allD.Nodup := E34TwoAxis.eraseDups_nodup _
  have hsplit : allD.length = (allD.filter (fun s => s % 2 == 1)).length + (allD.filter (fun s => s % 2 == 0)).length := by
    have hgen : ∀ (L : List Nat), L.length = (L.filter (fun s => s % 2 == 1)).length + (L.filter (fun s => s % 2 == 0)).length := fun L => by
      induction L with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.length_cons, List.filter_cons]
        have h01 : (0 == 1) = false := rfl
        have h10 : (1 == 0) = false := rfl
        rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
        · simp only [h0, h01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        · simp only [h1, h10, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    exact hgen allD
  -- 1. Bound odd distinct sums by aLen * bLen (each comes from an (i, j) pair with i % 2 ≠ j % 2)
  let oddPairs : List Nat :=
    (List.range aLen).flatMap fun i =>
      (List.range bLen).map fun j =>
        if 2 * i < 2 * j + 1 then P (2 * j + 1) - P (2 * i) else P (2 * i) - P (2 * j + 1)
  have hoddPairs_len : oddPairs.length = aLen * bLen := by
    have hfm : ∀ (L : List Nat) (k : Nat) (g : Nat → List Nat),
        (∀ x ∈ L, (g x).length = k) → (L.flatMap g).length = L.length * k := by
      intro L k g h; induction L with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons,
          h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy)), Nat.succ_mul]
        omega
    rw [hfm (List.range aLen) bLen _ (fun _ _ => by simp), List.length_range]
  have hodd_le : (allD.filter (fun s => s % 2 == 1)).length ≤ aLen * bLen := by
    rw [← hoddPairs_len]
    apply E34OE.length_le_of_nodup_subset
    · have hndf : ∀ (p : Nat → Bool) (L : List Nat), L.Nodup → (L.filter p).Nodup := by
        intro p L; induction L with
        | nil => intro _; exact List.nodup_nil
        | cons x xs ih =>
          intro h; have ⟨hx, hxs⟩ := List.nodup_cons.mp h
          simp only [List.filter_cons]
          cases p x
          · exact ih hxs
          · exact List.nodup_cons.mpr ⟨fun hm => hx (List.mem_filter.mp hm).1, ih hxs⟩
      exact hndf _ _ hallD_nd
    · intro s hs
      rw [List.mem_filter] at hs
      have ⟨hmem, hodd⟩ := hs
      have hsodd : s % 2 = 1 := by simp at hodd; exact hodd
      have hmem' := (E34TwoAxis.mem_eraseDups_iff _ s).mp hmem
      obtain ⟨u, d, hu, hd, rfl⟩ := E34OE.mem_all n f s hmem'
      have hseg := E34OE.seg_eq f u d
      have hs_eq : segSum f u (u + d) = P (u + d + 1) - P u := by
        have e : u + (d + 1) = u + d + 1 := by omega
        rw [e] at hseg; dsimp [P]; omega
      have hpar_P : ∀ k, k ≤ n → P k % 2 = k % 2 := by
        intro k hk
        rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
        · have he := hPeven (k / 2) (by omega)
          have ek : 2 * (k / 2) = k := by omega
          rw [ek] at he; omega
        · have ho := hPodd (k / 2) (by omega)
          have ek : 2 * (k / 2) + 1 = k := by omega
          rw [ek] at ho; omega
      have hpu := hpar_P u (by omega)
      have hpv := hpar_P (u + d + 1) (by omega)
      have hle_uv : P u ≤ P (u + d + 1) := Nat.le_of_lt (hP_mono u (u + d + 1) (by omega) (by omega))
      rw [hs_eq] at hsodd ⊢
      simp only [oddPairs, List.mem_flatMap, List.mem_map, List.mem_range]
      rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1
      · refine ⟨u / 2, by omega, (u + d + 1) / 2, by omega, ?_⟩
        have eu : 2 * (u / 2) = u := by omega
        have ev : 2 * ((u + d + 1) / 2) + 1 = u + d + 1 := by omega
        rw [eu, ev]; simp [show u < u + d + 1 by omega]
      · refine ⟨(u + d + 1) / 2, by omega, u / 2, by omega, ?_⟩
        have eu : 2 * (u / 2) + 1 = u := by omega
        have ev : 2 * ((u + d + 1) / 2) = u + d + 1 := by omega
        rw [eu, ev]; simp [show ¬ (u + d + 1 < u) by omega]
  -- 2. Bound even distinct sums by unionPosDiffCount A Bset N (each equals 4*d with d ∈ (A-A) ∪ (Bset-Bset))
  let evenMap : List Nat :=
    ((List.range N).filter (fun i => 0 < E34SL.diffMult A (i + 1) + E34SL.diffMult Bset (i + 1))).map (fun i => 4 * (i + 1))
  have heven_le : (allD.filter (fun s => s % 2 == 0)).length ≤ unionPosDiffCount A Bset N := by
    have hlen_em : evenMap.length = unionPosDiffCount A Bset N := by simp [evenMap, unionPosDiffCount]
    rw [← hlen_em]
    apply E34OE.length_le_of_nodup_subset
    · have hndf : ∀ (p : Nat → Bool) (L : List Nat), L.Nodup → (L.filter p).Nodup := by
        intro p L; induction L with
        | nil => intro _; exact List.nodup_nil
        | cons x xs ih =>
          intro h; have ⟨hx, hxs⟩ := List.nodup_cons.mp h
          simp only [List.filter_cons]
          cases p x
          · exact ih hxs
          · exact List.nodup_cons.mpr ⟨fun hm => hx (List.mem_filter.mp hm).1, ih hxs⟩
      exact hndf _ _ hallD_nd
    · intro s hs
      rw [List.mem_filter] at hs
      have ⟨hmem, hev⟩ := hs
      have hsev : s % 2 = 0 := by simp at hev; exact hev
      have hmem' := (E34TwoAxis.mem_eraseDups_iff _ s).mp hmem
      obtain ⟨u, d, hu, hd, rfl⟩ := E34OE.mem_all n f s hmem'
      have hseg := E34OE.seg_eq f u d
      have hs_eq : segSum f u (u + d) = P (u + d + 1) - P u := by
        have e : u + (d + 1) = u + d + 1 := by omega
        rw [e] at hseg; dsimp [P]; omega
      have hpar_P : ∀ k, k ≤ n → P k % 2 = k % 2 := by
        intro k hk
        rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
        · have he := hPeven (k / 2) (by omega)
          have ek : 2 * (k / 2) = k := by omega
          rw [ek] at he; omega
        · have ho := hPodd (k / 2) (by omega)
          have ek : 2 * (k / 2) + 1 = k := by omega
          rw [ek] at ho; omega
      have hpu := hpar_P u (by omega)
      have hpv := hpar_P (u + d + 1) (by omega)
      have hlt_uv := hP_mono u (u + d + 1) (by omega) (by omega)
      rw [hs_eq] at hsev ⊢
      simp only [evenMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1
      · have hiu := hPeven (u / 2) (by omega)
        have eu : 2 * (u / 2) = u := by omega
        rw [eu] at hiu
        have hiv := hPeven ((u + d + 1) / 2) (by omega)
        have ev : 2 * ((u + d + 1) / 2) = u + d + 1 := by omega
        rw [ev] at hiv
        let qd := (P (u + d + 1) - P u) / 4
        have hqd_pos : 1 ≤ qd := by dsimp [qd]; omega
        have hqd_le : qd ≤ N := by
          have : P (u + d + 1) ≤ P n := by
            rcases Nat.eq_or_lt_of_le (show u + d + 1 ≤ n by omega) with he | hlt
            · rw [he]; exact Nat.le_refl _
            · exact Nat.le_of_lt (hP_mono _ n hlt (Nat.le_refl n))
          dsimp [qd, N]; omega
        have hmemA1 : P (u + d + 1) / 4 ∈ A := by
          simp only [A, List.mem_map, List.mem_range]; exact ⟨(u + d + 1) / 2, by omega, by rw [ev]⟩
        have hmemA2 : P u / 4 ∈ A := by
          simp only [A, List.mem_map, List.mem_range]; exact ⟨u / 2, by omega, by rw [eu]⟩
        have hdm := E34SL.diffMult_pos_of_witness hmemA1 hmemA2 (by omega) (show P (u + d + 1) / 4 - P u / 4 = qd by dsimp [qd]; omega)
        refine ⟨qd - 1, ⟨by omega, ?_⟩, by dsimp [qd]; omega⟩
        have e1 : qd - 1 + 1 = qd := by omega
        rw [e1]; omega
      · have hiu := hPodd (u / 2) (by omega)
        have eu : 2 * (u / 2) + 1 = u := by omega
        rw [eu] at hiu
        have hiv := hPodd ((u + d + 1) / 2) (by omega)
        have ev : 2 * ((u + d + 1) / 2) + 1 = u + d + 1 := by omega
        rw [ev] at hiv
        have hc_le_u : c ≤ P u := by
          have h1 : P 1 ≤ P u := by
            rcases Nat.eq_or_lt_of_le (show 1 ≤ u by omega) with he | hlt
            · rw [he]; exact Nat.le_refl _
            · exact Nat.le_of_lt (hP_mono 1 u hlt (by omega))
          have h2 : c ≤ P 1 := Nat.mod_le (P 1) 4
          omega
        let qd := (P (u + d + 1) - P u) / 4
        have hqd_pos : 1 ≤ qd := by dsimp [qd]; omega
        have hqd_le : qd ≤ N := by
          have : P (u + d + 1) ≤ P n := by
            rcases Nat.eq_or_lt_of_le (show u + d + 1 ≤ n by omega) with he | hlt
            · rw [he]; exact Nat.le_refl _
            · exact Nat.le_of_lt (hP_mono _ n hlt (Nat.le_refl n))
          dsimp [qd, N]; omega
        have hmemB1 : (P (u + d + 1) - c) / 4 ∈ Bset := by
          simp only [Bset, List.mem_map, List.mem_range]; exact ⟨(u + d + 1) / 2, by omega, by rw [ev]⟩
        have hmemB2 : (P u - c) / 4 ∈ Bset := by
          simp only [Bset, List.mem_map, List.mem_range]; exact ⟨u / 2, by omega, by rw [eu]⟩
        have hdm := E34SL.diffMult_pos_of_witness hmemB1 hmemB2 (by omega) (show (P (u + d + 1) - c) / 4 - (P u - c) / 4 = qd by dsimp [qd]; omega)
        refine ⟨qd - 1, ⟨by omega, ?_⟩, by dsimp [qd]; omega⟩
        have e1 : qd - 1 + 1 = qd := by omega
        rw [e1]; omega
  -- 3. Combine with unionPosDiffCount_stable_leech!
  have hleech := unionPosDiffCount_stable_leech A Bset N hA_nd hA_bd hB_nd hB_bd
  rw [hA_len, hB_len] at hleech
  -- Exact parity arithmetic: 4 * aLen * bLen ≤ n^2 + 2n + 1, and 2 * (aLen^2 + bLen^2) ≤ n^2 + 2n + 2!
  have hab_prod : 4 * (aLen * bLen) ≤ n * n + 2 * n + 1 := by
    let k := n / 2
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have ha : aLen = k + 1 := rfl
      have hb : bLen = k := by dsimp [bLen, k]; omega
      have hn : n = 2 * k := by dsimp [k]; omega
      rw [ha, hb, hn]
      have e1 : 4 * ((k + 1) * k) = 4 * (k * k) + 4 * k := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      have e2 : 2 * k * (2 * k) = 4 * (k * k) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc]
      omega
    · have ha : aLen = k + 1 := rfl
      have hb : bLen = k + 1 := by dsimp [bLen, k]; omega
      have hn : n = 2 * k + 1 := by dsimp [k]; omega
      rw [ha, hb, hn]
      have e1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      have e2 : (2 * k + 1) * (2 * k + 1) = 4 * (k * k) + 4 * k + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        have : 2 * k * (2 * k) = 4 * (k * k) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc]
        omega
      rw [e1, e2]; omega
  have hab_sq : 2 * (aLen * aLen + bLen * bLen) ≤ n * n + 2 * n + 2 := by
    let k := n / 2
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have ha : aLen = k + 1 := rfl
      have hb : bLen = k := by dsimp [bLen, k]; omega
      have hn : n = 2 * k := by dsimp [k]; omega
      rw [ha, hb, hn]
      have e1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      have e2 : 2 * k * (2 * k) = 4 * (k * k) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc]
      rw [e1, e2]; omega
    · have ha : aLen = k + 1 := rfl
      have hb : bLen = k + 1 := by dsimp [bLen, k]; omega
      have hn : n = 2 * k + 1 := by dsimp [k]; omega
      rw [ha, hb, hn]
      have e1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      have e2 : (2 * k + 1) * (2 * k + 1) = 4 * (k * k) + 4 * k + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        have : 2 * k * (2 * k) = 4 * (k * k) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc]
        omega
      rw [e1, e2]; omega
  have hdist : affineDistinctCount 2 B n π = allD.length := rfl
  rw [hdist, hsplit]
  have h4N' : 1565533 * (4 * N) ≤ 1565533 * (n * n + (B + 1) * n) := Nat.mul_le_mul_left 1565533 h4N
  have e4N : 1565533 * (4 * N) = 4 * (1565533 * N) := by grind
  have eprod : 4 * (4000000 * unionPosDiffCount A Bset N) ≤
      4 * (1565533 * N + 1000000 * (aLen * aLen + bLen * bLen) + 20000000000) := Nat.mul_le_mul_left 4 hleech
  have esq : 2000000 * (2 * (aLen * aLen + bLen * bLen)) ≤ 2000000 * (n * n + 2 * n + 2) := Nat.mul_le_mul_left 2000000 hab_sq
  have eod : 4000000 * (4 * (aLen * bLen)) ≤ 4000000 * (n * n + 2 * n + 1) := Nat.mul_le_mul_left 4000000 hab_prod
  have hu_eq : (1565533 * (B + 1) + 16000000) * n = 1565533 * ((B + 1) * n) + 16000000 * n := by
    rw [Nat.add_mul, Nat.mul_assoc]
  rw [hu_eq]
  omega

/-- **Corollary (`alt_parity_odd_below_047285`, Scope `ODD-ALL`):**
    Unconditional `BND-13` ceiling on ALL strictly parity-alternating permutations (`2v + 1`):
      `16000000 * affineDistinctCount 2 1 n π ≤ 7565533 * n² + 19131066 * n + 84000000000`
    (`≤ 0.472846 n² + O(n) < 1/2`, ZERO `n₀`, ALL even and odd `n : Nat`). -/
theorem alt_parity_odd_below_047285 (n : Nat) (π : Nat → Nat)
    (hp : IsPerm n π) (halt : ∀ i, i + 1 < n → (π i + π (i + 1)) % 2 = 1) :
    16000000 * affineDistinctCount 2 1 n π ≤
      7565533 * (n * n) + 19131066 * n + 84000000000 :=
  alt_parity_2vB_below_047285 1 n (by decide) π hp halt

/-! ## Section 5: Distinct-Step Wing Lower Bound & Top-Quarter Parabolic Wing Injection -/

/-- Any `Nodup` list of positive integers `L` satisfies `2 * L.sum ≥ L.length * (L.length + 1)`. -/
theorem nodup_pos_sum_ge_tri : ∀ (L : List Nat), L.Nodup → (∀ x ∈ L, 1 ≤ x) →
    L.length * (L.length + 1) ≤ 2 * L.sum := by
  intro L
  -- Strong induction on L.length by extracting the maximum element!
  have hstrong : ∀ (k : Nat) (L : List Nat), L.length = k → L.Nodup → (∀ x ∈ L, 1 ≤ x) →
      k * (k + 1) ≤ 2 * L.sum := by
    intro k
    induction k with
    | zero => intro L hlen _ _; simp
    | succ m ih =>
      intro L hlen hnd hpos
      -- Every element of L is ≥ 1; either all elements ≤ m (impossible by pigeonhole on 1..m!) or ∃ x ∈ L, m + 1 ≤ x!
      have hex : ∃ x ∈ L, m + 1 ≤ x := by
        apply Classical.byContradiction
        intro hno
        have hsub : ∀ x ∈ L, x ∈ (List.range m).map (· + 1) := by
          intro x hx
          have hx1 := hpos x hx
          have hxm : x ≤ m := Classical.byContradiction fun hgt => hno ⟨x, hx, by omega⟩
          simp only [List.mem_map, List.mem_range]; exact ⟨x - 1, by omega, by omega⟩
        have hle := E34OE.length_le_of_nodup_subset hnd hsub
        simp only [List.length_map, List.length_range] at hle
        omega
      obtain ⟨x, hxL, hxm⟩ := hex
      -- Remove x from L via erase!
      let L' := L.filter (fun y => y != x)
      have hcount : L.countP (· == x) = 1 := by
        have hgo : ∀ (K : List Nat), K.Nodup → x ∈ K → K.countP (· == x) = 1 := by
          intro K hK hm; induction K with
          | nil => exact absurd hm List.not_mem_nil
          | cons a as iha =>
            have ⟨ha, has⟩ := List.nodup_cons.mp hK
            simp only [List.countP_cons]
            rcases List.mem_cons.mp hm with rfl | hmas
            · simp only [beq_self_eq_true, ↓reduceIte]
              have h0 : as.countP (· == x) = 0 := by
                have hgo0 : ∀ (M : List Nat), x ∉ M → M.countP (· == x) = 0 := by
                  intro M hM; induction M with
                  | nil => rfl
                  | cons b bs ihb =>
                    simp only [List.countP_cons]
                    have hne : (b == x) = false := by
                      cases hc : (b == x)
                      · rfl
                      · exact False.elim (hM ((beq_iff_eq.mp hc) ▸ List.mem_cons_self))
                    rw [hne]; exact ihb (fun hb => hM (List.mem_cons_of_mem b hb))
                exact hgo0 as ha
              omega
            · have hne : (a == x) = false := by
                cases hc : (a == x)
                · rfl
                · exact False.elim (ha ((beq_iff_eq.mp hc) ▸ hmas))
              rw [hne]; exact iha has hmas
        exact hgo L hnd hxL
      have hsplit_len : L.length = L'.length + L.countP (· == x) := by
        dsimp [L']
        have hgo : ∀ (K : List Nat), K.length = (K.filter (fun y => y != x)).length + K.countP (· == x) := by
          intro K; induction K with
          | nil => rfl
          | cons a as iha =>
            simp only [List.length_cons, List.filter_cons, List.countP_cons]
            cases hc : (a == x)
            · have hne : (a != x) = true := by simp [bne, hc]
              simp only [hne, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
            · have hne : (a != x) = false := by simp [bne, hc]
              simp only [hne, Bool.false_eq_true, ↓reduceIte]; omega
        exact hgo L
      have hsplit_sum : L.sum = L'.sum + x * L.countP (· == x) := by
        dsimp [L']
        have hgo : ∀ (K : List Nat), K.sum = (K.filter (fun y => y != x)).sum + x * K.countP (· == x) := by
          intro K; induction K with
          | nil => simp
          | cons a as iha =>
            simp only [List.sum_cons, List.filter_cons, List.countP_cons]
            cases hc : (a == x)
            · have hne : (a != x) = true := by simp [bne, hc]
              simp only [hne, Bool.false_eq_true, ↓reduceIte, List.sum_cons, Nat.add_zero]; omega
            · have hae : a = x := beq_iff_eq.mp hc
              have hne : (a != x) = false := by simp [bne, hc]
              subst hae; simp only [hne, Bool.false_eq_true, ↓reduceIte]; grind
        exact hgo L
      have hnd' : L'.Nodup := by
        dsimp [L']
        have hgo : ∀ (K : List Nat), K.Nodup → (K.filter (fun y => y != x)).Nodup := by
          intro K; induction K with
          | nil => intro _; exact List.nodup_nil
          | cons a as iha =>
            intro h; have ⟨ha, has⟩ := List.nodup_cons.mp h
            simp only [List.filter_cons]
            cases (a != x)
            · exact iha has
            · exact List.nodup_cons.mpr ⟨fun hm => ha (List.mem_filter.mp hm).1, iha has⟩
        exact hgo L hnd
      have hih := ih L' (by omega) hnd' (fun y hy => hpos y (List.mem_filter.mp hy).1)
      have he : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by grind
      have hxc : x * L.countP (· == x) = x := by rw [hcount, Nat.mul_one]
      omega
  exact hstrong L.length L rfl

/-- **Distinct-Step Wing Prefix-Sum Lower Bound (`wing_prefix_sum_lower_bound`):**
    For EVERY `IsPerm n π` and `a + b ≤ n`:
      `2 * (P(a) + (T - P(n - b))) ≥ (a + b) * (a + b + 1)`
    (because the `a` left-wing steps and `b` right-wing steps are `a + b` distinct positive integers!). -/
theorem wing_prefix_sum_lower_bound (n a b : Nat) (π : Nat → Nat) (hp : IsPerm n π) (hab : a + b ≤ n) :
    (a + b) * (a + b + 1) ≤ 2 * (rangeSum π 0 a + (rangeSum π 0 n - rangeSum π 0 (n - b))) := by
  have hsum_range : ∀ (u k : Nat), rangeSum π u k = ((List.range k).map (fun i => π (u + i))).sum := by
    intro u k; induction k with
    | zero => rfl
    | succ r ihr =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [rangeSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ihr]; omega
  have htail : rangeSum π 0 n - rangeSum π 0 (n - b) = rangeSum π (n - b) b := by
    have hsp := E34OE.rangeSum_add π 0 (n - b) b
    have he : n - b + b = n := by omega
    rw [he] at hsp
    simp only [Nat.zero_add] at hsp
    omega
  rw [htail, hsum_range 0 a, hsum_range (n - b) b]
  let L : List Nat := (List.range a).map (fun i => π (0 + i)) ++ (List.range b).map (fun i => π (n - b + i))
  have hL_len : L.length = a + b := by simp [L]
  have hL_sum : L.sum = ((List.range a).map (fun i => π (0 + i))).sum + ((List.range b).map (fun i => π (n - b + i))).sum := by
    simp [L]
  have hL_pos : ∀ x ∈ L, 1 ≤ x := by
    intro x hx; simp only [L, List.mem_append, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact (hp.1 (0 + i) (by omega)).1
    · exact (hp.1 (n - b + i) (by omega)).1
  have hL_nd : L.Nodup := by
    have h1 : ((List.range a).map (fun i => π (0 + i))).Nodup :=
      E34OE.nodup_map_on _ _ List.nodup_range (fun i hi j hj heq => by
        rw [List.mem_range] at hi hj
        have := hp.2.1 (0 + i) (0 + j) (by omega) (by omega) heq; omega)
    have h2 : ((List.range b).map (fun i => π (n - b + i))).Nodup :=
      E34OE.nodup_map_on _ _ List.nodup_range (fun i hi j hj heq => by
        rw [List.mem_range] at hi hj
        have := hp.2.1 (n - b + i) (n - b + j) (by omega) (by omega) heq; omega)
    have hdisj : ∀ x ∈ (List.range a).map (fun i => π (0 + i)),
        x ∉ (List.range b).map (fun i => π (n - b + i)) := by
      intro x hx1 hx2
      simp only [List.mem_map, List.mem_range] at hx1 hx2
      obtain ⟨i, hi, rfl⟩ := hx1
      obtain ⟨j, hj, heq⟩ := hx2
      have := hp.2.1 (n - b + j) (0 + i) (by omega) (by omega) heq
      omega
    have happ : ∀ (l1 l2 : List Nat), l1.Nodup → l2.Nodup → (∀ x ∈ l1, x ∉ l2) → (l1 ++ l2).Nodup := by
      intro l1 l2; induction l1 with
      | nil => intro _ h2 _; exact h2
      | cons x xs ih =>
        intro hl1 hl2 hd
        have ⟨hx, hxs⟩ := List.nodup_cons.mp hl1
        simp only [List.cons_append, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hxs hl2 (fun y hy => hd y (List.mem_cons_of_mem x hy))⟩
        rcases List.mem_append.mp hm with ha | hb
        · exact hx ha
        · exact hd x List.mem_cons_self hb
    exact happ _ _ h1 h2 hdisj
  have htri := nodup_pos_sum_ge_tri L hL_nd hL_pos
  rw [hL_len, hL_sum] at htri
  exact htri

/-- Wing prefix sumset `A + B` (`0 ≤ a, b ≤ m`) for the left wing `A_a = P(a)` and right wing
    `B_b = T - P(n - b)`. -/
def wingABSumList (n m : Nat) (π : Nat → Nat) : List Nat :=
  let T := rangeSum π 0 n
  (List.range (m + 1)).flatMap fun a =>
    (List.range (m + 1)).map fun b => rangeSum π 0 a + (T - rangeSum π 0 (n - b))

/-- Exact collision count `(m + 1)² - |A + B|` of the tip-wing sumset `A + B`. -/
def wingABCollisions (n m : Nat) (π : Nat → Nat) : Nat :=
  (m + 1) * (m + 1) - (wingABSumList n m π).eraseDups.length

private theorem wingABSumList_length (n m : Nat) (π : Nat → Nat) :
    (wingABSumList n m π).length = (m + 1) * (m + 1) := by
  unfold wingABSumList
  have hfm : ∀ (L : List Nat) (k : Nat) (g : Nat → List Nat),
      (∀ x ∈ L, (g x).length = k) → (L.flatMap g).length = L.length * k := by
    intro L k g h; induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy)), Nat.succ_mul]
      omega
  rw [hfm _ (m + 1) _ (fun _ _ => by simp), List.length_range]

private theorem list_len_sub_eraseDups_eq_sum_excess (L : List Nat) :
    L.length - L.eraseDups.length = (L.eraseDups.map (fun d => L.countP (· == d) - 1)).sum := by
  have h1 : (L.eraseDups.map (fun d => L.countP (· == d))).sum = L.length := by
    have hgo : ∀ (D K : List Nat), D.Nodup → (∀ x ∈ K, x ∈ D) → (D.map (fun d => K.countP (· == d))).sum = K.length := by
      intro D K hnd hcov; induction K with
      | nil =>
        have : ∀ (M : List Nat), (M.map (fun _ => 0)).sum = 0 := fun M => by
          induction M with | nil => rfl | cons _ ms ihm => simp [ihm]
        exact this D
      | cons x xs ih =>
        have hx : x ∈ D := hcov x List.mem_cons_self
        have hstep : (D.map (fun d => (x :: xs).countP (· == d))).sum =
            (D.map (fun d => (if x == d then 1 else 0) + xs.countP (· == d))).sum := by
          congr 1; apply List.map_congr_left; intro d _
          simp only [List.countP_cons]; cases (x == d) <;> omega
        have hadd : ∀ (M : List Nat) (f g : Nat → Nat), (M.map (fun d => f d + g d)).sum = (M.map f).sum + (M.map g).sum := by
          intro M f g; induction M with | nil => rfl | cons a as iha => simp only [List.map_cons, List.sum_cons, iha]; omega
        rw [hstep, hadd, ih (fun y hy => hcov y (List.mem_cons_of_mem x hy))]
        have hdel : ∀ (M : List Nat), M.Nodup → (M.map (fun d => if x == d then 1 else 0)).sum = if x ∈ M then 1 else 0 := by
          intro M hM; induction M with
          | nil => simp
          | cons a as iha =>
            have ⟨ha, has⟩ := List.nodup_cons.mp hM
            simp only [List.map_cons, List.sum_cons, iha has]
            by_cases hxa : x = a
            · subst hxa; simp [ha]
            · have hbf : (x == a) = false := by
                cases hc : (x == a)
                · rfl
                · exact False.elim (hxa (beq_iff_eq.mp hc))
              have hmem : (x ∈ a :: as) ↔ x ∈ as := by simp [hxa]
              rw [hbf]; simp [hmem]
        rw [hdel D hnd]; simp [hx]; omega
    exact hgo L.eraseDups L (E34TwoAxis.eraseDups_nodup L) (fun x hx => (E34TwoAxis.mem_eraseDups_iff L x).mpr hx)
  have h2 : (L.eraseDups.map (fun d => 1 + (L.countP (· == d) - 1))).sum =
      (L.eraseDups.map (fun d => L.countP (· == d))).sum := by
    congr 1; apply List.map_congr_left; intro d hd
    have hmem := (E34TwoAxis.mem_eraseDups_iff L d).mp hd
    have hpos : 1 ≤ L.countP (· == d) := by
      have hgo : ∀ (K : List Nat), d ∈ K → 1 ≤ K.countP (· == d) := by
        intro K hm; induction K with
        | nil => exact absurd hm List.not_mem_nil
        | cons a as iha =>
          simp only [List.countP_cons]
          rcases List.mem_cons.mp hm with rfl | hmas
          · simp
          · cases (a == d) <;> simp <;> have := iha hmas <;> omega
      exact hgo L hmem
    omega
  have h3 : ∀ (M : List Nat) (f : Nat → Nat), (M.map (fun d => 1 + f d)).sum = M.length + (M.map f).sum := by
    intro M f; induction M with | nil => simp | cons a as iha => simp only [List.map_cons, List.sum_cons, List.length_cons, iha]; omega
  rw [h3] at h2
  omega

/-- **Parabolic Tip-Wing Injection into Top-Quarter Collisions (`wing_AB_collisions_le_topQuarterExcess`):**
    If `2 * m < n` and the two wing tips satisfy `4 * (P(m) + (T - P(n - m))) ≤ T` (so every
    wing-to-wing run `P(n - b) - P(a) = T - (A_a + B_b)` lands in the top quarter `[3T/4, T]`),
    then EVERY collision in `A + B` is a distinct excess collision in `topQuarterExcessCollisions n π`! -/
theorem wing_AB_collisions_le_topQuarterExcess (n m : Nat) (π : Nat → Nat) (hp : IsPerm n π)
    (hm : 2 * m < n)
    (hwing : 4 * (rangeSum π 0 m + (rangeSum π 0 n - rangeSum π 0 (n - m))) ≤ rangeSum π 0 n) :
    wingABCollisions n m π ≤ topQuarterExcessCollisions n π := by
  let T := rangeSum π 0 n
  have hT_pos : 1 ≤ T := by
    have h2T := perm_total_eq n π hp
    have hn1 : 1 ≤ n := by omega
    have hmul : 1 * 2 ≤ n * (n + 1) := Nat.mul_le_mul hn1 (by omega)
    omega
  let W := wingABSumList n m π
  have hW_len := wingABSumList_length n m π
  unfold wingABCollisions
  rw [← hW_len, list_len_sub_eraseDups_eq_sum_excess W]
  -- Every w ∈ W satisfies 4 * w ≤ T (so s := T - w satisfies 3 * T ≤ 4 * s, 1 ≤ s ≤ T),
  -- and W.countP (· == w) ≤ runMult n π (T - w)!
  have hmono_pre : ∀ i j, i ≤ j → rangeSum π 0 i ≤ rangeSum π 0 j := by
    intro i j hij
    have hsp := E34OE.rangeSum_add π 0 i (j - i)
    have he : i + (j - i) = j := by omega
    rw [he] at hsp; omega
  have hW_bd : ∀ w ∈ W, 4 * w ≤ T := by
    intro w hw
    simp only [W, wingABSumList, List.mem_flatMap, List.mem_map, List.mem_range] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := hw
    have h1 := hmono_pre a m (by omega)
    have h2 := hmono_pre (n - m) (n - b) (by omega)
    have h3 := hmono_pre (n - b) n (by omega)
    omega
  -- Pointwise multiplicity domination: W.countP (· == w) ≤ runMult n π (T - w)!
  have hmult_dom : ∀ w, 4 * w ≤ T → W.countP (· == w) ≤ runMult n π (T - w) := by
    intro w hw4
    unfold W wingABSumList runMult allConsecSums
    have hcp_fm : ∀ (L : List Nat) (g : Nat → List Nat) (p : Nat → Bool),
        (L.flatMap g).countP p = (L.map (fun x => (g x).countP p)).sum := by
      intro L g p; induction L with
      | nil => rfl
      | cons x xs ih => simp only [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons, ih]
    rw [hcp_fm, hcp_fm]
    -- Split outer sum over List.range n at m + 1 ≤ n!
    have hsp : List.range n = List.range (m + 1) ++ (List.range (n - (m + 1))).map (fun k => m + 1 + k) := by
      have hgen : ∀ (a b : Nat), List.range (a + b) = List.range a ++ (List.range b).map (fun k => a + k) := by
        intro a b; induction b with
        | zero => simp
        | succ k ih =>
          rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append, List.append_assoc]
          simp
      have he : m + 1 + (n - (m + 1)) = n := by omega
      conv => lhs; rw [← he]
      exact hgen (m + 1) (n - (m + 1))
    rw [hsp, List.map_append, List.sum_append]
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    -- Compare term by term for a ∈ [0, m]!
    have hmap_le : ∀ (L : List Nat) (f g : Nat → Nat), (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum := by
      intro L f g h; induction L with
      | nil => exact Nat.le_refl 0
      | cons x xs ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))
    apply hmap_le; intro a ha
    rw [List.mem_range] at ha
    -- For fixed a ≤ m, each b ≤ m injects via d := n - b - a - 1 < n - a into List.range (n - a)
    -- with segSum π a (a + d) = P(n - b) - P(a) = T - (P(a) + (T - P(n - b)))!
    have hcp_map : ∀ (L : List Nat) (f : Nat → Nat) (p : Nat → Bool),
        (L.map f).countP p = (L.filter (fun x => p (f x))).length := by
      intro L f p; induction L with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons, List.countP_cons, List.filter_cons, ih]; cases p (f x) <;> simp
    rw [hcp_map, hcp_map]
    let L1 := (List.range (m + 1)).filter (fun b => (rangeSum π 0 a + (T - rangeSum π 0 (n - b)) == w))
    let L2 := (List.range (n - a)).filter (fun d => (segSum π a (a + d) == T - w))
    change L1.length ≤ L2.length
    have hnd1 : L1.Nodup := by
      have hndf : ∀ (p : Nat → Bool) (L : List Nat), L.Nodup → (L.filter p).Nodup := by
        intro p L; induction L with
        | nil => intro _; exact List.nodup_nil
        | cons x xs ih =>
          intro h; have ⟨hx, hxs⟩ := List.nodup_cons.mp h
          simp only [List.filter_cons]
          cases p x
          · exact ih hxs
          · exact List.nodup_cons.mpr ⟨fun hm => hx (List.mem_filter.mp hm).1, ih hxs⟩
      exact hndf _ _ List.nodup_range
    let g : Nat → Nat := fun b => n - b - a - 1
    have hnd_map : (L1.map g).Nodup :=
      E34OE.nodup_map_on g L1 hnd1 (fun b1 hb1 b2 hb2 heq => by
        have hb1' := List.mem_range.mp (List.mem_filter.mp hb1).1
        have hb2' := List.mem_range.mp (List.mem_filter.mp hb2).1
        dsimp [g] at heq; omega)
    have hlen_map : (L1.map g).length = L1.length := List.length_map g
    rw [← hlen_map]
    apply E34OE.length_le_of_nodup_subset hnd_map
    intro d hd
    rw [List.mem_map] at hd
    obtain ⟨b, hbL1, rfl⟩ := hd
    have ⟨hbR, hbEq⟩ := List.mem_filter.mp hbL1
    have hbm : b < m + 1 := List.mem_range.mp hbR
    have hweq : rangeSum π 0 a + (T - rangeSum π 0 (n - b)) = w := beq_iff_eq.mp hbEq
    have hseg := E34OE.seg_eq π a (g b)
    have hidx : a + (g b + 1) = n - b := by dsimp [g]; omega
    rw [hidx] at hseg
    have hle1 := hmono_pre a (n - b) (by omega)
    have hle2 := hmono_pre (n - b) n (by omega)
    have hseg_val : segSum π a (a + g b) = T - w := by omega
    rw [List.mem_filter, List.mem_range]
    exact ⟨by dsimp [g]; omega, beq_iff_eq.mpr hseg_val⟩
  -- Map each w ∈ W.eraseDups injectively to s := T - w ∈ [1, T] (index s - 1 < T)!
  have hsum_range_eq : topQuarterExcessCollisions n π =
      ((List.range T).map (fun i => if 3 * T ≤ 4 * (i + 1) then runMult n π (i + 1) - 1 else 0)).sum := by
    unfold topQuarterExcessCollisions
    have hgen : ∀ (f : Nat → Nat) (k : Nat), sumTo f k = ((List.range k).map f).sum := by
      intro f k; induction k with
      | zero => rfl
      | succ r ihr => rw [List.range_succ, List.map_append, List.sum_append, ← ihr]; simp [sumTo]
    exact hgen _ T
  rw [hsum_range_eq]
  -- Each w ∈ W.eraseDups maps to i := T - w - 1 < T injectively, with W.countP(w) - 1 ≤ f(T - w - 1)!
  let f : Nat → Nat := fun i => if 3 * T ≤ 4 * (i + 1) then runMult n π (i + 1) - 1 else 0
  have hsub_sum : ∀ (D K : List Nat), D.Nodup → (∀ x ∈ D, x ∈ K) → (D.map f).sum ≤ (K.map f).sum := by
    intro D K hnd hsub
    induction D generalizing K with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      have hxK : x ∈ K := hsub x List.mem_cons_self
      let K' := K.filter (fun y => y != x)
      have hK_ge : (K.map f).sum ≥ f x + (K'.map f).sum := by
        have hle_sub : ∀ (a : Nat) (N : List Nat), ((N.filter (fun y => y != a)).map f).sum ≤ (N.map f).sum := by
          intro a N; induction N with
          | nil => exact Nat.le_refl 0
          | cons b bs ihb =>
            simp only [List.filter_cons, List.map_cons, List.sum_cons]
            cases (b != a) <;> simp <;> omega
        have hgo : ∀ (M : List Nat), x ∈ M → f x + ((M.filter (fun y => y != x)).map f).sum ≤ (M.map f).sum := by
          intro M hm; induction M with
          | nil => exact absurd hm List.not_mem_nil
          | cons a as iha =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons]
            rcases List.mem_cons.mp hm with rfl | hmas
            · have hne : (x != x) = false := by simp [bne]
              simp only [hne, Bool.false_eq_true, ↓reduceIte]
              have := hle_sub x as; omega
            · cases hc : (a == x)
              · have hne : (a != x) = true := by simp [bne, hc]
                simp only [hne, ↓reduceIte, List.map_cons, List.sum_cons]
                have := iha hmas; omega
              · have hae : a = x := beq_iff_eq.mp hc
                subst hae
                have hne : (a != a) = false := by simp [bne]
                simp only [hne, Bool.false_eq_true, ↓reduceIte]
                have := hle_sub a as; omega
        exact hgo K hxK
      have hih := ih K' hxs (fun y hy => by
        rw [List.mem_filter]
        refine ⟨hsub y (List.mem_cons_of_mem x hy), ?_⟩
        simp only [bne]
        cases hc : (y == x)
        · rfl
        · exact False.elim (hx ((beq_iff_eq.mp hc) ▸ hy)))
      simp only [List.map_cons, List.sum_cons]
      omega
  let mapped : List Nat := W.eraseDups.map (fun w => T - w - 1)
  have hmap_nd : mapped.Nodup :=
    E34OE.nodup_map_on _ _ (E34TwoAxis.eraseDups_nodup W) (fun w1 hw1 w2 hw2 heq => by
      have h1 := hW_bd w1 ((E34TwoAxis.mem_eraseDups_iff W w1).mp hw1)
      have h2 := hW_bd w2 ((E34TwoAxis.mem_eraseDups_iff W w2).mp hw2)
      omega)
  have hmap_sub : ∀ x ∈ mapped, x ∈ List.range T := by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨w, hw, rfl⟩ := hx
    have h4 := hW_bd w ((E34TwoAxis.mem_eraseDups_iff W w).mp hw)
    rw [List.mem_range]; omega
  have h1 : (W.eraseDups.map (fun w => W.countP (· == w) - 1)).sum ≤ (mapped.map f).sum := by
    have hcomp : mapped.map f = W.eraseDups.map (fun w => f (T - w - 1)) := by
      simp only [mapped, List.map_map]; rfl
    rw [hcomp]
    have hmap_le : ∀ (L : List Nat) (g1 g2 : Nat → Nat), (∀ x ∈ L, g1 x ≤ g2 x) → (L.map g1).sum ≤ (L.map g2).sum := by
      intro L g1 g2 h; induction L with
      | nil => exact Nat.le_refl 0
      | cons x xs ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))
    apply hmap_le; intro w hw
    have h4 := hW_bd w ((E34TwoAxis.mem_eraseDups_iff W w).mp hw)
    have hdom := hmult_dom w h4
    dsimp [f]
    have he : T - w - 1 + 1 = T - w := by omega
    rw [he]
    have hq : 3 * T ≤ 4 * (T - w) := by omega
    simp only [hq, ↓reduceIte]; omega
  exact Nat.le_trans h1 (hsub_sum mapped (List.range T) hmap_nd hmap_sub)

/-- **Parabolic Tip-Wing Transfer to Erdős #34 at `499/500 = 0.998` Weight:**
    Whenever `n ≥ N_all`, `2 * m < n`, and `4 * (P(m) + (T - P(n - m))) ≤ T`, tip-wing `A + B`
    collisions subtract directly from `0.43785 n²` at weight `499/500 = 0.998`:
      `S(π) + (499/500) * wingABCollisions n m π + mode1ShapeTax n π ≤ 0.43785 n² + C_all n`! -/
theorem wing_AB_collisions_transfer_to_erdos34 :
    ∃ N_all C_all : Nat, N0_tab E34AllUpper.certTab ≤ N_all ∧
      ∀ (n m : Nat) (π : Nat → Nat), IsPerm n π → N_all ≤ n → 2 * m < n →
        4 * (rangeSum π 0 m + (rangeSum π 0 n - rangeSum π 0 (n - m))) ≤ rangeSum π 0 n →
        Q.ofNat (distinctSumCount n π) +
        qOfScaled 499 500 (by decide) * Q.ofNat (wingABCollisions n m π) +
        mode1ShapeTax n π ≤q
          Q.ofNat (n * n) * qOfScaled 4378500 SU SU_pos + Q.ofNat (C_all * n) := by
  obtain ⟨N_all, C_all, hN0, hM⟩ := unifying_master_bound_with_shape_tax
  refine ⟨N_all, C_all, hN0, fun n m π hp hn hm hwing => ?_⟩
  have h1 := hM n π hp hn
  have h2 := allUpper_topQuarter_excess_le_slack n π hp (Nat.le_trans hN0 hn)
  have h3 : Q.ofNat (wingABCollisions n m π) ≤q Q.ofNat (topQuarterExcessCollisions n π) := by
    have := wing_AB_collisions_le_topQuarterExcess n m π hp hm hwing
    simp only [Q.ofNat, Q.le]; omega
  have h4 := Q.le_trans
    (Q.mul_le_mul_of_nonneg_left (by simp only [qOfScaled, Q.zero, Q.ofInt, Q.le]; decide) h3) h2
  exact Q.le_trans (Q.add_le_add (Q.add_le_add (Q.le_refl _) h4) (Q.le_refl _)) h1

end E34Unifying

-- Axiom audit: every exported theorem must depend ONLY on standard Lean axioms
-- (`[propext, Classical.choice, Quot.sound]`, or empty).
#print axioms E34Unifying.topQuarterExcess_le_top45Excess
#print axioms E34Unifying.upperHalfExcess_eq_mid_add_top45
#print axioms E34Unifying.h_lowerFifth_bern
#print axioms E34Unifying.lowerFifth_bern_sound
#print axioms E34Unifying.h_top45_bern
#print axioms E34Unifying.top45_bern_sound
#print axioms E34Unifying.h_lowerFifth_rows
#print axioms E34Unifying.h_top45_rows
#print axioms E34Unifying.allUpper_lowerFifth_cos_ge
#print axioms E34Unifying.allUpper_top45_cos_le
#print axioms E34Unifying.allUpperLambda_lowerFifth_ge
#print axioms E34Unifying.allUpperLambda_top45_le
#print axioms E34Unifying.allUpperLambda_upperHalf_le
#print axioms E34Unifying.allUpper_three_band_le_slack
#print axioms E34Unifying.allUpper_holes_and_collisions_le_slack
#print axioms E34Unifying.allUpper_top45_excess_le_slack
#print axioms E34Unifying.allUpper_topQuarter_excess_le_slack
#print axioms E34Unifying.mode1ShapeTax_nonneg
#print axioms E34Unifying.mode1BoxDist_nonneg
#print axioms E34Unifying.mode1ShapeTax_rev
#print axioms E34Unifying.unifying_master_bound_with_shape_tax
#print axioms E34Unifying.unifying_four_way_conservation_bound
#print axioms E34Unifying.unclipped_transfer_holes_and_upperHalf
#print axioms E34Unifying.unclipped_transfer_006_upperHalf
#print axioms E34Unifying.unclipped_transfer_top45
#print axioms E34Unifying.unclipped_transfer_006_top45
#print axioms E34Unifying.affine2B_fejer_quadratic_ceiling
#print axioms E34Unifying.isPerm_padShiftPerm
#print axioms E34Unifying.affineDistinctCount_1_le_padShift
#print axioms E34Unifying.padShiftPerm_gpRe_close
#print axioms E34Unifying.all_affine_le2_joint_093677
#print axioms E34Unifying.erdos34_plus_odd_joint_continuous_093677
#print axioms E34Unifying.unionPosDiffCount_stable_leech
#print axioms E34Unifying.alt_parity_2vB_below_047285
#print axioms E34Unifying.alt_parity_odd_below_047285
#print axioms E34Unifying.nodup_pos_sum_ge_tri
#print axioms E34Unifying.wing_prefix_sum_lower_bound
#print axioms E34Unifying.wing_AB_collisions_le_topQuarterExcess
#print axioms E34Unifying.wing_AB_collisions_transfer_to_erdos34

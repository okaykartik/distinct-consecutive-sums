/-
  Erdős Problem #34 vs. Odd Problem: Unconditional Quadratic Separation (`CNT-34 ✓`, `L117`, `BND-23 ✓` + `BND-33 ✓`).
  Init-only Core Lean 4 (v4.37.0): ZERO Mathlib, ZERO `Real`, ZERO `Complex`, ZERO `AnalyticBridge`,
  ZERO `FloorBridge`, ZERO Weil bound, ZERO Erdős–Turán–Koksma, ZERO isotropic discrepancy,
  ZERO `sorry`, ZERO `native_decide`.

  Imports:
  - `OpenChainCore`: Sections A–B (`qualifying_10007`, `hensel_prim_root`, `open_chain_proposition`).
  - `RationalFourier`: Pure `RatQ`/`QC` Pythagorean circle, approximate roots of unity,
    geometric-sum cancellation, and `d`-dimensional Fejér box majorant (`fejerBox_upper_bound`).
  - `OpenChainCharSums`: Section C (`char_sum_2d_bound`, `char_sum_6d_bound`).
  - `AllUpperEndToEnd`: Unconditional Erdős #34 upper bound `≤ 4378500 / 10^7` (`BND-33 ✓`).

  Contents of this file:
  - Section D: Asymptotic `N_E` and `N_O1`/`N_O2` bounds via 2D/6D rational Fejér box covering
    (`K1_K0_asymptotic_bound`, `NO_asymptotic_bound`).
  - Section E: Exported capstone theorems (`odd_open_chain_prime_power_lower_bound`,
    `odd_open_chain_interval_lower_bound`, `unconditional_odd_strictly_above_erdos34`)
    and `#print axioms` verification.
-/
import OEUpper
import OpenChainCore
import RationalFourier
import OpenChainCharSums
import AllUpperEndToEnd

set_option autoImplicit false
set_option maxHeartbeats 8000000

namespace E34UncondSep
open E34OE E34RatFourier E34RatFourier.QC E34RatFourier.PythCircle E34AllUpper

-- ============================================================================
-- SECTION D: RATIONAL FEJÉR BOX BOUNDS (`K1_K0_asymptotic_bound`, `NO_asymptotic_bound`)
-- ============================================================================

/-- Elementary exponential growth: `2 ≤ a → n ≤ a ^ n`. -/
private theorem pow_ge_self (a : Nat) (ha : 2 ≤ a) : ∀ n : Nat, n ≤ a ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := pow_ge_self a ha n
    have hpos : 1 ≤ a ^ n := Nat.pow_pos (by omega)
    rw [Nat.pow_succ]
    have h2 : a ^ n * 2 ≤ a ^ n * a := Nat.mul_le_mul_left _ ha
    omega

/-- Rational Bernoulli inequality: `0 ≤ δ → 1 - δ ≤ c → n * δ ≤ 1 → 1 - n * δ ≤ ratPow c n`. -/
private theorem ratPow_bernoulli (c δ : RatQ) (hδ0 : 0 ≤ δ) (hc : 1 - δ ≤ c) :
    ∀ n : Nat, RatQ.ofNat n * δ ≤ 1 → (1 : RatQ) - RatQ.ofNat n * δ ≤ ratPow c n
  | 0, _ => by
    simp only [ratPow, RatQ.ofNat_zero, RatQ.zero_mul, RatQ.sub_eq_add_neg]
    have hneg0 : -(0 : RatQ) = 0 := by
      have := RatQ.add_neg_cancel (0 : RatQ); rwa [RatQ.zero_add] at this
    rw [hneg0, RatQ.add_zero]; exact RatQ.le_refl 1
  | n + 1, hn1 => by
    have hle_n : RatQ.ofNat n * δ ≤ RatQ.ofNat (n + 1) * δ :=
      RatQ.mul_le_mul_of_nonneg_right ((RatQ.ofNat_le_iff _ _).mpr (by omega)) hδ0
    have hn : RatQ.ofNat n * δ ≤ 1 := RatQ.le_trans hle_n hn1
    have h1_le : δ ≤ 1 := by
      have h1 := RatQ.mul_le_mul_of_nonneg_right ((RatQ.ofNat_le_iff 1 (n + 1)).mpr (by omega)) hδ0
      rw [RatQ.ofNat_one, RatQ.one_mul] at h1
      exact RatQ.le_trans h1 hn1
    have hih := ratPow_bernoulli c δ hδ0 hc n hn
    have h1mδ_nn : (0 : RatQ) ≤ 1 - δ := RatQ.sub_nonneg.mpr h1_le
    have h1mnδ_nn : (0 : RatQ) ≤ 1 - RatQ.ofNat n * δ := RatQ.sub_nonneg.mpr hn
    have hc_nn : (0 : RatQ) ≤ c := RatQ.le_trans h1mδ_nn hc
    have hprod_le : (1 - δ) * (1 - RatQ.ofNat n * δ) ≤ c * ratPow c n :=
      RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right hc h1mnδ_nn)
        (RatQ.mul_le_mul_of_nonneg_left hih hc_nn)
    have hexpand : (1 : RatQ) - RatQ.ofNat (n + 1) * δ ≤ (1 - δ) * (1 - RatQ.ofNat n * δ) := by
      have hsq_nn : (0 : RatQ) ≤ RatQ.ofNat n * (δ * δ) :=
        RatQ.mul_nonneg (RatQ.ofNat_nonneg n) (RatQ.mul_nonneg hδ0 hδ0)
      have heq : (1 - δ) * (1 - RatQ.ofNat n * δ) =
          (1 - RatQ.ofNat (n + 1) * δ) + RatQ.ofNat n * (δ * δ) := by
        rw [RatQ.sub_mul, RatQ.one_mul, RatQ.mul_sub, RatQ.mul_one, RatQ.ofNat_add, RatQ.ofNat_one, RatQ.add_mul, RatQ.one_mul]
        have hm : δ * (RatQ.ofNat n * δ) = RatQ.ofNat n * (δ * δ) := by ac_rfl
        rw [hm]
        simp only [RatQ.sub_eq_add_neg]
        have hneg_add : ∀ x y : RatQ, -(x + y) = -x + -y := fun x y => by
          have h1 : (x + y) + (-x + -y) = 0 := by
            calc (x + y) + (-x + -y) = (x + -x) + (y + -y) := by ac_rfl
              _ = 0 + 0 := by rw [RatQ.add_neg_cancel, RatQ.add_neg_cancel]
              _ = 0 := RatQ.add_zero 0
          have h2 := congrArg (fun z => -(x + y) + z) h1
          rw [← RatQ.add_assoc, RatQ.add_comm (-(x + y)), RatQ.add_neg_cancel, RatQ.zero_add, RatQ.add_zero] at h2
          exact h2.symm
        have hneg_neg : ∀ x : RatQ, -(-x) = x := fun x => by
          have h1 := RatQ.add_neg_cancel (-x)
          have h2 := congrArg (fun z => x + z) h1
          rw [← RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.zero_add, RatQ.add_zero] at h2
          exact h2
        rw [hneg_add, hneg_add, hneg_neg]
        ac_rfl
      rw [heq]
      have h0 := RatQ.add_le_add (RatQ.le_refl ((1 : RatQ) - RatQ.ofNat (n + 1) * δ)) hsq_nn
      rwa [RatQ.add_zero] at h0
    exact RatQ.le_trans hexpand hprod_le

/-- Elementary 6th-power bound: `10 * a ≤ b → (b + a)^6 ≤ (b + 11 * a) * b^5`. -/
private theorem add_pow6_le {b a : Nat} (h : 10 * a ≤ b) :
    (b + a) ^ 6 ≤ (b + 11 * a) * b ^ 5 := by
  have hstep : ∀ c : Nat, c ≤ 10 → (b + a) * (b + c * a) ≤ (b + (c + 2) * a) * b := by
    intro c hc
    have hca : c * a * a ≤ b * a := Nat.mul_le_mul_right a (Nat.le_trans (Nat.mul_le_mul_right a hc) h)
    have hL : (b + a) * (b + c * a) = b * b + (c + 1) * a * b + c * a * a := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.add_mul]
      have e1 : b * (c * a) = c * a * b := by ac_rfl
      have e3 : a * (c * a) = c * a * a := by ac_rfl
      rw [e1, e3]; omega
    have hR : (b + (c + 2) * a) * b = b * b + (c + 1) * a * b + b * a := by
      rw [Nat.add_mul, show c + 2 = (c + 1) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.add_mul]
      have e1 : a * b = b * a := Nat.mul_comm a b
      rw [e1]; omega
    rw [hL, hR]; omega
  have p2 : (b + a) ^ 2 ≤ (b + 3 * a) * b := by
    have : (b + a) ^ 2 = (b + a) * (b + 1 * a) := by simp [Nat.pow_succ, Nat.one_mul]
    rw [this]; exact hstep 1 (by omega)
  have p3 : (b + a) ^ 3 ≤ (b + 5 * a) * b ^ 2 := by
    calc (b + a) ^ 3 = (b + a) * (b + a) ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ (b + a) * ((b + 3 * a) * b) := Nat.mul_le_mul_left _ p2
      _ = ((b + a) * (b + 3 * a)) * b := by ac_rfl
      _ ≤ ((b + 5 * a) * b) * b := Nat.mul_le_mul_right b (hstep 3 (by omega))
      _ = (b + 5 * a) * b ^ 2 := by simp [Nat.pow_succ, Nat.mul_assoc]
  have p4 : (b + a) ^ 4 ≤ (b + 7 * a) * b ^ 3 := by
    calc (b + a) ^ 4 = (b + a) * (b + a) ^ 3 := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ (b + a) * ((b + 5 * a) * b ^ 2) := Nat.mul_le_mul_left _ p3
      _ = ((b + a) * (b + 5 * a)) * b ^ 2 := by ac_rfl
      _ ≤ ((b + 7 * a) * b) * b ^ 2 := Nat.mul_le_mul_right _ (hstep 5 (by omega))
      _ = (b + 7 * a) * b ^ 3 := by simp [Nat.pow_succ, Nat.mul_assoc]
  have p5 : (b + a) ^ 5 ≤ (b + 9 * a) * b ^ 4 := by
    calc (b + a) ^ 5 = (b + a) * (b + a) ^ 4 := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ (b + a) * ((b + 7 * a) * b ^ 3) := Nat.mul_le_mul_left _ p4
      _ = ((b + a) * (b + 7 * a)) * b ^ 3 := by ac_rfl
      _ ≤ ((b + 9 * a) * b) * b ^ 3 := Nat.mul_le_mul_right _ (hstep 7 (by omega))
      _ = (b + 9 * a) * b ^ 4 := by simp [Nat.pow_succ, Nat.mul_assoc]
  calc (b + a) ^ 6 = (b + a) * (b + a) ^ 5 := by rw [Nat.pow_succ, Nat.mul_comm]
    _ ≤ (b + a) * ((b + 9 * a) * b ^ 4) := Nat.mul_le_mul_left _ p5
    _ = ((b + a) * (b + 9 * a)) * b ^ 4 := by ac_rfl
    _ ≤ ((b + 11 * a) * b) * b ^ 4 := Nat.mul_le_mul_right _ (hstep 9 (by omega))
    _ = (b + 11 * a) * b ^ 5 := by simp [Nat.pow_succ, Nat.mul_assoc]

/-- Shared 1D Fejér lower bound on `[a, b)` in clean `1 - 1 / S` form. -/
private theorem fejer_pad_lower {M L N d H a b pad S : Nat} {ζ : QC}
    (hN : 1 ≤ N) (hd : 1 ≤ d) (hM_eq : M = d * N) (hH : 1 ≤ H) (hLpos : 0 < L)
    (hns : normSq ζ = 1)
    (hM_err : NormLe (pow ζ M - 1) (RatQ.ofNat (4 * M) / RatQ.ofNat L))
    (hchord : ∀ t, 1 ≤ t → t < M →
      (1 / RatQ.ofNat 16) * ((RatQ.ofNat (Nat.min t (M - t)) / RatQ.ofNat M) *
        (RatQ.ofNat (Nat.min t (M - t)) / RatQ.ofNat M)) ≤ normSq (pow ζ t - 1))
    (hb : b ≤ N) (hpad2 : 2 ≤ pad) (hlen : b - a + 2 * pad ≤ N)
    (hL_big : 512 * M * M * M * (H + N + 1) ≤ L)
    (hS : 1 ≤ S)
    (hHS : 512 * N * S ≤ H * (pad - 1))
    (hLS : 128 * M * M * H * H * S ≤ L) :
    ∀ x, a ≤ x → x < b →
      (1 : RatQ) - 1 / RatQ.ofNat S ≤ fejerInterval (pow ζ d) N H a b pad x := by
  intro x hax hxb
  have hfe := fejerInterval_lower_on_interval hN hd hM_eq hH hLpos hns hM_err hchord
    hax hxb hb hpad2 hlen hL_big
  dsimp only at hfe
  apply RatQ.le_trans _ hfe
  have h1 : RatQ.ofNat (256 * N) / RatQ.ofNat (H * (pad - 1)) ≤ 1 / RatQ.ofNat (2 * S) := by
    rw [← RatQ.ofNat_one]
    apply ratQ_div_le_div_of_mul (Nat.mul_pos hH (by omega)) (by omega)
    rw [Nat.one_mul]
    calc 256 * N * (2 * S) = 512 * N * S := by ac_rfl
      _ ≤ H * (pad - 1) := hHS
  have h2 : RatQ.ofNat (64 * M * M * H * H) / RatQ.ofNat L ≤ 1 / RatQ.ofNat (2 * S) := by
    rw [← RatQ.ofNat_one]
    apply ratQ_div_le_div_of_mul hLpos (by omega)
    rw [Nat.one_mul]
    calc 64 * M * M * H * H * (2 * S) = 128 * M * M * H * H * S := by ac_rfl
      _ ≤ L := hLS
  have hsum : 1 / RatQ.ofNat (2 * S) + 1 / RatQ.ofNat (2 * S) = 1 / RatQ.ofNat S := by
    rw [← RatQ.add_div, ← RatQ.ofNat_one, ← RatQ.ofNat_add]
    exact ratQ_div_eq_div_of_mul (by omega) (by omega) (by omega)
  have h3 := RatQ.add_le_add h1 h2
  rw [hsum] at h3
  have hsub : ∀ (u v w : RatQ), v + w ≤ u → (1 : RatQ) - u ≤ (1 - v) - w := by
    intro u v w hvw
    have hneg_add : -(v + w) = -v + -w := by
      have ha : (v + w) + (-v + -w) = 0 := by
        calc (v + w) + (-v + -w) = (v + -v) + (w + -w) := by ac_rfl
          _ = 0 + 0 := by rw [RatQ.add_neg_cancel, RatQ.add_neg_cancel]
          _ = 0 := RatQ.add_zero 0
      have hb := congrArg (fun z => -(v + w) + z) ha
      rw [← RatQ.add_assoc, RatQ.add_comm (-(v + w)), RatQ.add_neg_cancel, RatQ.zero_add, RatQ.add_zero] at hb
      exact hb.symm
    simp only [RatQ.sub_eq_add_neg]
    rw [RatQ.add_assoc, ← hneg_add]
    exact RatQ.add_le_add (RatQ.le_refl 1) (RatQ.neg_le_neg hvw)
  exact hsub _ _ _ h3

/-- Cancel a positive rational `RatQ.ofNat a / RatQ.ofNat b` on the left of a `RatQ` inequality. -/
private theorem ratQ_le_of_mul_div_le {a b : Nat} {x y : RatQ} (ha : 0 < a) (hb : 0 < b)
    (h : (RatQ.ofNat a / RatQ.ofNat b) * x ≤ (RatQ.ofNat a / RatQ.ofNat b) * y) : x ≤ y := by
  have h1 := RatQ.mul_le_mul_of_nonneg_left h (RatQ.ofNat_nonneg b)
  have hcancel : ∀ z : RatQ, RatQ.ofNat b * ((RatQ.ofNat a / RatQ.ofNat b) * z) = RatQ.ofNat a * z := by
    intro z
    rw [← RatQ.mul_assoc, ratQ_mul_div, RatQ.mul_comm (RatQ.ofNat b),
        RatQ.mul_div_cancel (RatQ.ofNat a) (RatQ.ofNat b) (RatQ.ofNat_ne_zero hb)]
  rw [hcancel x, hcancel y] at h1
  have h1' : x * RatQ.ofNat a ≤ y * RatQ.ofNat a := by
    rw [RatQ.mul_comm x, RatQ.mul_comm y]; exact h1
  have h2 := RatQ.div_le_div_of_pos h1' (RatQ.ofNat_pos ha)
  rwa [RatQ.mul_div_cancel x (RatQ.ofNat a) (RatQ.ofNat_ne_zero ha),
       RatQ.mul_div_cancel y (RatQ.ofNat a) (RatQ.ofNat_ne_zero ha)] at h2

/-- **2D ASYMPTOTIC EVEN-COLLISION BOUND (`K1_K0_asymptotic_bound`):**
    For EVERY qualifying prime `q` and EVERY precision `D ≥ 1`, there exists `K0` such that
    for ALL `k ≥ K0`, `N_E ≤ K0c² + K1² ≤ (1/8 + 1/(8D)) · φ²`! -/
theorem K1_K0_asymptotic_bound {q : Nat} (hq : IsQualifyingPrime q) (D : Nat) (hD : 1 ≤ D) :
    ∃ K0 : Nat, ∀ k ≥ K0,
      let φ := (q - 1) * q ^ (k - 1)
      let K1 := K1_half q k
      let K0c := φ / 2 - K1
      D * 8 * (K0c * K0c + K1 * K1) ≤ (D + 1) * (φ * φ) := by
  have hq5 := IsQualifyingPrime_ge5 hq
  let T := 128 * D
  let S := 64 * D
  let H := 1024 * T * S
  let Target := 1024 * H * H * D + 4 * T + 100
  refine ⟨24 * Target + 36, ?_⟩
  intro k hk
  intro φ K1 K0c
  have hk36 : 36 ≤ k := by omega
  have hk24 : 24 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  let m := q ^ k
  let M := (q - 1) * m
  let B := q ^ (k / 24)
  have hH_pos : 1 ≤ H := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hB_ge : Target ≤ B := by
    have h1 : k / 24 ≥ Target := by omega
    have h2 : k / 24 ≤ q ^ (k / 24) := pow_ge_self q (by omega) (k / 24)
    omega
  have hB_pos : 1 ≤ B := by omega
  have hm_ge_B : B ≤ m := Nat.pow_le_pow_right (by omega) (by omega)
  have hφ_ge_B : B ≤ φ := by
    have h1 : B ≤ q ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : q ^ (k - 1) ≤ (q - 1) * q ^ (k - 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hM_ge_m : m ≤ M := Nat.le_mul_of_pos_left m (by omega)
  have hM_ge_1000 : 1000 ≤ M := bound_M_ge_1000 hq5 hk36
  have hM_pos : 1 ≤ M := by omega
  have hm_pos : 1 ≤ m := by omega
  have hφ_pos : 1 ≤ φ := by omega
  have hM_φ : M = q * φ := by
    simp only [M, m, φ]
    have hqk : q ^ k = q * q ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      calc q ^ k = q ^ ((k - 1) + 1) := congrArg (q ^ ·) this
        _ = q ^ (k - 1) * q := Nat.pow_succ q (k - 1)
        _ = q * q ^ (k - 1) := Nat.mul_comm _ _
    rw [hqk]; ac_rfl
  have hM_m : M = (q - 1) * m := rfl
  have hφ_le_M : φ ≤ M := by rw [hM_φ]; exact Nat.le_mul_of_pos_left φ (by omega)
  let L := 1000 * M ^ 8 * H * H
  have hLpos : 0 < L := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos hM_pos)) hH_pos) hH_pos
  have hL_100 : 100 * M * M ≤ L := by
    have hM2 : M * M ≤ M ^ 8 := by
      have : M * M = M ^ 2 := by simp [Nat.pow_succ]
      rw [this]; exact Nat.pow_le_pow_right hM_pos (by omega)
    calc 100 * M * M = 100 * (M * M) := by ac_rfl
      _ ≤ 1000 * M ^ 8 := Nat.mul_le_mul (by omega) hM2
      _ ≤ 1000 * M ^ 8 * (H * H) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hH_pos hH_pos)
      _ = 1000 * M ^ 8 * H * H := by ac_rfl
  obtain ⟨ζ, hns, hM_err, hchord⟩ := exists_approx_root_of_unity M L (by omega) hL_100
  let ζ_φ := pow ζ q
  let ζ_m := pow ζ (q - 1)
  have hζφ_ns : normSq ζ_φ = 1 := QC.normSq_pow_one hns q
  have hζm_ns : normSq ζ_m = 1 := QC.normSq_pow_one hns (q - 1)
  have hH_small : 2 * H ≤ B := by
    have hH2 : H ≤ H * H := Nat.le_mul_of_pos_right H hH_pos
    have : 2 * H ≤ 1024 * H * H * D := by
      calc 2 * H ≤ 1024 * (H * H) := Nat.mul_le_mul (by omega) hH2
        _ = 1024 * H * H := by ac_rfl
        _ ≤ 1024 * H * H * D := Nat.le_mul_of_pos_right _ hD
    omega
  have hL_char2 : 1000 * M ^ 7 * H * H ≤ L := by
    have h1 : M ^ 7 ≤ M ^ 8 := Nat.pow_le_pow_right hM_pos (by omega)
    exact Nat.mul_le_mul_right H (Nat.mul_le_mul_right H (Nat.mul_le_mul_left 1000 h1))
  have hL_fejer : 512 * M * M * M * (H + M + 1) ≤ L := by
    have hHM : H + M + 1 ≤ 3 * M * H := by
      have h1 : M ≤ M * H := Nat.le_mul_of_pos_right M hH_pos
      have h2 : H ≤ M * H := Nat.le_mul_of_pos_left H hM_pos
      have h3 : 1 ≤ M * H := Nat.mul_pos hM_pos hH_pos
      have e3 : 3 * M * H = 3 * (M * H) := by ac_rfl
      omega
    have h1 : 512 * M * M * M * (H + M + 1) ≤ 1536 * M ^ 4 * H := by
      calc 512 * M * M * M * (H + M + 1)
          ≤ 512 * M * M * M * (3 * M * H) := Nat.mul_le_mul_left _ hHM
        _ = (512 * 3) * (M * M * M * M) * H := by ac_rfl
        _ = 1536 * M ^ 4 * H := by rw [show 512 * 3 = 1536 from rfl]; congr 2; simp [Nat.pow_succ, Nat.mul_assoc]
    have hM4 : 1536 ≤ 1000 * M ^ 4 := by
      have : 1000 ≤ M ^ 4 := Nat.le_trans hM_ge_1000 (by
        have : M ^ 1 ≤ M ^ 4 := Nat.pow_le_pow_right hM_pos (by omega); rwa [Nat.pow_one] at this)
      omega
    have e8 : M ^ 8 = M ^ 4 * M ^ 4 := by rw [← Nat.pow_add]
    calc 512 * M * M * M * (H + M + 1) ≤ 1536 * M ^ 4 * H := h1
      _ ≤ (1000 * M ^ 4) * M ^ 4 * H := Nat.mul_le_mul_right H (Nat.mul_le_mul_right _ hM4)
      _ = 1000 * M ^ 8 * H := by rw [e8]; ac_rfl
      _ ≤ 1000 * M ^ 8 * H * H := Nat.le_mul_of_pos_right _ hH_pos
  have hL_S : 128 * M * M * H * H * S ≤ L := by
    have hS_le_M : S ≤ M := by
      have : S ≤ 4 * T := by omega
      omega
    have hM3 : M * M * S ≤ M ^ 8 := by
      have : M * M * S ≤ M ^ 3 := by
        calc M * M * S ≤ M * M * M := Nat.mul_le_mul_left _ hS_le_M
          _ = M ^ 3 := by simp [Nat.pow_succ, Nat.mul_assoc]
      exact Nat.le_trans this (Nat.pow_le_pow_right hM_pos (by omega))
    calc 128 * M * M * H * H * S = 128 * (M * M * S) * H * H := by ac_rfl
      _ ≤ 1000 * M ^ 8 * H * H := Nat.mul_le_mul_right H (Nat.mul_le_mul_right H (Nat.mul_le_mul (by omega) hM3))
  -- Shared 2D box bound: any `[0, φ/2) × [a2, b2)` with `b2 ≤ m` and `b2 - a2 ≤ m/2 + 1` has `16*D*cnt ≤ (4*D+1)*φ`!
  have h2d_box : ∀ (a2 b2 : Nat), b2 ≤ m → b2 - a2 ≤ m / 2 + 1 →
      16 * D * ((List.range φ).filter (fun t => decide (0 ≤ t ∧ t < φ / 2) && decide (a2 ≤ iSeq m t ∧ iSeq m t < b2))).length ≤
        (4 * D + 1) * φ := by
    intro a2 b2 hb2 hw2
    let pad1 := φ / T
    let pad2 := m / T
    let d1 : BoxDim Nat := ⟨ζ_φ, φ, 0, φ / 2, pad1, id⟩
    let d2 : BoxDim Nat := ⟨ζ_m, m, a2, b2, pad2, iSeq m⟩
    let dims : List (BoxDim Nat) := [d1, d2]
    have hpad_props : ∀ N : Nat, 4 * T ≤ N →
        2 ≤ N / T ∧ 512 * N * S ≤ H * (N / T - 1) ∧ 2 * (N / T) + N / 2 + 1 ≤ N := by
      intro N hN4
      have hdiv_ge4 : 4 ≤ N / T := (Nat.le_div_iff_mul_le (by omega : 0 < T)).mpr (by rw [Nat.mul_comm]; omega)
      have hmul_div : N ≤ 2 * T * (N / T - 1) := by
        have hdm := Nat.div_add_mod N T
        have hmod := Nat.mod_lt N (by omega : 0 < T)
        have h1 : T * (N / T) + T ≤ 2 * T * (N / T - 1) := by
          have : 2 * T * (N / T - 1) = T * (2 * (N / T - 1)) := by ac_rfl
          rw [this, ← Nat.mul_succ]; exact Nat.mul_le_mul_left T (by omega)
        omega
      have h512 : 512 * N * S ≤ H * (N / T - 1) := by
        calc 512 * N * S ≤ 512 * (2 * T * (N / T - 1)) * S := Nat.mul_le_mul_right S (Nat.mul_le_mul_left 512 hmul_div)
          _ = (512 * 2) * T * S * (N / T - 1) := by ac_rfl
          _ = H * (N / T - 1) := by simp only [H]
      have h2pad : 2 * (N / T) + N / 2 + 1 ≤ N := by
        have h1 : T * (N / T) ≤ N := Nat.mul_div_le N T
        have h2 : 8 * (N / T) ≤ T * (N / T) := Nat.mul_le_mul_right _ (by omega)
        omega
      exact ⟨by omega, h512, h2pad⟩
    have hp1 := hpad_props φ (by omega)
    have hp2 := hpad_props m (by omega)
    let c_lb : RatQ := 1 - 1 / RatQ.ofNat S
    have hc_nn : (0 : RatQ) ≤ c_lb := by
      apply RatQ.sub_nonneg.mpr
      have h1 := RatQ.div_le_div_of_pos ((RatQ.ofNat_le_iff 1 S).mpr (by omega)) (RatQ.ofNat_pos (by omega : 0 < S))
      rwa [RatQ.ofNat_one, RatQ.div_self (RatQ.ofNat S) (RatQ.ofNat_ne_zero (by omega : 0 < S))] at h1
    have hdims : ∀ d ∈ dims, normSq d.ζN = 1 ∧ 1 ≤ d.N ∧ d.b - d.a + 2 * d.pad ≤ d.N := by
      intro d hd
      simp only [dims, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact ⟨hζφ_ns, hφ_pos, by simp only [d1, pad1]; omega⟩
      · exact ⟨hζm_ns, hm_pos, by simp only [d2, pad2]; omega⟩
    have hlb : ∀ d ∈ dims, ∀ x, d.a ≤ x → x < d.b → c_lb ≤ fejerInterval d.ζN d.N H d.a d.b d.pad x := by
      intro d hd x hax hxb
      simp only [dims, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · dsimp only [d1, pad1]
        exact fejer_pad_lower hφ_pos (by omega) hM_φ hH_pos hLpos hns hM_err hchord
          (by omega) hp1.1 (by omega)
          (Nat.le_trans (Nat.mul_le_mul_left _ (by omega : H + φ + 1 ≤ H + M + 1)) hL_fejer)
          (by omega) hp1.2.1 hL_S x hax hxb
      · dsimp only [d2, pad2]
        exact fejer_pad_lower hm_pos (by omega) hM_m hH_pos hLpos hns hM_err hchord
          hb2 hp2.1 (by omega)
          (Nat.le_trans (Nat.mul_le_mul_left _ (by omega : H + m + 1 ≤ H + M + 1)) hL_fejer)
          (by omega) hp2.2.1 hL_S x hax hxb
    have hchar : ∀ hs ∈ freqList H dims, allZero hs = false →
        NormLe (sumList ((List.range φ).map (fun t => boxChar t dims hs))) (RatQ.ofNat (2 * φ) / RatQ.ofNat B) := by
      intro hs hmem hnz
      obtain ⟨hlen, hbnd⟩ := freqList_mem_bounds H hH_pos dims hs hmem
      rcases hs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
      · simp [dims] at hlen
      · simp [dims] at hlen
      · have hk1 : k1.natAbs < H := hbnd k1 (by simp)
        have hk2 : k2.natAbs < H := hbnd k2 (by simp)
        have hne : k1 ≠ 0 ∨ k2 ≠ 0 := by
          by_cases h1 : k1 = 0
          · by_cases h2 : k2 = 0
            · subst h1; subst h2; simp [allZero] at hnz
            · exact Or.inr h2
          · exact Or.inl h1
        have hmap_eq : (List.range φ).map (fun t => boxChar t dims [k1, k2]) =
            (List.range φ).map (fun t : Nat => zpow ζ_φ (k1 * (t : Int)) * zpow ζ_m (k2 * (iSeq m t : Int))) := by
          apply List.map_congr_left; intro t _
          simp only [boxChar, dims, d1, d2, id, QC.mul_one]
        rw [hmap_eq]
        exact char_sum_2d_bound hq hk24 hH_pos hH_small hns hL_char2 hM_err hchord k1 k2 hne hk1 hk2
      · simp [dims] at hlen
    have hbox := fejerBox_upper_bound H hH_pos dims hdims c_lb hc_nn hlb (List.range φ)
      (RatQ.ofNat (2 * φ) / RatQ.ofNat B) (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hB_pos)) hchar
    simp only [dims, List.length_cons, List.length_nil, List.length_range, inBox, d1, d2, id, Bool.and_true] at hbox
    -- Lower bound `ratPow c_lb 2 ≥ (32*D - 1) / (32*D)`:
    have hc_pow : RatQ.ofNat (32 * D - 1) / RatQ.ofNat (32 * D) ≤ ratPow c_lb 2 := by
      have hbern := ratPow_bernoulli c_lb (1 / RatQ.ofNat S)
        (RatQ.div_nonneg (RatQ.ofNat_nonneg 1) (RatQ.ofNat_pos (by omega : 0 < S))) (RatQ.le_refl _) 2 (by
          rw [ratQ_mul_div, RatQ.mul_one]
          have h1 := RatQ.div_le_div_of_pos ((RatQ.ofNat_le_iff 2 S).mpr (by dsimp only [S]; omega))
            (RatQ.ofNat_pos (by omega : 0 < S))
          rwa [RatQ.div_self (RatQ.ofNat S) (RatQ.ofNat_ne_zero (by omega : 0 < S))] at h1)
      apply RatQ.le_trans _ hbern
      have h1 : (1 : RatQ) - RatQ.ofNat 2 * (1 / RatQ.ofNat S) = RatQ.ofNat (32 * D - 1) / RatQ.ofNat (32 * D) := by
        rw [ratQ_mul_div, RatQ.mul_one,
            ← RatQ.div_self (RatQ.ofNat S) (RatQ.ofNat_ne_zero (by omega : 0 < S)), ← RatQ.sub_div]
        have hsub : RatQ.ofNat S - RatQ.ofNat 2 = RatQ.ofNat (S - 2) := by
          have : RatQ.ofNat (S - 2) + RatQ.ofNat 2 = RatQ.ofNat S := by rw [← RatQ.ofNat_add, Nat.sub_add_cancel (by omega)]
          rw [← this, RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero]
        rw [hsub]
        apply ratQ_div_eq_div_of_mul (by omega) (by omega)
        dsimp only [S]
        have hS2 : 64 * D - 2 = 2 * (32 * D - 1) := by omega
        rw [hS2]
        calc 2 * (32 * D - 1) * (32 * D) = (32 * D - 1) * ((2 * 32) * D) := by ac_rfl
          _ = (32 * D - 1) * (64 * D) := by rw [show 2 * 32 = 64 from rfl]
      rw [h1]; exact RatQ.le_refl _
    -- Upper bound `boxVolPad [d1, d2] ≤ (64*D + 3)² / (128*D)² ≤ (8*D + 1) / (32*D)`:
    have hvol : boxVolPad [d1, d2] ≤ RatQ.ofNat (8 * D + 1) / RatQ.ofNat (32 * D) := by
      simp only [boxVolPad, d1, d2, pad1, pad2, RatQ.mul_one]
      have hdim_le : ∀ (w N : Nat), 4 * T ≤ N → w ≤ N / 2 + 1 →
          RatQ.ofNat (w + 2 * (N / T)) / RatQ.ofNat N ≤ RatQ.ofNat (64 * D + 3) / RatQ.ofNat T := by
        intro w N hN4 hw
        apply ratQ_div_le_div_of_mul (by omega) (by omega)
        have h1 : (N / 2) * T ≤ 64 * D * N := by
          have : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
          calc (N / 2) * T = (N / 2) * ((2 * 64) * D) := by simp only [T]
            _ = (2 * (N / 2)) * (64 * D) := by ac_rfl
            _ ≤ N * (64 * D) := Nat.mul_le_mul_right _ this
            _ = 64 * D * N := Nat.mul_comm _ _
        have h2 : 2 * (N / T) * T ≤ 2 * N := by
          have := Nat.mul_div_le N T
          calc 2 * (N / T) * T = 2 * (T * (N / T)) := by ac_rfl
            _ ≤ 2 * N := Nat.mul_le_mul_left 2 this
        have h3 : (w + 2 * (N / T)) * T ≤ (N / 2 + 1) * T + 2 * (N / T) * T := by
          rw [Nat.add_mul]; exact Nat.add_le_add_right (Nat.mul_le_mul_right T hw) _
        have h3b : (N / 2 + 1) * T = (N / 2) * T + T := by rw [Nat.add_mul, Nat.one_mul]
        have h4 : (64 * D + 3) * N = 64 * D * N + 2 * N + N := by
          rw [show 64 * D + 3 = 64 * D + 2 + 1 by omega, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        omega
      have h1 := hdim_le (φ / 2 - 0) φ (by omega) (by omega)
      have h2 := hdim_le (b2 - a2) m (by omega) hw2
      have hprod := RatQ.le_trans
        (RatQ.mul_le_mul_of_nonneg_right h1 (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hm_pos)))
        (RatQ.mul_le_mul_of_nonneg_left h2 (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos (by omega : 0 < T))))
      apply RatQ.le_trans hprod
      rw [RatQ.div_mul_div _ _ _ _ (RatQ.ofNat_ne_zero (by omega : 0 < T)) (RatQ.ofNat_ne_zero (by omega : 0 < T)),
          ← RatQ.ofNat_mul, ← RatQ.ofNat_mul]
      apply ratQ_div_le_div_of_mul (Nat.mul_pos (by omega) (by omega)) (by omega)
      have hL : (64 * D + 3) * (64 * D + 3) = 4096 * D * D + 384 * D + 9 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have a1 : 64 * D * (64 * D) = 4096 * D * D := by
          calc 64 * D * (64 * D) = (64 * 64) * D * D := by ac_rfl
            _ = 4096 * D * D := by rw [show 64 * 64 = 4096 from rfl]
        have a2 : 64 * D * 3 = 192 * D := by omega
        have a3 : 3 * (64 * D) = 192 * D := by omega
        rw [a1, a2, a3]; omega
      have hR : (8 * D + 1) * (T * T) = (4096 * D * D + 512 * D) * (32 * D) := by
        simp only [T]
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        congr 1
        · calc 8 * D * (128 * D * (128 * D)) = (8 * 128 * 128) * D * D * D := by ac_rfl
            _ = (4096 * 32) * D * D * D := by rw [show 8 * 128 * 128 = 4096 * 32 from rfl]
            _ = 4096 * D * D * (32 * D) := by ac_rfl
        · calc 128 * D * (128 * D) = (128 * 128) * D * D := by ac_rfl
            _ = (512 * 32) * D * D := by rw [show 128 * 128 = 512 * 32 from rfl]
            _ = 512 * D * (32 * D) := by ac_rfl
      rw [hL, hR]
      apply Nat.mul_le_mul_right (32 * D)
      have hD2 : D ≤ D * D := Nat.le_mul_of_pos_right D hD
      omega
    -- Upper bound char sum error: `(2*H - 1)^2 * (2 * φ / B) ≤ φ / (128 * D)`:
    have herr : RatQ.ofNat ((2 * H - 1) ^ 2) * (RatQ.ofNat (2 * φ) / RatQ.ofNat B) ≤
        RatQ.ofNat φ * (1 / RatQ.ofNat (128 * D)) := by
      rw [ratQ_mul_div, ← RatQ.ofNat_mul, ratQ_mul_div, RatQ.mul_one]
      apply ratQ_div_le_div_of_mul hB_pos (by omega)
      have hsq : (2 * H - 1) ^ 2 ≤ 4 * H * H := by
        have h1 : (2 * H - 1) ^ 2 ≤ (2 * H) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h2 : (2 * H) ^ 2 = 4 * H * H := by
          calc (2 * H) ^ 2 = (2 * H) * (2 * H) := by simp [Nat.pow_succ]
            _ = (2 * 2) * H * H := by ac_rfl
            _ = 4 * H * H := rfl
        omega
      calc (2 * H - 1) ^ 2 * (2 * φ) * (128 * D)
          ≤ (4 * H * H) * (2 * φ) * (128 * D) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsq)
        _ = φ * ((4 * 2 * 128) * H * H * D) := by ac_rfl
        _ = φ * (1024 * H * H * D) := by rw [show 4 * 2 * 128 = 1024 from rfl]
        _ ≤ φ * B := Nat.mul_le_mul_left φ (by omega)
    -- Combine into `(32*D - 1)/(32*D) * cnt ≤ (4*D + 1)/(16*D) * (32*D - 1)/(32*D) * φ`:
    let cnt := ((List.range φ).filter (fun t => decide (0 ≤ t ∧ t < φ / 2) && decide (a2 ≤ iSeq m t ∧ iSeq m t < b2))).length
    have hmain : (RatQ.ofNat (32 * D - 1) / RatQ.ofNat (32 * D)) * RatQ.ofNat cnt ≤
        (RatQ.ofNat (32 * D - 1) / RatQ.ofNat (32 * D)) * (RatQ.ofNat (4 * D + 1) / RatQ.ofNat (16 * D) * RatQ.ofNat φ) := by
      have h1 := RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right hc_pow (RatQ.ofNat_nonneg cnt)) hbox
      have h2 := RatQ.add_le_add (RatQ.mul_le_mul_of_nonneg_left hvol (RatQ.ofNat_nonneg φ)) herr
      have h3 := RatQ.le_trans h1 h2
      apply RatQ.le_trans h3
      rw [← RatQ.mul_add, RatQ.mul_comm (RatQ.ofNat φ), ← RatQ.mul_assoc]
      apply RatQ.mul_le_mul_of_nonneg_right _ (RatQ.ofNat_nonneg φ)
      rw [RatQ.div_mul_div _ _ _ _ (RatQ.ofNat_ne_zero (by omega : 0 < 32 * D)) (RatQ.ofNat_ne_zero (by omega : 0 < 16 * D)),
          ← RatQ.ofNat_mul, ← RatQ.ofNat_mul]
      have hL_eq : RatQ.ofNat (8 * D + 1) / RatQ.ofNat (32 * D) + 1 / RatQ.ofNat (128 * D) =
          RatQ.ofNat (32 * D + 5) / RatQ.ofNat (128 * D) := by
        have h1 : RatQ.ofNat (8 * D + 1) / RatQ.ofNat (32 * D) = RatQ.ofNat (4 * (8 * D + 1)) / RatQ.ofNat (128 * D) := by
          apply ratQ_div_eq_div_of_mul (by omega) (by omega)
          calc (8 * D + 1) * (128 * D) = (8 * D + 1) * ((4 * 32) * D) := by rw [show 4 * 32 = 128 from rfl]
            _ = 4 * (8 * D + 1) * (32 * D) := by ac_rfl
        rw [h1, ← RatQ.ofNat_one, ← RatQ.add_div, ← RatQ.ofNat_add]
        congr 2; omega
      rw [hL_eq]
      apply ratQ_div_le_div_of_mul (by omega) (Nat.mul_pos (by omega) (by omega))
      have hmul_L : (32 * D + 5) * (32 * D * (16 * D)) = (32 * D + 5) * (4 * D) * (128 * D) := by
        calc (32 * D + 5) * (32 * D * (16 * D)) = (32 * D + 5) * D * ((32 * 16) * D) := by ac_rfl
          _ = (32 * D + 5) * D * ((4 * 128) * D) := by rw [show 32 * 16 = 4 * 128 from rfl]
          _ = (32 * D + 5) * (4 * D) * (128 * D) := by ac_rfl
      rw [hmul_L]
      apply Nat.mul_le_mul_right (128 * D)
      have hL2 : (32 * D + 5) * (4 * D) = 128 * D * D + 20 * D := by
        rw [Nat.add_mul]
        have a1 : 32 * D * (4 * D) = 128 * D * D := by
          calc 32 * D * (4 * D) = (32 * 4) * D * D := by ac_rfl
            _ = 128 * D * D := by rw [show 32 * 4 = 128 from rfl]
        have a2 : 5 * (4 * D) = 20 * D := by omega
        rw [a1, a2]
      have hR2 : (32 * D - 1) * (4 * D + 1) = 128 * D * D + 28 * D - 1 := by
        have e1 : (32 * D - 1) * (4 * D + 1) + (4 * D + 1) = 32 * D * (4 * D + 1) := by
          calc (32 * D - 1) * (4 * D + 1) + (4 * D + 1)
              = (32 * D - 1) * (4 * D + 1) + 1 * (4 * D + 1) := by rw [Nat.one_mul]
            _ = (32 * D - 1 + 1) * (4 * D + 1) := by rw [← Nat.add_mul]
            _ = 32 * D * (4 * D + 1) := by rw [Nat.sub_add_cancel (by omega)]
        have e2 : 32 * D * (4 * D + 1) = 128 * D * D + 32 * D := by
          rw [Nat.mul_add, Nat.mul_one]
          have : 32 * D * (4 * D) = 128 * D * D := by
            calc 32 * D * (4 * D) = (32 * 4) * D * D := by ac_rfl
              _ = 128 * D * D := by rw [show 32 * 4 = 128 from rfl]
          rw [this]
        have hge : 1 ≤ 28 * D := by omega
        omega
      rw [hL2, hR2]; omega
    have hcancel := ratQ_le_of_mul_div_le (by omega : 0 < 32 * D - 1) (by omega : 0 < 32 * D) hmain
    have hfin := RatQ.mul_le_mul_of_nonneg_left hcancel (RatQ.ofNat_nonneg (16 * D))
    have hcancelR : RatQ.ofNat (16 * D) * ((RatQ.ofNat (4 * D + 1) / RatQ.ofNat (16 * D)) * RatQ.ofNat φ) =
        RatQ.ofNat ((4 * D + 1) * φ) := by
      rw [← RatQ.mul_assoc, ratQ_mul_div, RatQ.mul_comm (RatQ.ofNat (16 * D)),
          RatQ.mul_div_cancel (RatQ.ofNat (4 * D + 1)) (RatQ.ofNat (16 * D)) (RatQ.ofNat_ne_zero (by omega : 0 < 16 * D)),
          ← RatQ.ofNat_mul]
    rw [hcancelR, ← RatQ.ofNat_mul, RatQ.ofNat_le_iff] at hfin
    exact hfin
  -- Apply `h2d_box` to `K1` (`[(m+1)/2, m)`) and `K0c` (`[0, (m+1)/2)`):
  have hi_p := iSeq_props hq hk1
  have hm_odd : m % 2 = 1 := pow_odd_of_prime hq k
  have hK1_le : 16 * D * K1 ≤ (4 * D + 1) * φ := by
    have hsub : K1 ≤ ((List.range φ).filter (fun t => decide (0 ≤ t ∧ t < φ / 2) && decide ((m + 1) / 2 ≤ iSeq m t ∧ iSeq m t < m))).length := by
      dsimp only [K1, K1_half]
      apply nodup_len_le_of_inj (f := id) (list_nodup_filter _ List.nodup_range) (fun _ _ _ _ h => h)
      intro t ht; dsimp only [id]
      rw [List.mem_filter, List.mem_range] at ht
      rw [List.mem_filter, List.mem_range]
      have ht1 : t < φ / 2 := ht.1
      have hgt : (m - 1) / 2 < iSeq m t := of_decide_eq_true ht.2
      have hlt : iSeq m t < m := (hi_p.1 t).2.1
      refine ⟨by omega, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨Nat.zero_le t, ht1⟩, ⟨by omega, hlt⟩⟩
    exact Nat.le_trans (Nat.mul_le_mul_left (16 * D) hsub) (h2d_box ((m + 1) / 2) m (Nat.le_refl m) (by omega))
  have hK0c_le : 16 * D * K0c ≤ (4 * D + 1) * φ := by
    have hpart : ((List.range (φ / 2)).filter (fun t => !decide ((m - 1) / 2 < iSeq m t))).length + K1 = φ / 2 := by
      have hp : ∀ {α : Type} (l : List α) (f : α → Bool),
          (l.filter (fun x => !f x)).length + (l.filter f).length = l.length := by
        intro α l f; induction l with
        | nil => rfl
        | cons a t ih => simp only [List.filter_cons, List.length_cons]; cases f a <;> simp <;> omega
      have h1 := hp (List.range (φ / 2)) (fun t => decide ((m - 1) / 2 < iSeq m t))
      rwa [List.length_range] at h1
    have hK0c_eq : K0c = ((List.range (φ / 2)).filter (fun t => !decide ((m - 1) / 2 < iSeq m t))).length := by
      dsimp only [K0c]; omega
    have hsub : K0c ≤ ((List.range φ).filter (fun t => decide (0 ≤ t ∧ t < φ / 2) && decide (0 ≤ iSeq m t ∧ iSeq m t < (m + 1) / 2))).length := by
      rw [hK0c_eq]
      apply nodup_len_le_of_inj (f := id) (list_nodup_filter _ List.nodup_range) (fun _ _ _ _ h => h)
      intro t ht; dsimp only [id]
      rw [List.mem_filter, List.mem_range] at ht
      rw [List.mem_filter, List.mem_range]
      have ht1 : t < φ / 2 := ht.1
      have hle : ¬((m - 1) / 2 < iSeq m t) := by simpa using ht.2
      refine ⟨by omega, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨Nat.zero_le t, ht1⟩, ⟨Nat.zero_le _, by omega⟩⟩
    exact Nat.le_trans (Nat.mul_le_mul_left (16 * D) hsub) (h2d_box 0 ((m + 1) / 2) (by omega) (by omega))
  -- Square & add: `(16*D)^2 * (K0c^2 + K1^2) ≤ 2 * (4*D + 1)^2 * φ^2 ≤ 32 * D * (D + 1) * φ^2`:
  have hsq0 : (16 * D * K0c) * (16 * D * K0c) ≤ ((4 * D + 1) * φ) * ((4 * D + 1) * φ) :=
    Nat.mul_le_mul hK0c_le hK0c_le
  have hsq1 : (16 * D * K1) * (16 * D * K1) ≤ ((4 * D + 1) * φ) * ((4 * D + 1) * φ) :=
    Nat.mul_le_mul hK1_le hK1_le
  have hcomb : (32 * D) * (D * 8 * (K0c * K0c + K1 * K1)) ≤ (32 * D) * ((D + 1) * (φ * φ)) := by
    have hL : (32 * D) * (D * 8 * (K0c * K0c + K1 * K1)) =
        (16 * D * K0c) * (16 * D * K0c) + (16 * D * K1) * (16 * D * K1) := by
      have hterm : ∀ x : Nat, (32 * D) * (D * 8 * (x * x)) = (16 * D * x) * (16 * D * x) := fun x => by
        calc (32 * D) * (D * 8 * (x * x)) = (32 * 8) * D * D * x * x := by ac_rfl
          _ = (16 * 16) * D * D * x * x := by rw [show 32 * 8 = 16 * 16 from rfl]
          _ = (16 * D * x) * (16 * D * x) := by ac_rfl
      rw [Nat.mul_add, Nat.mul_add, hterm K0c, hterm K1]
    have hR : 2 * ((4 * D + 1) * (4 * D + 1)) ≤ (32 * D) * (D + 1) := by
      have e1 : (4 * D + 1) * (4 * D + 1) = 16 * D * D + 8 * D + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        have : 4 * D * (4 * D) = 16 * D * D := by
          calc 4 * D * (4 * D) = (4 * 4) * D * D := by ac_rfl
            _ = 16 * D * D := rfl
        rw [this]; omega
      have e2 : (32 * D) * (D + 1) = 32 * D * D + 32 * D := by
        rw [Nat.mul_add, Nat.mul_one]
      have h16 : 16 * D * D = 16 * (D * D) := by ac_rfl
      have h32 : 32 * D * D = 32 * (D * D) := by ac_rfl
      rw [e1, e2, h16, h32]; omega
    calc (32 * D) * (D * 8 * (K0c * K0c + K1 * K1))
        = (16 * D * K0c) * (16 * D * K0c) + (16 * D * K1) * (16 * D * K1) := hL
      _ ≤ ((4 * D + 1) * φ) * ((4 * D + 1) * φ) + ((4 * D + 1) * φ) * ((4 * D + 1) * φ) := Nat.add_le_add hsq0 hsq1
      _ = (2 * ((4 * D + 1) * (4 * D + 1))) * (φ * φ) := by rw [← Nat.two_mul]; ac_rfl
      _ ≤ ((32 * D) * (D + 1)) * (φ * φ) := Nat.mul_le_mul_right (φ * φ) hR
      _ = (32 * D) * ((D + 1) * (φ * φ)) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hcomb (by omega : 0 < 32 * D)

-- ============================================================================
-- SYMBOLIC `G = 2M` 6D CUBE-COVER COUNTING & `eps` THRESHOLD
-- ============================================================================

/-- Exact midpoint threshold equivalence for odd `m`:
    `eps m i = 1` (i.e. `(m - 1) / 2 < i`) iff `M ≤ (2 * M * i) / m`! -/
theorem eps_iff_grid {m M i : Nat} (hm_odd : m % 2 = 1) (hM : 1 ≤ M) :
    (m - 1) / 2 < i ↔ M ≤ (2 * M * i) / m := by
  have hm_pos : 0 < m := by omega
  have hm_eq : m = 2 * ((m - 1) / 2) + 1 := by omega
  constructor
  · intro hgt
    refine (Nat.le_div_iff_mul_le hm_pos).mpr ?_
    have h1 : (m - 1) / 2 + 1 ≤ i := by omega
    calc M * m = M * (2 * ((m - 1) / 2) + 1) := congrArg (M * ·) hm_eq
      _ = 2 * M * ((m - 1) / 2) + M := by rw [Nat.mul_add, Nat.mul_one]; ac_rfl
      _ ≤ 2 * M * ((m - 1) / 2) + 2 * M := by omega
      _ = 2 * M * ((m - 1) / 2 + 1) := by rw [Nat.mul_succ]
      _ ≤ 2 * M * i := Nat.mul_le_mul_left (2 * M) h1
  · intro hge
    by_cases hgt : (m - 1) / 2 < i
    · exact hgt
    · exfalso
      have hle : i ≤ (m - 1) / 2 := by omega
      have hlt : 2 * M * i < m * M := by
        calc 2 * M * i ≤ 2 * M * ((m - 1) / 2) := Nat.mul_le_mul_left (2 * M) hle
          _ < 2 * M * ((m - 1) / 2) + M := by omega
          _ = M * (2 * ((m - 1) / 2) + 1) := by rw [Nat.mul_add, Nat.mul_one]; ac_rfl
          _ = m * M := by rw [← hm_eq, Nat.mul_comm]
      have := Nat.div_lt_of_lt_mul hlt
      omega

/-- Natural sum of a `List Nat`. -/
def sumNat : List Nat → Nat
  | [] => 0
  | a :: t => a + sumNat t

private theorem sumNat_le_sumNat {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : sumNat (l.map f) ≤ sumNat (l.map g) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.map_cons, sumNat]
    exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem sumNat_const {α : Type} (l : List α) (c : Nat) :
    sumNat (l.map (fun _ => c)) = l.length * c := by
  induction l with
  | nil => simp [sumNat]
  | cons a t ih => simp only [List.map_cons, sumNat, List.length_cons, ih, Nat.add_mul, Nat.one_mul]; omega

private theorem sumNat_add {α : Type} (l : List α) (f g : α → Nat) :
    sumNat (l.map (fun x => f x + g x)) = sumNat (l.map f) + sumNat (l.map g) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumNat, ih]; omega

private theorem filter_flatMap_length {α β : Type} (l : List α) (F : α → List β) (p : β → Bool) :
    ((l.flatMap F).filter p).length = sumNat (l.map (fun a => ((F a).filter p).length)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, sumNat, ih]

private theorem sumNat_append (l1 l2 : List Nat) :
    sumNat (l1 ++ l2) = sumNat l1 + sumNat l2 := by
  induction l1 with
  | nil => simp [sumNat]
  | cons a t ih => simp only [List.cons_append, sumNat, ih]; omega

private theorem sumNat_range_succ (n : Nat) (f : Nat → Nat) :
    sumNat ((List.range (n + 1)).map f) = sumNat ((List.range n).map f) + f n := by
  rw [List.range_succ, List.map_append, List.map_singleton, sumNat_append]
  simp [sumNat]

private theorem list_range_succ_cons (k : Nat) :
    List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc List.range (k + 2)
        = List.range (k + 1) ++ [k + 1] := List.range_succ
      _ = (0 :: (List.range k).map (· + 1)) ++ [k + 1] := by rw [ih]
      _ = 0 :: ((List.range k).map (· + 1) ++ [k + 1]) := rfl
      _ = 0 :: ((List.range k ++ [k]).map (· + 1)) := by rw [List.map_append, List.map_singleton]
      _ = 0 :: (List.range (k + 1)).map (· + 1) := by rw [List.range_succ]

private theorem list_range_add (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun d => a + d) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, List.range_succ, List.range_succ, List.map_append, List.map_singleton,
        ← List.append_assoc, ← ih]

private theorem list_nodup_flatMap_disj {α β : Type} (l : List α) (F : α → List β)
    (hl : l.Nodup) (hF : ∀ a ∈ l, (F a).Nodup)
    (hdisj : ∀ a1 ∈ l, ∀ a2 ∈ l, a1 ≠ a2 → ∀ b, b ∈ F a1 → b ∉ F a2) :
    (l.flatMap F).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons]
    apply list_nodup_append (hF a (List.mem_cons_self ..))
      (ih ht (fun x hx => hF x (List.mem_cons_of_mem _ hx))
        (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hne))
    intro b hb hmem
    obtain ⟨a', ha', hba'⟩ := List.mem_flatMap.mp hmem
    have hne : a ≠ a' := fun heq => ha (heq ▸ ha')
    exact hdisj a (List.mem_cons_self ..) a' (List.mem_cons_of_mem _ ha') hne b hb hba'

private theorem range_filter_le_hi (G hi : Nat) :
    ((List.range G).filter (fun z => decide (z ≤ hi))).length ≤ hi + 1 := by
  have hsub : ((List.range G).filter (fun z => decide (z ≤ hi))).length ≤ (List.range (hi + 1)).length := by
    apply nodup_len_le_of_inj (f := id) (list_nodup_filter _ List.nodup_range) (fun _ _ _ _ h => h)
    intro z hz; dsimp only [id]; rw [List.mem_filter] at hz; rw [List.mem_range]; have := of_decide_eq_true hz.2; omega
  rwa [List.length_range] at hsub

private theorem range_filter_ge_lo (G lo : Nat) :
    ((List.range G).filter (fun z => decide (lo ≤ z))).length ≤ G - lo := by
  have hsub : ((List.range G).filter (fun z => decide (lo ≤ z))).length ≤ (List.range (G - lo)).length := by
    apply nodup_len_le_of_inj (f := fun z => z - lo) (list_nodup_filter _ List.nodup_range)
    · intro z1 hz1 z2 hz2 heq
      have h1 := of_decide_eq_true (List.mem_filter.mp hz1).2
      have h2 := of_decide_eq_true (List.mem_filter.mp hz2).2
      omega
    · intro z hz
      rw [List.mem_filter, List.mem_range] at hz
      have h1 := of_decide_eq_true hz.2
      rw [List.mem_range]; omega
  rwa [List.length_range] at hsub

/-- Covering `(ja, jb, jc) ∈ [0, G)³` cubes for the time-index region `ja ≤ jb ∧ jc + jb ≤ G + ja + 1`. -/
def abcBoxes (G : Nat) : List (Nat × Nat × Nat) :=
  ((List.range G).flatMap (fun ja =>
    (List.range G).flatMap (fun jb =>
      (List.range G).map (fun jc => (ja, jb, jc))))).filter
    (fun t => decide (t.1 ≤ t.2.1 ∧ t.2.2 + t.2.1 ≤ G + t.1 + 1))

/-- Symbolic cube-count bound: `3 * (abcBoxes G).length ≤ G³ + 9 * G²` for ALL `G ≥ 1`. -/
theorem abcBoxes_card (G : Nat) (_hG : 1 ≤ G) :
    3 * (abcBoxes G).length ≤ G * G * G + 9 * G * G := by
  let P : Nat × Nat × Nat → Bool := fun t => decide (t.1 ≤ t.2.1 ∧ t.2.2 + t.2.1 ≤ G + t.1 + 1)
  have hinner : ∀ ja ∈ List.range G,
      ((((List.range G).flatMap (fun jb => (List.range G).map (fun jc => (ja, jb, jc)))).filter P)).length ≤
      sumNat ((List.range (G - ja)).map (fun d => G + 2 - d)) := by
    intro ja hja
    have hja_lt := List.mem_range.mp hja
    rw [filter_flatMap_length]
    have hsplit : List.range G = List.range ja ++ (List.range (G - ja)).map (fun d => ja + d) := by
      have := list_range_add ja (G - ja); rwa [Nat.add_sub_of_le (by omega)] at this
    have hsum_split : ∀ (f : Nat → Nat),
        sumNat ((List.range G).map f) =
        sumNat ((List.range ja).map f) + sumNat (((List.range (G - ja)).map (fun d => ja + d)).map f) := fun f => by
      rw [hsplit, List.map_append, sumNat_append]
    rw [hsum_split]
    have hzero : sumNat ((List.range ja).map (fun jb =>
        (((List.range G).map (fun jc => (ja, jb, jc))).filter P).length)) = 0 := by
      have hle : sumNat ((List.range ja).map (fun jb =>
          (((List.range G).map (fun jc => (ja, jb, jc))).filter P).length)) ≤
          sumNat ((List.range ja).map (fun _ => 0)) := by
        apply sumNat_le_sumNat; intro jb hjb
        have hjb_lt := List.mem_range.mp hjb
        have hempty : (((List.range G).map (fun jc => (ja, jb, jc))).filter P) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx; obtain ⟨jc, _, rfl⟩ := List.mem_map.mp hx
          simp only [P, decide_eq_true_eq]; omega
        rw [hempty]; exact Nat.le_refl 0
      rw [sumNat_const, Nat.mul_zero] at hle; omega
    rw [hzero, Nat.zero_add, List.map_map]
    apply sumNat_le_sumNat; intro d hd
    have hd_lt := List.mem_range.mp hd
    simp only [Function.comp_apply]
    have hle_f : (((List.range G).map (fun jc => (ja, ja + d, jc))).filter P).length ≤
        ((List.range G).filter (fun jc => decide (jc ≤ G + 1 - d))).length := by
      rw [List.filter_map, List.length_map]
      apply nodup_len_le_of_inj (f := id) (list_nodup_filter _ List.nodup_range) (fun _ _ _ _ h => h)
      intro jc hjc; dsimp only [id]
      rw [List.mem_filter] at hjc ⊢
      refine ⟨hjc.1, ?_⟩
      simp only [Function.comp_apply, P, decide_eq_true_eq] at hjc ⊢
      omega
    exact Nat.le_trans hle_f (Nat.le_trans (range_filter_le_hi G (G + 1 - d)) (by omega))
  -- Exact inner sum: `2 * ∑_{d < u} (G + 2 - d) = u * (2 * G + 5 - u)`:
  have hsum_d : ∀ u : Nat, u ≤ G →
      2 * sumNat ((List.range u).map (fun d => G + 2 - d)) ≤ u * (2 * G + 5 - u) := by
    intro u; induction u with
    | zero => intro _; simp [sumNat]
    | succ u ih =>
      intro hu
      rw [sumNat_range_succ, Nat.mul_add]
      have h1 := ih (by omega)
      have h2 : u * (2 * G + 5 - u) + 2 * (G + 2 - u) = (u + 1) * (2 * G + 5 - (u + 1)) := by
        have e1 : 2 * G + 5 - u = (2 * G + 5 - (u + 1)) + 1 := by omega
        have e2 : 2 * (G + 2 - u) + u = 2 * G + 5 - (u + 1) := by omega
        rw [e1, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]; omega
      omega
  have houter : 2 * sumNat ((List.range G).map (fun ja => sumNat ((List.range (G - ja)).map (fun d => G + 2 - d)))) ≤
      sumNat ((List.range G).map (fun ja => (G - ja) * (2 * G + 5 - (G - ja)))) := by
    have hmul : ∀ l : List Nat, 2 * sumNat l = sumNat (l.map (2 * ·)) := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih => simp only [List.map_cons, sumNat, Nat.mul_add, ih]
    rw [hmul, List.map_map]
    apply sumNat_le_sumNat; intro ja hja
    exact hsum_d (G - ja) (by omega)
  have h1 : (abcBoxes G).length ≤ sumNat ((List.range G).map (fun ja => sumNat ((List.range (G - ja)).map (fun d => G + 2 - d)))) := by
    unfold abcBoxes
    rw [filter_flatMap_length]
    exact sumNat_le_sumNat (List.range G) _ _ hinner
  have hrev_sum : ∀ (n : Nat) (f : Nat → Nat),
      sumNat ((List.range n).map (fun i => f (n - i))) = sumNat ((List.range n).map (fun u => f (u + 1))) := by
    intro n f
    induction n with
    | zero => rfl
    | succ m ih =>
      have hshift : (List.range (m + 1)).map (fun i => f (m + 1 - i)) =
          f (m + 1) :: (List.range m).map (fun i => f (m - i)) := by
        rw [list_range_succ_cons m, List.map_cons, List.map_map]; congr 1
        apply List.map_congr_left; intro i _; simp [Function.comp_apply]
      rw [hshift, sumNat, ih, sumNat_range_succ]; omega
  have hbound_exact : ∀ n : Nat,
      3 * sumNat ((List.range n).map (fun u => (u + 1) * (2 * n + 5 - (u + 1)))) ≤
      2 * (n * n * n) + 18 * (n * n) := by
    intro n
    have hsplit_u : ∀ u ∈ List.range n, (u + 1) * (2 * n + 5 - (u + 1)) + (u + 1) * (u + 1) = (u + 1) * (2 * n + 5) := by
      intro u hu; have := List.mem_range.mp hu; rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have hsum1 : ∀ m : Nat, 2 * sumNat ((List.range m).map (fun u => u + 1)) = m * (m + 1) := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        rw [sumNat_range_succ, Nat.mul_add, ih]
        have eL : m * (m + 1) = m * m + m := by rw [Nat.mul_add, Nat.mul_one]
        have eR : (m + 1) * (m + 1 + 1) = m * m + 3 * m + 2 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        rw [eL, eR]; omega
    have hsum2 : ∀ m : Nat, 6 * sumNat ((List.range m).map (fun u => (u + 1) * (u + 1))) = m * (m + 1) * (2 * m + 1) := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        rw [sumNat_range_succ, Nat.mul_add, ih]
        have e1 : (m + 1) * (m + 2) * (2 * (m + 1) + 1) = m * (m + 1) * (2 * m + 1) + 6 * ((m + 1) * (m + 1)) := by
          have a1 : (m + 1) * (m + 2) = m * m + 3 * m + 2 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]; omega
          have a2 : (m * m + 3 * m + 2) * (2 * m + 3) = 2 * (m * m * m) + 9 * (m * m) + 13 * m + 6 := by
            rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
            have x1 : m * m * (2 * m) = 2 * (m * m * m) := by ac_rfl
            have x2 : m * m * 3 = 3 * (m * m) := by ac_rfl
            have x3 : 3 * m * (2 * m) = 6 * (m * m) := by
              calc 3 * m * (2 * m) = (3 * 2) * (m * m) := by ac_rfl
                _ = 6 * (m * m) := rfl
            have x4 : 3 * m * 3 = 9 * m := by omega
            rw [x1, x2, x3, x4]; omega
          have b1 : m * (m + 1) * (2 * m + 1) = 2 * (m * m * m) + 3 * (m * m) + m := by
            have hm1 : m * (m + 1) = m * m + m := by rw [Nat.mul_add, Nat.mul_one]
            rw [hm1, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]
            have x1 : m * m * (2 * m) = 2 * (m * m * m) := by ac_rfl
            have x2 : m * (2 * m) = 2 * (m * m) := by ac_rfl
            rw [x1, x2]; omega
          have b2 : 6 * ((m + 1) * (m + 1)) = 6 * (m * m) + 12 * m + 6 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
          rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, a1, a2, b1, b2]; omega
        exact e1.symm
    let S0 := sumNat ((List.range n).map (fun u => (u + 1) * (2 * n + 5 - (u + 1))))
    let S1 := sumNat ((List.range n).map (fun u => u + 1))
    let S2 := sumNat ((List.range n).map (fun u => (u + 1) * (u + 1)))
    have hrel : S0 + S2 = S1 * (2 * n + 5) := by
      have h1 := sumNat_add (List.range n) (fun u => (u + 1) * (2 * n + 5 - (u + 1))) (fun u => (u + 1) * (u + 1))
      have h2 : sumNat ((List.range n).map (fun u => (u + 1) * (2 * n + 5 - (u + 1)) + (u + 1) * (u + 1))) =
          sumNat ((List.range n).map (fun u => (u + 1) * (2 * n + 5))) := by
        congr 1; exact List.map_congr_left hsplit_u
      have h3 : ∀ l : List Nat, sumNat (l.map (fun u => (u + 1) * (2 * n + 5))) =
          sumNat (l.map (fun u => u + 1)) * (2 * n + 5) := by
        intro l; induction l with
        | nil => simp [sumNat]
        | cons a t ih => simp only [List.map_cons, sumNat]; rw [ih, ← Nat.add_mul]
      rw [← h1, h2, h3]
    have h6S0 : 6 * S0 + n * (n + 1) * (2 * n + 1) = 3 * (n * (n + 1)) * (2 * n + 5) := by
      have h6 := congrArg (6 * ·) hrel
      rw [Nat.mul_add, hsum2 n] at h6
      have e3 : 6 * (S1 * (2 * n + 5)) = 3 * (2 * S1) * (2 * n + 5) := by
        calc 6 * (S1 * (2 * n + 5)) = (3 * 2) * (S1 * (2 * n + 5)) := rfl
          _ = 3 * (2 * S1) * (2 * n + 5) := by ac_rfl
      rw [e3, hsum1 n] at h6; exact h6
    have hexp1 : 3 * (n * (n + 1)) * (2 * n + 5) = 6 * (n * n * n) + 21 * (n * n) + 15 * n := by
      rw [Nat.mul_add n, Nat.mul_one, Nat.mul_add 3, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have a1 : 3 * (n * n) * (2 * n) = 6 * (n * n * n) := by
        calc 3 * (n * n) * (2 * n) = (3 * 2) * (n * n * n) := by ac_rfl
          _ = 6 * (n * n * n) := rfl
      have a2 : 3 * (n * n) * 5 = 15 * (n * n) := by
        calc 3 * (n * n) * 5 = (3 * 5) * (n * n) := by ac_rfl
          _ = 15 * (n * n) := rfl
      have a3 : 3 * n * (2 * n) = 6 * (n * n) := by
        calc 3 * n * (2 * n) = (3 * 2) * (n * n) := by ac_rfl
          _ = 6 * (n * n) := rfl
      have a4 : 3 * n * 5 = 15 * n := by omega
      rw [a1, a2, a3, a4]; omega
    have hexp2 : n * (n + 1) * (2 * n + 1) = 2 * (n * n * n) + 3 * (n * n) + n := by
      have hm1 : n * (n + 1) = n * n + n := by rw [Nat.mul_add, Nat.mul_one]
      rw [hm1, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]
      have a1 : n * n * (2 * n) = 2 * (n * n * n) := by ac_rfl
      have a2 : n * (2 * n) = 2 * (n * n) := by ac_rfl
      rw [a1, a2]; omega
    rw [hexp1, hexp2] at h6S0
    have hn2 : n ≤ n * n := by cases n with | zero => simp | succ k => exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hrev := hrev_sum G (fun u => u * (2 * G + 5 - u))
  have h6 : 6 * (abcBoxes G).length ≤ 2 * (G * G * G) + 18 * (G * G) := by
    calc 6 * (abcBoxes G).length
        = 3 * (2 * (abcBoxes G).length) := by omega
      _ ≤ 3 * (2 * sumNat ((List.range G).map (fun ja => sumNat ((List.range (G - ja)).map (fun d => G + 2 - d))))) :=
          Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left 2 h1)
      _ ≤ 3 * sumNat ((List.range G).map (fun ja => (G - ja) * (2 * G + 5 - (G - ja)))) := Nat.mul_le_mul_left 3 houter
      _ = 3 * sumNat ((List.range G).map (fun u => (u + 1) * (2 * G + 5 - (u + 1)))) := by rw [hrev]
      _ ≤ 2 * (G * G * G) + 18 * (G * G) := hbound_exact G
  have e9 : 9 * G * G = 9 * (G * G) := by ac_rfl
  omega

/-- Covering `(ju, jup, jv) ∈ [0, 2M)³` cubes for the `e ∈ {1, 2}` value-sum region. -/
def uBoxes (e M : Nat) : List (Nat × Nat × Nat) :=
  let G := 2 * M
  ((List.range G).flatMap (fun ju =>
    (List.range G).flatMap (fun jup =>
      (List.range G).map (fun jv => (ju, jup, jv))))).filter
    (fun t =>
      let s := t.1 + t.2.1 + t.2.2
      if e == 1 then
        decide ((t.2.1 < M ∧ t.2.2 < M ∧ G - 2 ≤ s ∧ s ≤ 2 * G) ∨
                (M ≤ t.2.1 ∧ t.2.2 < M ∧ 2 * G - 2 ≤ s) ∨
                (t.2.1 < M ∧ M ≤ t.2.2 ∧ 2 * G - 2 ≤ s))
      else
        decide ((t.2.1 < M ∧ M ≤ t.2.2 ∧ s ≤ G) ∨
                (M ≤ t.2.1 ∧ t.2.2 < M ∧ s ≤ G) ∨
                (M ≤ t.2.1 ∧ M ≤ t.2.2 ∧ G - 2 ≤ s ∧ s ≤ 2 * G)))

/-- Symbolic cube-count bound: `6 * (uBoxes e M).length ≤ (2M)³ + 18 * (2M)²` for ALL `M ≥ 1`, `e ∈ {1, 2}`. -/
theorem uBoxes_card (e M : Nat) (he : e = 1 ∨ e = 2) (hM : 1 ≤ M) :
    let G := 2 * M
    6 * (uBoxes e M).length ≤ G * G * G + 18 * G * G := by
  intro G
  have hG2M : G = 2 * M := rfl
  -- Helper sums over `List.range M`:
  have hsum_lin : ∀ m : Nat, 2 * sumNat ((List.range m).map (fun a => a)) = m * (m - 1) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [sumNat_range_succ, Nat.mul_add, ih]
      cases m with
      | zero => rfl
      | succ k =>
        simp only [Nat.add_sub_cancel]
        have eL : (k + 1) * k = k * k + k := by rw [Nat.add_mul, Nat.one_mul]
        have eR : (k + 1 + 1) * (k + 1) = k * k + 3 * k + 2 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        rw [eL, eR]; omega
  have hsum_tri : ∀ m : Nat, 6 * sumNat ((List.range m).map (fun a => (a + 1) * (a + 2))) = 2 * m * (m + 1) * (m + 2) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [sumNat_range_succ, Nat.mul_add, ih]
      have e1 : 2 * (m + 1) * (m + 2) * (m + 3) = 2 * m * (m + 1) * (m + 2) + 6 * ((m + 1) * (m + 2)) := by
        have h1 : (m + 1) * (m + 2) * (2 * (m + 3)) = (m + 1) * (m + 2) * (2 * m) + (m + 1) * (m + 2) * 6 := by
          rw [← Nat.mul_add]; congr 1
        have a1 : 2 * (m + 1) * (m + 2) * (m + 3) = (m + 1) * (m + 2) * (2 * (m + 3)) := by ac_rfl
        have a2 : 2 * m * (m + 1) * (m + 2) = (m + 1) * (m + 2) * (2 * m) := by ac_rfl
        have a3 : 6 * ((m + 1) * (m + 2)) = (m + 1) * (m + 2) * 6 := by ac_rfl
        rw [a1, a2, a3]; exact h1
      exact e1.symm
  -- Reindex `uBoxes e M` cleanly by `(jup, jv)` outer and `ju` inner:
  let allTriples := (List.range G).flatMap (fun jup =>
    (List.range G).flatMap (fun jv =>
      (List.range G).map (fun ju => (ju, jup, jv))))
  have hlen_swap : ∀ p : Nat × Nat × Nat → Bool,
      (((List.range G).flatMap (fun ju => (List.range G).flatMap (fun jup =>
        (List.range G).map (fun jv => (ju, jup, jv))))).filter p).length ≤
      (allTriples.filter p).length := by
    intro p
    apply nodup_len_le_of_inj (f := id)
    · apply list_nodup_filter
      apply list_nodup_flatMap_disj _ _ List.nodup_range
      · intro a _
        apply list_nodup_flatMap_disj _ _ List.nodup_range
        · intro b _
          have hmap_nd : ∀ l : List Nat, l.Nodup → (l.map (fun c => (a, b, c))).Nodup := by
            intro l hl; induction l with
            | nil => exact List.nodup_nil
            | cons c t ih =>
              have ⟨hc, ht⟩ := List.nodup_cons.mp hl
              refine List.nodup_cons.mpr ⟨?_, ih ht⟩
              intro hm; obtain ⟨c', hc', heq⟩ := List.mem_map.mp hm
              have : c' = c := congrArg (fun z => z.2.2) heq; subst this; exact hc hc'
          exact hmap_nd _ List.nodup_range
        · intro b1 _ b2 _ hne x hx1 hx2
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1
          obtain ⟨_, _, heq⟩ := List.mem_map.mp hx2
          exact hne (congrArg (fun z => z.2.1) heq).symm
      · intro a1 _ a2 _ hne x hx1 hx2
        obtain ⟨_, _, hm1⟩ := List.mem_flatMap.mp hx1
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm1
        obtain ⟨_, _, hm2⟩ := List.mem_flatMap.mp hx2
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hm2
        exact hne (congrArg Prod.fst heq).symm
    · intro _ _ _ _ h; exact h
    · intro x hx
      rw [List.mem_filter] at hx ⊢
      refine ⟨?_, hx.2⟩
      simp only [allTriples, List.mem_flatMap, List.mem_map, List.mem_range] at hx ⊢
      obtain ⟨ju, hju, jup, hjup, jv, hjv, rfl⟩ := hx.1
      exact ⟨jup, hjup, jv, hjv, ju, hju, rfl⟩
  have hsplitG : List.range G = List.range M ++ (List.range M).map (fun a => M + a) := by
    have := list_range_add M M; rwa [show M + M = G by omega] at this
  have hsum_splitG : ∀ (f : Nat → Nat),
      sumNat ((List.range G).map f) =
      sumNat ((List.range M).map f) + sumNat (((List.range M).map (fun a => M + a)).map f) := fun f => by
    rw [hsplitG, List.map_append, sumNat_append]
  -- Helper: sum of `a + b + 2` over `(a, b) ∈ [0, M)²` is `M³ + M²`:
  have hsum_ab2 : sumNat ((List.range M).map (fun a => sumNat ((List.range M).map (fun b => a + b + 2)))) =
      M * M * M + M * M := by
    have hinner : ∀ a : Nat, 2 * sumNat ((List.range M).map (fun b => a + b + 2)) =
        2 * M * (a + 2) + M * (M - 1) := by
      intro a
      have heq : (List.range M).map (fun b => a + b + 2) = (List.range M).map (fun b => (a + 2) + b) := by
        apply List.map_congr_left; intro b _; omega
      rw [heq, sumNat_add, sumNat_const, List.length_range, Nat.mul_add, hsum_lin M]; ac_rfl
    have h2 : 2 * sumNat ((List.range M).map (fun a => sumNat ((List.range M).map (fun b => a + b + 2)))) =
        2 * (M * M * M + M * M) := by
      have hmul : ∀ l : List Nat, 2 * sumNat l = sumNat (l.map (2 * ·)) := by
        intro l; induction l with | nil => rfl | cons a t ih => simp only [List.map_cons, sumNat, Nat.mul_add, ih]
      rw [hmul, List.map_map]
      have hcon : (List.range M).map ((2 * ·) ∘ fun a => sumNat ((List.range M).map (fun b => a + b + 2))) =
          (List.range M).map (fun a => 2 * M * a + (4 * M + M * (M - 1))) := by
        apply List.map_congr_left; intro a _
        simp only [Function.comp_apply, hinner a, Nat.mul_add]; omega
      rw [hcon, sumNat_add, sumNat_const, List.length_range]
      have hpull : ∀ l : List Nat, sumNat (l.map (fun a => 2 * M * a)) = M * (2 * sumNat (l.map (fun a => a))) := by
        intro l; induction l with
        | nil => simp [sumNat]
        | cons a t ih => simp only [List.map_cons, sumNat, ih, Nat.mul_add]; ac_rfl
      rw [hpull, hsum_lin M]
      have hM1 : M * (M * (M - 1)) = M * M * M - M * M := by
        have e1 : M * (M - 1) + M = M * M := by
          calc M * (M - 1) + M = M * (M - 1) + M * 1 := by rw [Nat.mul_one]
            _ = M * (M - 1 + 1) := by rw [← Nat.mul_add]
            _ = M * M := by rw [Nat.sub_add_cancel hM]
        have e2 := congrArg (M * ·) e1
        rw [Nat.mul_add] at e2
        have a1 : M * (M * M) = M * M * M := by ac_rfl
        omega
      have e2 : M * (4 * M + M * (M - 1)) = 4 * (M * M) + M * (M * (M - 1)) := by rw [Nat.mul_add]; ac_rfl
      have hge : M * M ≤ M * M * M := Nat.le_mul_of_pos_right (M * M) hM
      rw [e2, hM1]; omega
    omega
  -- Helper: sum of `2*M + 1 - a - b` over `(a, b) ∈ [0, M)²` is `M³ + 2*M²`:
  have hsum_2M_sub : sumNat ((List.range M).map (fun a => sumNat ((List.range M).map (fun b => 2 * M + 1 - a - b)))) =
      M * M * M + 2 * M * M := by
    have hadd : sumNat ((List.range M).map (fun a => sumNat ((List.range M).map (fun b => 2 * M + 1 - a - b)))) +
        sumNat ((List.range M).map (fun a => sumNat ((List.range M).map (fun b => a + b + 2)))) =
        M * M * (2 * M + 3) := by
      rw [← sumNat_add]
      have hcon : (List.range M).map (fun a => sumNat ((List.range M).map (fun b => 2 * M + 1 - a - b)) +
            sumNat ((List.range M).map (fun b => a + b + 2))) =
          (List.range M).map (fun _ => M * (2 * M + 3)) := by
        apply List.map_congr_left; intro a ha
        have ha_lt := List.mem_range.mp ha
        rw [← sumNat_add]
        have hcon2 : (List.range M).map (fun b => (2 * M + 1 - a - b) + (a + b + 2)) =
            (List.range M).map (fun _ => 2 * M + 3) := by
          apply List.map_congr_left; intro b hb; have hb_lt := List.mem_range.mp hb; omega
        rw [hcon2, sumNat_const, List.length_range]
      rw [hcon, sumNat_const, List.length_range]; ac_rfl
    rw [hsum_ab2] at hadd
    have eR : M * M * (2 * M + 3) = 2 * (M * M * M) + 3 * (M * M) := by rw [Nat.mul_add]; ac_rfl
    have e2 : 2 * M * M = 2 * (M * M) := by ac_rfl
    omega
  -- Helper: triangular corner sum `∑_{a < M} ∑_{b < M} (if M ≤ a + b + 1 then a + b + 2 - M else 0)`:
  have hsum_corner1 : 6 * sumNat ((List.range M).map (fun a => sumNat ((List.range M).map (fun b =>
      if M ≤ a + b + 1 then a + b + 2 - M else 0)))) ≤ M * (M + 1) * (M + 2) := by
    have hrow : ∀ a ∈ List.range M, 2 * sumNat ((List.range M).map (fun b =>
        if M ≤ a + b + 1 then a + b + 2 - M else 0)) ≤ (a + 1) * (a + 2) := by
      intro a ha; have ha_lt := List.mem_range.mp ha
      have hsp : List.range M = List.range (M - 1 - a) ++ (List.range (a + 1)).map (fun k => (M - 1 - a) + k) := by
        have := list_range_add (M - 1 - a) (a + 1); rwa [show M - 1 - a + (a + 1) = M by omega] at this
      rw [hsp, List.map_append, sumNat_append]
      have hz : sumNat ((List.range (M - 1 - a)).map (fun b => if M ≤ a + b + 1 then a + b + 2 - M else 0)) = 0 := by
        have hle : sumNat ((List.range (M - 1 - a)).map (fun b => if M ≤ a + b + 1 then a + b + 2 - M else 0)) ≤
            sumNat ((List.range (M - 1 - a)).map (fun _ => 0)) := by
          apply sumNat_le_sumNat; intro b hb; have := List.mem_range.mp hb
          simp only [show ¬(M ≤ a + b + 1) by omega, ↓reduceIte]; exact Nat.le_refl 0
        rw [sumNat_const, Nat.mul_zero] at hle; omega
      rw [hz, Nat.zero_add, List.map_map]
      have hcon : (List.range (a + 1)).map ((fun b => if M ≤ a + b + 1 then a + b + 2 - M else 0) ∘ fun k => M - 1 - a + k) =
          (List.range (a + 1)).map (fun k => k + 1) := by
        apply List.map_congr_left; intro k _
        simp only [Function.comp_apply, show M ≤ a + (M - 1 - a + k) + 1 by omega, ↓reduceIte]; omega
      rw [hcon]
      have hsum_k1 : 2 * sumNat ((List.range (a + 1)).map (fun k => k + 1)) = (a + 1) * (a + 2) := by
        have h1 := sumNat_add (List.range (a + 1)) (fun k => k) (fun _ => 1)
        rw [h1, sumNat_const, List.length_range, Nat.mul_one, Nat.mul_add, hsum_lin (a + 1)]
        simp only [Nat.add_sub_cancel]
        rw [Nat.mul_add (a + 1) a 2]; omega
      omega
    have h3 : 6 * sumNat ((List.range M).map (fun a => sumNat ((List.range M).map (fun b =>
        if M ≤ a + b + 1 then a + b + 2 - M else 0)))) ≤
        3 * sumNat ((List.range M).map (fun a => (a + 1) * (a + 2))) := by
      have hmul : ∀ l : List Nat, 2 * sumNat l = sumNat (l.map (2 * ·)) := by
        intro l; induction l with | nil => rfl | cons a t ih => simp only [List.map_cons, sumNat, Nat.mul_add, ih]
      calc 6 * sumNat ((List.range M).map (fun a => sumNat ((List.range M).map (fun b =>
              if M ≤ a + b + 1 then a + b + 2 - M else 0))))
          = 3 * (2 * sumNat ((List.range M).map (fun a => sumNat ((List.range M).map (fun b =>
              if M ≤ a + b + 1 then a + b + 2 - M else 0))))) := by omega
        _ = 3 * sumNat ((List.range M).map ((2 * ·) ∘ fun a => sumNat ((List.range M).map (fun b =>
              if M ≤ a + b + 1 then a + b + 2 - M else 0)))) := by rw [hmul, List.map_map]
        _ ≤ 3 * sumNat ((List.range M).map (fun a => (a + 1) * (a + 2))) :=
            Nat.mul_le_mul_left 3 (sumNat_le_sumNat _ _ _ hrow)
    have htri := hsum_tri M
    have htri2 : 2 * M * (M + 1) * (M + 2) = 2 * (M * (M + 1) * (M + 2)) := by ac_rfl
    omega
  -- Helper: triangular corner sum `∑_{a < M} ∑_{b < M} (if a + b ≤ M then M + 1 - a - b else 0)`:
  have hsum_corner2 : 6 * sumNat ((List.range M).map (fun a => sumNat ((List.range M).map (fun b =>
      if a + b ≤ M then M + 1 - a - b else 0)))) ≤ (M + 1) * (M + 2) * (M + 3) := by
    have hrow : ∀ a ∈ List.range M, 2 * sumNat ((List.range M).map (fun b =>
        if a + b ≤ M then M + 1 - a - b else 0)) ≤ (M + 1 - a) * (M + 2 - a) := by
      intro a ha; have ha_lt := List.mem_range.mp ha
      let c := Nat.min M (M + 1 - a)
      have hc_le : c ≤ M := Nat.min_le_left _ _
      have hsp : List.range M = List.range c ++ (List.range (M - c)).map (fun k => c + k) := by
        have := list_range_add c (M - c); rwa [Nat.add_sub_of_le hc_le] at this
      rw [hsp, List.map_append, sumNat_append]
      have hz : sumNat ((List.range (M - c)).map ((fun b => if a + b ≤ M then M + 1 - a - b else 0) ∘ fun k => c + k)) = 0 := by
        have hle : sumNat ((List.range (M - c)).map ((fun b => if a + b ≤ M then M + 1 - a - b else 0) ∘ fun k => c + k)) ≤
            sumNat ((List.range (M - c)).map (fun _ => 0)) := by
          apply sumNat_le_sumNat; intro k hk
          have hk_lt := List.mem_range.mp hk
          simp only [Function.comp_apply]
          have hc_eq : c = M ∨ c = M + 1 - a := by dsimp only [c, Nat.min_def]; split <;> omega
          have hnot : ¬(a + (c + k) ≤ M) := by omega
          simp only [ite_eq_right hnot]; exact Nat.le_refl 0
        rw [sumNat_const, Nat.mul_zero] at hle; omega
      rw [List.map_map, hz, Nat.add_zero]
      have hle_sum : sumNat ((List.range c).map (fun b => if a + b ≤ M then M + 1 - a - b else 0)) ≤
          sumNat ((List.range (M + 1 - a)).map (fun b => M + 1 - a - b)) := by
        have hsub : List.range (M + 1 - a) = List.range c ++ (List.range (M + 1 - a - c)).map (fun k => c + k) := by
          have := list_range_add c (M + 1 - a - c); rwa [Nat.add_sub_of_le (Nat.min_le_right _ _)] at this
        rw [hsub, List.map_append, sumNat_append]
        have h1 : sumNat ((List.range c).map (fun b => if a + b ≤ M then M + 1 - a - b else 0)) ≤
            sumNat ((List.range c).map (fun b => M + 1 - a - b)) := by
          apply sumNat_le_sumNat; intro b _; split <;> omega
        omega
      have htri_r : ∀ n : Nat, 2 * sumNat ((List.range n).map (fun b => n - b)) = n * (n + 1) := by
        intro n; induction n with
        | zero => rfl
        | succ n ih =>
          rw [list_range_succ_cons n, List.map_cons, List.map_map, sumNat]
          have hcon : (List.range n).map ((fun b => n + 1 - b) ∘ (· + 1)) = (List.range n).map (fun b => n - b) := by
            apply List.map_congr_left; intro b _; simp [Function.comp_apply]
          rw [hcon, Nat.mul_add, ih, Nat.sub_zero]
          have eL : n * (n + 1) = n * n + n := by rw [Nat.mul_add, Nat.mul_one]
          have eR : (n + 1) * (n + 1 + 1) = n * n + 3 * n + 2 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
          rw [eL, eR]; omega
      calc 2 * sumNat ((List.range c).map (fun b => if a + b ≤ M then M + 1 - a - b else 0))
          ≤ 2 * sumNat ((List.range (M + 1 - a)).map (fun b => M + 1 - a - b)) := Nat.mul_le_mul_left 2 hle_sum
        _ = (M + 1 - a) * (M + 1 - a + 1) := htri_r (M + 1 - a)
        _ = (M + 1 - a) * (M + 2 - a) := by congr 1; omega
    have hrev_s : sumNat ((List.range M).map (fun a => (M + 1 - a) * (M + 2 - a))) ≤
        sumNat ((List.range (M + 1)).map (fun u => (u + 1) * (u + 2))) := by
      have hrec : ∀ m : Nat, sumNat ((List.range m).map (fun a => (m + 1 - a) * (m + 2 - a))) =
          sumNat ((List.range m).map (fun u => (u + 2) * (u + 3))) := by
        intro m; induction m with
        | zero => rfl
        | succ m ih =>
          have hcon2 : (List.range m).map ((fun a => (m + 1 + 1 - a) * (m + 1 + 2 - a)) ∘ (· + 1)) =
              (List.range m).map (fun a => (m + 1 - a) * (m + 2 - a)) := by
            apply List.map_congr_left; intro a _; simp [Function.comp_apply]
          calc sumNat ((List.range (m + 1)).map (fun a => (m + 1 + 1 - a) * (m + 1 + 2 - a)))
              = (m + 1 + 1 - 0) * (m + 1 + 2 - 0) +
                sumNat ((List.range m).map ((fun a => (m + 1 + 1 - a) * (m + 1 + 2 - a)) ∘ (· + 1))) := by
                  rw [list_range_succ_cons m, List.map_cons, List.map_map, sumNat]
            _ = (m + 2) * (m + 3) + sumNat ((List.range m).map (fun a => (m + 1 - a) * (m + 2 - a))) := by
                  rw [hcon2, Nat.sub_zero, Nat.sub_zero]
            _ = sumNat ((List.range m).map (fun u => (u + 2) * (u + 3))) + (m + 2) * (m + 3) := by
                  rw [ih, Nat.add_comm]
            _ = sumNat ((List.range (m + 1)).map (fun u => (u + 2) * (u + 3))) := (sumNat_range_succ _ _).symm
      rw [hrec M]
      have hshift : sumNat ((List.range (M + 1)).map (fun u => (u + 1) * (u + 2))) =
          2 + sumNat ((List.range M).map (fun u => (u + 2) * (u + 3))) := by
        rw [list_range_succ_cons M, List.map_cons, List.map_map, sumNat]
        have hcon : (List.range M).map ((fun u => (u + 1) * (u + 2)) ∘ (· + 1)) =
            (List.range M).map (fun u => (u + 2) * (u + 3)) := by
          apply List.map_congr_left; intro u _; simp [Function.comp_apply]
        rw [hcon]
      omega
    have hmul : ∀ l : List Nat, 2 * sumNat l = sumNat (l.map (2 * ·)) := by
      intro l; induction l with | nil => rfl | cons a t ih => simp only [List.map_cons, sumNat, Nat.mul_add, ih]
    have h6 : 6 * sumNat ((List.range M).map (fun a => sumNat ((List.range M).map (fun b =>
        if a + b ≤ M then M + 1 - a - b else 0)))) ≤
        3 * sumNat ((List.range (M + 1)).map (fun u => (u + 1) * (u + 2))) := by
      calc 6 * sumNat ((List.range M).map (fun a => sumNat ((List.range M).map (fun b =>
              if a + b ≤ M then M + 1 - a - b else 0))))
          = 3 * (2 * sumNat ((List.range M).map (fun a => sumNat ((List.range M).map (fun b =>
              if a + b ≤ M then M + 1 - a - b else 0))))) := by omega
        _ = 3 * sumNat ((List.range M).map ((2 * ·) ∘ fun a => sumNat ((List.range M).map (fun b =>
              if a + b ≤ M then M + 1 - a - b else 0)))) := by rw [hmul, List.map_map]
        _ ≤ 3 * sumNat ((List.range M).map (fun a => (M + 1 - a) * (M + 2 - a))) :=
            Nat.mul_le_mul_left 3 (sumNat_le_sumNat _ _ _ hrow)
        _ ≤ 3 * sumNat ((List.range (M + 1)).map (fun u => (u + 1) * (u + 2))) := Nat.mul_le_mul_left 3 hrev_s
    have htri := hsum_tri (M + 1)
    have htri2 : 2 * (M + 1) * (M + 1 + 1) * (M + 1 + 2) = 2 * ((M + 1) * (M + 2) * (M + 3)) := by ac_rfl
    omega
  -- Now split `e = 1` vs `e = 2`, summing the 4 quadrants `(jup, jv) ∈ {lo, hi}²`:
  rcases he with rfl | rfl
  · let P1 : Nat × Nat × Nat → Bool := fun t =>
      decide ((t.2.1 < M ∧ t.2.2 < M ∧ G - 2 ≤ t.1 + t.2.1 + t.2.2 ∧ t.1 + t.2.1 + t.2.2 ≤ 2 * G) ∨
              (M ≤ t.2.1 ∧ t.2.2 < M ∧ 2 * G - 2 ≤ t.1 + t.2.1 + t.2.2) ∨
              (t.2.1 < M ∧ M ≤ t.2.2 ∧ 2 * G - 2 ≤ t.1 + t.2.1 + t.2.2))
    have hu1 : uBoxes 1 M = ((List.range G).flatMap (fun ju => (List.range G).flatMap (fun jup =>
        (List.range G).map (fun jv => (ju, jup, jv))))).filter P1 := rfl
    rw [hu1]
    refine Nat.le_trans (Nat.mul_le_mul_left 6 (hlen_swap P1)) ?_
    simp only [allTriples, filter_flatMap_length]
    rw [hsum_splitG]
    have hQ : ∀ (jup jv : Nat),
        (((List.range G).map (fun ju => (ju, jup, jv))).filter P1).length ≤
        (if jup < M ∧ jv < M then jup + jv + 2
         else if M ≤ jup ∧ jv < M then (if M ≤ (jup - M) + jv + 1 then (jup - M) + jv + 2 - M else 0)
         else if jup < M ∧ M ≤ jv then (if M ≤ jup + (jv - M) + 1 then jup + (jv - M) + 2 - M else 0)
         else 0) := by
      intro jup jv
      rw [List.filter_map, List.length_map]
      by_cases h1 : jup < M ∧ jv < M
      · simp only [ite_eq_left h1]
        have hle : ((List.range G).filter (P1 ∘ fun ju => (ju, jup, jv))).length ≤
            ((List.range G).filter (fun ju => decide (G - 2 - (jup + jv) ≤ ju))).length := by
          apply nodup_len_le_of_inj (f := id) (list_nodup_filter _ List.nodup_range) (fun _ _ _ _ h => h)
          intro ju hju; dsimp only [id]; rw [List.mem_filter] at hju ⊢
          rcases hju with ⟨hju1, hju2⟩; refine ⟨hju1, ?_⟩
          simp only [Function.comp_apply, P1, decide_eq_true_eq] at hju2 ⊢
          rcases hju2 with h | h | h <;> omega
        exact Nat.le_trans hle (Nat.le_trans (range_filter_ge_lo G (G - 2 - (jup + jv))) (by omega))
      · by_cases h2 : M ≤ jup ∧ jv < M
        · simp only [ite_eq_right h1, ite_eq_left h2]
          by_cases hc : M ≤ jup - M + jv + 1
          · simp only [ite_eq_left hc]
            have hle : ((List.range G).filter (P1 ∘ fun ju => (ju, jup, jv))).length ≤
                ((List.range G).filter (fun ju => decide (2 * G - 2 - (jup + jv) ≤ ju))).length := by
              apply nodup_len_le_of_inj (f := id) (list_nodup_filter _ List.nodup_range) (fun _ _ _ _ h => h)
              intro ju hju; dsimp only [id]; rw [List.mem_filter] at hju ⊢
              rcases hju with ⟨hju1, hju2⟩; refine ⟨hju1, ?_⟩
              simp only [Function.comp_apply, P1, decide_eq_true_eq] at hju2 ⊢
              rcases hju2 with h | h | h <;> omega
            exact Nat.le_trans hle (Nat.le_trans (range_filter_ge_lo G (2 * G - 2 - (jup + jv))) (by omega))
          · simp only [ite_eq_right hc]
            have hemp : ((List.range G).filter (P1 ∘ fun ju => (ju, jup, jv))) = [] := by
              rw [List.filter_eq_nil_iff]; intro ju hju; have := List.mem_range.mp hju
              simp only [Function.comp_apply, P1, decide_eq_true_eq]
              rintro (h | h | h) <;> omega
            rw [hemp]; exact Nat.le_refl 0
        · by_cases h3 : jup < M ∧ M ≤ jv
          · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
            by_cases hc : M ≤ jup + (jv - M) + 1
            · simp only [ite_eq_left hc]
              have hle : ((List.range G).filter (P1 ∘ fun ju => (ju, jup, jv))).length ≤
                  ((List.range G).filter (fun ju => decide (2 * G - 2 - (jup + jv) ≤ ju))).length := by
                apply nodup_len_le_of_inj (f := id) (list_nodup_filter _ List.nodup_range) (fun _ _ _ _ h => h)
                intro ju hju; dsimp only [id]; rw [List.mem_filter] at hju ⊢
                rcases hju with ⟨hju1, hju2⟩; refine ⟨hju1, ?_⟩
                simp only [Function.comp_apply, P1, decide_eq_true_eq] at hju2 ⊢
                rcases hju2 with h | h | h <;> omega
              exact Nat.le_trans hle (Nat.le_trans (range_filter_ge_lo G (2 * G - 2 - (jup + jv))) (by omega))
            · simp only [ite_eq_right hc]
              have hemp : ((List.range G).filter (P1 ∘ fun ju => (ju, jup, jv))) = [] := by
                rw [List.filter_eq_nil_iff]; intro ju hju; have := List.mem_range.mp hju
                simp only [Function.comp_apply, P1, decide_eq_true_eq]
                rintro (h | h | h) <;> omega
              rw [hemp]; exact Nat.le_refl 0
          · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
            have hemp : ((List.range G).filter (P1 ∘ fun ju => (ju, jup, jv))) = [] := by
              rw [List.filter_eq_nil_iff]; intro ju _
              simp only [Function.comp_apply, P1, decide_eq_true_eq]
              rintro (h | h | h) <;> omega
            rw [hemp]; exact Nat.le_refl 0
    -- Sum the 4 quadrants:
    have hlo_jup : sumNat ((List.range M).map (fun jup => sumNat ((List.range G).map (fun jv =>
        (((List.range G).map (fun ju => (ju, jup, jv))).filter P1).length)))) ≤
        (M * M * M + M * M) + sumNat ((List.range M).map (fun a => sumNat ((List.range M).map (fun b =>
          if M ≤ a + b + 1 then a + b + 2 - M else 0)))) := by
      rw [← hsum_ab2, ← sumNat_add]
      apply sumNat_le_sumNat; intro a ha; have ha_lt := List.mem_range.mp ha
      rw [hsum_splitG, List.map_map]
      apply Nat.add_le_add
      · apply sumNat_le_sumNat; intro b hb; have hb_lt := List.mem_range.mp hb
        have hq := hQ a b; simp only [ite_eq_left (And.intro ha_lt hb_lt)] at hq; exact hq
      · apply sumNat_le_sumNat; intro b _
        simp only [Function.comp_apply]
        have hq := hQ a (M + b)
        simp only [ite_eq_right (by omega : ¬(a < M ∧ M + b < M)),
                   ite_eq_right (by omega : ¬(M ≤ a ∧ M + b < M)),
                   ite_eq_left (by omega : a < M ∧ M ≤ M + b), Nat.add_sub_cancel_left] at hq
        exact hq
    have hhi_jup : sumNat (((List.range M).map (fun a => M + a)).map (fun jup => sumNat ((List.range G).map (fun jv =>
        (((List.range G).map (fun ju => (ju, jup, jv))).filter P1).length)))) ≤
        sumNat ((List.range M).map (fun a => sumNat ((List.range M).map (fun b =>
          if M ≤ a + b + 1 then a + b + 2 - M else 0)))) := by
      rw [List.map_map]
      apply sumNat_le_sumNat; intro a _
      simp only [Function.comp_apply]
      rw [hsum_splitG, List.map_map]
      have hz : sumNat ((List.range M).map ((fun jv =>
          (((List.range G).map (fun ju => (ju, M + a, jv))).filter P1).length) ∘ fun b => M + b)) = 0 := by
        have hle : sumNat ((List.range M).map ((fun jv =>
            (((List.range G).map (fun ju => (ju, M + a, jv))).filter P1).length) ∘ fun b => M + b)) ≤
            sumNat ((List.range M).map (fun _ => 0)) := by
          apply sumNat_le_sumNat; intro b _
          simp only [Function.comp_apply]
          have hq := hQ (M + a) (M + b)
          simp only [ite_eq_right (by omega : ¬(M + a < M ∧ M + b < M)),
                     ite_eq_right (by omega : ¬(M ≤ M + a ∧ M + b < M)),
                     ite_eq_right (by omega : ¬(M + a < M ∧ M ≤ M + b))] at hq
          exact hq
        rw [sumNat_const, Nat.mul_zero] at hle; omega
      rw [hz, Nat.add_zero]
      apply sumNat_le_sumNat; intro b hb; have hb_lt := List.mem_range.mp hb
      have hq := hQ (M + a) b
      simp only [ite_eq_right (by omega : ¬(M + a < M ∧ b < M)),
                 ite_eq_left (by omega : M ≤ M + a ∧ b < M), Nat.add_sub_cancel_left] at hq
      exact hq
    have htot := Nat.add_le_add hlo_jup hhi_jup
    have h6 := Nat.mul_le_mul_left 6 htot
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at h6
    have hM3 : M * (M + 1) * (M + 2) = M * M * M + 3 * (M * M) + 2 * M := by
      have hm1 : M * (M + 1) = M * M + M := by rw [Nat.mul_add, Nat.mul_one]
      rw [hm1, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have a1 : M * M * 2 = 2 * (M * M) := by ac_rfl
      rw [a1]; omega
    have hG3 : G * G * G = 8 * (M * M * M) := by
      calc G * G * G = (2 * 2 * 2) * (M * M * M) := by simp only [G]; ac_rfl
        _ = 8 * (M * M * M) := rfl
    have hG2 : 18 * G * G = 72 * (M * M) := by
      calc 18 * G * G = (18 * 2 * 2) * (M * M) := by simp only [G]; ac_rfl
        _ = 72 * (M * M) := rfl
    have hM1 : M ≤ M * M := Nat.le_mul_of_pos_right M hM
    rw [hG3, hG2]; rw [hM3] at hsum_corner1; omega
  · let P2 : Nat × Nat × Nat → Bool := fun t =>
      decide ((t.2.1 < M ∧ M ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 ≤ G) ∨
              (M ≤ t.2.1 ∧ t.2.2 < M ∧ t.1 + t.2.1 + t.2.2 ≤ G) ∨
              (M ≤ t.2.1 ∧ M ≤ t.2.2 ∧ G - 2 ≤ t.1 + t.2.1 + t.2.2 ∧ t.1 + t.2.1 + t.2.2 ≤ 2 * G))
    have hu2 : uBoxes 2 M = ((List.range G).flatMap (fun ju => (List.range G).flatMap (fun jup =>
        (List.range G).map (fun jv => (ju, jup, jv))))).filter P2 := rfl
    rw [hu2]
    refine Nat.le_trans (Nat.mul_le_mul_left 6 (hlen_swap P2)) ?_
    simp only [allTriples, filter_flatMap_length]
    rw [hsum_splitG]
    have hQ : ∀ (jup jv : Nat), jup < G → jv < G →
        (((List.range G).map (fun ju => (ju, jup, jv))).filter P2).length ≤
        (if jup < M ∧ M ≤ jv then (if jup + (jv - M) ≤ M then M + 1 - jup - (jv - M) else 0)
         else if M ≤ jup ∧ jv < M then (if (jup - M) + jv ≤ M then M + 1 - (jup - M) - jv else 0)
         else if M ≤ jup ∧ M ≤ jv then 2 * M + 1 - (jup - M) - (jv - M)
         else 0) := by
      intro jup jv hjup hjv
      rw [List.filter_map, List.length_map]
      by_cases h1 : jup < M ∧ M ≤ jv
      · simp only [ite_eq_left h1]
        by_cases hc : jup + (jv - M) ≤ M
        · simp only [ite_eq_left hc]
          have hle : ((List.range G).filter (P2 ∘ fun ju => (ju, jup, jv))).length ≤
              ((List.range G).filter (fun ju => decide (ju ≤ M - jup - (jv - M)))).length := by
            apply nodup_len_le_of_inj (f := id) (list_nodup_filter _ List.nodup_range) (fun _ _ _ _ h => h)
            intro ju hju; dsimp only [id]; rw [List.mem_filter] at hju ⊢
            rcases hju with ⟨hju1, hju2⟩; refine ⟨hju1, ?_⟩
            simp only [Function.comp_apply, P2, decide_eq_true_eq] at hju2 ⊢
            rcases hju2 with h | h | h <;> omega
          exact Nat.le_trans hle (Nat.le_trans (range_filter_le_hi G (M - jup - (jv - M))) (by omega))
        · simp only [ite_eq_right hc]
          have hemp : ((List.range G).filter (P2 ∘ fun ju => (ju, jup, jv))) = [] := by
            rw [List.filter_eq_nil_iff]; intro ju _
            simp only [Function.comp_apply, P2, decide_eq_true_eq]
            rintro (h | h | h) <;> omega
          rw [hemp]; exact Nat.le_refl 0
      · by_cases h2 : M ≤ jup ∧ jv < M
        · simp only [ite_eq_right h1, ite_eq_left h2]
          by_cases hc : jup - M + jv ≤ M
          · simp only [ite_eq_left hc]
            have hle : ((List.range G).filter (P2 ∘ fun ju => (ju, jup, jv))).length ≤
                ((List.range G).filter (fun ju => decide (ju ≤ M - (jup - M) - jv))).length := by
              apply nodup_len_le_of_inj (f := id) (list_nodup_filter _ List.nodup_range) (fun _ _ _ _ h => h)
              intro ju hju; dsimp only [id]; rw [List.mem_filter] at hju ⊢
              rcases hju with ⟨hju1, hju2⟩; refine ⟨hju1, ?_⟩
              simp only [Function.comp_apply, P2, decide_eq_true_eq] at hju2 ⊢
              rcases hju2 with h | h | h <;> omega
            exact Nat.le_trans hle (Nat.le_trans (range_filter_le_hi G (M - (jup - M) - jv)) (by omega))
          · simp only [ite_eq_right hc]
            have hemp : ((List.range G).filter (P2 ∘ fun ju => (ju, jup, jv))) = [] := by
              rw [List.filter_eq_nil_iff]; intro ju _
              simp only [Function.comp_apply, P2, decide_eq_true_eq]
              rintro (h | h | h) <;> omega
            rw [hemp]; exact Nat.le_refl 0
        · by_cases h3 : M ≤ jup ∧ M ≤ jv
          · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
            have hle : ((List.range G).filter (P2 ∘ fun ju => (ju, jup, jv))).length ≤
                ((List.range G).filter (fun ju => decide (ju ≤ 2 * M - (jup - M) - (jv - M)))).length := by
              apply nodup_len_le_of_inj (f := id) (list_nodup_filter _ List.nodup_range) (fun _ _ _ _ h => h)
              intro ju hju; dsimp only [id]; rw [List.mem_filter] at hju ⊢
              rcases hju with ⟨hju1, hju2⟩; refine ⟨hju1, ?_⟩
              simp only [Function.comp_apply, P2, decide_eq_true_eq] at hju2 ⊢
              rcases hju2 with h | h | h <;> omega
            exact Nat.le_trans hle (Nat.le_trans (range_filter_le_hi G (2 * M - (jup - M) - (jv - M))) (by omega))
          · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
            have hemp : ((List.range G).filter (P2 ∘ fun ju => (ju, jup, jv))) = [] := by
              rw [List.filter_eq_nil_iff]; intro ju _
              simp only [Function.comp_apply, P2, decide_eq_true_eq]
              rintro (h | h | h) <;> omega
            rw [hemp]; exact Nat.le_refl 0
    have hlo_jup : sumNat ((List.range M).map (fun jup => sumNat ((List.range G).map (fun jv =>
        (((List.range G).map (fun ju => (ju, jup, jv))).filter P2).length)))) ≤
        sumNat ((List.range M).map (fun a => sumNat ((List.range M).map (fun b =>
          if a + b ≤ M then M + 1 - a - b else 0)))) := by
      apply sumNat_le_sumNat; intro a ha; have ha_lt := List.mem_range.mp ha
      rw [hsum_splitG, List.map_map]
      have hz : sumNat ((List.range M).map (fun b =>
          (((List.range G).map (fun ju => (ju, a, b))).filter P2).length)) = 0 := by
        have hle : sumNat ((List.range M).map (fun b =>
            (((List.range G).map (fun ju => (ju, a, b))).filter P2).length)) ≤
            sumNat ((List.range M).map (fun _ => 0)) := by
          apply sumNat_le_sumNat; intro b hb; have hb_lt := List.mem_range.mp hb
          have hq := hQ a b (by omega) (by omega)
          simp only [ite_eq_right (by omega : ¬(a < M ∧ M ≤ b)),
                     ite_eq_right (by omega : ¬(M ≤ a ∧ b < M)),
                     ite_eq_right (by omega : ¬(M ≤ a ∧ M ≤ b))] at hq
          exact hq
        rw [sumNat_const, Nat.mul_zero] at hle; omega
      rw [hz, Nat.zero_add]
      apply sumNat_le_sumNat; intro b hb; have hb_lt := List.mem_range.mp hb
      simp only [Function.comp_apply]
      have hq := hQ a (M + b) (by omega) (by omega)
      simp only [ite_eq_left (by omega : a < M ∧ M ≤ M + b), Nat.add_sub_cancel_left] at hq
      exact hq
    have hhi_jup : sumNat (((List.range M).map (fun a => M + a)).map (fun jup => sumNat ((List.range G).map (fun jv =>
        (((List.range G).map (fun ju => (ju, jup, jv))).filter P2).length)))) ≤
        sumNat ((List.range M).map (fun a => sumNat ((List.range M).map (fun b =>
          if a + b ≤ M then M + 1 - a - b else 0)))) + (M * M * M + 2 * M * M) := by
      rw [← hsum_2M_sub, ← sumNat_add, List.map_map]
      apply sumNat_le_sumNat; intro a ha; have ha_lt := List.mem_range.mp ha
      simp only [Function.comp_apply]
      rw [hsum_splitG, List.map_map]
      apply Nat.add_le_add
      · apply sumNat_le_sumNat; intro b hb; have hb_lt := List.mem_range.mp hb
        have hq := hQ (M + a) b (by omega) (by omega)
        simp only [ite_eq_right (by omega : ¬(M + a < M ∧ M ≤ b)),
                   ite_eq_left (by omega : M ≤ M + a ∧ b < M), Nat.add_sub_cancel_left] at hq
        exact hq
      · apply sumNat_le_sumNat; intro b hb; have hb_lt := List.mem_range.mp hb
        simp only [Function.comp_apply]
        have hq := hQ (M + a) (M + b) (by omega) (by omega)
        simp only [ite_eq_right (by omega : ¬(M + a < M ∧ M ≤ M + b)),
                   ite_eq_right (by omega : ¬(M ≤ M + a ∧ M + b < M)),
                   ite_eq_left (by omega : M ≤ M + a ∧ M ≤ M + b), Nat.add_sub_cancel_left] at hq
        exact hq
    have htot := Nat.add_le_add hlo_jup hhi_jup
    have h6 := Nat.mul_le_mul_left 6 htot
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at h6
    have hM3 : (M + 1) * (M + 2) * (M + 3) = M * M * M + 6 * (M * M) + 11 * M + 6 := by
      have a1 : (M + 1) * (M + 2) = M * M + 3 * M + 2 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]; omega
      rw [a1, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have x1 : M * M * 3 = 3 * (M * M) := by ac_rfl
      have x2 : 3 * M * M = 3 * (M * M) := by ac_rfl
      have x3 : 3 * M * 3 = 9 * M := by omega
      rw [x1, x2, x3]; omega
    have hG3 : G * G * G = 8 * (M * M * M) := by
      calc G * G * G = (2 * 2 * 2) * (M * M * M) := by simp only [G]; ac_rfl
        _ = 8 * (M * M * M) := rfl
    have hG2 : 18 * G * G = 72 * (M * M) := by
      calc 18 * G * G = (18 * 2 * 2) * (M * M) := by simp only [G]; ac_rfl
        _ = 72 * (M * M) := rfl
    have hM1 : M ≤ M * M := Nat.le_mul_of_pos_right M hM
    have h1M : 1 ≤ M * M := Nat.mul_pos hM hM
    have e2M : 2 * M * M = 2 * (M * M) := by ac_rfl
    rw [hG3, hG2]; rw [hM3] at hsum_corner2; omega

/-- **6D ASYMPTOTIC ODD-COLLISION BOUND (`NO_asymptotic_bound`):**
    For EVERY qualifying prime `q`, `e ∈ {1, 2}`, and EVERY precision `D ≥ 1`,
    there exists `K0` such that for ALL `k ≥ K0`:
      `NO_count(q, k, e) ≤ (1/18 + 1/(18D)) · φ²`! -/
theorem NO_asymptotic_bound {q : Nat} (hq : IsQualifyingPrime q)
    (e : Nat) (he : e = 1 ∨ e = 2) (D : Nat) (hD : 1 ≤ D) :
    ∃ K0 : Nat, ∀ k ≥ K0, ∀ (hk1 : 1 ≤ k),
      let φ := (q - 1) * q ^ (k - 1)
      D * 18 * NO_count hq hk1 e ≤ (D + 1) * (φ * φ) := by
  have hq5 := IsQualifyingPrime_ge5 hq
  let Mg := 300 * D
  let G := 2 * Mg
  let P := 2000 * D
  let S := 600 * D
  let H := 1024 * P * G * S
  let Target := 6000 * D * (2 * H) ^ 6 * G ^ 6 + 4 * P * G + 100
  refine ⟨24 * Target + 36, ?_⟩
  intro k hk hk1
  intro φ
  have hk36 : 36 ≤ k := by omega
  let m := q ^ k
  let M := (q - 1) * m
  let B := q ^ (k / 24)
  have hG2M : G = 2 * Mg := rfl
  have hMg_pos : 1 ≤ Mg := by omega
  have hG_pos : 1 ≤ G := by omega
  have hP_pos : 1 ≤ P := by omega
  have hS_pos : 1 ≤ S := by omega
  have hH_pos : 1 ≤ H := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hP_pos) hG_pos) hS_pos
  have hB_ge : Target ≤ B := by
    have h1 : k / 24 ≥ Target := by omega
    have h2 : k / 24 ≤ q ^ (k / 24) := pow_ge_self q (by omega) (k / 24)
    omega
  have hB_pos : 1 ≤ B := by omega
  have hm_ge_B : B ≤ m := Nat.pow_le_pow_right (by omega) (by omega)
  have hφ_ge_B : B ≤ φ := by
    have h1 : B ≤ q ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : q ^ (k - 1) ≤ (q - 1) * q ^ (k - 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hM_ge_m : m ≤ M := Nat.le_mul_of_pos_left m (by omega)
  have hM_ge_1000 : 1000 ≤ M := bound_M_ge_1000 hq5 hk36
  have hM_pos : 1 ≤ M := by omega
  have hm_pos : 1 ≤ m := by omega
  have hφ_pos : 1 ≤ φ := by omega
  have hm_odd : m % 2 = 1 := pow_odd_of_prime hq k
  have hM_φ : M = q * φ := by
    simp only [M, m, φ]
    have hqk : q ^ k = q * q ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      calc q ^ k = q ^ ((k - 1) + 1) := congrArg (q ^ ·) this
        _ = q ^ (k - 1) * q := Nat.pow_succ q (k - 1)
        _ = q * q ^ (k - 1) := Nat.mul_comm _ _
    rw [hqk]; ac_rfl
  have hM_m : M = (q - 1) * m := rfl
  have hφ_le_M : φ ≤ M := by rw [hM_φ]; exact Nat.le_mul_of_pos_left φ (by omega)
  let L := 1000 * M ^ 8 * H * H
  have hLpos : 0 < L := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos hM_pos)) hH_pos) hH_pos
  have hL_100 : 100 * M * M ≤ L := by
    have hM2 : M * M ≤ M ^ 8 := by
      have : M * M = M ^ 2 := by simp [Nat.pow_succ]
      rw [this]; exact Nat.pow_le_pow_right hM_pos (by omega)
    calc 100 * M * M = 100 * (M * M) := by ac_rfl
      _ ≤ 1000 * M ^ 8 := Nat.mul_le_mul (by omega) hM2
      _ ≤ 1000 * M ^ 8 * (H * H) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hH_pos hH_pos)
      _ = 1000 * M ^ 8 * H * H := by ac_rfl
  obtain ⟨ζ, hns, hM_err, hchord⟩ := exists_approx_root_of_unity M L (by omega) hL_100
  let ζ_φ := pow ζ q
  let ζ_m := pow ζ (q - 1)
  have hζφ_ns : normSq ζ_φ = 1 := QC.normSq_pow_one hns q
  have hζm_ns : normSq ζ_m = 1 := QC.normSq_pow_one hns (q - 1)
  have hH_small : 2 * H ≤ B := by
    have h1 : 2 * H ≤ (2 * H) ^ 6 := by
      have : (2 * H) ^ 1 ≤ (2 * H) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega); rwa [Nat.pow_one] at this
    have h2 : (2 * H) ^ 6 ≤ 6000 * D * (2 * H) ^ 6 * G ^ 6 := by
      have hp1 : 1 ≤ 6000 * D := by omega
      have hp2 : 1 ≤ G ^ 6 := Nat.pow_pos hG_pos
      calc (2 * H) ^ 6 ≤ (6000 * D) * (2 * H) ^ 6 := Nat.le_mul_of_pos_left _ hp1
        _ ≤ 6000 * D * (2 * H) ^ 6 * G ^ 6 := Nat.le_mul_of_pos_right _ hp2
    omega
  have hL_fejer : 512 * M * M * M * (H + M + 1) ≤ L := by
    have hHM : H + M + 1 ≤ 3 * M * H := by
      have h1 : M ≤ M * H := Nat.le_mul_of_pos_right M hH_pos
      have h2 : H ≤ M * H := Nat.le_mul_of_pos_left H hM_pos
      have h3 : 1 ≤ M * H := Nat.mul_pos hM_pos hH_pos
      have e3 : 3 * M * H = 3 * (M * H) := by ac_rfl
      omega
    have h1 : 512 * M * M * M * (H + M + 1) ≤ 1536 * M ^ 4 * H := by
      calc 512 * M * M * M * (H + M + 1)
          ≤ 512 * M * M * M * (3 * M * H) := Nat.mul_le_mul_left _ hHM
        _ = (512 * 3) * (M * M * M * M) * H := by ac_rfl
        _ = 1536 * M ^ 4 * H := by rw [show 512 * 3 = 1536 from rfl]; congr 2; simp [Nat.pow_succ, Nat.mul_assoc]
    have hM4 : 1536 ≤ 1000 * M ^ 4 := by
      have : 1000 ≤ M ^ 4 := Nat.le_trans hM_ge_1000 (by
        have : M ^ 1 ≤ M ^ 4 := Nat.pow_le_pow_right hM_pos (by omega); rwa [Nat.pow_one] at this)
      omega
    have e8 : M ^ 8 = M ^ 4 * M ^ 4 := by rw [← Nat.pow_add]
    calc 512 * M * M * M * (H + M + 1) ≤ 1536 * M ^ 4 * H := h1
      _ ≤ (1000 * M ^ 4) * M ^ 4 * H := Nat.mul_le_mul_right H (Nat.mul_le_mul_right _ hM4)
      _ = 1000 * M ^ 8 * H := by rw [e8]; ac_rfl
      _ ≤ 1000 * M ^ 8 * H * H := Nat.le_mul_of_pos_right _ hH_pos
  have hL_S : 128 * M * M * H * H * S ≤ L := by
    have hS_le_M : S ≤ M := by
      have : S ≤ 4 * P * G := by
        calc S = G := by omega
          _ ≤ 4 * P * G := Nat.le_mul_of_pos_left G (by omega)
      omega
    have hM3 : M * M * S ≤ M ^ 8 := by
      have : M * M * S ≤ M ^ 3 := by
        calc M * M * S ≤ M * M * M := Nat.mul_le_mul_left _ hS_le_M
          _ = M ^ 3 := by simp [Nat.pow_succ, Nat.mul_assoc]
      exact Nat.le_trans this (Nat.pow_le_pow_right hM_pos (by omega))
    calc 128 * M * M * H * H * S = 128 * (M * M * S) * H * H := by ac_rfl
      _ ≤ 1000 * M ^ 8 * H * H := Nat.mul_le_mul_right H (Nat.mul_le_mul_right H (Nat.mul_le_mul (by omega) hM3))
  -- Define 6D grid intervals and box list:
  let lo : Nat → Nat → Nat := fun j N => (j * N) / G
  let hi : Nat → Nat → Nat := fun j N => ((j + 1) * N + G - 1) / G
  let padφ := φ / (P * G)
  let padm := m / (P * G)
  let boxDims : (Nat × Nat × Nat) × (Nat × Nat × Nat) → List (BoxDim (Nat × Nat)) := fun bx =>
    let ja := bx.1.1; let jb := bx.1.2.1; let jc := bx.1.2.2
    let ju := bx.2.1; let jup := bx.2.2.1; let jv := bx.2.2.2
    [ ⟨ζ_φ, φ, lo ja φ, hi ja φ, padφ, fun p => p.1⟩,
      ⟨ζ_φ, φ, lo jb φ, hi jb φ, padφ, fun p => (p.1 + p.2) % φ⟩,
      ⟨ζ_φ, φ, lo jc φ, hi jc φ, padφ, fun p => dlog hq hk1 (jVal m φ e p.1 p.2)⟩,
      ⟨ζ_m, m, lo ju m, hi ju m, padm, fun p => iSeq m p.1⟩,
      ⟨ζ_m, m, lo jup m, hi jup m, padm, fun p => iSeq m (p.1 + p.2)⟩,
      ⟨ζ_m, m, lo jv m, hi jv m, padm, fun p => jVal m φ e p.1 p.2⟩ ]
  let allBoxes := (abcBoxes G).flatMap (fun abc => (uBoxes e Mg).map (fun u => (abc, u)))
  -- Step 1: Every `p ∈ validPairs` with `isCollO p = true` falls into some `bx ∈ allBoxes`:
  have hcover : ∀ p ∈ validPairs q k e, isCollO hq hk1 e p = true →
      ∃ bx ∈ allBoxes, inBox p (boxDims bx) = true := by
    intro p hp hcoll
    rcases p with ⟨t, d⟩
    have hi_p := iSeq_props hq hk1
    simp only [isCollO, decide_eq_true_eq] at hcoll
    obtain ⟨ht_lt, htp_lt, htj_lt, htjde_lt, hsum_eq⟩ := hcoll
    change t < φ - 1 at ht_lt
    change t + d < φ - 1 at htp_lt
    change dlog hq hk1 (jVal m φ e t d) < φ - 1 at htj_lt
    change dlog hq hk1 (jVal m φ e t d) + d + e < φ at htjde_lt
    let tp := t + d
    let i := iSeq m t; let ip := iSeq m tp; let j := jVal m φ e t d
    let tj := dlog hq hk1 j; let jp := iSeq m (tj + d + e)
    have htp_eq : tp = t + d := rfl
    have htj_eq : tj = dlog hq hk1 (jVal m φ e t d) := rfl
    have htp_mod : (t + d) % φ = tp := Nat.mod_eq_of_lt (by omega)
    have hi_lt : i < m := (hi_p.1 t).2.1
    have hip_lt : ip < m := (hi_p.1 tp).2.1
    have hj_lt : j < m := Nat.mod_lt _ hm_pos
    have hjp_p := hi_p.1 (tj + d + e)
    have hjp1 : 1 ≤ jp := hjp_p.1
    have hjp_lt : jp < m := hjp_p.2.1
    let ja := (G * t) / φ; let jb := (G * tp) / φ; let jc := (G * tj) / φ
    let ju := (G * i) / m; let jup := (G * ip) / m; let jv := (G * j) / m
    have hgrid_lt : ∀ x N, x < N → (G * x) / N < G := fun x N hx =>
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm N G]; exact Nat.mul_lt_mul_of_pos_left hx hG_pos)
    have hja_lt : ja < G := hgrid_lt t φ (by omega)
    have hjb_lt : jb < G := hgrid_lt tp φ (by omega)
    have hjc_lt : jc < G := hgrid_lt tj φ (by omega)
    have hju_lt : ju < G := hgrid_lt i m hi_lt
    have hjup_lt : jup < G := hgrid_lt ip m hip_lt
    have hjv_lt : jv < G := hgrid_lt j m hj_lt
    have hgrid_in : ∀ x N, 1 ≤ N → x < N → lo ((G * x) / N) N ≤ x ∧ x < hi ((G * x) / N) N := by
      intro x N hN hx
      let jx := (G * x) / N
      have hlo1 : jx * N ≤ G * x := by rw [Nat.mul_comm]; exact Nat.mul_div_le (G * x) N
      have hhi1 : G * x < (jx + 1) * N := by
        have hdm := Nat.div_add_mod (G * x) N
        have hmd := Nat.mod_lt (G * x) (by omega : 0 < N)
        have hjx_eq : jx = (G * x) / N := rfl
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm jx N, hjx_eq]; omega
      constructor
      · dsimp only [lo]; exact (Nat.div_le_iff_le_mul_add_pred hG_pos).mpr (Nat.le_trans hlo1 (Nat.le_add_right _ _))
      · dsimp only [hi]
        have hgx : x * G < (jx + 1) * N := by rw [Nat.mul_comm]; exact hhi1
        have hdiv_ge : x + 1 ≤ ((jx + 1) * N + G - 1) / G :=
          (Nat.le_div_iff_mul_le hG_pos).mpr (by rw [Nat.add_mul, Nat.one_mul]; omega)
        dsimp only [jx] at hdiv_ge; omega
    -- Verify `(ja, jb, jc) ∈ abcBoxes G`:
    have habc_mem : (ja, jb, jc) ∈ abcBoxes G := by
      simp only [abcBoxes, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range, decide_eq_true_eq]
      refine ⟨⟨ja, hja_lt, jb, hjb_lt, jc, hjc_lt, rfl⟩, ?_, ?_⟩
      · exact Nat.div_le_div_right (Nat.mul_le_mul_left G (by omega : t ≤ tp))
      · have h1 : jc * φ ≤ G * tj := by rw [Nat.mul_comm]; exact Nat.mul_div_le (G * tj) φ
        have h2 : jb * φ ≤ G * tp := by rw [Nat.mul_comm]; exact Nat.mul_div_le (G * tp) φ
        have h3 : G * t < (ja + 1) * φ := by
          have hdm := Nat.div_add_mod (G * t) φ; have hmd := Nat.mod_lt (G * t) hφ_pos
          have hja_eq : ja = (G * t) / φ := rfl
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ja φ, hja_eq]; omega
        have h4 : G * (tj + tp) < G * (φ + t) := Nat.mul_lt_mul_of_pos_left (by omega) hG_pos
        have h5 : (jc + jb) * φ < (G + ja + 1) * φ := by
          calc (jc + jb) * φ = jc * φ + jb * φ := Nat.add_mul _ _ _
            _ ≤ G * tj + G * tp := Nat.add_le_add h1 h2
            _ = G * (tj + tp) := (Nat.mul_add G tj tp).symm
            _ < G * (φ + t) := h4
            _ = G * φ + G * t := Nat.mul_add G φ t
            _ < G * φ + (ja + 1) * φ := Nat.add_lt_add_left h3 (G * φ)
            _ = G * φ + (ja * φ + φ) := by rw [Nat.add_mul, Nat.one_mul]
            _ = (G + ja + 1) * φ := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        have h6 : jc + jb < G + ja + 1 := by
          by_cases hlt : jc + jb < G + ja + 1
          · exact hlt
          · exfalso; have := Nat.mul_le_mul_right φ (by omega : G + ja + 1 ≤ jc + jb); omega
        omega
    -- Verify `(ju, jup, jv) ∈ uBoxes e Mg`:
    have hu_mem : (ju, jup, jv) ∈ uBoxes e Mg := by
      have hlo_u : ju * m ≤ G * i := by rw [Nat.mul_comm]; exact Nat.mul_div_le (G * i) m
      have hlo_up : jup * m ≤ G * ip := by rw [Nat.mul_comm]; exact Nat.mul_div_le (G * ip) m
      have hlo_v : jv * m ≤ G * j := by rw [Nat.mul_comm]; exact Nat.mul_div_le (G * j) m
      have hhi_u : G * i < (ju + 1) * m := by
        have hdm := Nat.div_add_mod (G * i) m; have hmd := Nat.mod_lt (G * i) hm_pos
        have heq : ju = (G * i) / m := rfl
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ju m, heq]; omega
      have hhi_up : G * ip < (jup + 1) * m := by
        have hdm := Nat.div_add_mod (G * ip) m; have hmd := Nat.mod_lt (G * ip) hm_pos
        have heq : jup = (G * ip) / m := rfl
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm jup m, heq]; omega
      have hhi_v : G * j < (jv + 1) * m := by
        have hdm := Nat.div_add_mod (G * j) m; have hmd := Nat.mod_lt (G * j) hm_pos
        have heq : jv = (G * j) / m := rfl
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm jv m, heq]; omega
      have heps_up : (m - 1) / 2 < ip ↔ Mg ≤ jup := eps_iff_grid hm_odd hMg_pos
      have heps_v : (m - 1) / 2 < j ↔ Mg ≤ jv := eps_iff_grid hm_odd hMg_pos
      have hsum_lo : ∀ C : Nat, i + ip + j ≤ C * m → ju + jup + jv ≤ C * G := by
        intro C hC
        have h1 : (ju + jup + jv) * m ≤ (C * G) * m := by
          calc (ju + jup + jv) * m = ju * m + jup * m + jv * m := by rw [Nat.add_mul, Nat.add_mul]
            _ ≤ G * i + G * ip + G * j := by omega
            _ = G * (i + ip + j) := by rw [Nat.mul_add, Nat.mul_add]
            _ ≤ G * (C * m) := Nat.mul_le_mul_left G hC
            _ = (C * G) * m := by ac_rfl
        exact Nat.le_of_mul_le_mul_right h1 hm_pos
      have hsum_hi : ∀ C : Nat, C * m ≤ i + ip + j → C * G - 2 ≤ ju + jup + jv := by
        intro C hC
        have h1 : (C * G) * m < (ju + jup + jv + 3) * m := by
          calc (C * G) * m = G * (C * m) := by ac_rfl
            _ ≤ G * (i + ip + j) := Nat.mul_le_mul_left G hC
            _ = G * i + G * ip + G * j := by rw [Nat.mul_add, Nat.mul_add]
            _ < (ju + 1) * m + (jup + 1) * m + (jv + 1) * m := by omega
            _ = (ju + jup + jv + 3) * m := by rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
        have h2 : C * G < ju + jup + jv + 3 := by
          by_cases hlt : C * G < ju + jup + jv + 3
          · exact hlt
          · exfalso; have := Nat.mul_le_mul_right m (by omega : ju + jup + jv + 3 ≤ C * G); omega
        exact Nat.sub_le_iff_le_add.mpr (Nat.le_of_lt_succ h2)
      rcases he with rfl | rfl
      · simp only [uBoxes, beq_self_eq_true, ↓reduceIte, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range, decide_eq_true_eq]
        refine ⟨⟨ju, hju_lt, jup, hjup_lt, jv, hjv_lt, rfl⟩, ?_⟩
        simp only [↓reduceIte] at hsum_eq
        change i + ip + j + jp = 2 * m + 1 + m * (eps m ip + eps m j) at hsum_eq
        by_cases hup : (m - 1) / 2 < ip <;> by_cases hv : (m - 1) / 2 < j
        · exfalso
          have e1 : eps m ip = 1 := by simp [eps, hup]
          have e2 : eps m j = 1 := by simp [eps, hv]
          rw [e1, e2] at hsum_eq; omega
        · right; left
          have e1 : eps m ip = 1 := by simp [eps, hup]
          have e2 : eps m j = 0 := by simp [eps, hv]
          rw [e1, e2] at hsum_eq
          have hjup_ge : Mg ≤ jup := heps_up.mp hup
          have hjv_ltM : jv < Mg := by by_cases hlt : jv < Mg; exact hlt; exact absurd (heps_v.mpr (by omega)) hv
          have hhi := hsum_hi 2 (by omega)
          exact ⟨hjup_ge, hjv_ltM, hhi⟩
        · right; right
          have e1 : eps m ip = 0 := by simp [eps, hup]
          have e2 : eps m j = 1 := by simp [eps, hv]
          rw [e1, e2] at hsum_eq
          have hjup_ltM : jup < Mg := by by_cases hlt : jup < Mg; exact hlt; exact absurd (heps_up.mpr (by omega)) hup
          have hjv_ge : Mg ≤ jv := heps_v.mp hv
          have hhi := hsum_hi 2 (by omega)
          exact ⟨hjup_ltM, hjv_ge, hhi⟩
        · left
          have e1 : eps m ip = 0 := by simp [eps, hup]
          have e2 : eps m j = 0 := by simp [eps, hv]
          rw [e1, e2] at hsum_eq
          have hjup_ltM : jup < Mg := by by_cases hlt : jup < Mg; exact hlt; exact absurd (heps_up.mpr (by omega)) hup
          have hjv_ltM : jv < Mg := by by_cases hlt : jv < Mg; exact hlt; exact absurd (heps_v.mpr (by omega)) hv
          have hhi := hsum_hi 1 (by omega)
          have hlo := hsum_lo 2 (by omega)
          rw [Nat.one_mul] at hhi
          exact ⟨hjup_ltM, hjv_ltM, hhi, hlo⟩
      · simp only [uBoxes, show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
                   List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range, decide_eq_true_eq]
        refine ⟨⟨ju, hju_lt, jup, hjup_lt, jv, hjv_lt, rfl⟩, ?_⟩
        simp only [show ¬(2 = 1) by omega, ↓reduceIte] at hsum_eq
        change i + ip + j + jp + 1 = m * (eps m ip + eps m j) at hsum_eq
        by_cases hup : (m - 1) / 2 < ip <;> by_cases hv : (m - 1) / 2 < j
        · right; right
          have e1 : eps m ip = 1 := by simp [eps, hup]
          have e2 : eps m j = 1 := by simp [eps, hv]
          rw [e1, e2] at hsum_eq
          have hjup_ge : Mg ≤ jup := heps_up.mp hup
          have hjv_ge : Mg ≤ jv := heps_v.mp hv
          have hhi := hsum_hi 1 (by omega)
          have hlo := hsum_lo 2 (by omega)
          rw [Nat.one_mul] at hhi
          exact ⟨hjup_ge, hjv_ge, hhi, hlo⟩
        · right; left
          have e1 : eps m ip = 1 := by simp [eps, hup]
          have e2 : eps m j = 0 := by simp [eps, hv]
          rw [e1, e2] at hsum_eq
          have hjup_ge : Mg ≤ jup := heps_up.mp hup
          have hjv_ltM : jv < Mg := by by_cases hlt : jv < Mg; exact hlt; exact absurd (heps_v.mpr (by omega)) hv
          have hlo := hsum_lo 1 (by omega)
          rw [Nat.one_mul] at hlo
          exact ⟨hjup_ge, hjv_ltM, hlo⟩
        · left
          have e1 : eps m ip = 0 := by simp [eps, hup]
          have e2 : eps m j = 1 := by simp [eps, hv]
          rw [e1, e2] at hsum_eq
          have hjup_ltM : jup < Mg := by by_cases hlt : jup < Mg; exact hlt; exact absurd (heps_up.mpr (by omega)) hup
          have hjv_ge : Mg ≤ jv := heps_v.mp hv
          have hlo := hsum_lo 1 (by omega)
          rw [Nat.one_mul] at hlo
          exact ⟨hjup_ltM, hjv_ge, hlo⟩
        · exfalso
          have e1 : eps m ip = 0 := by simp [eps, hup]
          have e2 : eps m j = 0 := by simp [eps, hv]
          rw [e1, e2] at hsum_eq; omega
    refine ⟨((ja, jb, jc), (ju, jup, jv)), ?_, ?_⟩
    · simp only [allBoxes, List.mem_flatMap, List.mem_map]
      exact ⟨(ja, jb, jc), habc_mem, (ju, jup, jv), hu_mem, rfl⟩
    · simp only [inBox, boxDims, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hgrid_in t φ hφ_pos (by omega), ?_, hgrid_in tj φ hφ_pos (by omega),
              hgrid_in i m hm_pos hi_lt, hgrid_in ip m hm_pos hip_lt, hgrid_in j m hm_pos hj_lt⟩
      rw [htp_mod]; exact hgrid_in tp φ hφ_pos (by omega)
  -- Step 2: Union bound `NO_count ≤ ∑_{bx ∈ allBoxes} #{p ∈ validPairs : inBox p (boxDims bx)}`:
  have hunion : NO_count hq hk1 e ≤
      sumNat (allBoxes.map (fun bx => ((validPairs q k e).filter (fun p => inBox p (boxDims bx))).length)) := by
    have hgen : ∀ (pts : List (Nat × Nat)),
        (∀ p ∈ pts, isCollO hq hk1 e p = true → ∃ bx ∈ allBoxes, inBox p (boxDims bx) = true) →
        (pts.filter (isCollO hq hk1 e)).length ≤
        sumNat (allBoxes.map (fun bx => (pts.filter (fun p => inBox p (boxDims bx))).length)) := by
      intro pts
      induction pts with
      | nil => intro _; simp [sumNat_const]
      | cons p t ih =>
        intro hcov
        have iht := ih (fun x hx hc => hcov x (List.mem_cons_of_mem _ hx) hc)
        simp only [List.filter_cons]
        cases hcp : isCollO hq hk1 e p
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply Nat.le_trans iht
          apply sumNat_le_sumNat; intro bx _
          cases inBox p (boxDims bx) <;> simp
        · simp only [↓reduceIte, List.length_cons]
          obtain ⟨bx0, hbx0_mem, hbx0_in⟩ := hcov p (List.mem_cons_self ..) hcp
          have hinc : ∀ (bs : List ((Nat × Nat × Nat) × (Nat × Nat × Nat))),
              bx0 ∈ bs →
              sumNat (bs.map (fun bx => (t.filter (fun x => inBox x (boxDims bx))).length)) + 1 ≤
              sumNat (bs.map (fun bx => ((if inBox p (boxDims bx) then p :: t.filter (fun x => inBox x (boxDims bx))
                else t.filter (fun x => inBox x (boxDims bx)))).length)) := by
            intro bs; induction bs with
            | nil => intro h; cases h
            | cons b bt ihb =>
              intro hmem
              simp only [List.map_cons, sumNat]
              rcases List.mem_cons.mp hmem with rfl | hbt
              · rw [hbx0_in]; simp only [↓reduceIte, List.length_cons]
                have htail : sumNat (bt.map (fun bx => (t.filter (fun x => inBox x (boxDims bx))).length)) ≤
                    sumNat (bt.map (fun bx => (if inBox p (boxDims bx) then p :: t.filter (fun x => inBox x (boxDims bx))
                      else t.filter (fun x => inBox x (boxDims bx))).length)) := by
                  apply sumNat_le_sumNat; intro bx _; cases inBox p (boxDims bx) <;> simp
                omega
              · have hhd : (t.filter (fun x => inBox x (boxDims b))).length ≤
                    (if inBox p (boxDims b) then p :: t.filter (fun x => inBox x (boxDims b))
                      else t.filter (fun x => inBox x (boxDims b))).length := by
                  cases inBox p (boxDims b) <;> simp
                have htl := ihb hbt; omega
          exact Nat.le_trans (Nat.add_le_add_right iht 1) (hinc allBoxes hbx0_mem)
    exact hgen (validPairs q k e) hcover
  -- Step 3: Uniform Fejér upper bound on EVERY box `bx ∈ allBoxes`:
  have hvp_len : (validPairs q k e).length ≤ φ * φ := by
    have h1 := List.length_filter_le (fun p : Nat × Nat => jVal m φ e p.1 p.2 % q != 0)
      ((List.range φ).flatMap (fun t => (lambdaSet q φ e).map (fun d => (t, d))))
    have hfl : ∀ (l : List Nat), (l.flatMap (fun t => (lambdaSet q φ e).map (fun d => (t, d)))).length =
        l.length * (lambdaSet q φ e).length := by
      intro l; induction l with
      | nil => simp
      | cons _ t ih => simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih, Nat.add_mul, Nat.one_mul]; omega
    have hlam : (lambdaSet q φ e).length ≤ φ := by
      have := List.length_filter_le (fun d => goodCross q d && goodCross q (d + e)) (List.range φ)
      rwa [List.length_range] at this
    calc (validPairs q k e).length
        ≤ ((List.range φ).flatMap (fun t => (lambdaSet q φ e).map (fun d => (t, d)))).length := h1
      _ = φ * (lambdaSet q φ e).length := by rw [hfl, List.length_range]
      _ ≤ φ * φ := Nat.mul_le_mul_left φ hlam
  have hbox_ub : ∀ bx ∈ allBoxes,
      (RatQ.ofNat (100 * D - 1) / RatQ.ofNat (100 * D)) *
        RatQ.ofNat (((validPairs q k e).filter (fun p => inBox p (boxDims bx))).length) ≤
      (RatQ.ofNat (50 * D + 1) / RatQ.ofNat (50 * D * G ^ 6) +
       1 / RatQ.ofNat (1000 * D * G ^ 6)) * RatQ.ofNat (φ * φ) := by
    intro bx hbx
    simp only [allBoxes, List.mem_flatMap, List.mem_map] at hbx
    obtain ⟨abc, habc, u, hu, rfl⟩ := hbx
    simp only [abcBoxes, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range] at habc
    obtain ⟨⟨ja, hja, jb, hjb, jc, hjc, rfl⟩, _⟩ := habc
    simp only [uBoxes, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range] at hu
    obtain ⟨⟨ju, hju, jup, hjup, jv, hjv, rfl⟩, _⟩ := hu
    -- Shared 1D grid-interval properties for any `j < G` and `N ≥ 4 * P * G`:
    have hdim_props : ∀ j N, j < G → 4 * P * G ≤ N →
        hi j N ≤ N ∧ 2 ≤ N / (P * G) ∧ hi j N - lo j N + 2 * (N / (P * G)) ≤ N ∧
        512 * N * S ≤ H * (N / (P * G) - 1) ∧
        RatQ.ofNat (hi j N - lo j N + 2 * (N / (P * G))) / RatQ.ofNat N ≤
          RatQ.ofNat (P + 3) / RatQ.ofNat (P * G) := by
      intro j N hj hN4
      have hPG_pos : 0 < P * G := Nat.mul_pos hP_pos hG_pos
      have hhi_le : hi j N ≤ N := by
        simp only [hi]
        have h1 : (j + 1) * N + G - 1 < (N + 1) * G := by
          have : (j + 1) * N ≤ G * N := Nat.mul_le_mul_right N (by omega)
          rw [Nat.add_mul N 1 G, Nat.one_mul, Nat.mul_comm N G]; omega
        have hlt_div : ((j + 1) * N + G - 1) / G < N + 1 :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm G (N + 1)]; exact h1)
        omega
      have hdiv_ge4 : 4 ≤ N / (P * G) := by
        apply (Nat.le_div_iff_mul_le hPG_pos).mpr
        calc 4 * (P * G) = 4 * P * G := by ac_rfl
          _ ≤ N := hN4
      have hwid : hi j N - lo j N ≤ N / G + 2 := by
        simp only [hi, lo]
        have h1 : ((j + 1) * N + G - 1) / G ≤ (j * N) / G + N / G + 2 := by
          have hdm1 := Nat.div_add_mod (j * N) G
          have hdm2 := Nat.div_add_mod N G
          have hlt : (j + 1) * N + G - 1 < ((j * N) / G + N / G + 3) * G := by
            rw [Nat.add_mul j 1 N, Nat.one_mul, Nat.add_mul _ 3 G, Nat.add_mul _ _ G,
                Nat.mul_comm ((j * N) / G) G, Nat.mul_comm (N / G) G]
            have hm1 := Nat.mod_lt (j * N) hG_pos
            have hm2 := Nat.mod_lt N hG_pos
            omega
          have hlt_div : ((j + 1) * N + G - 1) / G < (j * N) / G + N / G + 3 :=
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm G]; exact hlt)
          omega
        exact Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm (N / G + 2), ← Nat.add_assoc]; exact h1)
      have hlen_le : hi j N - lo j N + 2 * (N / (P * G)) ≤ N := by
        have h1 : G * (N / G) ≤ N := Nat.mul_div_le N G
        have h2 : P * G * (N / (P * G)) ≤ N := Nat.mul_div_le N (P * G)
        have h3 : 4 * (N / G) ≤ G * (N / G) := Nat.mul_le_mul_right _ (by omega)
        have h4 : 4 * (N / (P * G)) ≤ P * G * (N / (P * G)) := Nat.mul_le_mul_right _
          (Nat.le_trans (by omega : 4 ≤ P) (Nat.le_mul_of_pos_right P hG_pos))
        have hN8 : 8 ≤ N := by
          have : 8 ≤ 4 * P * G := by
            have : 2 ≤ P * G := Nat.le_trans (by omega : 2 ≤ P) (Nat.le_mul_of_pos_right P hG_pos)
            calc 8 = 4 * 2 := rfl
              _ ≤ 4 * (P * G) := Nat.mul_le_mul_left 4 this
              _ = 4 * P * G := by ac_rfl
          omega
        omega
      have h512 : 512 * N * S ≤ H * (N / (P * G) - 1) := by
        have hmul_div : N ≤ 2 * (P * G) * (N / (P * G) - 1) := by
          have hdm := Nat.div_add_mod N (P * G)
          have hmod := Nat.mod_lt N hPG_pos
          have h1 : (P * G) * (N / (P * G)) + (P * G) ≤ 2 * (P * G) * (N / (P * G) - 1) := by
            have : 2 * (P * G) * (N / (P * G) - 1) = (P * G) * (2 * (N / (P * G) - 1)) := by ac_rfl
            rw [this, ← Nat.mul_succ]; exact Nat.mul_le_mul_left (P * G) (by omega)
          omega
        calc 512 * N * S ≤ 512 * (2 * (P * G) * (N / (P * G) - 1)) * S :=
              Nat.mul_le_mul_right S (Nat.mul_le_mul_left 512 hmul_div)
          _ = (512 * 2) * P * G * S * (N / (P * G) - 1) := by ac_rfl
          _ = H * (N / (P * G) - 1) := by simp only [H]
      have hvol1 : RatQ.ofNat (hi j N - lo j N + 2 * (N / (P * G))) / RatQ.ofNat N ≤
          RatQ.ofNat (P + 3) / RatQ.ofNat (P * G) := by
        apply ratQ_div_le_div_of_mul (by omega) hPG_pos
        have h1 : (N / G) * (P * G) ≤ P * N := by
          have := Nat.mul_div_le N G
          calc (N / G) * (P * G) = P * (G * (N / G)) := by ac_rfl
            _ ≤ P * N := Nat.mul_le_mul_left P this
        have h2 : 2 * (N / (P * G)) * (P * G) ≤ 2 * N := by
          have := Nat.mul_div_le N (P * G)
          calc 2 * (N / (P * G)) * (P * G) = 2 * ((P * G) * (N / (P * G))) := by ac_rfl
            _ ≤ 2 * N := Nat.mul_le_mul_left 2 this
        have h3 : 2 * (P * G) ≤ N := by
          calc 2 * (P * G) ≤ 4 * (P * G) := Nat.mul_le_mul_right _ (by omega)
            _ = 4 * P * G := by ac_rfl
            _ ≤ N := hN4
        have h4 : (hi j N - lo j N + 2 * (N / (P * G))) * (P * G) ≤
            (N / G) * (P * G) + 2 * (P * G) + 2 * (N / (P * G)) * (P * G) := by
          rw [Nat.add_mul]
          have := Nat.mul_le_mul_right (P * G) hwid
          rw [Nat.add_mul] at this; omega
        have h5 : (P + 3) * N = P * N + 2 * N + N := by
          rw [show P + 3 = P + 2 + 1 by omega, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        omega
      exact ⟨hhi_le, by omega, hlen_le, h512, hvol1⟩
    have hpa := hdim_props ja φ hja (by omega)
    have hpb := hdim_props jb φ hjb (by omega)
    have hpc := hdim_props jc φ hjc (by omega)
    have hpu := hdim_props ju m hju (by omega)
    have hpup := hdim_props jup m hjup (by omega)
    have hpv := hdim_props jv m hjv (by omega)
    let c_lb : RatQ := 1 - 1 / RatQ.ofNat S
    have hc_nn : (0 : RatQ) ≤ c_lb := by
      apply RatQ.sub_nonneg.mpr
      have h1 := RatQ.div_le_div_of_pos ((RatQ.ofNat_le_iff 1 S).mpr hS_pos) (RatQ.ofNat_pos hS_pos)
      rwa [RatQ.ofNat_one, RatQ.div_self (RatQ.ofNat S) (RatQ.ofNat_ne_zero hS_pos)] at h1
    let dims := boxDims ((ja, jb, jc), (ju, jup, jv))
    have hdims : ∀ d ∈ dims, normSq d.ζN = 1 ∧ 1 ≤ d.N ∧ d.b - d.a + 2 * d.pad ≤ d.N := by
      intro d hd
      simp only [dims, boxDims, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨hζφ_ns, hφ_pos, hpa.2.2.1⟩
      · exact ⟨hζφ_ns, hφ_pos, hpb.2.2.1⟩
      · exact ⟨hζφ_ns, hφ_pos, hpc.2.2.1⟩
      · exact ⟨hζm_ns, hm_pos, hpu.2.2.1⟩
      · exact ⟨hζm_ns, hm_pos, hpup.2.2.1⟩
      · exact ⟨hζm_ns, hm_pos, hpv.2.2.1⟩
    have hlb : ∀ d ∈ dims, ∀ x, d.a ≤ x → x < d.b → c_lb ≤ fejerInterval d.ζN d.N H d.a d.b d.pad x := by
      intro d hd x hax hxb
      simp only [dims, boxDims, List.mem_cons, List.not_mem_nil, or_false] at hd
      have hLφ : 512 * M * M * M * (H + φ + 1) ≤ L :=
        Nat.le_trans (Nat.mul_le_mul_left _ (by omega : H + φ + 1 ≤ H + M + 1)) hL_fejer
      have hLm : 512 * M * M * M * (H + m + 1) ≤ L :=
        Nat.le_trans (Nat.mul_le_mul_left _ (by omega : H + m + 1 ≤ H + M + 1)) hL_fejer
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fejer_pad_lower hφ_pos (by omega) hM_φ hH_pos hLpos hns hM_err hchord hpa.1 hpa.2.1 hpa.2.2.1 hLφ hS_pos hpa.2.2.2.1 hL_S x hax hxb
      · exact fejer_pad_lower hφ_pos (by omega) hM_φ hH_pos hLpos hns hM_err hchord hpb.1 hpb.2.1 hpb.2.2.1 hLφ hS_pos hpb.2.2.2.1 hL_S x hax hxb
      · exact fejer_pad_lower hφ_pos (by omega) hM_φ hH_pos hLpos hns hM_err hchord hpc.1 hpc.2.1 hpc.2.2.1 hLφ hS_pos hpc.2.2.2.1 hL_S x hax hxb
      · exact fejer_pad_lower hm_pos (by omega) hM_m hH_pos hLpos hns hM_err hchord hpu.1 hpu.2.1 hpu.2.2.1 hLm hS_pos hpu.2.2.2.1 hL_S x hax hxb
      · exact fejer_pad_lower hm_pos (by omega) hM_m hH_pos hLpos hns hM_err hchord hpup.1 hpup.2.1 hpup.2.2.1 hLm hS_pos hpup.2.2.2.1 hL_S x hax hxb
      · exact fejer_pad_lower hm_pos (by omega) hM_m hH_pos hLpos hns hM_err hchord hpv.1 hpv.2.1 hpv.2.2.1 hLm hS_pos hpv.2.2.2.1 hL_S x hax hxb
    have hchar : ∀ hs ∈ freqList H dims, allZero hs = false →
        NormLe (sumList ((validPairs q k e).map (fun p => boxChar p dims hs)))
          (RatQ.ofNat (6 * φ * φ) / RatQ.ofNat B) := by
      intro hs hmem hnz
      obtain ⟨hlen, hbnd⟩ := freqList_mem_bounds H hH_pos dims hs hmem
      rcases hs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | ⟨k6, _ | ⟨k7, rest⟩⟩⟩⟩⟩⟩⟩
      · simp [dims, boxDims] at hlen
      · simp [dims, boxDims] at hlen
      · simp [dims, boxDims] at hlen
      · simp [dims, boxDims] at hlen
      · simp [dims, boxDims] at hlen
      · simp [dims, boxDims] at hlen
      · have hk1_lt : k1.natAbs < H := hbnd k1 (by simp)
        have hk2_lt : k2.natAbs < H := hbnd k2 (by simp)
        have hk3_lt : k3.natAbs < H := hbnd k3 (by simp)
        have hk4_lt : k4.natAbs < H := hbnd k4 (by simp)
        have hk5_lt : k5.natAbs < H := hbnd k5 (by simp)
        have hk6_lt : k6.natAbs < H := hbnd k6 (by simp)
        have hne : k1 ≠ 0 ∨ k2 ≠ 0 ∨ k3 ≠ 0 ∨ k4 ≠ 0 ∨ k5 ≠ 0 ∨ k6 ≠ 0 := by
          by_cases h1 : k1 = 0
          · by_cases h2 : k2 = 0
            · by_cases h3 : k3 = 0
              · by_cases h4 : k4 = 0
                · by_cases h5 : k5 = 0
                  · by_cases h6 : k6 = 0
                    · subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; simp [allZero] at hnz
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
                · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
              · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inl h2)
          · exact Or.inl h1
        have hmap_eq : (validPairs q k e).map (fun p => boxChar p dims [k1, k2, k3, k4, k5, k6]) =
            (validPairs q k e).map (char6Term hq hk1 e ζ_φ ζ_m k1 k2 k3 k4 k5 k6) := by
          apply List.map_congr_left; intro p _
          simp only [boxChar, dims, boxDims, char6Term, QC.mul_one, ← QC.mul_assoc]; rfl
        rw [hmap_eq]
        exact char_sum_6d_bound hq hk36 he hH_pos hH_small hns (Nat.le_refl L) hM_err hchord
          k1 k2 k3 k4 k5 k6 hne hk1_lt hk2_lt hk3_lt hk4_lt hk5_lt hk6_lt
      · simp [dims, boxDims] at hlen
    have hbox := fejerBox_upper_bound H hH_pos dims hdims c_lb hc_nn hlb (validPairs q k e)
      (RatQ.ofNat (6 * φ * φ) / RatQ.ofNat B) (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hB_pos)) hchar
    -- Lower bound `ratPow c_lb 6 ≥ (100*D - 1) / (100*D)`:
    have hc_pow : RatQ.ofNat (100 * D - 1) / RatQ.ofNat (100 * D) ≤ ratPow c_lb 6 := by
      have hbern := ratPow_bernoulli c_lb (1 / RatQ.ofNat S)
        (RatQ.div_nonneg (RatQ.ofNat_nonneg 1) (RatQ.ofNat_pos hS_pos)) (RatQ.le_refl _) 6 (by
          rw [ratQ_mul_div, RatQ.mul_one]
          have h1 := RatQ.div_le_div_of_pos ((RatQ.ofNat_le_iff 6 S).mpr (by dsimp only [S]; omega)) (RatQ.ofNat_pos hS_pos)
          rwa [RatQ.div_self (RatQ.ofNat S) (RatQ.ofNat_ne_zero hS_pos)] at h1)
      apply RatQ.le_trans _ hbern
      have h1 : (1 : RatQ) - RatQ.ofNat 6 * (1 / RatQ.ofNat S) = RatQ.ofNat (100 * D - 1) / RatQ.ofNat (100 * D) := by
        rw [ratQ_mul_div, RatQ.mul_one, ← RatQ.div_self (RatQ.ofNat S) (RatQ.ofNat_ne_zero hS_pos), ← RatQ.sub_div]
        have hsub : RatQ.ofNat S - RatQ.ofNat 6 = RatQ.ofNat (S - 6) := by
          have : RatQ.ofNat (S - 6) + RatQ.ofNat 6 = RatQ.ofNat S := by rw [← RatQ.ofNat_add, Nat.sub_add_cancel (by omega)]
          rw [← this, RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero]
        rw [hsub]
        apply ratQ_div_eq_div_of_mul hS_pos (by omega)
        dsimp only [S]
        have hS6 : 600 * D - 6 = 6 * (100 * D - 1) := by omega
        rw [hS6]
        calc 6 * (100 * D - 1) * (100 * D) = (100 * D - 1) * ((6 * 100) * D) := by ac_rfl
          _ = (100 * D - 1) * (600 * D) := by rw [show 6 * 100 = 600 from rfl]
      rw [h1]; exact RatQ.le_refl _
    -- Upper bound `boxVolPad dims ≤ ((P + 3) / (P * G))^6 ≤ (50 * D + 1) / (50 * D * G^6)`:
    have hvol : boxVolPad dims ≤ RatQ.ofNat (50 * D + 1) / RatQ.ofNat (50 * D * G ^ 6) := by
      let u := RatQ.ofNat (P + 3) / RatQ.ofNat (P * G)
      have hu_nn : (0 : RatQ) ≤ u := RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos (Nat.mul_pos hP_pos hG_pos))
      have hprod6 : ∀ (x1 x2 x3 x4 x5 x6 : RatQ),
          0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 → 0 ≤ x4 → 0 ≤ x5 → 0 ≤ x6 →
          x1 ≤ u → x2 ≤ u → x3 ≤ u → x4 ≤ u → x5 ≤ u → x6 ≤ u →
          x1 * (x2 * (x3 * (x4 * (x5 * (x6 * 1))))) ≤ ratPow u 6 := by
        intro x1 x2 x3 x4 x5 x6 n1 n2 n3 n4 n5 n6 l1 l2 l3 l4 l5 l6
        have m2 := fun {a b c d : RatQ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : a ≤ c) (hbd : b ≤ d) =>
          RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right hab hb) (RatQ.mul_le_mul_of_nonneg_left hbd hc)
        have p6 : x6 * 1 ≤ u * 1 := by rw [RatQ.mul_one, RatQ.mul_one]; exact l6
        have p5 := m2 (by rw [RatQ.mul_one]; exact n6) hu_nn l5 p6
        have p4 := m2 (RatQ.mul_nonneg n5 (by rw [RatQ.mul_one]; exact n6)) hu_nn l4 p5
        have p3 := m2 (RatQ.mul_nonneg n4 (RatQ.mul_nonneg n5 (by rw [RatQ.mul_one]; exact n6))) hu_nn l3 p4
        have p2 := m2 (RatQ.mul_nonneg n3 (RatQ.mul_nonneg n4 (RatQ.mul_nonneg n5 (by rw [RatQ.mul_one]; exact n6)))) hu_nn l2 p3
        exact m2 (RatQ.mul_nonneg n2 (RatQ.mul_nonneg n3 (RatQ.mul_nonneg n4 (RatQ.mul_nonneg n5 (by rw [RatQ.mul_one]; exact n6))))) hu_nn l1 p2
      have h6le : boxVolPad dims ≤ ratPow u 6 := by
        simp only [boxVolPad, dims, boxDims]
        exact hprod6 _ _ _ _ _ _
          (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hφ_pos))
          (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hφ_pos))
          (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hφ_pos))
          (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hm_pos))
          (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hm_pos))
          (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hm_pos))
          hpa.2.2.2.2 hpb.2.2.2.2 hpc.2.2.2.2 hpu.2.2.2.2 hpup.2.2.2.2 hpv.2.2.2.2
      have hratPow_div : ∀ (a b : Nat) (hb : 0 < b) (n : Nat),
          ratPow (RatQ.ofNat a / RatQ.ofNat b) n = RatQ.ofNat (a ^ n) / RatQ.ofNat (b ^ n) := by
        intro a b hb n; induction n with
        | zero => simp [ratPow, RatQ.ofNat_one, ratQ_div_one]
        | succ n ih =>
          simp only [ratPow, ih]
          rw [RatQ.div_mul_div _ _ _ _ (RatQ.ofNat_ne_zero hb) (RatQ.ofNat_ne_zero (Nat.pow_pos hb)),
              ← RatQ.ofNat_mul, ← RatQ.ofNat_mul, Nat.pow_succ, Nat.pow_succ, Nat.mul_comm a, Nat.mul_comm b]
      apply RatQ.le_trans h6le
      rw [hratPow_div (P + 3) (P * G) (Nat.mul_pos hP_pos hG_pos) 6]
      apply ratQ_div_le_div_of_mul (Nat.pow_pos (Nat.mul_pos hP_pos hG_pos)) (Nat.mul_pos (by omega) (Nat.pow_pos hG_pos))
      have hpow6 := add_pow6_le (b := P) (a := 3) (by omega)
      have hPG6 : (P * G) ^ 6 = P ^ 6 * G ^ 6 := Nat.mul_pow P G 6
      rw [hPG6]
      have h33 : (P + 33) * (50 * D) ≤ (50 * D + 1) * P := by
        simp only [P]
        have a1 : (2000 * D + 33) * (50 * D) = 100000 * D * D + 1650 * D := by
          rw [Nat.add_mul]
          congr 1
          · calc 2000 * D * (50 * D) = (2000 * 50) * D * D := by ac_rfl
              _ = 100000 * D * D := rfl
          · omega
        have a2 : (50 * D + 1) * (2000 * D) = 100000 * D * D + 2000 * D := by
          rw [Nat.add_mul, Nat.one_mul]
          congr 1
          calc 50 * D * (2000 * D) = (50 * 2000) * D * D := by ac_rfl
            _ = 100000 * D * D := rfl
        rw [a1, a2]; omega
      calc (P + 3) ^ 6 * (50 * D * G ^ 6)
          ≤ ((P + 33) * P ^ 5) * (50 * D * G ^ 6) := Nat.mul_le_mul_right _ hpow6
        _ = ((P + 33) * (50 * D)) * (P ^ 5 * G ^ 6) := by ac_rfl
        _ ≤ ((50 * D + 1) * P) * (P ^ 5 * G ^ 6) := Nat.mul_le_mul_right _ h33
        _ = (50 * D + 1) * (P ^ 6 * G ^ 6) := by rw [show P ^ 6 = P * P ^ 5 by rw [Nat.pow_succ, Nat.mul_comm]]; ac_rfl
    -- Upper bound char error: `(2*H - 1)^6 * (6 * φ^2 / B) ≤ φ^2 / (1000 * D * G^6)`:
    have herr : RatQ.ofNat ((2 * H - 1) ^ 6) * (RatQ.ofNat (6 * φ * φ) / RatQ.ofNat B) ≤
        (1 / RatQ.ofNat (1000 * D * G ^ 6)) * RatQ.ofNat (φ * φ) := by
      rw [ratQ_mul_div, ← RatQ.ofNat_mul, RatQ.mul_comm _ (RatQ.ofNat (φ * φ)), ratQ_mul_div, RatQ.mul_one]
      apply ratQ_div_le_div_of_mul hB_pos (Nat.mul_pos (by omega) (Nat.pow_pos hG_pos))
      have h6 : (2 * H - 1) ^ 6 ≤ (2 * H) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      calc (2 * H - 1) ^ 6 * (6 * φ * φ) * (1000 * D * G ^ 6)
          ≤ (2 * H) ^ 6 * (6 * φ * φ) * (1000 * D * G ^ 6) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h6)
        _ = (φ * φ) * ((6 * 1000) * D * (2 * H) ^ 6 * G ^ 6) := by ac_rfl
        _ = (φ * φ) * (6000 * D * (2 * H) ^ 6 * G ^ 6) := by rw [show 6 * 1000 = 6000 from rfl]
        _ ≤ (φ * φ) * B := Nat.mul_le_mul_left _ (by omega)
    -- Combine into per-box inequality:
    have h1 := RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right hc_pow (RatQ.ofNat_nonneg _)) hbox
    have h2 : RatQ.ofNat (validPairs q k e).length * boxVolPad dims ≤
        RatQ.ofNat (50 * D + 1) / RatQ.ofNat (50 * D * G ^ 6) * RatQ.ofNat (φ * φ) := by
      rw [RatQ.mul_comm _ (RatQ.ofNat (φ * φ))]
      exact RatQ.le_trans
        (RatQ.mul_le_mul_of_nonneg_left hvol (RatQ.ofNat_nonneg _))
        (RatQ.mul_le_mul_of_nonneg_right ((RatQ.ofNat_le_iff _ _).mpr hvp_len)
          (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos (Nat.mul_pos (by omega) (Nat.pow_pos hG_pos)))))
    rw [RatQ.add_mul]
    exact RatQ.le_trans h1 (RatQ.add_le_add h2 herr)
  -- Step 4: Sum `hbox_ub` over all `bx ∈ allBoxes`:
  have hall_len : allBoxes.length = (abcBoxes G).length * (uBoxes e Mg).length := by
    have hfl : ∀ (l : List (Nat × Nat × Nat)),
        (l.flatMap (fun abc => (uBoxes e Mg).map (fun u => (abc, u)))).length =
        l.length * (uBoxes e Mg).length := by
      intro l; induction l with
      | nil => simp
      | cons _ t ih => simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih, Nat.add_mul, Nat.one_mul]; omega
    exact hfl (abcBoxes G)
  have hsum_boxes :
      (RatQ.ofNat (100 * D - 1) / RatQ.ofNat (100 * D)) * RatQ.ofNat (NO_count hq hk1 e) ≤
      RatQ.ofNat allBoxes.length *
        ((RatQ.ofNat (50 * D + 1) / RatQ.ofNat (50 * D * G ^ 6) +
          1 / RatQ.ofNat (1000 * D * G ^ 6)) * RatQ.ofNat (φ * φ)) := by
    have hsum_rat : ∀ (C R : RatQ) (bs : List ((Nat × Nat × Nat) × (Nat × Nat × Nat))),
        (∀ bx ∈ bs, C * RatQ.ofNat (((validPairs q k e).filter (fun p => inBox p (boxDims bx))).length) ≤ R) →
        C * RatQ.ofNat (sumNat (bs.map (fun bx => ((validPairs q k e).filter (fun p => inBox p (boxDims bx))).length))) ≤
        RatQ.ofNat bs.length * R := by
      intro C R bs; induction bs with
      | nil => intro _; simp [sumNat, RatQ.ofNat_zero, RatQ.mul_zero, RatQ.zero_mul]; exact RatQ.le_refl 0
      | cons b bt ih =>
        intro hb
        simp only [List.map_cons, sumNat, List.length_cons, RatQ.ofNat_add, RatQ.ofNat_one,
                   RatQ.mul_add, RatQ.add_mul, RatQ.one_mul]
        rw [RatQ.add_comm (RatQ.ofNat bt.length * R)]
        exact RatQ.add_le_add (hb b (List.mem_cons_self ..)) (ih (fun x hx => hb x (List.mem_cons_of_mem _ hx)))
    exact RatQ.le_trans
      (RatQ.mul_le_mul_of_nonneg_left ((RatQ.ofNat_le_iff _ _).mpr hunion)
        (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos (by omega : 0 < 100 * D))))
      (hsum_rat _ _ allBoxes hbox_ub)
  -- Step 5: Bound `allBoxes.length` using `abcBoxes_card` and `uBoxes_card` (`allBoxes.length ≤ G^6` and `18 * allBoxes.length ≤ (20*D+1)/(20*D) * G^6`):
  have hall_le_G6 : allBoxes.length ≤ G ^ 6 := by
    have h2_fl : ∀ (a : Nat) (l2 l3 : List Nat),
        (l2.flatMap (fun b => l3.map (fun c => (a, b, c)))).length = l2.length * l3.length := by
      intro a l2 l3; induction l2 with
      | nil => simp
      | cons _ t2 ih2 =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
        rw [ih2, Nat.add_mul, Nat.one_mul]; omega
    have h3 : ∀ (l1 l2 l3 : List Nat), (l1.flatMap (fun a => l2.flatMap (fun b => l3.map (fun c => (a, b, c))))).length =
        l1.length * l2.length * l3.length := by
      intro l1 l2 l3; induction l1 with
      | nil => simp
      | cons a t ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
        rw [h2_fl a l2 l3, Nat.add_mul, Nat.one_mul, Nat.add_mul]; omega
    have h1 : (abcBoxes G).length ≤ G * G * G := by
      have hlen := List.length_filter_le (fun t : Nat × Nat × Nat => decide (t.1 ≤ t.2.1 ∧ t.2.2 + t.2.1 ≤ G + t.1 + 1))
        ((List.range G).flatMap (fun ja => (List.range G).flatMap (fun jb => (List.range G).map (fun jc => (ja, jb, jc)))))
      rw [h3, List.length_range] at hlen; exact hlen
    have h2 : (uBoxes e Mg).length ≤ G * G * G := by
      unfold uBoxes; dsimp only
      exact Nat.le_trans (List.length_filter_le _ _) (by rw [h3, List.length_range]; exact Nat.le_refl _)
    rw [hall_len]
    calc (abcBoxes G).length * (uBoxes e Mg).length ≤ (G * G * G) * (G * G * G) := Nat.mul_le_mul h1 h2
      _ = G ^ 6 := by simp [Nat.pow_succ, Nat.mul_assoc]
  have hall_18 : 18 * allBoxes.length * (20 * D) ≤ (20 * D + 1) * G ^ 6 := by
    have h1 := abcBoxes_card G hG_pos
    have h2 := uBoxes_card e Mg he hMg_pos
    dsimp only at h2
    have hprod : 18 * allBoxes.length ≤ (G + 9) * (G + 18) * G ^ 4 := by
      rw [hall_len]
      have e1 : G * G * G + 9 * G * G = (G + 9) * (G * G) := by rw [Nat.add_mul]; ac_rfl
      have e2 : G * G * G + 18 * G * G = (G + 18) * (G * G) := by rw [Nat.add_mul]; ac_rfl
      rw [e1] at h1; rw [e2] at h2
      calc 18 * ((abcBoxes G).length * (uBoxes e Mg).length)
          = (3 * 6) * ((abcBoxes G).length * (uBoxes e Mg).length) := rfl
        _ = (3 * (abcBoxes G).length) * (6 * (uBoxes e Mg).length) := by ac_rfl
        _ ≤ ((G + 9) * (G * G)) * ((G + 18) * (G * G)) := Nat.mul_le_mul h1 h2
        _ = (G + 9) * (G + 18) * G ^ 4 := by
            have : (G * G) * (G * G) = G ^ 4 := by simp [Nat.pow_succ, Nat.mul_assoc]
            rw [← this]; ac_rfl
    have hG2_bd : (G + 9) * (G + 18) * (20 * D) ≤ (20 * D + 1) * (G * G) := by
      have hG_eq : G = 600 * D := by omega
      rw [hG_eq]
      have hL : (600 * D + 9) * (600 * D + 18) = 360000 * D * D + 16200 * D + 162 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have a1 : 600 * D * (600 * D) = 360000 * D * D := by
          calc 600 * D * (600 * D) = (600 * 600) * D * D := by ac_rfl
            _ = 360000 * D * D := rfl
        have a2 : 600 * D * 18 = 10800 * D := by omega
        have a3 : 9 * (600 * D) = 5400 * D := by omega
        rw [a1, a2, a3]; omega
      have hR : (20 * D + 1) * (600 * D * (600 * D)) = (360000 * D * D + 18000 * D) * (20 * D) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        congr 1
        · calc 20 * D * (600 * D * (600 * D)) = (20 * 600 * 600) * D * D * D := by ac_rfl
            _ = (360000 * 20) * D * D * D := rfl
            _ = 360000 * D * D * (20 * D) := by ac_rfl
        · calc 600 * D * (600 * D) = (600 * 600) * D * D := by ac_rfl
            _ = (18000 * 20) * D * D := rfl
            _ = 18000 * D * (20 * D) := by ac_rfl
      rw [hL, hR]
      apply Nat.mul_le_mul_right (20 * D)
      omega
    calc 18 * allBoxes.length * (20 * D)
        ≤ ((G + 9) * (G + 18) * G ^ 4) * (20 * D) := Nat.mul_le_mul_right _ hprod
      _ = ((G + 9) * (G + 18) * (20 * D)) * G ^ 4 := by ac_rfl
      _ ≤ ((20 * D + 1) * (G * G)) * G ^ 4 := Nat.mul_le_mul_right _ hG2_bd
      _ = (20 * D + 1) * G ^ 6 := by
          have : (G * G) * G ^ 4 = G ^ 6 := by simp [Nat.pow_succ, Nat.mul_assoc]
          rw [← this]; ac_rfl
  -- Step 6: Finish clean rational comparison and cancel `(100*D - 1) / (100*D) > 0`:
  have hfinal : (RatQ.ofNat (100 * D - 1) / RatQ.ofNat (100 * D)) * RatQ.ofNat (NO_count hq hk1 e) ≤
      (RatQ.ofNat (100 * D - 1) / RatQ.ofNat (100 * D)) *
        ((RatQ.ofNat (D + 1) / RatQ.ofNat (18 * D)) * RatQ.ofNat (φ * φ)) := by
    apply RatQ.le_trans hsum_boxes
    rw [← RatQ.mul_assoc, ← RatQ.mul_assoc]
    apply RatQ.mul_le_mul_of_nonneg_right _ (RatQ.ofNat_nonneg (φ * φ))
    rw [RatQ.mul_add]
    have ht1 : RatQ.ofNat allBoxes.length * (RatQ.ofNat (50 * D + 1) / RatQ.ofNat (50 * D * G ^ 6)) ≤
        RatQ.ofNat ((20 * D + 1) * (50 * D + 1)) / RatQ.ofNat (18000 * D * D) := by
      rw [ratQ_mul_div, ← RatQ.ofNat_mul]
      apply ratQ_div_le_div_of_mul (Nat.mul_pos (by omega) (Nat.pow_pos hG_pos)) (Nat.mul_pos (by omega) hD)
      calc allBoxes.length * (50 * D + 1) * (18000 * D * D)
          = allBoxes.length * (50 * D + 1) * ((18 * 20 * 50) * D * D) := rfl
        _ = (18 * allBoxes.length * (20 * D)) * ((50 * D + 1) * (50 * D)) := by ac_rfl
        _ ≤ ((20 * D + 1) * G ^ 6) * ((50 * D + 1) * (50 * D)) := Nat.mul_le_mul_right _ hall_18
        _ = (20 * D + 1) * (50 * D + 1) * (50 * D * G ^ 6) := by ac_rfl
    have ht2 : RatQ.ofNat allBoxes.length * (1 / RatQ.ofNat (1000 * D * G ^ 6)) ≤
        RatQ.ofNat (18 * D) / RatQ.ofNat (18000 * D * D) := by
      rw [ratQ_mul_div, RatQ.mul_one]
      apply ratQ_div_le_div_of_mul (Nat.mul_pos (by omega) (Nat.pow_pos hG_pos)) (Nat.mul_pos (by omega) hD)
      calc allBoxes.length * (18000 * D * D)
          ≤ G ^ 6 * (18000 * D * D) := Nat.mul_le_mul_right _ hall_le_G6
        _ = G ^ 6 * ((18 * 1000) * D * D) := rfl
        _ = (18 * D) * (1000 * D * G ^ 6) := by ac_rfl
    apply RatQ.le_trans (RatQ.add_le_add ht1 ht2)
    rw [← RatQ.add_div, ← RatQ.ofNat_add,
        RatQ.div_mul_div _ _ _ _ (RatQ.ofNat_ne_zero (by omega : 0 < 100 * D)) (RatQ.ofNat_ne_zero (by omega : 0 < 18 * D)),
        ← RatQ.ofNat_mul, ← RatQ.ofNat_mul]
    apply ratQ_div_le_div_of_mul (Nat.mul_pos (by omega) hD) (Nat.mul_pos (by omega) (by omega))
    have hden : 18000 * D * D = 10 * (100 * D * (18 * D)) := by
      calc 18000 * D * D = (10 * 100 * 18) * D * D := rfl
        _ = 10 * (100 * D * (18 * D)) := by ac_rfl
    rw [hden]
    have hnum : (20 * D + 1) * (50 * D + 1) + 18 * D ≤ ((100 * D - 1) * (D + 1)) * 10 := by
      have eL : (20 * D + 1) * (50 * D + 1) + 18 * D = 1000 * D * D + 88 * D + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        have a1 : 20 * D * (50 * D) = 1000 * D * D := by
          calc 20 * D * (50 * D) = (20 * 50) * D * D := by ac_rfl
            _ = 1000 * D * D := rfl
        rw [a1]; omega
      have eR : (100 * D - 1) * (D + 1) = 100 * D * D + 99 * D - 1 := by
        have e1 : (100 * D - 1) * (D + 1) + (D + 1) = 100 * D * (D + 1) := by
          calc (100 * D - 1) * (D + 1) + (D + 1)
              = (100 * D - 1) * (D + 1) + 1 * (D + 1) := by rw [Nat.one_mul]
            _ = (100 * D - 1 + 1) * (D + 1) := by rw [← Nat.add_mul]
            _ = 100 * D * (D + 1) := by rw [Nat.sub_add_cancel (by omega)]
        have e2 : 100 * D * (D + 1) = 100 * D * D + 100 * D := by rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [eL, eR]
      have hge : 1 ≤ 99 * D := by omega
      have eR10 : (100 * D * D + 99 * D - 1) * 10 + 10 = (100 * D * D + 99 * D) * 10 := by
        calc (100 * D * D + 99 * D - 1) * 10 + 10
            = (100 * D * D + 99 * D - 1) * 10 + 1 * 10 := by rw [Nat.one_mul]
          _ = (100 * D * D + 99 * D - 1 + 1) * 10 := by rw [← Nat.add_mul]
          _ = (100 * D * D + 99 * D) * 10 := by rw [Nat.sub_add_cancel (by omega)]
      have eR10' : (100 * D * D + 99 * D) * 10 = 1000 * D * D + 990 * D := by
        rw [Nat.add_mul]
        congr 1
        · calc 100 * D * D * 10 = (100 * 10) * D * D := by ac_rfl
            _ = 1000 * D * D := rfl
        · omega
      omega
    calc ((20 * D + 1) * (50 * D + 1) + 18 * D) * (100 * D * (18 * D))
        ≤ (((100 * D - 1) * (D + 1)) * 10) * (100 * D * (18 * D)) := Nat.mul_le_mul_right _ hnum
      _ = (100 * D - 1) * (D + 1) * (10 * (100 * D * (18 * D))) := by ac_rfl
  have hcancel := ratQ_le_of_mul_div_le (by omega : 0 < 100 * D - 1) (by omega : 0 < 100 * D) hfinal
  have hmul := RatQ.mul_le_mul_of_nonneg_left hcancel (RatQ.ofNat_nonneg (18 * D))
  have hcancelR : RatQ.ofNat (18 * D) * ((RatQ.ofNat (D + 1) / RatQ.ofNat (18 * D)) * RatQ.ofNat (φ * φ)) =
      RatQ.ofNat ((D + 1) * (φ * φ)) := by
    rw [← RatQ.mul_assoc, ratQ_mul_div, RatQ.mul_comm (RatQ.ofNat (18 * D)),
        RatQ.mul_div_cancel (RatQ.ofNat (D + 1)) (RatQ.ofNat (18 * D)) (RatQ.ofNat_ne_zero (by omega : 0 < 18 * D)),
        ← RatQ.ofNat_mul]
  rw [hcancelR, ← RatQ.ofNat_mul, RatQ.ofNat_le_iff] at hmul
  calc D * 18 * NO_count hq hk1 e = (18 * D) * NO_count hq hk1 e := by ac_rfl
    _ ≤ (D + 1) * (φ * φ) := hmul

-- ============================================================================
-- SECTION E: GENERAL `BND-23` PRIME-POWER & INTERVAL LOWER BOUNDS AND
--            HEADLINE UNCONDITIONAL SEPARATION (`CNT-34 ✓`, `BND-23 ✓` + `BND-33 ✓`)
-- ============================================================================

/-- **GENERAL `BND-23 ✓` PRIME-POWER OPEN-CHAIN LOWER BOUND (`odd_open_chain_prime_power_lower_bound`):**
    For EVERY qualifying prime `q` (`IsQualifyingPrime q`) and EVERY precision `D ≥ 1`,
    there exists `K0` such that for ALL `k ≥ K0` and ALL `n ≥ 2 * q^k`, there is a permutation
    `π` of `{1, …, n}` whose odd-domain count `S_odd(π)` satisfies:
      `((127 * D - 17) * (q - 1) - 144 * D) · φ² ≤ 72 * D * (q - 1) · S_odd(π) + 576 * D * (q - 1) · φ`!
    Dividing by `72 * D * (q - 1) * (2 * q^k)²` yields
      `S_odd(π) / (2 q^k)² ≥ ((q - 1) / q)² · (127 / 288 - 17 / (288 D) - 1 / (2(q - 1))) - O(1 / q^k)`! -/
theorem odd_open_chain_prime_power_lower_bound {q : Nat} (hq : IsQualifyingPrime q)
    (D : Nat) (hD : 1 ≤ D) :
    ∃ K0 : Nat, ∀ k ≥ K0, ∀ n : Nat, 2 * q ^ k ≤ n →
      ∃ π : Nat → Nat, IsPerm n π ∧
        let φ := (q - 1) * q ^ (k - 1)
        ((127 * D - 17) * (q - 1) - 144 * D) * (φ * φ) ≤
          72 * D * (q - 1) * distinctSumCount n (fun i => 2 * π i + 1) +
          576 * D * (q - 1) * φ := by
  have hq5 := IsQualifyingPrime_ge5 hq
  obtain ⟨K_E, hK_E⟩ := K1_K0_asymptotic_bound hq D hD
  obtain ⟨K_O1, hK_O1⟩ := NO_asymptotic_bound hq 1 (Or.inl rfl) D hD
  obtain ⟨K_O2, hK_O2⟩ := NO_asymptotic_bound hq 2 (Or.inr rfl) D hD
  refine ⟨Nat.max (Nat.max K_E K_O1) (Nat.max K_O2 1), ?_⟩
  intro k hk n hn
  have hk1 : 1 ≤ k := Nat.le_trans (Nat.le_trans (Nat.le_max_right K_O2 1) (Nat.le_max_right _ _)) hk
  have hkE : K_E ≤ k := Nat.le_trans (Nat.le_trans (Nat.le_max_left K_E K_O1) (Nat.le_max_left _ _)) hk
  have hkO1 : K_O1 ≤ k := Nat.le_trans (Nat.le_trans (Nat.le_max_right K_E K_O1) (Nat.le_max_left _ _)) hk
  have hkO2 : K_O2 ≤ k := Nat.le_trans (Nat.le_trans (Nat.le_max_left K_O2 1) (Nat.le_max_right _ _)) hk
  have hE := hK_E k hkE
  have hO1 := hK_O1 k hkO1 hk1
  have hO2 := hK_O2 k hkO2 hk1
  let φ := (q - 1) * q ^ (k - 1)
  let π := openChainPerm (q ^ k) φ n
  obtain ⟨hperm, hprop⟩ := open_chain_proposition hq hk1 hn
  refine ⟨π, hperm, ?_⟩
  dsimp only at hE hO1 hO2 hprop ⊢
  let NE := (φ / 2 - K1_half q k) * (φ / 2 - K1_half q k) + K1_half q k * K1_half q k
  let NO1 := NO_count hq hk1 1
  let NO2 := NO_count hq hk1 2
  let Sodd := distinctSumCount n (fun i => 2 * π i + 1)
  have h72_coll : 72 * D * (NE + NO1 + NO2) ≤ 17 * (D + 1) * (φ * φ) := by
    have h1 : 72 * D * NE ≤ 9 * (D + 1) * (φ * φ) := by
      calc 72 * D * NE = (9 * 8) * D * NE := rfl
        _ = 9 * (D * 8 * NE) := by ac_rfl
        _ ≤ 9 * ((D + 1) * (φ * φ)) := Nat.mul_le_mul_left 9 hE
        _ = 9 * (D + 1) * (φ * φ) := by ac_rfl
    have h2 : 72 * D * NO1 ≤ 4 * (D + 1) * (φ * φ) := by
      calc 72 * D * NO1 = (4 * 18) * D * NO1 := rfl
        _ = 4 * (D * 18 * NO1) := by ac_rfl
        _ ≤ 4 * ((D + 1) * (φ * φ)) := Nat.mul_le_mul_left 4 hO1
        _ = 4 * (D + 1) * (φ * φ) := by ac_rfl
    have h3 : 72 * D * NO2 ≤ 4 * (D + 1) * (φ * φ) := by
      calc 72 * D * NO2 = (4 * 18) * D * NO2 := rfl
        _ = 4 * (D * 18 * NO2) := by ac_rfl
        _ ≤ 4 * ((D + 1) * (φ * φ)) := Nat.mul_le_mul_left 4 hO2
        _ = 4 * (D + 1) * (φ * φ) := by ac_rfl
    have e17 : 17 * (D + 1) * (φ * φ) = 9 * (D + 1) * (φ * φ) + 4 * (D + 1) * (φ * φ) + 4 * (D + 1) * (φ * φ) := by
      rw [show (17 : Nat) = 9 + 4 + 4 from rfl, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    rw [Nat.mul_add, Nat.mul_add, e17]; omega
  have h72_prop := Nat.mul_le_mul_left (72 * D) hprop
  have h1 : 144 * D * (q - 1) * (φ * φ) ≤
      72 * D * (q - 1) * Sodd + (q - 1) * (72 * D * (NE + NO1 + NO2)) +
      144 * D * (φ * φ) + 576 * D * (q - 1) * φ := by
    have eL : 72 * D * (2 * (q - 1) * (φ * φ)) = 144 * D * (q - 1) * (φ * φ) := by
      calc 72 * D * (2 * (q - 1) * (φ * φ)) = (72 * 2) * D * (q - 1) * (φ * φ) := by ac_rfl
        _ = 144 * D * (q - 1) * (φ * φ) := rfl
    have eR : 72 * D * ((q - 1) * (Sodd + NE + NO1 + NO2) + 2 * (φ * φ) + 8 * (q - 1) * φ) =
        72 * D * (q - 1) * Sodd + (q - 1) * (72 * D * (NE + NO1 + NO2)) +
        144 * D * (φ * φ) + 576 * D * (q - 1) * φ := by
      have hsplit_s : Sodd + NE + NO1 + NO2 = Sodd + (NE + NO1 + NO2) := by omega
      rw [hsplit_s, Nat.mul_add (q - 1) Sodd, Nat.mul_add (72 * D), Nat.mul_add (72 * D), Nat.mul_add (72 * D)]
      have a1 : 72 * D * ((q - 1) * Sodd) = 72 * D * (q - 1) * Sodd := by ac_rfl
      have a2 : 72 * D * ((q - 1) * (NE + NO1 + NO2)) = (q - 1) * (72 * D * (NE + NO1 + NO2)) := by ac_rfl
      have a5 : 72 * D * (2 * (φ * φ)) = 144 * D * (φ * φ) := by
        calc 72 * D * (2 * (φ * φ)) = (72 * 2) * D * (φ * φ) := by ac_rfl
          _ = 144 * D * (φ * φ) := rfl
      have a6 : 72 * D * (8 * (q - 1) * φ) = 576 * D * (q - 1) * φ := by
        calc 72 * D * (8 * (q - 1) * φ) = (72 * 8) * D * (q - 1) * φ := by ac_rfl
          _ = 576 * D * (q - 1) * φ := rfl
      rw [a1, a2, a5, a6]
    rw [eL, eR] at h72_prop; exact h72_prop
  have h2 := Nat.mul_le_mul_left (q - 1) h72_coll
  have h3 : ((127 * D - 17) * (q - 1) - 144 * D) * (φ * φ) +
      (q - 1) * (17 * (D + 1) * (φ * φ)) + 144 * D * (φ * φ) =
      144 * D * (q - 1) * (φ * φ) := by
    have hcoeff : ((127 * D - 17) * (q - 1) - 144 * D) + (q - 1) * (17 * (D + 1)) + 144 * D =
        144 * D * (q - 1) := by
      have hge1 : 144 * D ≤ (127 * D - 17) * (q - 1) := by
        have : 110 * D * 4 ≤ (127 * D - 17) * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
        omega
      rw [Nat.add_right_comm, Nat.sub_add_cancel hge1]
      have e1 : (127 * D - 17) * (q - 1) + (q - 1) * (17 * (D + 1)) =
          ((127 * D - 17) + (17 * D + 17)) * (q - 1) := by
        rw [Nat.mul_comm (q - 1), ← Nat.add_mul, Nat.mul_add, Nat.mul_one]
      rw [e1]; congr 1; omega
    calc ((127 * D - 17) * (q - 1) - 144 * D) * (φ * φ) +
          (q - 1) * (17 * (D + 1) * (φ * φ)) + 144 * D * (φ * φ)
        = (((127 * D - 17) * (q - 1) - 144 * D) + (q - 1) * (17 * (D + 1)) + 144 * D) * (φ * φ) := by
          rw [Nat.add_mul, Nat.add_mul]; congr 1; congr 1; ac_rfl
      _ = (144 * D * (q - 1)) * (φ * φ) := by rw [hcoeff]
  change ((127 * D - 17) * (q - 1) - 144 * D) * (φ * φ) ≤ 72 * D * (q - 1) * Sodd + 576 * D * (q - 1) * φ
  omega

/-- **POSITIVE-DENSITY INTERVAL LOWER BOUND FOR ANY QUALIFYING PRIME `q` (`odd_open_chain_interval_lower_bound`):**
    On EVERY interval `n ∈ [2 * q^k, (1001 / 1000) * 2 * q^k]` (`k ≥ K0`), expresses the
    `odd_open_chain_prime_power_lower_bound` directly in terms of `n²`! -/
theorem odd_open_chain_interval_lower_bound {q : Nat} (hq : IsQualifyingPrime q)
    (D : Nat) (hD : 1 ≤ D) :
    ∃ K0 : Nat, ∀ k ≥ K0, ∀ n : Nat,
      2 * q ^ k ≤ n →
      1000 * n ≤ 1001 * (2 * q ^ k) →
      ∃ π : Nat → Nat, IsPerm n π ∧
        let coeff := ((127 * D - 17) * (q - 1) - 144 * D) * (q - 1)
        coeff * (1000 * 1000) * (n * n) ≤
          72 * D * (q * q) * (2002 * 2002) * distinctSumCount n (fun i => 2 * π i + 1) +
          576 * D * (q - 1) * q * (2002 * 2002) * q ^ k := by
  have hq5 := IsQualifyingPrime_ge5 hq
  obtain ⟨K0, hK0⟩ := odd_open_chain_prime_power_lower_bound hq D hD
  refine ⟨Nat.max K0 1, ?_⟩
  intro k hk n hlo hhi
  have hk1 : 1 ≤ k := Nat.le_trans (Nat.le_max_right K0 1) hk
  have hkK0 : K0 ≤ k := Nat.le_trans (Nat.le_max_left K0 1) hk
  obtain ⟨π, hperm, hbd⟩ := hK0 k hkK0 n hlo
  refine ⟨π, hperm, ?_⟩
  dsimp only at hbd ⊢
  let m := q ^ k
  let φ := (q - 1) * q ^ (k - 1)
  have hφq : φ * q = (q - 1) * m := by
    simp only [φ, m]
    have hqk : q ^ k = q ^ (k - 1) * q := by
      have : k = (k - 1) + 1 := by omega
      calc q ^ k = q ^ ((k - 1) + 1) := congrArg (q ^ ·) this
        _ = q ^ (k - 1) * q := Nat.pow_succ q (k - 1)
    rw [hqk]; ac_rfl
  -- Multiply `hbd` by `q * q`, substitute `φ * q = (q - 1) * m`, and cancel `q - 1 > 0`:
  have hbd_q2 := Nat.mul_le_mul_left (q * q) hbd
  have hcancel_qm1 : ((127 * D - 17) * (q - 1) - 144 * D) * (q - 1) * (m * m) ≤
      72 * D * (q * q) * distinctSumCount n (fun i => 2 * π i + 1) +
      576 * D * (q - 1) * q * m := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < q - 1)
    have hL : (q - 1) * (((127 * D - 17) * (q - 1) - 144 * D) * (q - 1) * (m * m)) =
        (q * q) * (((127 * D - 17) * (q - 1) - 144 * D) * (φ * φ)) := by
      have hsq : ((q - 1) * m) * ((q - 1) * m) = (φ * q) * (φ * q) := by rw [hφq]
      calc (q - 1) * (((127 * D - 17) * (q - 1) - 144 * D) * (q - 1) * (m * m))
          = ((127 * D - 17) * (q - 1) - 144 * D) * (((q - 1) * m) * ((q - 1) * m)) := by ac_rfl
        _ = ((127 * D - 17) * (q - 1) - 144 * D) * ((φ * q) * (φ * q)) := by rw [hsq]
        _ = (q * q) * (((127 * D - 17) * (q - 1) - 144 * D) * (φ * φ)) := by ac_rfl
    have hR : (q - 1) * (72 * D * (q * q) * distinctSumCount n (fun i => 2 * π i + 1) +
        576 * D * (q - 1) * q * m) =
        (q * q) * (72 * D * (q - 1) * distinctSumCount n (fun i => 2 * π i + 1) +
        576 * D * (q - 1) * φ) := by
      rw [Nat.mul_add, Nat.mul_add]
      congr 1
      · ac_rfl
      · calc (q - 1) * (576 * D * (q - 1) * q * m)
            = 576 * D * (q - 1) * q * ((q - 1) * m) := by ac_rfl
          _ = 576 * D * (q - 1) * q * (φ * q) := by rw [← hφq]
          _ = (q * q) * (576 * D * (q - 1) * φ) := by ac_rfl
    rw [hL, hR]; exact hbd_q2
  -- Use `1000 * n ≤ 2002 * m` → `1000² * n² ≤ 2002² * m²`:
  have hn2_le : (1000 * 1000) * (n * n) ≤ (2002 * 2002) * (m * m) := by
    have h1 : 1000 * n ≤ 2002 * m := by omega
    have h2 := Nat.mul_le_mul h1 h1
    calc (1000 * 1000) * (n * n) = (1000 * n) * (1000 * n) := by ac_rfl
      _ ≤ (2002 * m) * (2002 * m) := h2
      _ = (2002 * 2002) * (m * m) := by ac_rfl
  let coeff := ((127 * D - 17) * (q - 1) - 144 * D) * (q - 1)
  have hmul := Nat.mul_le_mul_left (2002 * 2002) hcancel_qm1
  calc coeff * (1000 * 1000) * (n * n)
      = coeff * ((1000 * 1000) * (n * n)) := by ac_rfl
    _ ≤ coeff * ((2002 * 2002) * (m * m)) := Nat.mul_le_mul_left coeff hn2_le
    _ = (2002 * 2002) * (coeff * (m * m)) := by ac_rfl
    _ ≤ (2002 * 2002) * (72 * D * (q * q) * distinctSumCount n (fun i => 2 * π i + 1) +
          576 * D * (q - 1) * q * m) := hmul
    _ = 72 * D * (q * q) * (2002 * 2002) * distinctSumCount n (fun i => 2 * π i + 1) +
          576 * D * (q - 1) * q * (2002 * 2002) * m := by
        rw [Nat.mul_add]
        have e1 : (2002 * 2002) * (72 * D * (q * q) * distinctSumCount n (fun i => 2 * π i + 1)) =
            72 * D * (q * q) * (2002 * 2002) * distinctSumCount n (fun i => 2 * π i + 1) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2002 * 2002) (72 * D * (q * q))]
        have e2 : (2002 * 2002) * (576 * D * (q - 1) * q * m) =
            576 * D * (q - 1) * q * (2002 * 2002) * m := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2002 * 2002) (576 * D * (q - 1) * q)]
        rw [e1, e2]

private theorem uncond_sep_combine (n m Sodd S34 C34 Wv Lv cv M6 : Nat)
    (hW_pos : 0 < Wv)
    (h10M : 10000000 ≤ 500 * Wv)
    (hmargin : 4389500 * Wv ≤ 10000000 * (cv * M6))
    (hn_ge : C34 + Lv + 1000000 ≤ n)
    (hm_lt_n : m < n)
    (hn_pos : 0 < n)
    (hodd : cv * M6 * (n * n) ≤ Wv * Sodd + Lv * m)
    (h34 : 10000000 * S34 ≤ 4378500 * (n * n) + C34 * n) :
    10000000 * Sodd > 10000000 * S34 + 10000 * (n * n) := by
  have hodd10 := Nat.mul_le_mul_left 10000000 hodd
  have hstep1 : 4389500 * Wv * (n * n) ≤
      Wv * (10000000 * Sodd) + 10000000 * Lv * m := by
    calc 4389500 * Wv * (n * n)
        ≤ (10000000 * (cv * M6)) * (n * n) := Nat.mul_le_mul_right (n * n) hmargin
      _ = 10000000 * (cv * M6 * (n * n)) := by ac_rfl
      _ ≤ 10000000 * (Wv * Sodd + Lv * m) := hodd10
      _ = Wv * (10000000 * Sodd) + 10000000 * Lv * m := by
          rw [Nat.mul_add]; congr 1 <;> ac_rfl
  have hlin_odd : 10000000 * Lv * m < 500 * Wv * (n * n) := by
    have hL_le : 10000000 * Lv ≤ 500 * Wv * n := by
      calc 10000000 * Lv ≤ (500 * Wv) * Lv := Nat.mul_le_mul_right Lv h10M
        _ ≤ 500 * Wv * n := Nat.mul_le_mul_left (500 * Wv) (by omega)
    calc 10000000 * Lv * m ≤ (500 * Wv * n) * m := Nat.mul_le_mul_right m hL_le
      _ < (500 * Wv * n) * n := Nat.mul_lt_mul_of_pos_left hm_lt_n (Nat.mul_pos (Nat.mul_pos (Nat.zero_lt_succ 499) hW_pos) hn_pos)
      _ = 500 * Wv * (n * n) := by ac_rfl
  have hlin_34 : Wv * (C34 * n) < 500 * Wv * (n * n) := by
    have h1 : C34 < 500 * n := by omega
    have h2 : C34 * n < (500 * n) * n := Nat.mul_lt_mul_of_pos_right h1 hn_pos
    calc Wv * (C34 * n) < Wv * ((500 * n) * n) := Nat.mul_lt_mul_of_pos_left h2 hW_pos
      _ = 500 * Wv * (n * n) := by ac_rfl
  have h34_W : Wv * (10000000 * S34 + 10000 * (n * n)) ≤
      4388500 * Wv * (n * n) + Wv * (C34 * n) := by
    have h1 : 10000000 * S34 + 10000 * (n * n) ≤ 4388500 * (n * n) + C34 * n := by
      have e : 4388500 * (n * n) = 4378500 * (n * n) + 10000 * (n * n) := by rw [← Nat.add_mul]
      omega
    have h2 := Nat.mul_le_mul_left Wv h1
    rw [Nat.mul_add Wv (4388500 * (n * n))] at h2
    have eW : Wv * (4388500 * (n * n)) = 4388500 * Wv * (n * n) := by ac_rfl
    rwa [eW] at h2
  have hstrict : Wv * (10000000 * S34 + 10000 * (n * n)) <
      Wv * (10000000 * Sodd) := by
    have e4389500 : 4389500 * Wv * (n * n) = 4388500 * Wv * (n * n) + 500 * Wv * (n * n) + 500 * Wv * (n * n) := by
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    omega
  exact Nat.lt_of_mul_lt_mul_left hstrict

/-- **HEADLINE UNCONDITIONAL SEPARATION THEOREM (`unconditional_odd_strictly_above_erdos34`, `CNT-34 ✓`):**
    Combines:
    - `BND-23 ✓` (`odd_open_chain_interval_lower_bound` instantiated at certified safe qualifying prime `q = 10007`, `D = 2000`, giving `S_odd / n² ≥ 0.439924...` on `[2 · 10007^k, (1001 / 1000) · 2 · 10007^k]`)
    - `BND-33 ✓` (`E34AllUpper.all_upper_bound`: `S_34(n, π) ≤ 0.4378500 · n² + C · n` for ALL `π ∈ S_n`)
    to prove unconditionally, in pure Init-only Core Lean 4 (ZERO Mathlib, ZERO `Real`, ZERO `AnalyticBridge`,
    ZERO `FloorBridge`, ZERO `sorry`, ZERO `native_decide`):
      On every positive-density interval `n ∈ [2 · 10007^k, (1001 / 1000) · 2 · 10007^k]` (`k ≥ K0`),
      there exists a permutation `π_odd ∈ S_n` whose odd-domain distinct contiguous sum count
      beats EVERY Erdős #34 permutation `π_34 ∈ S_n` by strictly more than `+0.001 · n²`! -/
theorem unconditional_odd_strictly_above_erdos34 :
    ∃ K0 : Nat, ∀ k ≥ K0, ∀ n : Nat,
      2 * 10007 ^ k ≤ n →
      1000 * n ≤ 1001 * (2 * 10007 ^ k) →
      ∃ π_odd : Nat → Nat, IsPerm n π_odd ∧
        ∀ π_34 : Nat → Nat, IsPerm n π_34 →
          10000000 * distinctSumCount n (fun i => 2 * π_odd i + 1) >
          10000000 * distinctSumCount n π_34 + 10000 * (n * n) := by
  obtain ⟨C34, hC34⟩ := E34AllUpper.all_upper_bound
  obtain ⟨K_int, hK_int⟩ := odd_open_chain_interval_lower_bound qualifying_10007 2000 (by omega)
  let q := 10007
  let D := 2000
  let W := 72 * D * (q * q) * (2002 * 2002)
  let LinErr := 576 * D * (q - 1) * q * (2002 * 2002)
  -- Choose `K0` large enough that `n ≥ 2 * 10007^k` swallows both `C34 * n` and `LinErr * m`:
  refine ⟨Nat.max K_int (C34 + LinErr + 1000000), ?_⟩
  intro k hk n hlo hhi
  have hk_int : K_int ≤ k := Nat.le_trans (Nat.le_max_left _ _) hk
  have hk_big : C34 + LinErr + 1000000 ≤ k := Nat.le_trans (Nat.le_max_right _ _) hk
  obtain ⟨π_odd, hperm_odd, hodd⟩ := hK_int k hk_int n hlo hhi
  refine ⟨π_odd, hperm_odd, ?_⟩
  intro π_34 hperm_34
  have h34 := hC34 n π_34 hperm_34
  dsimp only at hodd
  let m := 10007 ^ k
  have hm_ge : C34 + LinErr + 1000000 ≤ m := Nat.le_trans hk_big (pow_ge_self 10007 (by omega) k)
  have hm_pos : 0 < m := Nat.pow_pos (by omega : 0 < 10007)
  have hm_lt_n : m < n := Nat.lt_of_lt_of_le (by rw [Nat.two_mul]; exact Nat.lt_add_of_pos_right hm_pos) hlo
  have hn_pos : 0 < n := Nat.lt_trans hm_pos hm_lt_n
  have hn_ge : C34 + LinErr + 1000000 ≤ n := Nat.le_trans hm_ge (Nat.le_of_lt hm_lt_n)
  -- Exact leading-coefficient margin verified over `Nat`:
  -- `10000000 * coeff * 1000^2 ≥ 4389500 * W`!
  let coeff := ((127 * D - 17) * (q - 1) - 144 * D) * (q - 1)
  have hmargin : 4389500 * W ≤ 10000000 * (coeff * (1000 * 1000)) := by decide
  have hW_pos : 0 < W := by decide
  have h10M : 10000000 ≤ 500 * W := by decide
  exact uncond_sep_combine n m (distinctSumCount n (fun i => 2 * π_odd i + 1)) (distinctSumCount n π_34)
    C34 W LinErr coeff (1000 * 1000) hW_pos h10M hmargin hn_ge hm_lt_n hn_pos hodd h34

-- ============================================================================
-- AXIOM AUDIT (ALL EXPORTED THEOREMS MUST BE STRICTLY CORE LEAN 4 AXIOMS!)
-- ============================================================================

#print axioms qualifying_10007
#print axioms hensel_prim_root
#print axioms open_chain_proposition
#print axioms char_sum_2d_bound
#print axioms char_sum_6d_bound
#print axioms K1_K0_asymptotic_bound
#print axioms NO_asymptotic_bound
#print axioms odd_open_chain_prime_power_lower_bound
#print axioms odd_open_chain_interval_lower_bound
#print axioms unconditional_odd_strictly_above_erdos34

end E34UncondSep

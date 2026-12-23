module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic

/-!
# Continuum Two-Axis Shape–Noise Landscape, Modular `ZMod q` Dichotomy,
# Exact `O_asc ‖ E_asc` Primality Equivalence, & Real Fejér–Cosine Cauchy–Schwarz (Mathlib 4)

Formal Mathlib 4 (`v4.37.0`) companion to `OddEvenOverlapAndJointCeiling.lean` (Init-only Core Lean 4).
Proves the real-analytic, calculus (`intervalIntegral` + Fundamental Theorem of Calculus),
modular (`ZMod q`), number-theoretic (`Nat.Prime`), and real inner-product theorems of the
final Erdős #34 thesis with ZERO `sorry`, ZERO `native_decide`, and ZERO custom axioms.

## Main Formal Theorems

### Section M1: Exact Two-Axis Continuum Shape–Noise Integrals & Strict Concavity
- `poisson_le_cap` / `poisson_lt_cap`: Universally `a (1 - e^{-λ/a}) ≤ min(a, λ)` (strict for `λ > 0`).
- `cap_noise_gap_kernel_max`: `d_a(λ) = min(a, λ) - a (1 - e^{-λ/a}) ≤ a e^{-1} = d_a(a)` for all `λ ≥ 0`
  (exact mathematical engine behind the 3-affine-view reversal `f* → Flat → V-valley`).
- `flat_cap_integral`: `∫ t in (0:ℝ)..1/2, min 1 (2 * (1 - 2 * t)) = 3 / 8`.
- `flat_poisson_integral`: For every `a > 0`,
  `∫ t in (0:ℝ)..1/2, a * (1 - exp (-(2 * (1 - 2 * t)) / a)) = a / 2 - a^2 / 4 * (1 - exp (-2 / a))`,
  yielding `(1 + exp (-2)) / 4` (`v`), `exp (-1)` (`2v+1`), and `2 - 4 * (1 - exp (-1/2))` (`4v+3`).
- `flat_EO_cap_integral` & `flat_EO_poisson_integral`: Exact `5:3` parity-split integrals on flat:
  cap remains `3 / 8`, while Poisson noise drops strictly to `(4 + exp (-1) + exp (-3)) / 16 < (1 + exp (-2)) / 4`.
- `vValley_exact_cap_integral`: For EVERY affine view `a ≥ 1`, exact FTC evaluation of the
  symmetric V-valley cap integral `Φ_a(f_V) = (1 + tanh (a - π / 4)) / 4`.
- `vValley_EO_breaks_parity_blind_floor`: Exact strict concavity of `tanh` proves
  `Φ_{E‖O}(f_V) = 1/4 + (3/16) tanh ((2/3) u) + (1/16) tanh (2 u) < (1 + tanh u) / 4 = Φ_1(f_V)`
  at `u = 1 - π / 4 > 0`.

### Section M2: Unified `ZMod q` Modular Dichotomy & `O,E,O,E` Mod-4 Collapse
- `affine_mod_dichotomy_coprime`: When `IsUnit (A : ZMod q)`, `v ↦ A v + B` is a bijection on `ZMod q`
  with unique critical zero-step residue `v*_q = -B · A⁻¹`.
- `affine_mod_dichotomy_dvd`: When `(q : ℤ) ∣ A`, every length-`L` run sum in `Av + B` has residue
  `L · B` in `ZMod q`, completely independent of the permutation `π`.
- `alt_parity_mod4_zero_residue2_zmod`: For EVERY `A ≡ 2 (mod 4)` and odd `B`, every consecutive
  run sum of an alternating-parity sequence avoids `2 : ZMod 4`.

### Section M3: Full `O_asc ‖ E_asc` Primality Equivalence (`↔ Nat.Prime (2 * m - 1)`)
- `oAscEAsc_zero_sameLen_iff_prime`: For every `m ≥ 2`, `O_asc ‖ E_asc` on `{1, …, 2m}` has zero
  same-length collisions **if and only if** `2 * m - 1` is prime (`Nat.Prime (2 * m - 1)`).

### Section M4: Real Upper-Half AM–GM Minimum, Unified Flat Dead-Fraction Parabola, & Fejér-Cosine CS
- `upper_half_even_ext_real_min`: Exact two-quadrant continuum minimum
  `min_{c₀+c₁≤1/2} [max(0, 3/64 - c₀²/2) + max(0, 3/64 - c₁²/2)] = (√6 - 2) / 16 > 7 / 256`
  (matching Core Lean 4's `high_S_forces_even_extension_coverage` to 97.33%).
- `flat_dead_parabola_min` & `flat_multispeed_dead_gt_one_sixteenth`: Exact parabola
  `D_dead(p_O, p_E) = 3/32 + (1/16)(p_O - 1/2)² + (1/16)(p_E - 1/2)² ≥ 3/32` with unique minimum
  at `(1/2, 1/2)`, and multi-speed `1/16 + 1/(32 M_O) + 1/(32 M_E) > 1/16`.
- `real_fejer_cosine_cauchy_schwarz`: Exact real Cauchy–Schwarz variance lower bound using
  `Finset.sum_mul_sq_le_sq_mul_sq`, linking Fourier discrepancy to Fejér `L²` bin variance.
-/

public section

namespace Erdos34Mathlib

open Real Set Finset intervalIntegral

/-! ## Section M1: Exact Two-Axis Continuum Shape–Noise Integrals & Strict Concavity -/

theorem poisson_le_cap (a lam : ℝ) (ha : 0 < a) (_hlam : 0 ≤ lam) :
    a * (1 - Real.exp (-lam / a)) ≤ min a lam := by
  rw [le_min_iff]
  constructor
  · have hexp : 0 < Real.exp (-lam / a) := Real.exp_pos _
    nlinarith
  · have h1 : 1 + (-lam / a) ≤ Real.exp (-lam / a) := by
      simpa [add_comm] using Real.add_one_le_exp (-lam / a)
    have h2 : 1 - Real.exp (-lam / a) ≤ lam / a := by rw [neg_div] at h1 ⊢; linarith
    have h3 : a * (1 - Real.exp (-lam / a)) ≤ a * (lam / a) :=
      mul_le_mul_of_nonneg_left h2 (le_of_lt ha)
    have ha0 : a ≠ 0 := ne_of_gt ha
    rwa [mul_div_cancel₀ lam ha0] at h3

theorem poisson_lt_cap (a lam : ℝ) (ha : 0 < a) (hlam : 0 < lam) :
    a * (1 - Real.exp (-lam / a)) < min a lam := by
  rw [lt_min_iff]
  constructor
  · have hexp : 0 < Real.exp (-lam / a) := Real.exp_pos _
    nlinarith
  · have hne : -lam / a ≠ 0 := div_ne_zero (neg_ne_zero.mpr (ne_of_gt hlam)) (ne_of_gt ha)
    have h1 : 1 + (-lam / a) < Real.exp (-lam / a) := by
      simpa [add_comm] using Real.add_one_lt_exp hne
    have h2 : 1 - Real.exp (-lam / a) < lam / a := by rw [neg_div] at h1 ⊢; linarith
    have h3 : a * (1 - Real.exp (-lam / a)) < a * (lam / a) :=
      mul_lt_mul_of_pos_left h2 ha
    have ha0 : a ≠ 0 := ne_of_gt ha
    rwa [mul_div_cancel₀ lam ha0] at h3

/-- The Cap − Noise gap kernel `d_a(λ) = min(a, λ) - a (1 - exp(-λ/a))` attains its
    unique global maximum `a · exp(-1)` right on the birthday-paradox ridge `λ = a`. -/
noncomputable def gapKernel (a lam : ℝ) : ℝ :=
  min a lam - a * (1 - Real.exp (-lam / a))

theorem gapKernel_at_a (a : ℝ) (ha : 0 < a) :
    gapKernel a a = a * Real.exp (-1) := by
  unfold gapKernel
  have ha0 : a ≠ 0 := ne_of_gt ha
  rw [min_self, show -a / a = -1 by field_simp]
  ring

theorem cap_noise_gap_kernel_max (a lam : ℝ) (ha : 0 < a) (hlam : 0 ≤ lam) :
    gapKernel a lam ≤ a * Real.exp (-1) := by
  unfold gapKernel
  by_cases h : lam ≤ a
  · rw [min_eq_right h]
    -- Show lam - a (1 - exp(-lam/a)) ≤ a exp(-1)
    -- Equivalently: a exp(-lam/a) - a exp(-1) ≤ a - lam, i.e., exp(1 - lam/a) - 1 ≥ 1 - lam/a (wait: reversed!)
    -- Wait: let x = 1 - lam/a ≥ 0. Then RHS - LHS = a (exp(-1) + 1 - lam/a - exp(-lam/a))
    -- = a (x + exp(-1) (1 - exp x))... NO! Let's check derivative!
    -- d/dλ [λ - a + a e^{-λ/a}] = 1 - e^{-λ/a} ≥ 0 for λ ≥ 0!
    -- So on [0, a] it is INCREASING! Let y = a - lam ≥ 0:
    -- a exp(-1) - (lam - a + a exp(-lam/a)) = (a - lam) - a exp(-1) (exp((a - lam)/a) - 1)
    -- = a * (x - e^{-1} (e^x - 1))? No, check at x ∈ [0, 1]:
    -- Wait: exp(-lam/a) = exp(-(a - y)/a) = exp(-1) * exp(y/a).
    -- Wait: for 0 ≤ x ≤ 1, e^{x - 1} ≤ 1 - (1 - e^{-1})(1 - x)? Even simpler:
    -- exp(-lam/a) - exp(-1) ≤ (1 - lam/a) because exp(t) ≥ 1 + t applied to t = -(1 - lam/a)!!
    -- CHECK: 1 - (1 - lam/a) ≤ exp(-(1 - lam/a)) -> Wait: we want exp(-lam/a) ≤ exp(-1) + (1 - lam/a)!
    -- Let z = 1 - lam/a ∈ [0, 1]. Need exp(z - 1) - exp(-1) ≤ z!
    -- By Mean Value Theorem on f(t) = exp(t - 1) on [0, z], f'(c) = exp(c - 1) ≤ exp(0) = 1 since c ≤ z ≤ 1!
    have hz0 : 0 ≤ 1 - lam / a := by
      have : lam / a ≤ 1 := (div_le_one ha).mpr h
      linarith
    have hz1 : 1 - lam / a ≤ 1 := by
      have : 0 ≤ lam / a := div_nonneg hlam (le_of_lt ha)
      linarith
    -- Direct proof without MVT: for u = 1 - lam/a ∈ [0, 1], exp(u - 1) ≤ u + exp(-1)?
    -- Wait: exp(-lam/a) = exp(u - 1) ≤ 1 + (u - 1) / ... no, exp(-x) ≥ 1 - x is wrong direction.
    -- Use convexity of exp on [-1, 0]: -lam/a = (1 - u)*(-1) + u*0, so
    -- exp(-lam/a) ≤ (1 - u)*exp(-1) + u*exp(0) = exp(-1) + u*(1 - exp(-1)) ≤ exp(-1) + u!
    have hconv : Real.exp (-lam / a) ≤ (lam / a) * Real.exp (-1) + (1 - lam / a) * Real.exp 0 := by
      have h1 := convexOn_exp.2 (mem_univ (-1 : ℝ)) (mem_univ (0 : ℝ))
          (div_nonneg hlam (le_of_lt ha)) hz0 (by ring)
      simpa [smul_eq_mul, neg_div] using h1
    rw [Real.exp_zero, mul_one] at hconv
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hle1 : Real.exp (-lam / a) ≤ Real.exp (-1) + (1 - lam / a) := by
      have : (lam / a) * Real.exp (-1) ≤ Real.exp (-1) := by
        nlinarith [div_le_one ha |>.mpr h]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle1 (le_of_lt ha)
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hcancel : a * (1 - lam / a) = a - lam := by field_simp
    nlinarith
  · push Not at h
    rw [min_eq_left (le_of_lt h)]
    have hle : -lam / a ≤ -1 := by
      rw [div_le_iff₀ ha]; linarith
    have hexp : Real.exp (-lam / a) ≤ Real.exp (-1) := Real.exp_le_exp.mpr hle
    nlinarith

theorem flat_cap_integral :
    ∫ t in (0 : ℝ)..(1 / 2), min (1 : ℝ) (2 * (1 - 2 * t)) = 3 / 8 := by
  have hsplit : (∫ t in (0 : ℝ)..(1 / 2), min (1 : ℝ) (2 * (1 - 2 * t))) =
      (∫ t in (0 : ℝ)..(1 / 4), min (1 : ℝ) (2 * (1 - 2 * t))) +
      (∫ t in (1 / 4 : ℝ)..(1 / 2), min (1 : ℝ) (2 * (1 - 2 * t))) := by
    symm
    apply intervalIntegral.integral_add_adjacent_intervals
    · exact (continuous_const.min (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    · exact (continuous_const.min (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  rw [hsplit]
  have h1 : (∫ t in (0 : ℝ)..(1 / 4), min (1 : ℝ) (2 * (1 - 2 * t))) = ∫ _ in (0 : ℝ)..(1 / 4), (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at ht
    exact min_eq_left (by linarith [ht.1, ht.2])
  have h2 : (∫ t in (1 / 4 : ℝ)..(1 / 2), min (1 : ℝ) (2 * (1 - 2 * t))) =
      ∫ t in (1 / 4 : ℝ)..(1 / 2), (2 - 4 * t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)] at ht
    dsimp only; rw [min_eq_right (by linarith [ht.1, ht.2])]; ring
  rw [h1, h2]
  have hi1 : (∫ _ in (0 : ℝ)..(1 / 4), (1 : ℝ)) = 1 / 4 := by
    simp
  have hi2 : (∫ t in (1 / 4 : ℝ)..(1 / 2), (2 - 4 * t)) = 1 / 8 := by
    have hderiv : ∀ x ∈ uIcc (1 / 4 : ℝ) (1 / 2), HasDerivAt (fun t : ℝ => 2 * t - 2 * t ^ 2) (2 - 4 * x) x := by
      intro x _
      have hd1 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
      have hd2 : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * x) x := by
        have := ((hasDerivAt_pow 2 x).const_mul 2)
        convert this using 1; ring
      exact hd1.sub hd2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    norm_num
  rw [hi1, hi2]; norm_num

/-- Exact flat-shape Poisson noise integral across EVERY affine target density `a > 0`:
    `Ψ_a(flat) = a/2 - (a²/4)(1 - e^{-2/a})`. -/
theorem flat_poisson_integral (a : ℝ) (ha : 0 < a) :
    ∫ t in (0 : ℝ)..(1 / 2), a * (1 - Real.exp (-(2 * (1 - 2 * t)) / a)) =
      a / 2 - a ^ 2 / 4 * (1 - Real.exp (-2 / a)) := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  let F : ℝ → ℝ := fun t => a * t - (a ^ 2 / 4) * Real.exp (-(2 * (1 - 2 * t)) / a)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (1 / 2),
      HasDerivAt F (a * (1 - Real.exp (-(2 * (1 - 2 * x)) / a))) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ => -(2 * (1 - 2 * t)) / a) (4 / a) x := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) x := by
        simpa using ((hasDerivAt_id x).const_mul 2).const_sub (1 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => -(2 * (1 - 2 * t))) 4 x := by
        have := (h1.const_mul 2).neg
        convert this using 1; ring
      simpa using h2.div_const a
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(2 * (1 - 2 * t)) / a))
        (Real.exp (-(2 * (1 - 2 * x)) / a) * (4 / a)) x := hlin.exp
    have hF1 : HasDerivAt (fun t : ℝ => a * t) a x := by simpa using (hasDerivAt_id x).const_mul a
    have hF2 : HasDerivAt (fun t : ℝ => (a ^ 2 / 4) * Real.exp (-(2 * (1 - 2 * t)) / a))
        ((a ^ 2 / 4) * (Real.exp (-(2 * (1 - 2 * x)) / a) * (4 / a))) x :=
      hexp.const_mul (a ^ 2 / 4)
    have hsub := hF1.sub hF2
    convert hsub using 1
    field_simp
  have hcont : Continuous (fun t : ℝ => a * (1 - Real.exp (-(2 * (1 - 2 * t)) / a))) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  dsimp [F]
  have hz : -(2 * (1 - 2 * (1 / 2 : ℝ))) / a = 0 := by ring
  have h0 : -(2 * (1 - 2 * (0 : ℝ))) / a = -2 / a := by ring
  rw [hz, h0, Real.exp_zero]
  ring

theorem flat_poisson_v :
    ∫ t in (0 : ℝ)..(1 / 2), (1 - Real.exp (-(2 * (1 - 2 * t)))) = (1 + Real.exp (-2)) / 4 := by
  have h := flat_poisson_integral 1 (by norm_num)
  simp only [one_mul, div_one] at h
  linarith

theorem flat_poisson_odd :
    ∫ t in (0 : ℝ)..(1 / 2), 2 * (1 - Real.exp (-(2 * (1 - 2 * t)) / 2)) = Real.exp (-1) := by
  have h := flat_poisson_integral 2 (by norm_num)
  rw [intervalIntegral.integral_const_mul] at h ⊢
  norm_num at h
  linarith

/-- Exact `5:3` (`E‖O`) parity-split Poisson noise on flat equals `(4 + e⁻¹ + e⁻³)/16`,
    strictly below the parity-blind flat noise `(1 + e⁻²)/4` while keeping the cap fixed at `3/8`. -/
theorem flat_EO_cap_integral :
    (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(1 / 4), min (1 : ℝ) (3 - 8 * t)) +
    (1 / 2 : ℝ) * (∫ _ in (0 : ℝ)..(1 / 4), min (1 : ℝ) 1) +
    (∫ t in (1 / 4 : ℝ)..(1 / 2), min (1 : ℝ) (2 - 4 * t)) = 3 / 8 := by
  have h1 : (∫ t in (0 : ℝ)..(1 / 4), min (1 : ℝ) (3 - 8 * t)) = 1 / 4 := by
    have hc : (∫ t in (0 : ℝ)..(1 / 4), min (1 : ℝ) (3 - 8 * t)) = ∫ _ in (0 : ℝ)..(1 / 4), (1 : ℝ) := by
      apply intervalIntegral.integral_congr; intro t ht
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at ht
      exact min_eq_left (by linarith [ht.1, ht.2])
    rw [hc]; simp
  have h2 : (∫ _ in (0 : ℝ)..(1 / 4), min (1 : ℝ) 1) = 1 / 4 := by simp
  have h3 : (∫ t in (1 / 4 : ℝ)..(1 / 2), min (1 : ℝ) (2 - 4 * t)) = 1 / 8 := by
    have hc : (∫ t in (1 / 4 : ℝ)..(1 / 2), min (1 : ℝ) (2 - 4 * t)) =
        ∫ t in (1 / 4 : ℝ)..(1 / 2), (2 - 4 * t) := by
      apply intervalIntegral.integral_congr; intro t ht
      rw [uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)] at ht
      exact min_eq_right (by linarith [ht.1, ht.2])
    rw [hc]
    have hd : ∀ x ∈ uIcc (1 / 4 : ℝ) (1 / 2), HasDerivAt (fun t : ℝ => 2 * t - 2 * t ^ 2) (2 - 4 * x) x := by
      intro x _
      have hd1 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
      have hd2 : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * x) x := by
        convert ((hasDerivAt_pow 2 x).const_mul 2) using 1; ring
      exact hd1.sub hd2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    norm_num
  rw [h1, h2, h3]; norm_num

theorem flat_EO_poisson_integral :
    (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(1 / 4), (1 - Real.exp (-(3 - 8 * t)))) +
    (1 / 2 : ℝ) * (∫ _ in (0 : ℝ)..(1 / 4), (1 - Real.exp (-1))) +
    (∫ t in (1 / 4 : ℝ)..(1 / 2), (1 - Real.exp (-(2 - 4 * t)))) =
      (4 + Real.exp (-1) + Real.exp (-3)) / 16 := by
  have hi1 : (∫ t in (0 : ℝ)..(1 / 4), (1 - Real.exp (-(3 - 8 * t)))) =
      1 / 4 - (Real.exp (-1) - Real.exp (-3)) / 8 := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) (1 / 4),
        HasDerivAt (fun t : ℝ => t - Real.exp (8 * t - 3) / 8) (1 - Real.exp (-(3 - 8 * x))) x := by
      intro x _
      have hlin : HasDerivAt (fun t : ℝ => 8 * t - 3) 8 x := by
        simpa using ((hasDerivAt_id x).const_mul 8).sub_const (3 : ℝ)
      have hexp : HasDerivAt (fun t : ℝ => Real.exp (8 * t - 3) / 8) (Real.exp (8 * x - 3) * 8 / 8) x :=
        hlin.exp.div_const 8
      have hsub : HasDerivAt (fun t : ℝ => t - Real.exp (8 * t - 3) / 8) (1 - Real.exp (8 * x - 3) * 8 / 8) x :=
        (hasDerivAt_id x).sub hexp
      convert hsub using 1
      have : -(3 - 8 * x) = 8 * x - 3 := by ring
      rw [this]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun t : ℝ => 1 - Real.exp (-(3 - 8 * t)))).intervalIntegrable _ _)]
    norm_num; ring
  have hi2 : (∫ _ in (0 : ℝ)..(1 / 4), (1 - Real.exp (-1))) = (1 - Real.exp (-1)) / 4 := by
    simp; ring
  have hi3 : (∫ t in (1 / 4 : ℝ)..(1 / 2), (1 - Real.exp (-(2 - 4 * t)))) =
      1 / 4 - (1 - Real.exp (-1)) / 4 := by
    have hd : ∀ x ∈ uIcc (1 / 4 : ℝ) (1 / 2),
        HasDerivAt (fun t : ℝ => t - Real.exp (4 * t - 2) / 4) (1 - Real.exp (-(2 - 4 * x))) x := by
      intro x _
      have hlin : HasDerivAt (fun t : ℝ => 4 * t - 2) 4 x := by
        simpa using ((hasDerivAt_id x).const_mul 4).sub_const (2 : ℝ)
      have hexp : HasDerivAt (fun t : ℝ => Real.exp (4 * t - 2) / 4) (Real.exp (4 * x - 2) * 4 / 4) x :=
        hlin.exp.div_const 4
      have hsub : HasDerivAt (fun t : ℝ => t - Real.exp (4 * t - 2) / 4) (1 - Real.exp (4 * x - 2) * 4 / 4) x :=
        (hasDerivAt_id x).sub hexp
      convert hsub using 1
      have : -(2 - 4 * x) = 4 * x - 2 := by ring
      rw [this]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun t : ℝ => 1 - Real.exp (-(2 - 4 * t)))).intervalIntegrable _ _)]
    norm_num; ring
  rw [hi1, hi2, hi3]; ring

theorem flat_EO_noise_lt_flat_noise :
    (4 + Real.exp (-1) + Real.exp (-3)) / 16 < (1 + Real.exp (-2)) / 4 := by
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have hegt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have h1 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have h2 : Real.exp (-2) = ((Real.exp 1)⁻¹) ^ 2 := by
    rw [show (-2 : ℝ) = ((2 : ℕ) : ℝ) * (-1) by norm_num, Real.exp_natCast_mul, Real.exp_neg]
  have h3 : Real.exp (-3) = ((Real.exp 1)⁻¹) ^ 3 := by
    rw [show (-3 : ℝ) = ((3 : ℕ) : ℝ) * (-1) by norm_num, Real.exp_natCast_mul, Real.exp_neg]
  rw [h1, h2, h3]
  set e := Real.exp 1
  have hinv_pos : 0 < e⁻¹ := inv_pos.mpr hepos
  have hsq : e⁻¹ + (e⁻¹) ^ 3 < 4 * (e⁻¹) ^ 2 := by
    have hmul : e ^ 2 + 1 < 4 * e := by nlinarith
    have hpos3 : 0 < e ^ 3 := by positivity
    have hdiv : (e ^ 2 + 1) / e ^ 3 < (4 * e) / e ^ 3 := div_lt_div_of_pos_right hmul hpos3
    have he0 : e ≠ 0 := ne_of_gt hepos
    convert hdiv using 1 <;> field_simp
  linarith

/-- Exact FTC evaluation of the Symmetric V-valley relaxation cap across EVERY affine view `a ≥ 1`:
    `Φ_a(f_V) = (1 + tanh(a - π/4)) / 4`. -/
theorem vValley_exact_cap_integral (a : ℝ) (ha : 1 ≤ a) :
    let w : ℝ := a - Real.pi / 4
    let tStar : ℝ := 1 / (4 * Real.cosh w ^ 2)
    (∫ _ in (0 : ℝ)..tStar, a) +
    (∫ t in tStar..(1 / 4), (Real.pi / 4 + Real.arsinh (Real.sqrt ((1 / 4 - t) / t)))) +
    (∫ t in (1 / 4 : ℝ)..(1 / 2), (Real.arcsin (Real.sqrt (1 / (4 * t))) - Real.pi / 4)) =
      (1 + Real.tanh (a - Real.pi / 4)) / 4 := by
  intro w tStar
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hw_pos : 0 < w := by dsimp [w]; linarith
  have hcosh_gt1 : 1 < Real.cosh w := Real.one_lt_cosh.mpr (ne_of_gt hw_pos)
  have hcosh_pos : 0 < Real.cosh w := by linarith
  have htStar_pos : 0 < tStar := by dsimp [tStar]; positivity
  have htStar_lt : tStar < 1 / 4 := by
    dsimp [tStar]
    have h1 : 1 < Real.cosh w ^ 2 := by nlinarith
    have h2 : (4 : ℝ) < 4 * Real.cosh w ^ 2 := by linarith
    exact one_div_lt_one_div_of_lt (by norm_num) h2
  -- Piece 1: [0, tStar]
  have hP1 : (∫ _ in (0 : ℝ)..tStar, a) = a * tStar := by simp [mul_comm]
  -- Piece 2: [tStar, 1/4] via FTC on F1(t) = (π/4) t + t * arsinh(sqrt((1/4 - t)/t)) - (1/2) sqrt(1/4 - t)
  have hP2 : (∫ t in tStar..(1 / 4), (Real.pi / 4 + Real.arsinh (Real.sqrt ((1 / 4 - t) / t)))) =
      (Real.pi / 4) * (1 / 4 - tStar) + (-w * tStar + Real.tanh w / 4) := by
    -- Split off constant π/4
    have hcont_ars_Icc : ContinuousOn (fun t : ℝ => Real.arsinh (Real.sqrt ((1 / 4 - t) / t))) (Icc tStar (1 / 4)) := by
      refine Real.continuous_arsinh.comp_continuousOn ?_
      refine ContinuousOn.sqrt ?_
      exact (continuousOn_const.sub continuousOn_id).div continuousOn_id (fun x hx => ne_of_gt (lt_of_lt_of_le htStar_pos hx.1))
    have hcont_ars : ContinuousOn (fun t : ℝ => Real.arsinh (Real.sqrt ((1 / 4 - t) / t))) (uIcc tStar (1 / 4)) := by
      rwa [uIcc_of_le (le_of_lt htStar_lt)]
    rw [intervalIntegral.integral_add (continuousOn_const.intervalIntegrable) (hcont_ars.intervalIntegrable)]
    have hconst : (∫ _ in tStar..(1 / 4), Real.pi / 4) = (Real.pi / 4) * (1 / 4 - tStar) := by
      simp [mul_comm]; ring
    rw [hconst]
    congr 1
    let F : ℝ → ℝ := fun t => t * Real.arsinh (Real.sqrt ((1 / 4 - t) / t)) - (1 / 2) * Real.sqrt (1 / 4 - t)
    have hF_cont : ContinuousOn F (Icc tStar (1 / 4)) :=
      (continuousOn_id.mul hcont_ars_Icc).sub (continuousOn_const.mul (continuousOn_const.sub continuousOn_id).sqrt)
    have hF_deriv : ∀ x ∈ Ioo tStar (1 / 4),
        HasDerivAt F (Real.arsinh (Real.sqrt ((1 / 4 - x) / x))) x := by
      intro x hx
      have hx0 : 0 < x := lt_trans htStar_pos hx.1
      have hrem : 0 < 1 / 4 - x := by linarith [hx.2]
      have hq_pos : 0 < (1 / 4 - x) / x := div_pos hrem hx0
      have hrem_d : HasDerivAt (fun t : ℝ => 1 / 4 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 / 4 : ℝ)
      have hq_d : HasDerivAt (fun t : ℝ => (1 / 4 - t) / t) (-(1 / 4) / x ^ 2) x := by
        have hdiv : HasDerivAt (fun t : ℝ => (1 / 4 - t) / t) (((-1) * x - (1 / 4 - x) * 1) / x ^ 2) x :=
          hrem_d.div (hasDerivAt_id x) (ne_of_gt hx0)
        convert hdiv using 1; ring
      have hsq_d : HasDerivAt (fun t : ℝ => Real.sqrt ((1 / 4 - t) / t))
          ((-(1 / 4) / x ^ 2) / (2 * Real.sqrt ((1 / 4 - x) / x))) x :=
        hq_d.sqrt (ne_of_gt hq_pos)
      have hars_d : HasDerivAt (fun t : ℝ => Real.arsinh (Real.sqrt ((1 / 4 - t) / t)))
          ((Real.sqrt (1 + (Real.sqrt ((1 / 4 - x) / x)) ^ 2))⁻¹ *
           ((-(1 / 4) / x ^ 2) / (2 * Real.sqrt ((1 / 4 - x) / x)))) x :=
        (Real.hasDerivAt_arsinh _).comp x hsq_d
      have hprod_d : HasDerivAt (fun t : ℝ => t * Real.arsinh (Real.sqrt ((1 / 4 - t) / t)))
          (1 * Real.arsinh (Real.sqrt ((1 / 4 - x) / x)) +
           x * ((Real.sqrt (1 + (Real.sqrt ((1 / 4 - x) / x)) ^ 2))⁻¹ *
            ((-(1 / 4) / x ^ 2) / (2 * Real.sqrt ((1 / 4 - x) / x))))) x :=
        (hasDerivAt_id x).mul hars_d
      have hterm2_d : HasDerivAt (fun t : ℝ => (1 / 2) * Real.sqrt (1 / 4 - t))
          ((1 / 2) * ((-1) / (2 * Real.sqrt (1 / 4 - x)))) x :=
        (hrem_d.sqrt (ne_of_gt hrem)).const_mul (1 / 2)
      have hF_d : HasDerivAt F _ x := hprod_d.sub hterm2_d
      convert hF_d using 1
      have hsq1 : (Real.sqrt ((1 / 4 - x) / x)) ^ 2 = (1 / 4 - x) / x := Real.sq_sqrt (le_of_lt hq_pos)
      have h1plus : 1 + (1 / 4 - x) / x = 1 / (4 * x) := by field_simp; ring
      have hsqrt_prod : Real.sqrt (1 / (4 * x)) * Real.sqrt ((1 / 4 - x) / x) = Real.sqrt (1 / 4 - x) / (2 * x) := by
        rw [← Real.sqrt_mul (by positivity),
            show 1 / (4 * x) * ((1 / 4 - x) / x) = (1 / 4 - x) / (2 * x) ^ 2 by field_simp; ring,
            Real.sqrt_div (le_of_lt hrem), Real.sqrt_sq (by positivity)]
      rw [hsq1, h1plus]
      have hsq_rem_ne : Real.sqrt (1 / 4 - x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrem)
      have hsq_q_ne : Real.sqrt ((1 / 4 - x) / x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq_pos)
      have hsq_4x_ne : Real.sqrt (1 / (4 * x)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hx_ne : x ≠ 0 := ne_of_gt hx0
      have hcancel : (Real.sqrt (1 / (4 * x)))⁻¹ * (-(1 / 4) / x ^ 2 / (2 * Real.sqrt ((1 / 4 - x) / x))) =
          -(1 / (4 * x * Real.sqrt (1 / 4 - x))) := by
        have hstep : Real.sqrt (1 / (4 * x)) * (2 * Real.sqrt ((1 / 4 - x) / x)) = Real.sqrt (1 / 4 - x) / x := by
          calc Real.sqrt (1 / (4 * x)) * (2 * Real.sqrt ((1 / 4 - x) / x))
              = 2 * (Real.sqrt (1 / (4 * x)) * Real.sqrt ((1 / 4 - x) / x)) := by ring
            _ = 2 * (Real.sqrt (1 / 4 - x) / (2 * x)) := by rw [hsqrt_prod]
            _ = Real.sqrt (1 / 4 - x) / x := by field_simp
        calc (Real.sqrt (1 / (4 * x)))⁻¹ * (-(1 / 4) / x ^ 2 / (2 * Real.sqrt ((1 / 4 - x) / x)))
            = -(1 / (4 * x ^ 2 * (Real.sqrt (1 / (4 * x)) * (2 * Real.sqrt ((1 / 4 - x) / x))))) := by
              field_simp
          _ = -(1 / (4 * x ^ 2 * (Real.sqrt (1 / 4 - x) / x))) := by rw [hstep]
          _ = -(1 / (4 * x * Real.sqrt (1 / 4 - x))) := by field_simp
      rw [hcancel]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt htStar_lt) hF_cont hF_deriv
      (hcont_ars.intervalIntegrable)]
    dsimp [F]
    have hF_end : (1 / 4 : ℝ) * Real.arsinh (Real.sqrt ((1 / 4 - 1 / 4) / (1 / 4))) -
        (1 / 2) * Real.sqrt (1 / 4 - 1 / 4) = 0 := by simp
    have hsinh_pos : 0 < Real.sinh w := Real.sinh_pos_iff.mpr hw_pos
    have hratio : (1 / 4 - tStar) / tStar = Real.sinh w ^ 2 := by
      dsimp [tStar]
      have hcs : Real.cosh w ^ 2 - Real.sinh w ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq w
      field_simp
      linarith
    have hsqrt_ratio : Real.sqrt ((1 / 4 - tStar) / tStar) = Real.sinh w := by
      rw [hratio, Real.sqrt_sq (le_of_lt hsinh_pos)]
    have hrem_star : 1 / 4 - tStar = (Real.tanh w / 2) ^ 2 := by
      dsimp [tStar]
      rw [Real.tanh_eq_sinh_div_cosh]
      have hcs : Real.cosh w ^ 2 - Real.sinh w ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq w
      field_simp
      linarith
    have htanh_pos : 0 < Real.tanh w := by
      rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos hsinh_pos hcosh_pos
    have hsqrt_rem : Real.sqrt (1 / 4 - tStar) = Real.tanh w / 2 := by
      rw [hrem_star, Real.sqrt_sq (by linarith)]
    rw [hF_end, hsqrt_ratio, Real.arsinh_sinh, hsqrt_rem]
    ring
  -- Piece 3: [1/4, 1/2] via FTC on G(t) = t * arcsin(sqrt(1/(4t))) + (1/2) sqrt(t - 1/4)
  have hP3 : (∫ t in (1 / 4 : ℝ)..(1 / 2), (Real.arcsin (Real.sqrt (1 / (4 * t))) - Real.pi / 4)) =
      1 / 4 - Real.pi / 16 := by
    have hcont_arc_Icc : ContinuousOn (fun t : ℝ => Real.arcsin (Real.sqrt (1 / (4 * t)))) (Icc (1 / 4) (1 / 2)) := by
      refine Real.continuous_arcsin.comp_continuousOn ?_
      refine ContinuousOn.sqrt ?_
      exact continuousOn_const.div (continuousOn_const.mul continuousOn_id) (fun x hx => by linarith [hx.1])
    have hcont_arc : ContinuousOn (fun t : ℝ => Real.arcsin (Real.sqrt (1 / (4 * t)))) (uIcc (1 / 4) (1 / 2)) := by
      rwa [uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
    rw [intervalIntegral.integral_sub (hcont_arc.intervalIntegrable) (continuousOn_const.intervalIntegrable)]
    have hconst : (∫ _ in (1 / 4 : ℝ)..(1 / 2), Real.pi / 4) = Real.pi / 16 := by simp; ring
    rw [hconst]
    congr 1
    let G : ℝ → ℝ := fun t => t * Real.arcsin (Real.sqrt (1 / (4 * t))) + (1 / 2) * Real.sqrt (t - 1 / 4)
    have hG_cont : ContinuousOn G (Icc (1 / 4) (1 / 2)) :=
      (continuousOn_id.mul hcont_arc_Icc).add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const).sqrt)
    have hG_deriv : ∀ x ∈ Ioo (1 / 4 : ℝ) (1 / 2),
        HasDerivAt G (Real.arcsin (Real.sqrt (1 / (4 * x)))) x := by
      intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hrem : 0 < x - 1 / 4 := by linarith [hx.1]
      have hq_pos : 0 < 1 / (4 * x) := by positivity
      have hq_lt1 : 1 / (4 * x) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [hx.1]
      have hq_d : HasDerivAt (fun t : ℝ => 1 / (4 * t)) (-(1 / (4 * x ^ 2))) x := by
        have h1 : HasDerivAt (fun t : ℝ => 4 * t) 4 x := by simpa using (hasDerivAt_id x).const_mul 4
        have hinv : HasDerivAt (fun t : ℝ => 1 / (4 * t)) ((0 * (4 * x) - 1 * 4) / (4 * x) ^ 2) x :=
          (hasDerivAt_const x (1 : ℝ)).div h1 (by positivity)
        convert hinv using 1; ring
      have hsq_d : HasDerivAt (fun t : ℝ => Real.sqrt (1 / (4 * t)))
          ((-(1 / (4 * x ^ 2))) / (2 * Real.sqrt (1 / (4 * x)))) x :=
        hq_d.sqrt (ne_of_gt hq_pos)
      have hsq_lt1 : Real.sqrt (1 / (4 * x)) < 1 := by
        rw [Real.sqrt_lt' (by norm_num)]; linarith
      have harc_d : HasDerivAt (fun t : ℝ => Real.arcsin (Real.sqrt (1 / (4 * t))))
          ((Real.sqrt (1 - (Real.sqrt (1 / (4 * x))) ^ 2))⁻¹ *
           ((-(1 / (4 * x ^ 2))) / (2 * Real.sqrt (1 / (4 * x))))) x := by
        have h1 := (Real.hasDerivAt_arcsin (ne_of_gt (by linarith [Real.sqrt_nonneg (1 / (4 * x))])) (ne_of_lt hsq_lt1)).comp x hsq_d
        simpa only [Function.comp_def, one_div] using h1
      have hprod_d : HasDerivAt (fun t : ℝ => t * Real.arcsin (Real.sqrt (1 / (4 * t))))
          (1 * Real.arcsin (Real.sqrt (1 / (4 * x))) +
           x * ((Real.sqrt (1 - (Real.sqrt (1 / (4 * x))) ^ 2))⁻¹ *
            ((-(1 / (4 * x ^ 2))) / (2 * Real.sqrt (1 / (4 * x)))))) x :=
        (hasDerivAt_id x).mul harc_d
      have hrem_d : HasDerivAt (fun t : ℝ => t - 1 / 4) 1 x := by
        simpa using (hasDerivAt_id x).sub_const (1 / 4 : ℝ)
      have hterm2_d : HasDerivAt (fun t : ℝ => (1 / 2) * Real.sqrt (t - 1 / 4))
          ((1 / 2) * (1 / (2 * Real.sqrt (x - 1 / 4)))) x :=
        (hrem_d.sqrt (ne_of_gt hrem)).const_mul (1 / 2)
      have hG_d : HasDerivAt G _ x := hprod_d.add hterm2_d
      convert hG_d using 1
      have hsq1 : (Real.sqrt (1 / (4 * x))) ^ 2 = 1 / (4 * x) := Real.sq_sqrt (le_of_lt hq_pos)
      have h1sub : 1 - 1 / (4 * x) = (x - 1 / 4) / x := by field_simp
      have hsqrt_prod : Real.sqrt ((x - 1 / 4) / x) * Real.sqrt (1 / (4 * x)) = Real.sqrt (x - 1 / 4) / (2 * x) := by
        rw [← Real.sqrt_mul (by positivity),
            show ((x - 1 / 4) / x) * (1 / (4 * x)) = (x - 1 / 4) / (2 * x) ^ 2 by field_simp; ring,
            Real.sqrt_div (le_of_lt hrem), Real.sqrt_sq (by positivity)]
      rw [hsq1, h1sub]
      have hsq_rem_ne : Real.sqrt (x - 1 / 4) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrem)
      have hsq_q_ne : Real.sqrt (1 / (4 * x)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq_pos)
      have hsq_s_ne : Real.sqrt ((x - 1 / 4) / x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hx_ne : x ≠ 0 := ne_of_gt hx0
      have hcancel : (Real.sqrt ((x - 1 / 4) / x))⁻¹ * (-(1 / (4 * x ^ 2)) / (2 * Real.sqrt (1 / (4 * x)))) =
          -(1 / (4 * x * Real.sqrt (x - 1 / 4))) := by
        have hstep : Real.sqrt ((x - 1 / 4) / x) * (2 * Real.sqrt (1 / (4 * x))) = Real.sqrt (x - 1 / 4) / x := by
          calc Real.sqrt ((x - 1 / 4) / x) * (2 * Real.sqrt (1 / (4 * x)))
              = 2 * (Real.sqrt ((x - 1 / 4) / x) * Real.sqrt (1 / (4 * x))) := by ring
            _ = 2 * (Real.sqrt (x - 1 / 4) / (2 * x)) := by rw [hsqrt_prod]
            _ = Real.sqrt (x - 1 / 4) / x := by field_simp
        calc (Real.sqrt ((x - 1 / 4) / x))⁻¹ * (-(1 / (4 * x ^ 2)) / (2 * Real.sqrt (1 / (4 * x))))
            = -(1 / (4 * x ^ 2 * (Real.sqrt ((x - 1 / 4) / x) * (2 * Real.sqrt (1 / (4 * x)))))) := by
              field_simp
          _ = -(1 / (4 * x ^ 2 * (Real.sqrt (x - 1 / 4) / x))) := by rw [hstep]
          _ = -(1 / (4 * x * Real.sqrt (x - 1 / 4))) := by field_simp
      rw [hcancel]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
      hG_cont hG_deriv (hcont_arc.intervalIntegrable)]
    dsimp [G]
    have hv1 : (1 / (4 * (1 / 2 : ℝ))) = (Real.sqrt 2 / 2) ^ 2 := by
      have : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      ring_nf; linarith
    have hsqrt_half : Real.sqrt (1 / (4 * (1 / 2 : ℝ))) = Real.sqrt 2 / 2 := by
      rw [hv1, Real.sqrt_sq (by positivity)]
    have hrem_half : Real.sqrt ((1 / 2 : ℝ) - 1 / 4) = 1 / 2 := by
      rw [show (1 / 2 : ℝ) - 1 / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h14 : (1 / (4 * (1 / 4 : ℝ))) = 1 := by norm_num
    rw [hsqrt_half, hrem_half, h14, Real.sqrt_one, Real.arcsin_one,
        show Real.arcsin (Real.sqrt 2 / 2) = Real.pi / 4 by
          rw [← Real.sin_pi_div_four]; exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    norm_num; ring
  rw [hP1, hP2, hP3]
  dsimp [w]
  ring

/-- Strict concavity of `tanh` on `(0, ∞)` proves that `5:3` parity-splitting on the V-valley
    strictly breaks below the parity-blind global floor `Φ_1(f_V) = (1 + tanh(1 - π/4)) / 4`. -/
theorem tanh_strict_concave_weight_3_1 (u : ℝ) (hu : 0 < u) :
    (3 / 4 : ℝ) * Real.tanh ((2 / 3) * u) + (1 / 4 : ℝ) * Real.tanh (2 * u) < Real.tanh u := by
  -- Set t = exp((2/3) u) > 1. Then:
  -- tanh((2/3) u) = (t^2 - 1)/(t^2 + 1)
  -- tanh(u) = (t^3 - 1)/(t^3 + 1)
  -- tanh(2 u) = (t^6 - 1)/(t^6 + 1)
  -- Direct polynomial factorization of RHS - LHS:
  -- 4 (t^3 - 1)/(t^3 + 1) - 3 (t^2 - 1)/(t^2 + 1) - (t^6 - 1)/(t^6 + 1)
  -- = 2 t^2 (t - 1)^3 (t + 1) (t^4 + 2 t^3 + 3 t^2 + 2 t + 1) / ((t^2 + 1)(t^3 + 1)(t^6 + 1)) > 0!
  set x : ℝ := u / 3
  have hx : 0 < x := by positivity
  set t : ℝ := Real.exp x
  have ht1 : 1 < t := Real.one_lt_exp_iff.mpr hx
  have ht0 : 0 < t := by linarith
  have hth : ∀ (k : ℕ), Real.tanh ((k : ℝ) * x) = (t ^ (2 * k) - 1) / (t ^ (2 * k) + 1) := by
    intro k
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hp : Real.exp ((k : ℝ) * x) = t ^ k := by
      dsimp [t]; rw [← Real.exp_natCast_mul]
    have hm : Real.exp (-((k : ℝ) * x)) = (t ^ k)⁻¹ := by
      rw [Real.exp_neg, hp]
    rw [hp, hm]
    have htk : t ^ k ≠ 0 := pow_ne_zero k (ne_of_gt ht0)
    have hpos : 0 < t ^ (2 * k) + 1 := by positivity
    have hpow : t ^ k * t ^ k = t ^ (2 * k) := by rw [← pow_add, two_mul]
    field_simp
    nlinarith [hpow]
  have h23 : (2 / 3 : ℝ) * u = ((2 : ℕ) : ℝ) * x := by dsimp [x]; ring
  have h1 : u = ((3 : ℕ) : ℝ) * x := by dsimp [x]; ring
  have h2 : 2 * u = ((6 : ℕ) : ℝ) * x := by dsimp [x]; ring
  rw [h23, h2, h1, hth 2, hth 3, hth 6]
  have hd1 : 0 < t ^ 4 + 1 := by positivity
  have hd2 : 0 < t ^ 6 + 1 := by positivity
  have hd3 : 0 < t ^ 12 + 1 := by positivity
  rw [← sub_pos]
  have hnum : (t ^ 6 - 1) / (t ^ 6 + 1) -
      ((3 / 4 : ℝ) * ((t ^ 4 - 1) / (t ^ 4 + 1)) + (1 / 4 : ℝ) * ((t ^ 12 - 1) / (t ^ 12 + 1))) =
      ((t ^ 2 - 1) ^ 3 * t ^ 4 * (3 * t ^ 8 + 5 * t ^ 6 + 6 * t ^ 4 + 5 * t ^ 2 + 3) / 2) /
      ((t ^ 4 + 1) * (t ^ 6 + 1) * (t ^ 12 + 1)) := by
    field_simp
    ring
  rw [hnum]
  have htm1 : 0 < t ^ 2 - 1 := by nlinarith
  positivity

theorem vValley_EO_breaks_parity_blind_floor :
    let u : ℝ := 1 - Real.pi / 4
    (1 / 4 : ℝ) + (3 / 16 : ℝ) * Real.tanh ((2 / 3) * u) + (1 / 16 : ℝ) * Real.tanh (2 * u) <
      (1 + Real.tanh u) / 4 := by
  intro u
  have hu : 0 < u := by dsimp [u]; linarith [Real.pi_lt_four]
  have h := tanh_strict_concave_weight_3_1 u hu
  linarith

/-! ## Section M2: Unified `ZMod q` Modular Dichotomy & `O,E,O,E` Mod-4 Collapse -/

/-- Coprime regime (`IsUnit (A : ZMod q)`): `v ↦ A v + B` permutes `ZMod q` bijectively with
    a UNIQUE critical zero-step residue `v*_q = -B · A⁻¹`. -/
theorem affine_mod_dichotomy_coprime (q : ℕ) (A B : ℤ) (hA : IsUnit (A : ZMod q)) :
    (∃! v : ZMod q, (A : ZMod q) * v + (B : ZMod q) = 0) ∧
    Function.Bijective (fun v : ZMod q => (A : ZMod q) * v + (B : ZMod q)) := by
  obtain ⟨u, hu⟩ := hA
  constructor
  · refine ⟨-(B : ZMod q) * (u⁻¹ : (ZMod q)ˣ), ?_, fun v hv => ?_⟩
    · rw [← hu]
      calc (u : ZMod q) * (-(B : ZMod q) * (u⁻¹ : (ZMod q)ˣ)) + (B : ZMod q)
          = -(B : ZMod q) * ((u : ZMod q) * (u⁻¹ : (ZMod q)ˣ)) + (B : ZMod q) := by ring
        _ = -(B : ZMod q) * 1 + (B : ZMod q) := by rw [Units.mul_inv]
        _ = 0 := by ring
    · rw [← hu] at hv
      have h1 : (u : ZMod q) * v = -(B : ZMod q) := eq_neg_of_add_eq_zero_left hv
      calc v = (u⁻¹ : (ZMod q)ˣ) * ((u : ZMod q) * v) := by rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = (u⁻¹ : (ZMod q)ˣ) * (-(B : ZMod q)) := by rw [h1]
        _ = -(B : ZMod q) * (u⁻¹ : (ZMod q)ˣ) := by ring
  · refine ⟨fun v₁ v₂ h => ?_, fun y => ?_⟩
    · rw [← hu] at h
      have h1 : (u : ZMod q) * v₁ = (u : ZMod q) * v₂ := add_right_cancel h
      calc v₁ = (u⁻¹ : (ZMod q)ˣ) * ((u : ZMod q) * v₁) := by rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = (u⁻¹ : (ZMod q)ˣ) * ((u : ZMod q) * v₂) := by rw [h1]
        _ = v₂ := by rw [← mul_assoc, Units.inv_mul, one_mul]
    · refine ⟨(u⁻¹ : (ZMod q)ˣ) * (y - (B : ZMod q)), ?_⟩
      rw [← hu]
      calc (u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) * (y - (B : ZMod q))) + (B : ZMod q)
          = ((u : ZMod q) * (u⁻¹ : (ZMod q)ˣ)) * (y - (B : ZMod q)) + (B : ZMod q) := by ring
        _ = 1 * (y - (B : ZMod q)) + (B : ZMod q) := by rw [Units.mul_inv]
        _ = y := by ring

/-- Divisible regime (`(q : ℤ) ∣ A`): every length-`L` run sum in `A v + B` has residue `L · B`
    in `ZMod q`, completely independent of the permutation `π`. -/
theorem affine_mod_dichotomy_dvd (q : ℕ) (A B : ℤ) (hdvd : (q : ℤ) ∣ A)
    (p : ℕ → ℤ) (u L : ℕ) :
    ((∑ i ∈ Finset.Ico u (u + L), (A * p i + B) : ℤ) : ZMod q) =
      (L : ZMod q) * (B : ZMod q) := by
  have hA0 : (A : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd A q).mpr hdvd
  push_cast
  simp [hA0, Finset.sum_const, Nat.card_Ico]

/-- Alternating parity (`O,E,O,E`) avoids `2 : ZMod 4` across EVERY view `A v + B` with
    `A ≡ 2 (mod 4)` and `B` odd (`2v+1, 2v+3, 6v+1, 6v+5, 6v+7, 10v+3, …`). -/
theorem alt_parity_mod4_zero_residue2_zmod (A B : ℤ) (hA : A % 4 = 2) (hB : B % 2 = 1)
    (n : ℕ) (p : ℕ → ℤ) (halt : ∀ k, k + 1 < n → (p k + p (k + 1)) % 2 = 1)
    (u L : ℕ) (hL : 1 ≤ L) (huL : u + L ≤ n) :
    ((∑ i ∈ Finset.Ico u (u + L), (A * p i + B) : ℤ) : ZMod 4) ≠ 2 := by
  have hA4 : (A : ZMod 4) = 2 := by
    have hd : ((4 : ℕ) : ℤ) ∣ A - 2 := by omega
    have hz : ((A - 2 : ℤ) : ZMod 4) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hd
    push_cast at hz; linear_combination hz
  have hB4 : (B : ZMod 4) = 1 ∨ (B : ZMod 4) = 3 := by
    have hrem : B % 4 = 1 ∨ B % 4 = 3 := by omega
    rcases hrem with h1 | h3
    · left
      have hd : ((4 : ℕ) : ℤ) ∣ B - 1 := by omega
      have hz : ((B - 1 : ℤ) : ZMod 4) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hd
      push_cast at hz; linear_combination hz
    · right
      have hd : ((4 : ℕ) : ℤ) ∣ B - 3 := by omega
      have hz : ((B - 3 : ℤ) : ZMod 4) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hd
      push_cast at hz; linear_combination hz
  have hpair : ∀ k, k + 1 < n →
      (((A * p k + B) + (A * p (k + 1) + B) : ℤ) : ZMod 4) = 0 := by
    intro k hk
    have hsum := halt k hk
    let qA := A / 4
    let qS := (p k + p (k + 1)) / 2
    let qB := B / 2
    have hA_eq : A = 4 * qA + 2 := by dsimp [qA]; omega
    have hS_eq : p k + p (k + 1) = 2 * qS + 1 := by dsimp [qS]; omega
    have hB_eq : B = 2 * qB + 1 := by dsimp [qB]; omega
    have hdvd : ((4 : ℕ) : ℤ) ∣ (A * p k + B + (A * p (k + 1) + B)) := by
      refine ⟨qA * (2 * qS + 1) + qS + qB + 1, ?_⟩
      have h1 : A * p k + B + (A * p (k + 1) + B) = A * (p k + p (k + 1)) + 2 * B := by ring
      rw [h1, hA_eq, hS_eq, hB_eq]; push_cast; ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hdvd
  have heven : ∀ a t, a + 2 * t ≤ n →
      ((∑ i ∈ Finset.Ico a (a + 2 * t), (A * p i + B) : ℤ) : ZMod 4) = 0 := by
    intro a t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro hat
      have hsp : a + 2 * (t + 1) = (a + 2 * t) + 2 := by omega
      rw [hsp, ← Finset.sum_Ico_consecutive (f := fun i => A * p i + B) (m := a) (n := a + 2 * t) (k := a + 2 * t + 2) (by omega) (by omega),
          Int.cast_add, ih (by omega), zero_add]
      have h2 : Finset.Ico (a + 2 * t) (a + 2 * t + 2) = {a + 2 * t, a + 2 * t + 1} := by
        ext x; simp [Finset.mem_Ico]; omega
      rw [h2, Finset.sum_pair (by omega : a + 2 * t ≠ a + 2 * t + 1)]
      exact hpair (a + 2 * t) (by omega)
  rcases Nat.even_or_odd L with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [show t + t = 2 * t by omega] at huL ⊢
    rw [heven u t huL]
    decide
  · have hsp : u + (2 * t + 1) = (u + 2 * t) + 1 := by omega
    rw [hsp, ← Finset.sum_Ico_consecutive (f := fun i => A * p i + B) (m := u) (n := u + 2 * t) (k := u + 2 * t + 1) (by omega) (by omega),
        Int.cast_add, heven u t (by omega), zero_add, Nat.Ico_succ_singleton, Finset.sum_singleton]
    push_cast
    rw [hA4]
    -- Show (2 : ZMod 4) * (π (u + 2*t) : ZMod 4) + (B : ZMod 4) is odd (1 or 3), hence ≠ 2
    have hx4 : (p (u + 2 * t) : ZMod 4) = 0 ∨ (p (u + 2 * t) : ZMod 4) = 1 ∨
        (p (u + 2 * t) : ZMod 4) = 2 ∨ (p (u + 2 * t) : ZMod 4) = 3 := by
      have : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
      exact this _
    rcases hB4 with hB | hB <;> rw [hB] <;> rcases hx4 with h | h | h | h <;> rw [h] <;> decide

/-! ## Section M3: Exact `O_asc ‖ E_asc` Primality Equivalence (`↔ Nat.Prime (2 * m - 1)`) -/

def oAscEAscM (m i : ℕ) : ℕ :=
  if i < m then 2 * i + 1 else 2 * (i - m) + 2

def segSumM (p : ℕ → ℕ) (u L : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico u (u + L), p i

private theorem oAscEAscM_prefix (m k : ℕ) (hk : k ≤ 2 * m) :
    ∑ i ∈ Finset.range k, oAscEAscM m i =
      if k ≤ m then k * k else m * m + (k - m) * (k - m + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    unfold oAscEAscM
    by_cases hkm : k < m
    · simp only [hkm, show k ≤ m by omega, show k + 1 ≤ m by omega, ↓reduceIte]; ring
    · by_cases hke : k = m
      · subst hke; simp only [show ¬ k < k by omega, le_refl, show ¬ k + 1 ≤ k by omega, ↓reduceIte]; simp
      · simp only [hkm, show ¬ k ≤ m by omega, show ¬ k + 1 ≤ m by omega, ↓reduceIte]
        have : k + 1 - m = (k - m) + 1 := by omega
        rw [this]; ring

private theorem oAscEAscM_segSum_formula (m u L : ℕ) (huL : u + L ≤ 2 * m) :
    segSumM (oAscEAscM m) u L =
      if u + L ≤ m then L * (2 * u + L)
      else if m ≤ u then L * (2 * (u - m) + L + 1)
      else L * (L + 1) + (m - u) * (2 * m - 1) - 2 * L * (m - u) := by
  have hseg : segSumM (oAscEAscM m) u L + ∑ i ∈ Finset.range u, oAscEAscM m i =
      ∑ i ∈ Finset.range (u + L), oAscEAscM m i := by
    unfold segSumM
    rw [add_comm]
    have := Finset.sum_Ico_consecutive (f := oAscEAscM m) (Nat.zero_le u) (Nat.le_add_right u L)
    simpa [Nat.Ico_zero_eq_range] using this
  rw [oAscEAscM_prefix m u (by omega), oAscEAscM_prefix m (u + L) huL] at hseg
  by_cases hO : u + L ≤ m
  · simp only [hO, show u ≤ m by omega, ↓reduceIte] at hseg ⊢
    zify at hseg ⊢; nlinarith
  · by_cases hE : m ≤ u
    · simp only [hO, hE, ↓reduceIte]
      by_cases hu_eq : u = m
      · subst hu_eq
        simp only [le_refl, show ¬ u + L ≤ u by omega, ↓reduceIte, Nat.add_sub_cancel_left] at hseg
        simp only [Nat.sub_self]; zify at hseg ⊢; nlinarith
      · simp only [show ¬ u ≤ m by omega, show ¬ u + L ≤ m by omega, ↓reduceIte] at hseg
        have e1 : u + L - m = (u - m) + L := by omega
        rw [e1] at hseg
        zify at hseg ⊢; nlinarith
    · simp only [hO, hE, ↓reduceIte]
      simp only [show u ≤ m by omega, show ¬ u + L ≤ m by omega, ↓reduceIte] at hseg
      have hle : 2 * L * (m - u) ≤ L * (L + 1) + (m - u) * (2 * m - 1) := by
        zify [show u ≤ m by omega, show m ≤ u + L by omega, show 1 ≤ 2 * m by omega] at hseg ⊢
        nlinarith
      zify [hle, show u ≤ m by omega, show m ≤ u + L by omega, show 1 ≤ 2 * m by omega] at hseg ⊢
      nlinarith

/-- **Full Primality Equivalence:** For every `m ≥ 2`, `O_asc ‖ E_asc` on `{1, …, 2m}` has
    ZERO same-length collisions **if and only if** `2 * m - 1` is prime! -/
theorem oAscEAsc_zero_sameLen_iff_prime (m : ℕ) (hm : 2 ≤ m) :
    (∀ L u₁ u₂, 1 ≤ L → u₁ + L ≤ 2 * m → u₂ + L ≤ 2 * m →
      segSumM (oAscEAscM m) u₁ L = segSumM (oAscEAscM m) u₂ L → u₁ = u₂) ↔
    Nat.Prime (2 * m - 1) := by
  constructor
  · -- (→) Contrapositive: if 2m - 1 ≥ 3 is composite, exhibit an explicit collision at length L = minFac(2m-1)!
    intro hzero
    by_contra hnp
    have hgt1 : 1 < 2 * m - 1 := by omega
    have hne1 : 2 * m - 1 ≠ 1 := by omega
    let L := (2 * m - 1).minFac
    have hLp : Nat.Prime L := Nat.minFac_prime hne1
    have hLdvd : L ∣ 2 * m - 1 := Nat.minFac_dvd (2 * m - 1)
    have hL_ne : L ≠ 2 * m - 1 := fun h => hnp (h ▸ hLp)
    obtain ⟨q, hq⟩ := hLdvd
    have hL_odd : L % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one L with h0 | h1
      · have : (2 * m - 1) % 2 = 0 := by rw [hq, Nat.mul_mod, h0]; simp
        omega
      · exact h1
    have hq_odd : q % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
      · have : (2 * m - 1) % 2 = 0 := by rw [hq, Nat.mul_mod, h0]; simp
        omega
      · exact h1
    have hL_ge3 : 3 ≤ L := by have := hLp.two_le; omega
    have hq_ge3 : 3 ≤ q := by
      by_contra hlt; push Not at hlt
      have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl <;> simp at hq <;> omega
    let u₁ := (q - 1) / 2
    let u₂ := m - 1
    have hu1_fit : u₁ + L ≤ m := by
      have h2u1 : 2 * u₁ = q - 1 := by dsimp [u₁]; omega
      have hmul : 2 * u₁ + 2 * L ≤ 2 * m := by
        zify [show 1 ≤ 2 * m by omega, show 1 ≤ q by omega] at hq h2u1 ⊢
        nlinarith
      omega
    have hu2_fit : u₂ + L ≤ 2 * m := by
      have : L < 2 * m - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) ⟨q, hq⟩) hL_ne
      omega
    have heq : segSumM (oAscEAscM m) u₁ L = segSumM (oAscEAscM m) u₂ L := by
      rw [oAscEAscM_segSum_formula m u₁ L (by omega), oAscEAscM_segSum_formula m u₂ L hu2_fit]
      simp only [hu1_fit, show ¬ u₂ + L ≤ m by omega, show ¬ m ≤ u₂ by omega, ↓reduceIte]
      have hm_u2 : m - u₂ = 1 := by dsimp [u₂]; omega
      have h2u1 : 2 * u₁ = q - 1 := by dsimp [u₁]; omega
      rw [hm_u2, one_mul, mul_one, hq]
      zify [show 2 * L ≤ L * (L + 1) + L * q by nlinarith, show 1 ≤ q by omega] at h2u1 ⊢
      nlinarith
    have hcontra := hzero L u₁ u₂ (by omega) (by omega) hu2_fit heq
    omega
  · -- (←) If 2m - 1 is prime, no cross-boundary sum can be divisible by L < 2m - 1, and each region is strictly monotone!
    intro hprime L u₁ u₂ hL hu₁ hu₂ heq
    by_cases hL2m : L = 2 * m
    · omega
    · rw [oAscEAscM_segSum_formula m u₁ L hu₁, oAscEAscM_segSum_formula m u₂ L hu₂] at heq
      have hnot_dvd : ∀ r, L < 2 * m - 1 → 1 ≤ r → r < L →
          ¬ (L ∣ (L * (L + 1) + r * (2 * m - 1) - 2 * L * r)) := by
        intro r hLlt hr1 hrL hdvd
        have hle : 2 * L * r ≤ L * (L + 1) + r * (2 * m - 1) := by nlinarith
        have hdvd2 : L ∣ r * (2 * m - 1) := by
          obtain ⟨k, hk⟩ := hdvd
          have hadd : L * (L + 1) + r * (2 * m - 1) = L * (k + 2 * r) := by
            zify [hle] at hk ⊢; linarith
          have hmul : L * (L + 1) ≤ L * (k + 2 * r) := by omega
          have hk2 : L + 1 ≤ k + 2 * r := Nat.le_of_mul_le_mul_left hmul (by omega)
          refine ⟨k + 2 * r - (L + 1), ?_⟩
          zify [hk2] at hadd ⊢; linarith
        have hcop : Nat.Coprime L (2 * m - 1) :=
          (hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hLlt)).symm
        have hr_dvd : L ∣ r := hcop.dvd_of_dvd_mul_right hdvd2
        exact absurd (Nat.le_of_dvd (by omega) hr_dvd) (by omega)
      split_ifs at heq with hO1 hO2 hE2 hE1 hO2' hE2' hO2'' hE2''
      · have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < L) heq; omega
      · have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < L) heq; omega
      · exfalso; exact hnot_dvd (m - u₂) (by omega) (by omega) (by omega) ⟨2 * u₁ + L, heq.symm⟩
      · have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < L) heq; omega
      · have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < L) heq; omega
      · exfalso; exact hnot_dvd (m - u₂) (by omega) (by omega) (by omega) ⟨2 * (u₁ - m) + L + 1, heq.symm⟩
      · exfalso; exact hnot_dvd (m - u₁) (by omega) (by omega) (by omega) ⟨2 * u₂ + L, heq⟩
      · exfalso; exact hnot_dvd (m - u₁) (by omega) (by omega) (by omega) ⟨2 * (u₂ - m) + L + 1, heq⟩
      · have hle1 : 2 * L * (m - u₁) ≤ L * (L + 1) + (m - u₁) * (2 * m - 1) := by
          have : 2 * L * (m - u₁) ≤ L * (L + 1) + (m - u₁) * (2 * m - 1) := by
            have := oAscEAscM_segSum_formula m u₁ L hu₁
            have h1 : (m - u₁ : ℤ) * (2 * (m : ℤ) - 1) + (L : ℤ) * ((L : ℤ) + 1) - 2 * (L : ℤ) * (m - u₁ : ℤ) =
                ((u₁ + L - m : ℤ) * (u₁ + L - m + 1) + (m : ℤ) ^ 2 - (u₁ : ℤ) ^ 2) := by
              have hu1m : (u₁ : ℤ) = (m : ℤ) - (m - u₁ : ℤ) := by omega
              have ht1 : (u₁ + L - m : ℤ) = (L : ℤ) - (m - u₁ : ℤ) := by omega
              nlinarith
            have h2 : 0 ≤ (u₁ + L - m : ℤ) * (u₁ + L - m + 1) + (m : ℤ) ^ 2 - (u₁ : ℤ) ^ 2 := by
              have : (u₁ : ℤ) ≤ m := by omega
              have : (0 : ℤ) ≤ u₁ + L - m := by omega
              nlinarith
            zify [show u₁ ≤ m by omega, show 1 ≤ 2 * m by omega]
            linarith
          exact this
        have hle2 : 2 * L * (m - u₂) ≤ L * (L + 1) + (m - u₂) * (2 * m - 1) := by
          have h1 : (m - u₂ : ℤ) * (2 * (m : ℤ) - 1) + (L : ℤ) * ((L : ℤ) + 1) - 2 * (L : ℤ) * (m - u₂ : ℤ) =
              ((u₂ + L - m : ℤ) * (u₂ + L - m + 1) + (m : ℤ) ^ 2 - (u₂ : ℤ) ^ 2) := by
            have hu2m : (u₂ : ℤ) = (m : ℤ) - (m - u₂ : ℤ) := by omega
            have ht2 : (u₂ + L - m : ℤ) = (L : ℤ) - (m - u₂ : ℤ) := by omega
            nlinarith
          have h2 : 0 ≤ (u₂ + L - m : ℤ) * (u₂ + L - m + 1) + (m : ℤ) ^ 2 - (u₂ : ℤ) ^ 2 := by
            have : (u₂ : ℤ) ≤ m := by omega
            have : (0 : ℤ) ≤ u₂ + L - m := by omega
            nlinarith
          zify [show u₂ ≤ m by omega, show 1 ≤ 2 * m by omega]
          linarith
        zify [hle1, hle2, show u₁ ≤ m by omega, show u₂ ≤ m by omega, show 1 ≤ 2 * m by omega] at heq
        have hfac : (((m : ℤ) - u₁) - ((m : ℤ) - u₂)) * (2 * (m : ℤ) - 1 - 2 * (L : ℤ)) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with hz | hz
        · omega
        · omega

/-! ## Section M4: Real AM–GM Coverage Minimum, Unified Flat Dead Parabola, & Fejér-Cosine CS -/

/-- Exact sharp two-quadrant continuum minimum matching Core Lean 4's
    `high_S_forces_even_extension_coverage`:
    for `c₀, c₁ ≥ 0` with `c₀ + c₁ ≤ 1/2`, the two-quadrant coverage
    `max 0 (3/64 - c₀²/2) + max 0 (3/64 - c₁²/2)` is bounded below by `(√6 - 2) / 16`,
    attained at `(√6 / 8, (4 - √6) / 8)`, and strictly exceeds Core Lean 4's rational `7 / 256`
    (since `39² = 1521 < 1536 = 16² · 6`, so `7/256` captures `97.33%` of the sharp floor). -/
theorem upper_half_even_ext_real_min (c0 c1 : ℝ) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1)
    (hsum : c0 + c1 ≤ 1 / 2) :
    (Real.sqrt 6 - 2) / 16 ≤ max 0 (3 / 64 - c0 ^ 2 / 2) + max 0 (3 / 64 - c1 ^ 2 / 2) ∧
    (7 / 256 : ℝ) < (Real.sqrt 6 - 2) / 16 ∧
    (max 0 (3 / 64 - (Real.sqrt 6 / 8) ^ 2 / 2) +
     max 0 (3 / 64 - ((4 - Real.sqrt 6) / 8) ^ 2 / 2) = (Real.sqrt 6 - 2) / 16) := by
  have hsq6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsq6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsq6_lt : Real.sqrt 6 < 2.5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq6_gt : (39 / 16 : ℝ) < Real.sqrt 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 39 / 16)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨?_, by linarith, ?_⟩
  · by_cases h0 : Real.sqrt 6 / 8 ≤ c0
    · have hc1_le : c1 ≤ (4 - Real.sqrt 6) / 8 := by linarith
      have h1 : (Real.sqrt 6 - 2) / 16 ≤ 3 / 64 - c1 ^ 2 / 2 := by nlinarith [hsq6]
      have h2 : (0 : ℝ) ≤ max 0 (3 / 64 - c0 ^ 2 / 2) := le_max_left _ _
      have h3 : 3 / 64 - c1 ^ 2 / 2 ≤ max 0 (3 / 64 - c1 ^ 2 / 2) := le_max_right _ _
      linarith
    · by_cases h1 : Real.sqrt 6 / 8 ≤ c1
      · have hc0_le : c0 ≤ (4 - Real.sqrt 6) / 8 := by linarith
        have ha : (Real.sqrt 6 - 2) / 16 ≤ 3 / 64 - c0 ^ 2 / 2 := by nlinarith [hsq6]
        have hb : (0 : ℝ) ≤ max 0 (3 / 64 - c1 ^ 2 / 2) := le_max_left _ _
        have hc : 3 / 64 - c0 ^ 2 / 2 ≤ max 0 (3 / 64 - c0 ^ 2 / 2) := le_max_right _ _
        linarith
      · push Not at h0 h1
        have hm0 : 3 / 64 - c0 ^ 2 / 2 ≤ max 0 (3 / 64 - c0 ^ 2 / 2) := le_max_right _ _
        have hm1 : 3 / 64 - c1 ^ 2 / 2 ≤ max 0 (3 / 64 - c1 ^ 2 / 2) := le_max_right _ _
        by_cases hs : c0 + c1 ≤ Real.sqrt 6 / 8
        · have hsq_le : c0 ^ 2 + c1 ^ 2 ≤ (c0 + c1) ^ 2 := by nlinarith
          have hs2 : (c0 + c1) ^ 2 ≤ (Real.sqrt 6 / 8) ^ 2 := by nlinarith
          nlinarith [hsq6]
        · push Not at hs
          have hprod : 0 ≤ (Real.sqrt 6 / 8 - c0) * (Real.sqrt 6 / 8 - c1) := by nlinarith
          have hq : ((c0 + c1) - 1 / 2) * ((c0 + c1) + 1 / 2 - Real.sqrt 6 / 4) ≤ 0 := by nlinarith
          nlinarith [hsq6]
  · have hA : 3 / 64 - (Real.sqrt 6 / 8) ^ 2 / 2 = 0 := by nlinarith [hsq6]
    have hB : 3 / 64 - ((4 - Real.sqrt 6) / 8) ^ 2 / 2 = (Real.sqrt 6 - 2) / 16 := by nlinarith [hsq6]
    rw [hA, hB, max_self, max_eq_right (by linarith)]
    ring

/-- Exact unified `E‖O` flat dead-fraction parabola:
    `D_dead(p_O, p_E) = 3/32 + (1/16)(p_O - 1/2)² + (1/16)(p_E - 1/2)² ≥ 3/32`,
    with equality iff `p_O = p_E = 1/2`. -/
theorem flat_dead_parabola_min (pO pE : ℝ) :
    3 / 32 ≤ 3 / 32 + (1 / 16) * (pO - 1 / 2) ^ 2 + (1 / 16) * (pE - 1 / 2) ^ 2 ∧
    (3 / 32 + (1 / 16) * (pO - 1 / 2) ^ 2 + (1 / 16) * (pE - 1 / 2) ^ 2 = 3 / 32 ↔
      pO = 1 / 2 ∧ pE = 1 / 2) := by
  constructor
  · nlinarith [sq_nonneg (pO - 1 / 2), sq_nonneg (pE - 1 / 2)]
  · constructor
    · intro h
      have h1 : (pO - 1 / 2) ^ 2 = 0 := by nlinarith [sq_nonneg (pO - 1 / 2), sq_nonneg (pE - 1 / 2)]
      have h2 : (pE - 1 / 2) ^ 2 = 0 := by nlinarith [sq_nonneg (pO - 1 / 2), sq_nonneg (pE - 1 / 2)]
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨rfl, rfl⟩; norm_num

theorem flat_multispeed_dead_gt_one_sixteenth (MO ME : ℝ) (hMO : 0 < MO) (hME : 0 < ME) :
    (1 / 16 : ℝ) < 1 / 16 + 1 / (32 * MO) + 1 / (32 * ME) := by
  have h1 : 0 < 1 / (32 * MO) := by positivity
  have h2 : 0 < 1 / (32 * ME) := by positivity
  linarith

/-- **Real Fejér–Cosine Cauchy–Schwarz Variance Lower Bound** (using Mathlib's
    `Finset.sum_mul_sq_le_sq_mul_sq`): for any window length `B > 0`, bin counts `c`, and
    test cosine `φ`, the squared discrepancy `(B · ⟨c, φ⟩ - M · S₁)²` is bounded by
    `(1/B) · (∑ (B c_w - M)²) · (B S₂ - S₁²)`. -/
theorem real_fejer_cosine_cauchy_schwarz (B : ℕ) (hB : 0 < B) (c φ : ℕ → ℝ) :
    let M : ℝ := ∑ w ∈ Finset.range B, c w
    let S1 : ℝ := ∑ w ∈ Finset.range B, φ w
    let S2 : ℝ := ∑ w ∈ Finset.range B, (φ w) ^ 2
    let IP : ℝ := ∑ w ∈ Finset.range B, c w * φ w
    (B : ℝ) * ((B : ℝ) * IP - M * S1) ^ 2 ≤
      (∑ w ∈ Finset.range B, ((B : ℝ) * c w - M) ^ 2) * ((B : ℝ) * S2 - S1 ^ 2) := by
  intro M S1 S2 IP
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range B)
    (fun w => (B : ℝ) * c w - M) (fun w => (B : ℝ) * φ w - S1)
  have hL : ∑ w ∈ Finset.range B, ((B : ℝ) * c w - M) * ((B : ℝ) * φ w - S1) =
      (B : ℝ) * ((B : ℝ) * IP - M * S1) := by
    have hexp : ∀ w, ((B : ℝ) * c w - M) * ((B : ℝ) * φ w - S1) =
        (B : ℝ) ^ 2 * (c w * φ w) - (B : ℝ) * S1 * c w - (B : ℝ) * M * φ w + M * S1 := fun w => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
             Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [M, S1, IP]; ring
  have hR2 : ∑ w ∈ Finset.range B, ((B : ℝ) * φ w - S1) ^ 2 =
      (B : ℝ) * ((B : ℝ) * S2 - S1 ^ 2) := by
    have hexp : ∀ w, ((B : ℝ) * φ w - S1) ^ 2 =
        (B : ℝ) ^ 2 * (φ w) ^ 2 - (2 * (B : ℝ) * S1) * φ w + S1 ^ 2 := fun w => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
             Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [S1, S2]; ring
  rw [hL, hR2] at hcs
  have hfac : ((B : ℝ) * ((B : ℝ) * IP - M * S1)) ^ 2 =
      (B : ℝ) * ((B : ℝ) * ((B : ℝ) * IP - M * S1) ^ 2) := by ring
  have hfacR : (∑ w ∈ Finset.range B, ((B : ℝ) * c w - M) ^ 2) * ((B : ℝ) * ((B : ℝ) * S2 - S1 ^ 2)) =
      (B : ℝ) * ((∑ w ∈ Finset.range B, ((B : ℝ) * c w - M) ^ 2) * ((B : ℝ) * S2 - S1 ^ 2)) := by ring
  rw [hfac, hfacR] at hcs
  exact le_of_mul_le_mul_left hcs hBpos

end Erdos34Mathlib

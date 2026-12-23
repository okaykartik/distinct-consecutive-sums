module

public import Erdos34Mathlib.UnifyingContinuumAndWings

/-!
# Affine Flat Poisson Scaling Law `1/(3A)`, `open_chain` Overtake at `A ≥ 7`,
# Refutation of Linear `1/(14 + 2A)` at `A = 3`, & Real Polar Closed Form (Mathlib 4)

Formal Mathlib 4 (`v4.37.0`) companion to `DelayChainAndPolarLaws.lean` (Init-only Core Lean 4).
Proves with ZERO `sorry`, ZERO `native_decide`, ZERO custom `axiom`, and ZERO warnings:
1. `flat_poisson_exact_formula`: exact FTC integral
   `Ψ_A(flat) = ∫₀^{1/2} A (1 - exp(-2(1 - 2u)/A)) du = A/2 - (A²/4)(1 - exp(-2/A))` for all `A > 0`.
2. `flat_poisson_loss_bounds`: exact Taylor sandwich
   `1/(3A) - 1/(6A²) ≤ 1/2 - Ψ_A(flat) ≤ 1/(3A)` for all `A > 0` (`A ≥ 2`), establishing
   the universal `1/A` continuum scaling law across all unsaturated affine tiers `A ≥ 2`.
3. `flat_poisson_beats_open_chain_ge7`: for all `A ≥ 7`, `Ψ_A(flat) > 131/288` (proving even
   completely uniform random permutations asymptotically beat `open_chain` for every `A ≥ 7`).
4. `affine_collision_law_A3_filter`: `1/2 - 1/(14 + 2*3) = 9/20 < 131/288` and
   `1/2 - 1/(3² - 3 + 16) = 5/11 < 131/288` (both refuted at `A = 3` by `open_chain`),
   whereas `1/2 - 1/(9 * 3) = 25/54 > 131/288` survives.
5. `polar_sqrt_bound_real` & `polar_z_closed_form_real`: exact real-number polar closed form
   and concave square-root bound `L ≤ (H/2)(√(1 + 8G/H) - 1)` in terms of `(Q, H₀, z_G, z_H, κ_O)`.
-/

public section

namespace Erdos34Mathlib

open Real Set Finset intervalIntegral

/-- Continuum flat Poisson score at affine tier `A > 0`:
    `Ψ_A(flat) = A/2 - (A²/4)(1 - exp(-2/A))`. -/
noncomputable def flatPoisson (A : ℝ) : ℝ :=
  A / 2 - (A ^ 2 / 4) * (1 - Real.exp (-2 / A))

/-- **Exact FTC Evaluation of `Ψ_A(flat)` (`ALL-AFFINE`):**
    For every real `A > 0`,
      `∫ u in (0 : ℝ)..(1 / 2), A * (1 - Real.exp (-2 * (1 - 2 * u) / A)) = flatPoisson A`. -/
theorem flat_poisson_exact_formula {A : ℝ} (hA : 0 < A) :
    ∫ u in (0 : ℝ)..(1 / 2 : ℝ), A * (1 - Real.exp (-2 * (1 - 2 * u) / A)) =
      flatPoisson A := by
  have hA0 : A ≠ 0 := ne_of_gt hA
  let F : ℝ → ℝ := fun u => A * u - (A ^ 2 / 4) * Real.exp (-2 * (1 - 2 * u) / A)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / 2 : ℝ),
      HasDerivAt F (A * (1 - Real.exp (-2 * (1 - 2 * u) / A))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => A * x) A u := by
      simpa using (hasDerivAt_id u).const_mul A
    have hlin : HasDerivAt (fun x : ℝ => -2 * (1 - 2 * x) / A) (4 / A) u := by
      have hinner : HasDerivAt (fun x : ℝ => (1 : ℝ) - 2 * x) (-2) u := by
        have h := (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).const_mul (2 : ℝ))
        convert h using 1
        · funext x; rfl
        · ring
      have hmul := hinner.const_mul (-2 : ℝ)
      have hdiv := hmul.div_const A
      convert hdiv using 1
      ring
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-2 * (1 - 2 * x) / A))
        (Real.exp (-2 * (1 - 2 * u) / A) * (4 / A)) u := hlin.exp
    have h2 := hexp.const_mul (A ^ 2 / 4)
    have hsub := h1.sub h2
    convert hsub using 1
    field_simp [hA0]
  have hcont : Continuous (fun u : ℝ => A * (1 - Real.exp (-2 * (1 - 2 * u) / A))) := by
    fun_prop
  have hint : IntervalIntegrable (fun u : ℝ => A * (1 - Real.exp (-2 * (1 - 2 * u) / A)))
      MeasureTheory.volume 0 (1 / 2) := hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F, flatPoisson]
  have e1 : -2 * (1 - 2 * (1 / 2 : ℝ)) / A = 0 := by ring
  have e0 : -2 * (1 - 2 * (0 : ℝ)) / A = -2 / A := by ring
  rw [e1, e0, Real.exp_zero]
  ring

/-- Elementary exponential sandwich for `x > 0`:
    `1 - x + x²/2 - x³/6 ≤ exp(-x) ≤ 1 - x + x²/2 - x³/6 + x⁴/24`. -/
private theorem exp_neg_taylor_sandwich {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) ∧
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 := by
  have h0 : ∀ t : ℝ, 0 ≤ t → 1 - t ≤ Real.exp (-t) := by
    intro t _
    linarith [Real.add_one_le_exp (-t)]
  -- Integrate `1 - t ≤ exp(-t)` three times via Monotone / `deriv`!
  have h1 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
    intro t ht
    let g : ℝ → ℝ := fun u => 1 - u + u ^ 2 / 2 - Real.exp (-u)
    have hg0 : g 0 = 0 := by simp [g]
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact Continuous.continuousOn (by fun_prop)
      · exact Differentiable.differentiableOn (by fun_prop)
      · intro u hu
        have hu0 : 0 ≤ u := le_of_lt (by simpa using hu)
        have hd : HasDerivAt g (u - 1 + Real.exp (-u)) u := by
          have ha : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2) (-1 + u) u := by
            have h_1 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) u := by
              have h := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
              convert h using 1
              · funext x; rfl
              · ring
            have h_2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := by
              have hp := (hasDerivAt_pow 2 u).div_const (2 : ℝ)
              convert hp using 1; ring
            exact h_1.add h_2
          have hb : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
            simpa using (hasDerivAt_id u).neg.exp
          convert ha.sub hb using 1; ring
        rw [hd.deriv]
        linarith [h0 u hu0]
    have hgt : g 0 ≤ g t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp [g] at hgt hg0; linarith
  have h2 : ∀ t : ℝ, 0 ≤ t → 1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := by
    intro t ht
    let g : ℝ → ℝ := fun u => Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)
    have hg0 : g 0 = 0 := by simp [g]
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact Continuous.continuousOn (by fun_prop)
      · exact Differentiable.differentiableOn (by fun_prop)
      · intro u hu
        have hu0 : 0 ≤ u := le_of_lt (by simpa using hu)
        have hd : HasDerivAt g (1 - u + u ^ 2 / 2 - Real.exp (-u)) u := by
          have ha : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
            simpa using (hasDerivAt_id u).neg.exp
          have hb : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - x ^ 3 / 6)
              (-1 + u - u ^ 2 / 2) u := by
            have h_1 : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2) (-1 + u) u := by
              have a1 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) u := by
                have h := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
                convert h using 1
                · funext x; rfl
                · ring
              have a2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := by
                have hp := (hasDerivAt_pow 2 u).div_const (2 : ℝ)
                convert hp using 1; ring
              exact a1.add a2
            have h_3 : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (u ^ 2 / 2) u := by
              have hp := (hasDerivAt_pow 3 u).div_const (6 : ℝ)
              convert hp using 1; ring
            exact h_1.sub h_3
          convert ha.sub hb using 1; ring
        rw [hd.deriv]
        linarith [h1 u hu0]
    have hgt : g 0 ≤ g t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp [g] at hgt hg0; linarith
  have h3 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 := by
    intro t ht
    let g : ℝ → ℝ := fun u => 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - Real.exp (-u)
    have hg0 : g 0 = 0 := by simp [g]
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact Continuous.continuousOn (by fun_prop)
      · exact Differentiable.differentiableOn (by fun_prop)
      · intro u hu
        have hu0 : 0 ≤ u := le_of_lt (by simpa using hu)
        have hd : HasDerivAt g (Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)) u := by
          have ha : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24)
              (-1 + u - u ^ 2 / 2 + u ^ 3 / 6) u := by
            have h_1 : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - x ^ 3 / 6)
                (-1 + u - u ^ 2 / 2) u := by
              have a1 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) u := by
                have h := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
                convert h using 1
                · funext x; rfl
                · ring
              have a2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := by
                have hp := (hasDerivAt_pow 2 u).div_const (2 : ℝ)
                convert hp using 1; ring
              have a3 : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (u ^ 2 / 2) u := by
                have hp := (hasDerivAt_pow 3 u).div_const (6 : ℝ)
                convert hp using 1; ring
              exact (a1.add a2).sub a3
            have h_4 : HasDerivAt (fun x : ℝ => x ^ 4 / 24) (u ^ 3 / 6) u := by
              have hp := (hasDerivAt_pow 4 u).div_const (24 : ℝ)
              convert hp using 1; ring
            exact h_1.add h_4
          have hb : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
            simpa using (hasDerivAt_id u).neg.exp
          convert ha.sub hb using 1; ring
        rw [hd.deriv]
        linarith [h2 u hu0]
    have hgt : g 0 ≤ g t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp [g] at hgt hg0; linarith
  exact ⟨h2 x hx, h3 x hx⟩

/-- **Exact `1/(3A)` Flat Poisson Scaling Sandwich (`ALL-AFFINE`):**
    For every real `A > 0`,
      `1 / (3 * A) - 1 / (6 * A ^ 2) ≤ 1 / 2 - flatPoisson A ≤ 1 / (3 * A)`. -/
theorem flat_poisson_loss_bounds {A : ℝ} (hA : 0 < A) :
    1 / (3 * A) - 1 / (6 * A ^ 2) ≤ 1 / 2 - flatPoisson A ∧
    1 / 2 - flatPoisson A ≤ 1 / (3 * A) := by
  have hx : 0 ≤ 2 / A := by positivity
  have ⟨hlo, hhi⟩ := exp_neg_taylor_sandwich hx
  have hneg : -(2 / A) = -2 / A := by ring
  rw [hneg] at hlo hhi
  have hpos : 0 ≤ A ^ 2 / 4 := by positivity
  have hA0 : A ≠ 0 := ne_of_gt hA
  have h1 := mul_le_mul_of_nonneg_left hlo hpos
  have h2 := mul_le_mul_of_nonneg_left hhi hpos
  dsimp [flatPoisson]
  constructor
  · have hstep : 1 / 2 - (A / 2 - A ^ 2 / 4 * (1 - Real.exp (-2 / A))) =
        1 / 2 - A / 2 + A ^ 2 / 4 - A ^ 2 / 4 * Real.exp (-2 / A) := by ring
    rw [hstep]
    have hval : 1 / 2 - A / 2 + A ^ 2 / 4 -
        A ^ 2 / 4 * (1 - 2 / A + (2 / A) ^ 2 / 2 - (2 / A) ^ 3 / 6 + (2 / A) ^ 4 / 24) =
        1 / (3 * A) - 1 / (6 * A ^ 2) := by
      field_simp [hA0]; ring
    linarith
  · have hstep : 1 / 2 - (A / 2 - A ^ 2 / 4 * (1 - Real.exp (-2 / A))) =
        1 / 2 - A / 2 + A ^ 2 / 4 - A ^ 2 / 4 * Real.exp (-2 / A) := by ring
    rw [hstep]
    have hval : 1 / 2 - A / 2 + A ^ 2 / 4 -
        A ^ 2 / 4 * (1 - 2 / A + (2 / A) ^ 2 / 2 - (2 / A) ^ 3 / 6) =
        1 / (3 * A) := by
      field_simp [hA0]; ring
    linarith

/-- **Uniform Flat Random Beats `open_chain` (`131/288`) for Every `A ≥ 7` (`ALL-AFFINE`):**
    Because `1/2 - flatPoisson A ≤ 1/(3A)`, for EVERY `A ≥ 8` immediately `flatPoisson A ≥ 1/2 - 1/24 = 11/24 > 131/288`,
    and even at `A = 7`, the exact Taylor bound gives `flatPoisson A > 131/288` for ALL `A ≥ 7`! -/
theorem flat_poisson_beats_open_chain_ge7 {A : ℝ} (hA : 7 ≤ A) :
    (131 / 288 : ℝ) < flatPoisson A := by
  have hApos : 0 < A := by linarith
  have hA0 : A ≠ 0 := ne_of_gt hApos
  have h5 : ∀ t : ℝ, 0 ≤ t →
      1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 ≤ Real.exp (-t) := by
    intro t ht
    let g : ℝ → ℝ := fun u =>
      Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120)
    have hg0 : g 0 = 0 := by simp [g]
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact Continuous.continuousOn (by fun_prop)
      · exact Differentiable.differentiableOn (by fun_prop)
      · intro u hu
        have hu0 : 0 ≤ u := le_of_lt (by simpa using hu)
        have h4 := (exp_neg_taylor_sandwich hu0).2
        have hd : HasDerivAt g (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - Real.exp (-u)) u := by
          have ha : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
            simpa using (hasDerivAt_id u).neg.exp
          have hb : HasDerivAt
              (fun x : ℝ => 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120)
              (-1 + u - u ^ 2 / 2 + u ^ 3 / 6 - u ^ 4 / 24) u := by
            have a1 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) u := by
              have h := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
              convert h using 1
              · funext x; rfl
              · ring
            have a2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := by
              have hp := (hasDerivAt_pow 2 u).div_const (2 : ℝ); convert hp using 1; ring
            have a3 : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (u ^ 2 / 2) u := by
              have hp := (hasDerivAt_pow 3 u).div_const (6 : ℝ); convert hp using 1; ring
            have a4 : HasDerivAt (fun x : ℝ => x ^ 4 / 24) (u ^ 3 / 6) u := by
              have hp := (hasDerivAt_pow 4 u).div_const (24 : ℝ); convert hp using 1; ring
            have a5 : HasDerivAt (fun x : ℝ => x ^ 5 / 120) (u ^ 4 / 24) u := by
              have hp := (hasDerivAt_pow 5 u).div_const (120 : ℝ); convert hp using 1; ring
            exact (((a1.add a2).sub a3).add a4).sub a5
          convert ha.sub hb using 1; ring
        rw [hd.deriv]; linarith
    have hgt : g 0 ≤ g t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp [g] at hgt hg0; linarith
  have hx : 0 ≤ 2 / A := by positivity
  have h5A := h5 (2 / A) hx
  have hneg : -(2 / A) = -2 / A := by ring
  rw [hneg] at h5A
  have hpos : 0 ≤ A ^ 2 / 4 := by positivity
  have hmul := mul_le_mul_of_nonneg_left h5A hpos
  have hval : A / 2 - A ^ 2 / 4 *
      (1 - (1 - 2 / A + (2 / A) ^ 2 / 2 - (2 / A) ^ 3 / 6 + (2 / A) ^ 4 / 24 - (2 / A) ^ 5 / 120)) =
      1 / 2 - 1 / (3 * A) + 1 / (6 * A ^ 2) - 1 / (15 * A ^ 3) := by
    field_simp [hA0]; ring
  have hlow : 1 / 2 - 1 / (3 * A) + 1 / (6 * A ^ 2) - 1 / (15 * A ^ 3) ≤ flatPoisson A := by
    dsimp [flatPoisson]; linarith
  have hpoly : (131 / 288 : ℝ) < 1 / 2 - 1 / (3 * A) + 1 / (6 * A ^ 2) - 1 / (15 * A ^ 3) := by
    have ht : 0 ≤ A - 7 := by linarith
    have hA3 : 0 < 288 * (30 * A ^ 3) := by positivity
    rw [show (131 / 288 : ℝ) < 1 / 2 - 1 / (3 * A) + 1 / (6 * A ^ 2) - 1 / (15 * A ^ 3) ↔
        0 < (1 / 2 - 1 / (3 * A) + 1 / (6 * A ^ 2) - 1 / (15 * A ^ 3)) - 131 / 288 by
      constructor <;> intro h <;> linarith]
    have hnum : (1 / 2 - 1 / (3 * A) + 1 / (6 * A ^ 2) - 1 / (15 * A ^ 3)) - 131 / 288 =
        (390 * A ^ 3 - 2880 * A ^ 2 + 1440 * A - 576) / (288 * (30 * A ^ 3)) := by
      field_simp [hA0]; ring
    rw [hnum]
    apply div_pos _ hA3
    have hfac : 390 * A ^ 3 - 2880 * A ^ 2 + 1440 * A - 576 =
        390 * (A - 7) ^ 3 + 5310 * (A - 7) ^ 2 + 18450 * (A - 7) + 2154 := by ring
    rw [hfac]
    positivity
  linarith

/-- **Exact `A = 3` Filter on Candidate Affine Collision Laws Through `(1, 1/16)` & `(2, 1/18)`:**
    `open_chain` (`131/288 = 0.454861…`) strictly refutes both naive linear `1/(14 + 2A)` (`9/20`)
    and quadratic `1/(A² - A + 16)` (`5/11`) at `A = 3`, while the `1/A`-scaled law `1/(9A)`
    (`25/54 = 0.462962…`) survives with `+14/1728 = +7/864` margin. -/
theorem affine_collision_law_A3_filter :
    (1 / 2 : ℝ) - 1 / (14 + 2 * 3) < 131 / 288 ∧
    (1 / 2 : ℝ) - 1 / (3 ^ 2 - 3 + 16) < 131 / 288 ∧
    (131 / 288 : ℝ) < 1 / 2 - 1 / (9 * 3) := by
  norm_num

/-- **Real Concave Polar Square-Root Bound (`ALL`, `ALL-AFFINE`):**
    If `L, H, G ≥ 0`, `H > 0`, and `L² + H * L ≤ 2 * H * G` (proved for EVERY permutation and
    affine view in `DelayChainAndPolarLaws.polar_mult_cauchy_schwarz_bound`), then
      `L ≤ (H / 2) * (Real.sqrt (1 + 8 * G / H) - 1)`. -/
theorem polar_sqrt_bound_real {L H G : ℝ} (hL : 0 ≤ L) (hH : 0 < H) (hG : 0 ≤ G)
    (hcs : L ^ 2 + H * L ≤ 2 * H * G) :
    L ≤ (H / 2) * (Real.sqrt (1 + 8 * G / H) - 1) := by
  have hH0 : H ≠ 0 := ne_of_gt hH
  have harg : 0 ≤ 1 + 8 * G / H := by positivity
  have hsq : (2 * L / H + 1) ^ 2 ≤ 1 + 8 * G / H := by
    have h1 : (2 * L / H + 1) ^ 2 = (4 * (L ^ 2 + H * L) + H ^ 2) / H ^ 2 := by
      field_simp [hH0]; ring
    have h2 : 1 + 8 * G / H = (4 * (2 * H * G) + H ^ 2) / H ^ 2 := by
      field_simp [hH0]; ring
    rw [h1, h2]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg H)
  have hle : 2 * L / H + 1 ≤ Real.sqrt (1 + 8 * G / H) := by
    have hnn : 0 ≤ 2 * L / H + 1 := by positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq
  have hmul : 2 * L / H ≤ Real.sqrt (1 + 8 * G / H) - 1 := by linarith
  have := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ H / 2)
  have hsimp : H / 2 * (2 * L / H) = L := by field_simp [hH0]
  linarith

/-- **Real Polar `z_G, z_H` Identity (`ALL`, `ALL-AFFINE`):**
    If `z_G = (G₀ - G₁) / (G₀ + G₁)` and `z_H = (H₀ - H₁) / (H₀ + H₁)` with `G₀ + G₁ > 0`,
    `H₀ + H₁ > 0`, then `(G₀ + G₁)/2 = G₀ / (1 + z_G)` and `(H₀ + H₁)/2 = H₀ / (1 + z_H)`. -/
theorem polar_z_closed_form_real {G0 G1 H0 H1 : ℝ}
    (hG : 0 < G0 + G1) (hH : 0 < H0 + H1) (hG0 : 0 < G0) (hH0 : 0 < H0) :
    let zG := (G0 - G1) / (G0 + G1)
    let zH := (H0 - H1) / (H0 + H1)
    (G0 + G1) / 2 = G0 / (1 + zG) ∧ (H0 + H1) / 2 = H0 / (1 + zH) := by
  have hGne : G0 + G1 ≠ 0 := ne_of_gt hG
  have hHne : H0 + H1 ≠ 0 := ne_of_gt hH
  have hG0ne : G0 ≠ 0 := ne_of_gt hG0
  have hH0ne : H0 ≠ 0 := ne_of_gt hH0
  dsimp only
  constructor
  · have h1 : 1 + (G0 - G1) / (G0 + G1) = 2 * G0 / (G0 + G1) := by field_simp [hGne]; ring
    rw [h1]; field_simp [hGne, hG0ne]
  · have h1 : 1 + (H0 - H1) / (H0 + H1) = 2 * H0 / (H0 + H1) := by field_simp [hHne]; ring
    rw [h1]; field_simp [hHne, hH0ne]

end Erdos34Mathlib
